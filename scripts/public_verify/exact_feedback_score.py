#!/usr/bin/env python3
"""Standalone exact rational verification of the 64D reported-feedback controller.

Verifies the complete rectangular-Kraus public-report feedback controller on the
16 local frame projectors, confirming:
  - identical erased nonselective channel across all 16 first-party settings,
  - second-party marginal 1/4 at first-party setting 0 versus 0 at setting 2,
  - exact rational witness expectation 61/16 on the designated 64D witness S_wit
    (derived directly by inverting the 16-projector local frame; no external
    coefficient files or private imports).
"""
from collections import defaultdict
from itertools import combinations, product
from sympy import I, Matrix, Rational as R, eye, expand, zeros


def local_projectors_and_dual():
    es = [eye(4)[:, i] for i in range(4)]
    vs = es + [es[i] + phase * es[j] for phase in (1, I) for i, j in combinations(range(4), 2)]
    # P_k are rank-1 projectors (trace 1); selected event operators are M_k = P_k / 2 (trace 1/2)
    ps = [v * v.H / (v.H * v)[0] for v in vs]
    ms = [p / 2 for p in ps]
    for m in ms:
        assert m.H == m and m.trace() == R(1, 2) and 2 * m * m == m
    synth = Matrix.hstack(*(m.reshape(16, 1) for m in ms))
    assert synth.rank() == 16
    return ps, ms, synth.inv()


def flatten64(m):
    return {
        tuple(4 * ((i >> d) & 3) + ((j >> d) & 3) for d in (4, 2, 0)): v
        for (i, j), v in m.todok().items()
    }


def transform_tensor3(m16, data):
    cols = [[(i, m16[i, j]) for i in range(16) if m16[i, j]] for j in range(16)]
    for axis in range(3):
        nxt = defaultdict(int)
        for key, v in data.items():
            for i, a in cols[key[axis]]:
                nxt[key[:axis] + (i,) + key[axis + 1 :]] += a * v
        data = {k: expand(v) for k, v in nxt.items() if expand(v) != 0}
    return data


def lab_kraus(p, outcome):
    q = p if outcome == 0 else eye(4) - p
    ks = []
    for h in range(4):
        k = Matrix(2, 2, lambda x, i: q[h, 2 * i + x] / 2)
        ks.extend([k, k])
    return ks


def apply_kraus(ks, rho):
    out = zeros(ks[0].rows, ks[0].rows)
    for k in ks:
        out += k * rho * k.H
    return out.applyfunc(expand)


def is_complete(ks, dim_in):
    acc = zeros(dim_in, dim_in)
    for k in ks:
        acc += k.H * k
    return acc.applyfunc(expand) == eye(dim_in)


def choi_matrix(ks, dim_in, dim_out):
    size = dim_in * dim_out
    out = zeros(size, size)
    for i, j in product(range(dim_in), repeat=2):
        for x, y in product(range(dim_out), repeat=2):
            val = sum(k[x, i].conjugate() * k[y, j] for k in ks)
            out[dim_out * i + x, dim_out * j + y] = expand(val)
    return out


def verify_feedback_61_16():
    ps, ms, synth_inv = local_projectors_and_dual()

    # Exact witness S_wit = (63/64) I_64 - (1/4) W_coh and its 613 exact weights
    a, b = zeros(64, 1), zeros(64, 1)
    for x, y in product(range(2), repeat=2):
        a[24 * x + 6 * y] = 1
        b[36 * x + 18 * y + 1] = 1
    w_coh = (a + b) * (a + b).H / 2
    s_wit = R(63, 64) * eye(64) - w_coh / 4
    weights = transform_tensor3(synth_inv, flatten64(s_wit))
    assert len(weights) == 613

    # Local Kraus operators for all 16 settings & both outcomes
    labs = [[lab_kraus(p, o) for o in range(2)] for p in ps]
    tag = [Matrix(4, 2, lambda r, c, a_out=a_out: 1 if r == 2 * c + a_out else 0) for a_out in range(2)]
    erase = [tag[a_out].H for a_out in range(2)]
    reset = [[Matrix(2, 2, lambda r, c, a=a, j=j: 1 if (r == a and c == j) else 0) for j in range(2)] for a in range(2)]
    controller = [k * tag[a_out].H for a_out in range(2) for k in reset[a_out]]
    finish = [Matrix(4, 2, lambda r, c, j=j: 1 if (r == 0 and c == j) else 0) for j in range(2)]
    source = Matrix([[1, 0], [0, 0]])

    # Verify Kraus completeness for controller, erasure, finish, reset, and tagging maps
    assert is_complete(controller, 4) and is_complete(erase, 4) and is_complete(finish, 2)
    for a_out in range(2):
        assert is_complete(reset[a_out], 2) and is_complete([tag[a_out]], 2)

    # Verify exact nonselective channel equality across ALL 2x2 inputs via Choi matrix J(E_r) = I_4 / 2
    # (and check that tagging followed by classical-record erasure reproduces the same channel)
    expected_choi = R(1, 2) * eye(4)
    for r in range(16):
        nonselective = labs[r][0] + labs[r][1]
        assert is_complete(nonselective, 2)
        assert choi_matrix(nonselective, 2, 2) == expected_choi
        tagged_all = [tag[a_out] * k for a_out in range(2) for k in labs[r][a_out]]
        assert is_complete(tagged_all, 2)
        erased_all = [e * k for e in erase for k in tagged_all]
        assert choi_matrix(erased_all, 2, 2) == expected_choi

    # Compute native outputs for outcome (a, b) on first-party r, second-party s
    # Precompute outcome-resolved outputs on source for each r and a
    after_r = [[apply_kraus(labs[r][a_out], source) for a_out in range(2)] for r in range(16)]
    after_ctrl = [[apply_kraus(reset[a_out], after_r[r][a_out]) for a_out in range(2)] for r in range(16)]

    # Check second-party marginals at s = 0, b = 0 across r = 0 vs r = 2
    marg0 = sum(apply_kraus(labs[0][0], after_ctrl[0][a_out]).trace() for a_out in range(2))
    marg2 = sum(apply_kraus(labs[0][0], after_ctrl[2][a_out]).trace() for a_out in range(2))
    assert expand(marg0) == R(1, 4)
    assert expand(marg2) == 0

    # Evaluate exact witness expectation on the (a=0, b=0, f=0) outcome slice
    native_00 = {}
    for r, s in product(range(16), repeat=2):
        native_00[(r, s)] = apply_kraus(finish, apply_kraus(labs[s][0], after_ctrl[r][0]))

    score = R(0)
    for (r, s, t), w in weights.items():
        prob_000 = expand((ms[t] * native_00[(r, s)]).trace())
        score += w * prob_000
    score = expand(score)
    assert score == R(61, 16), f"Expected 61/16, got {score}"
    print("Nonselective & erased Choi matrices     : all 16 equal I_4 / 2 (exact)")
    print(f"Reported-feedback second-party marginals: r=0 -> {marg0}, r=2 -> {marg2}")
    print(f"Reported-feedback exact witness score   : {score}")


if __name__ == "__main__":
    verify_feedback_61_16()
    print("PASS")
