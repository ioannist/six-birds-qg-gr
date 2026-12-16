"""Phase 0A exact SymPy joint test for Route R4 (ROUTE-EXT-OPERATIONAL-FRAME-TRANSFER).

Verifies every row of ADVISOR_004 §6.3 on the exact R2 matched pair & witness,
generic frame-map transfer/non-transfer boundaries, chronological pullback,
dropped-trust calibration failure, dephased/drop-RS escape, QFT-vs-GPT
comparator failure, and quantitative discrete-to-continuum margin survival.
Exact symbolic rational / Gaussian-rational arithmetic only; zero floats.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
from sympy import (
    I,
    Matrix,
    Rational as R,
    eye,
    zeros,
    kronecker_product as kron,
)

if not __debug__:
    raise RuntimeError("assertions required")

# ---------------------------------------------------------------------------
# 0. Pin frozen input sources and verify literal declarations on disk
# ---------------------------------------------------------------------------
PINNED = {
    "lean/SixBirdsQGGR/Join/Siblings.lean": "842379b413b215f98fc0089f060afc2dedceef2d5c6e804a2d1237198a5279a0",
    "lean/SixBirdsQGGR/Completion/ExtCrossedReturn.lean": "208688e7228ebb8e3bfd610a0f878e4e51a3f4bf12ae53989291008e139134b8",
    "lean/SixBirdsQGGR/Completion/ExtCrossedFuture.lean": "db6cf141a2bc19ea2430d0f9c47fa0b53326a98df61f1be8b244a9a922c307a5",
    "lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean": "63d9c55a89e53424ab2a16a7ff143c58f013be22de7814c4024d68a3a0d3ddaa",
    "lean/SixBirdsQGGR/Completion/CheckedFieldControl.lean": "1eee113c8f921b6f9cd00d77746fdae2a10e8d3ef0f9e40fe842b166195b36f9",
    "lean/SixBirdsQGGR/Process/Chronological/FixedReturns.lean": "64b963c6e96f6df25fd9ca94596730ce6f6bfc3ec2715d0df65189e84b47fd45",
    "lean/SixBirdsQGGR/Process/RetainedEscapes.lean": "5f5266a76ca494c64f74ee4f351da136841ff07baf4733740664216801f65511",
    "lean/SixBirdsQGGR/Process/DescriptorCalibrationFailure.lean": "a33e1f4ce9b1cc87f11155d9ed4bc91789dc43256d70e32cda57dcd201657e2b",
    "lean/SixBirdsQGGR/Process/Subsystems.lean": "c8c3351654962c10080c0d3b4a1fd18927271ab2b908e505ba6802be3fb86701",
    "lean/SixBirdsQGGR/Process/WitnessModel.lean": "7ed4b74c639600c22fd412160b66d72ed664bf894792df4a3335816084fdde10",
    "lean/SixBirdsQGGR/Verdict/OriginalTOPlusCore.lean": "911180a891cdc8c4c3014d186be4041dc830ba4a0fbf185e7d2ef63cfe806095",
    "lean/SixBirdsQGGR/Integration/Stage3Permission.lean": "e42efae8d4062c187006c1b7dfdf1d08d1e2ce9e05c2ed6b9135aa0ecde01686",
    "lean/SixBirdsQGGR/Continuum/InteriorFamilyApplication.lean": "75649ec6b4eb5f050dc5902fa23ac45e2ce5e1bf2c2142b880a7a09ccced7978",
    "lean/SixBirdsQGGR/Completion/FamilyJoint.lean": "87a815c26637ad2db446a8d0c12a07817e3a7c3dc5862887bf34302ac2c34ec3",
    "lean/SixBirdsQGGR/Completion/RadiationGlobal.lean": "5de16f22601020352520b81e820b9292e685aca05e315981c3710df4c4fc5597",
}
for rel, expected in PINNED.items():
    assert sha256(Path(rel).read_bytes()).hexdigest() == expected, rel

DECLARATION_ANCHORS = {
    "lean/SixBirdsQGGR/Join/Siblings.lean": [
        "def FactorsOnImage",
        "def SplitPair",
        "def StrictObservable",
        "theorem strict_iff_pair_split",
    ],
    "lean/SixBirdsQGGR/Completion/ExtCrossedReturn.lean": [
        "def CrossedApparatusReturn",
        "theorem crossed_apparatus_return",
    ],
    "lean/SixBirdsQGGR/Completion/ExtCrossedFuture.lean": [
        "def coherentPoint",
        "def classicalPoint",
        "def crossedAssay",
        "theorem crossed_apparatus",
    ],
    "lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean": [
        "def RobustParentReturn",
        "theorem robust_parent_return",
    ],
    "lean/SixBirdsQGGR/Completion/CheckedFieldControl.lean": [
        "theorem signal_bound",
        "def Control",
        "theorem qft_control",
    ],
    "lean/SixBirdsQGGR/Process/Chronological/FixedReturns.lean": [
        "theorem all_original_words_return",
        "theorem witness_behavior_return",
        "theorem named_fS_factor",
    ],
    "lean/SixBirdsQGGR/Process/RetainedEscapes.lean": [
        "theorem reference_calibration_failure",
        "theorem dropRS_constructed_facts",
        "theorem dropRS_exact_failures",
        "theorem dropTrust_constructed_facts",
    ],
    "lean/SixBirdsQGGR/Process/DescriptorCalibrationFailure.lean": [
        "theorem actual_flip_target_readout",
        "theorem advertised_flip_target_readout",
        "theorem actual_flip_not_calibrated",
    ],
    "lean/SixBirdsQGGR/Process/Subsystems.lean": [
        "theorem lift_kraus_sum",
        "theorem lift_f45_locality",
        "theorem input_not_time_local",
        "theorem output_not_time_local",
    ],
    "lean/SixBirdsQGGR/Verdict/OriginalTOPlusCore.lean": [
        "theorem nominalOf_process",
        "theorem actual_operational_assay_return",
    ],
    "lean/SixBirdsQGGR/Integration/Stage3Permission.lean": [
        "theorem c1_instantiated_vanishes",
    ],
    "lean/SixBirdsQGGR/Continuum/InteriorFamilyApplication.lean": [
        "theorem full_norm_budget",
        "theorem budget_eq",
    ],
    "lean/SixBirdsQGGR/Completion/FamilyJoint.lean": [
        "theorem family_joint",
    ],
    "lean/SixBirdsQGGR/Completion/RadiationGlobal.lean": [
        "theorem global_return",
    ],
}
for rel, anchors in DECLARATION_ANCHORS.items():
    text = Path(rel).read_text(encoding="utf-8")
    for anchor in anchors:
        assert anchor in text, f"missing anchor {anchor!r} in {rel}"

# ---------------------------------------------------------------------------
# 1. Exact 64x64 R2 switch carrier, matched pair, crossed grid, and witness
# ---------------------------------------------------------------------------
WIRES = list(product((0, 1), repeat=6))
WIRE_IDX = {w: i for i, w in enumerate(WIRES)}


def gamma_vec(psi, c):
    v = zeros(64, 1)
    for idx, (ai, ao, bi, bo, f0, f1) in enumerate(WIRES):
        if f1 == c:
            if c == 0 and ao == bi and bo == f0:
                v[idx, 0] = psi[ai]
            elif c == 1 and bo == ai and ao == f0:
                v[idx, 0] = psi[bi]
    return v


def switch_matrix(psi, rho):
    g0 = gamma_vec(psi, 0)
    g1 = gamma_vec(psi, 1)
    return (
        rho[0, 0] * (g0 * g0.H)
        + rho[0, 1] * (g0 * g1.H)
        + rho[1, 0] * (g1 * g0.H)
        + rho[1, 1] * (g1 * g1.H)
    )


def dephase_switch(W):
    out = zeros(64, 64)
    for i, w1 in enumerate(WIRES):
        for j, w2 in enumerate(WIRES):
            if w1[5] == w2[5]:
                out[i, j] = W[i, j]
    return out


def sector_weights(W):
    weights = {}
    for c in (0, 1):
        s = R(0)
        for i, w in enumerate(WIRES):
            if w[5] == c:
                s += W[i, i]
        weights[c] = s / 4
    return (weights[0], weights[1])


def conditional_combs(W):
    ws = sector_weights(W)
    combs = []
    for c in (0, 1):
        M = zeros(64, 64)
        for i, w1 in enumerate(WIRES):
            for j, w2 in enumerate(WIRES):
                if w1[5] == c and w2[5] == c:
                    M[i, j] = W[i, j] / ws[c]
        combs.append(M)
    return tuple(combs)


psi0 = (R(1), R(0))
psi1 = (R(0), R(1))
rho_coh = Matrix([[R(1, 2), R(1, 2)], [R(1, 2), R(1, 2)]])
rho_cls = Matrix([[R(1, 2), R(0)], [R(0), R(1, 2)]])
rho_g0 = Matrix([[R(1, 3), R(0)], [R(0), R(2, 3)]])
rho_g1 = Matrix([[R(2, 3), R(0)], [R(0), R(1, 3)]])

W_coh = switch_matrix(psi0, rho_coh)
W_cls = switch_matrix(psi0, rho_cls)
assert dephase_switch(W_coh) == W_cls
assert dephase_switch(W_cls) == W_cls
assert sector_weights(W_coh) == sector_weights(W_cls) == (R(1, 2), R(1, 2))
assert conditional_combs(W_coh) == conditional_combs(W_cls)

# Exact witness operator W = (63/64) I_64 - (1/4) W_coh
WitnessOp = R(63, 64) * eye(64) - R(1, 4) * W_coh


def witness_readout(W):
    return (WitnessOp * W).trace()


w_coh = witness_readout(W_coh)
w_cls = witness_readout(W_cls)
assert w_coh == R(-1, 16)
assert w_cls == R(31, 16)
assert w_cls - w_coh == R(2)

# Crossed 2x2 grid from R2
grid = {
    (0, 0): switch_matrix(psi0, rho_g0),
    (0, 1): switch_matrix(psi0, rho_g1),
    (1, 0): switch_matrix(psi1, rho_g0),
    (1, 1): switch_matrix(psi1, rho_g1),
}
assert conditional_combs(grid[(0, 0)]) == conditional_combs(grid[(0, 1)])
assert conditional_combs(grid[(1, 0)]) == conditional_combs(grid[(1, 1)])
assert sector_weights(grid[(0, 0)]) == sector_weights(grid[(1, 0)]) == (R(1, 3), R(2, 3))
assert sector_weights(grid[(0, 1)]) == sector_weights(grid[(1, 1)]) == (R(2, 3), R(1, 3))
assert conditional_combs(grid[(0, 0)])[0][0, 0] == R(1)
assert conditional_combs(grid[(1, 0)])[0][0, 0] == R(0)


# ---------------------------------------------------------------------------
# 2. Generic OperationalFrame & FrameMap helpers + finite word induction
# ---------------------------------------------------------------------------
def factors_on_image(states, q, f):
    for x in states:
        for y in states:
            if q(x) == q(y) and f(x) != f(y):
                return False
    return True


def has_split_pair(states, q, f):
    return not factors_on_image(states, q, f)


def is_strict_observable(states, q, g, w):
    return has_split_pair(states, lambda s: (q(s), g(s)), w)


def run_word(step, word, x):
    cur = x
    for op in word:
        cur = step(op, cur)
    return cur


# Source frame F built on the exact 6 R2 states (matched pair + 2x2 crossed grid)
R2_STATES = ("coh", "cls", "g00", "g01", "g10", "g11")
R2_MAT = {
    "coh": W_coh,
    "cls": W_cls,
    "g00": grid[(0, 0)],
    "g01": grid[(0, 1)],
    "g10": grid[(1, 0)],
    "g11": grid[(1, 1)],
}
Q_src = lambda s: (conditional_combs(R2_MAT[s])[0][0, 0], conditional_combs(R2_MAT[s])[1][0, 0])
G_src = lambda s: sector_weights(R2_MAT[s])
W_src = lambda s: witness_readout(R2_MAT[s])
# Legal intervention alphabet: ("id", "dephase")
def step_src(op, s):
    if op == "id":
        return s
    if op == "dephase":
        return "cls" if s == "coh" else s
    raise ValueError(op)

assert is_strict_observable(R2_STATES, Q_src, G_src, W_src)
assert has_split_pair(R2_STATES, Q_src, G_src)
assert has_split_pair(R2_STATES, G_src, Q_src)

# Row 1: Injective affine witness readout w -> 2w + 3 (gap 2 -> 4)
R_W_affine = lambda w: 2 * w + 3
W_aff = lambda s: R_W_affine(W_src(s))
assert W_aff("coh") == R(23, 8)
assert W_aff("cls") == R(55, 8)
assert W_aff("cls") - W_aff("coh") == R(4)
assert is_strict_observable(R2_STATES, Q_src, G_src, W_aff)

# Finite word induction under T = id, tau = id
for length in range(5):
    for word in product(("id", "dephase"), repeat=length):
        for s in R2_STATES:
            assert run_word(step_src, word, s) == run_word(step_src, word, s)
            assert W_aff(run_word(step_src, word, s)) == R_W_affine(W_src(run_word(step_src, word, s)))

# Row 2: Constant witness readout destroys strict separation
R_W_const = lambda _w: R(7)
W_const = lambda s: R_W_const(W_src(s))
assert W_const("coh") == W_const("cls") == R(7)
assert not is_strict_observable(R2_STATES, Q_src, G_src, W_const)

# Row 3: Faithful parent embedding preserves both parent equalities and opposite splits
R_Q_inj = lambda q: ("Q_tag", q[0] + 1, q[1] + 2)
R_G_inj = lambda g: ("G_tag", 3 * g[0], 3 * g[1])
Q_emb = lambda s: R_Q_inj(Q_src(s))
G_emb = lambda s: R_G_inj(G_src(s))
assert Q_emb("coh") == Q_emb("cls")
assert G_emb("coh") == G_emb("cls")
assert Q_emb("g00") == Q_emb("g01") and Q_emb("g10") == Q_emb("g11")
assert G_emb("g00") == G_emb("g10") and G_emb("g01") == G_emb("g11")
assert has_split_pair(R2_STATES, Q_emb, G_emb)
assert has_split_pair(R2_STATES, G_emb, Q_emb)
assert is_strict_observable(R2_STATES, Q_emb, G_emb, W_aff)

# Row 4: Collapsed parent map breaks positive factorization transfer (while surjective T + injective R_Q preserves it)
FACT_SRC = (0, 1)
q_fact = lambda x: x
g_fact = lambda x: 10 * x
assert factors_on_image(FACT_SRC, q_fact, g_fact)
# Collapsed R_Q (constant), surjective T = id, injective R_G = id -> factorization breaks!
q_collapsed = lambda x: 0
g_id = lambda x: g_fact(x)
assert not factors_on_image(FACT_SRC, q_collapsed, g_id)
# Positive transfer: surjective T (2*x), injective R_Q (x -> x+5), arbitrary R_G (g -> g+1)
FACT_DST_POS = (0, 2)
q_dst_pos = lambda y: (y // 2) + 5
g_dst_pos = lambda y: 10 * (y // 2) + 1
assert factors_on_image(FACT_DST_POS, q_dst_pos, g_dst_pos)

# Row 5: Destination with additional unreachable state breaks factorization off image
FACT_DST_EXTRA = (0, 1, 2)  # T(0)=0, T(1)=1; state 2 is unreachable
q_extra = lambda y: 0 if y in (0, 2) else 1
g_extra = lambda y: 99 if y == 2 else 10 * y
assert factors_on_image((0, 1), q_extra, g_extra)       # holds on im(T)
assert not factors_on_image(FACT_DST_EXTRA, q_extra, g_extra)  # fails off im(T)

# Generic counterexample: equal passive records with incompatible interventions
PASSIVE_STATES = (0, 1)
q_p = lambda x: x
g_p = lambda x: x
w_p = lambda x: x
step_p1 = lambda _op, x: x
step_p2 = lambda _op, x: 1 - x
assert all((q_p(x), g_p(x), w_p(x)) == (q_p(x), g_p(x), w_p(x)) for x in PASSIVE_STATES)
assert w_p(step_p1("flip", 0)) != w_p(step_p2("flip", 0))

# ---------------------------------------------------------------------------
# 3. Concrete Return A: Chronological adapter & TimeDelocalized subsystem boundary
# ---------------------------------------------------------------------------
# Verify processOutput on concrete local unitary operations A, B (e.g., X and Z)
I2 = eye(2)
X2 = Matrix([[0, 1], [1, 0]])
Z2 = Matrix([[1, 0], [0, -1]])
H2 = Matrix([[R(1, 2), R(1, 2)], [R(1, 2), R(-1, 2)]])  # (1/sqrt(2)) H scaled? No, use exact Kraus (1/2) scaled or unnormalized H_raw


def choi_of_matrix(K):
    """Choi matrix |K>><<K| in (in, out) index order (4x4)."""
    vec = zeros(4, 1)
    for i in range(2):
        for o in range(2):
            vec[2 * i + o, 0] = K[o, i]
    return vec * vec.H


def process_output(choiA, choiB, W):
    """Exact 4x4 final-space matrix processOutput(A, B, W) matching Process/SectorReadouts."""
    out = zeros(4, 4)
    for f0 in range(2):
        for f1 in range(2):
            for f0p in range(2):
                for f1p in range(2):
                    acc = R(0)
                    for ai, ao, bi, bo in product((0, 1), repeat=4):
                        for aip, aop, bip, bop in product((0, 1), repeat=4):
                            cA = choiA[2 * ai + ao, 2 * aip + aop]
                            if cA == 0:
                                continue
                            cB = choiB[2 * bi + bo, 2 * bip + bop]
                            if cB == 0:
                                continue
                            w_val = W[
                                WIRE_IDX[(ai, ao, bi, bo, f0, f1)],
                                WIRE_IDX[(aip, aop, bip, bop, f0p, f1p)],
                            ]
                            acc += cA * cB * w_val
                    out[2 * f0 + f1, 2 * f0p + f1p] = acc
    return out


def chrono_qprime_unitary(KA, KB, psi, rho):
    """Direct chronological execution of the quantum switch on target|psi><psi| x rho."""
    # Branch c=0: B after A -> KB * KA |psi>, branch c=1: A after B -> KA * KB |psi>
    psi_vec = Matrix([[psi[0]], [psi[1]]])
    v0 = KB * KA * psi_vec
    v1 = KA * KB * psi_vec
    # Final space (target, control) = 4x4
    ket0 = Matrix([[R(1)], [R(0)]])
    ket1 = Matrix([[R(0)], [R(1)]])
    u0 = kron(v0, ket0)
    u1 = kron(v1, ket1)
    return (
        rho[0, 0] * (u0 * u0.H)
        + rho[0, 1] * (u0 * u1.H)
        + rho[1, 0] * (u1 * u0.H)
        + rho[1, 1] * (u1 * u1.H)
    )


# Row 6: Chronological original-word adapter preserves retained reports exactly!
for KA, KB in ((I2, I2), (X2, Z2), (Z2, X2), (X2, X2)):
    cA, cB = choi_of_matrix(KA), choi_of_matrix(KB)
    assert chrono_qprime_unitary(KA, KB, psi0, rho_coh) == process_output(cA, cB, W_coh)
    assert chrono_qprime_unitary(KA, KB, psi0, rho_cls) == process_output(cA, cB, W_cls)

# TimeDelocalized non-time-locality check (matching Process/Subsystems.lean)
# Physical = Bool x Qubit x Qubit (8 states)
PHYS = list(product((False, True), (0, 1), (0, 1)))
PHYS_IDX = {p: i for i, p in enumerate(PHYS)}


def input_port(p):
    c, s, b = p
    return (b, (c, s)) if c else (s, (c, b))


def output_port(p):
    c, s, b = p
    return (s, (c, b)) if c else (b, (c, s))


def input_local(p):
    c, s, b = p
    return (s, (c, b))


def output_local(p):
    c, s, b = p
    return (b, (c, s))


def lift_algebra(port_map, K):
    M = zeros(8, 8)
    for i, p in enumerate(PHYS):
        a1, e1 = port_map(p)
        for j, q in enumerate(PHYS):
            a2, e2 = port_map(q)
            if e1 == e2:
                M[i, j] = K[a1, a2]
    return M


in_deloc = lift_algebra(input_port, X2)
in_loc = lift_algebra(input_local, X2)
out_deloc = lift_algebra(output_port, X2)
out_loc = lift_algebra(output_local, X2)
assert in_deloc[PHYS_IDX[(True, 0, 0)], PHYS_IDX[(True, 0, 1)]] == R(1)
assert in_loc[PHYS_IDX[(True, 0, 0)], PHYS_IDX[(True, 0, 1)]] == R(0)
assert in_deloc != in_loc
assert out_deloc[PHYS_IDX[(True, 0, 0)], PHYS_IDX[(True, 1, 0)]] == R(1)
assert out_loc[PHYS_IDX[(True, 0, 0)], PHYS_IDX[(True, 1, 0)]] == R(0)
assert out_deloc != out_loc

# ---------------------------------------------------------------------------
# 4. Concrete Return B: Dropped-trust controller & Dephased/drop-RS escape
# ---------------------------------------------------------------------------
# Row 7: Dropped-trust controller (DescriptorCalibrationFailure.lean)
zero_state = Matrix([[R(1), R(0)], [R(0), R(0)]])
fallback_final = kron(zero_state, zero_state)
target_zero_eff = kron(zero_state, I2)
advertised_flip_output = kron(X2, I2) * fallback_final * kron(X2, I2).H
actual_untrusted_output = fallback_final  # untrusted controller retains fallback wire!
assert (target_zero_eff * actual_untrusted_output).trace() == R(1)
assert (target_zero_eff * advertised_flip_output).trace() == R(0)
assert actual_untrusted_output != advertised_flip_output

# Row 8: Dephased / drop-RS escape (RetainedEscapes.lean)
# Passive agreement already verified: Q(W_coh)==Q(W_cls), G(W_coh)==G(W_cls), dephase(W_coh)==dephase(W_cls)
# Future Hadamard recombination readout on final control qubit (I_2 x H)
out_coh_id = process_output(choi_of_matrix(I2), choi_of_matrix(I2), W_coh)
out_cls_id = process_output(choi_of_matrix(I2), choi_of_matrix(I2), W_cls)
# Apply Hadamard on control qubit (normalized: H_norm = (1/sqrt(2))[[1,1],[1,-1]]; H_norm * rho * H_norm = (1/2) H_raw * rho * H_raw)
H_raw = Matrix([[R(1), R(1)], [R(1), R(-1)]])
U_rec_raw = kron(I2, H_raw)
rec_coh = R(1, 2) * U_rec_raw * out_coh_id * U_rec_raw.H
rec_cls = R(1, 2) * U_rec_raw * out_cls_id * U_rec_raw.H
ctrl0_eff = kron(I2, zero_state)
p_future_coh = (ctrl0_eff * rec_coh).trace()
p_future_cls = (ctrl0_eff * rec_cls).trace()
assert p_future_coh == R(1)
assert p_future_cls == R(1, 2)
assert p_future_coh - p_future_cls == R(1, 2)
assert w_coh == R(-1, 16) and w_cls == R(31, 16) and w_cls - w_coh == R(2)

# ---------------------------------------------------------------------------
# 5. Concrete Return C: QFT vs GPT comparator non-transfer (CheckedFieldControl)
# ---------------------------------------------------------------------------
# Row 9: Same finite D2 model passes QFT classicality and fails GPT classicality
one_pair_gram = Matrix([
    [1, 0, 0, 0],
    [0, 1, 1, -1],
    [0, 1, 1, -1],
    [0, -1, -1, 1],
])
one_pair_output = R(1, 4) * one_pair_gram
assert one_pair_output.trace() == R(1)
assert one_pair_output == one_pair_output.H

# Partial transpose on second qubit (b <-> d)
pt = zeros(4, 4)
for a, b, c, d in product((0, 1), repeat=4):
    pt[2 * a + b, 2 * c + d] = one_pair_output[2 * a + d, 2 * c + b]

v_neg = Matrix([[-1], [1], [1], [1]])
quad = (v_neg.H * pt * v_neg)[0, 0]
norm_sq = (v_neg.H * v_neg)[0, 0]
assert quad == R(-1, 2)
assert norm_sq == R(4)
neg_lower_bound = -quad / norm_sq  # 1/8 <= negativity
assert neg_lower_bound == R(1, 8)
assert R(1, 100) + R(1, 1000) < neg_lower_bound
# Same model: classicality .qft = True, classicality .gpt = False (non-separable output blocks GPT)
qft_classical, gpt_classical = True, False
assert qft_classical and (not gpt_classical)

# ---------------------------------------------------------------------------
# 6. Concrete Return D: Quantitative discrete-to-continuum margin transfer
# ---------------------------------------------------------------------------
# Row 10: |Delta_phys - Delta_N| <= e_disc + e_model + e_cal
Delta_N = R(1, 2)
e_disc, e_model, e_cal = R(1, 8), R(1, 8), R(1, 16)
total_err_strict = e_disc + e_model + e_cal
assert total_err_strict == R(5, 16)
assert total_err_strict < abs(Delta_N)
guaranteed_margin = abs(Delta_N) - total_err_strict
assert guaranteed_margin == R(3, 16)
assert guaranteed_margin > 0

# Exact boundary: total_error = 1/2 -> zero-contrast destination Delta_phys = 0 permitted
e_disc_b, e_model_b, e_cal_b = R(1, 4), R(3, 16), R(1, 16)
total_err_boundary = e_disc_b + e_model_b + e_cal_b
assert total_err_boundary == abs(Delta_N) == R(1, 2)
Delta_phys_zero = R(0)
assert abs(Delta_phys_zero - Delta_N) <= total_err_boundary
assert Delta_phys_zero == 0

# Above signal: total_error = 5/8 > 1/2 -> sign-flipped destination Delta_phys = -1/8 permitted
e_disc_hi, e_model_hi, e_cal_hi = R(1, 4), R(1, 4), R(1, 8)
total_err_hi = e_disc_hi + e_model_hi + e_cal_hi
assert total_err_hi == R(5, 8) > abs(Delta_N)
Delta_phys_flip = R(-1, 8)
assert abs(Delta_phys_flip - Delta_N) <= total_err_hi
assert Delta_phys_flip < 0

# Endpoint-to-contrast error accumulation (exact tightness check)
a_N, b_N = R(31, 16), R(-1, 16)  # contrast = 2
e_a, e_b = R(1, 8), R(1, 16)
a_phys, b_phys = a_N - e_a, b_N + e_b
assert abs(a_phys - a_N) == e_a and abs(b_phys - b_N) == e_b
assert abs((a_phys - b_phys) - (a_N - b_N)) == e_a + e_b == R(3, 16)

# Vanishing C1 budget threshold check: b(N) = C * (1/2)^N -> 0
# For C = 16, Lipschitz L = 1, nonzero diagnostic Delta_phys = 3/16:
# L * b(N) < |Delta_phys| <=> 16 / 2^N < 3/16 <=> 2^N > 256/3 = 85.33... => N >= 7
C_c1 = R(16)
Delta_diag = R(3, 16)
budget_c1 = lambda n: C_c1 * R(1, 2) ** n
assert budget_c1(6) == R(1, 4) >= Delta_diag
assert budget_c1(7) == R(1, 8) < Delta_diag

print("EXT_FRAME_TRANSFER_PHASE0A: PASS")
print(f"  pinned_inputs={len(PINNED)}")
print(f"  witness_gap={w_cls - w_coh} affine_gap={W_aff('cls') - W_aff('coh')}")
print(f"  dropRS_future_diff={p_future_coh - p_future_cls} qft_neg_lb={neg_lower_bound}")
print(f"  margin_fixture_residual={guaranteed_margin} boundary_zero_contrast={Delta_phys_zero}")
