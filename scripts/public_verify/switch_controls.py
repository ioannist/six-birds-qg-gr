#!/usr/bin/env python3
"""Independent exact controls on the L0/L3/L4/L7 interfaces.

No project imports, floating arithmetic, saved witness coefficients or external
sources. This challenges the application of the theorems to the named pair.
The universal two-order bound and the all-word proof remain Lean results.
"""
from collections import defaultdict
from itertools import combinations, product
from sympy import I, Matrix, Rational as R, eye, sqrt, symbols, expand, zeros


def histories():
    X = Matrix([[0, 1], [1, 0]])
    Y = Matrix([[0, -I], [I, 0]])
    A, B = [(eye(2) + I * m) / sqrt(2) for m in (X, Y)]
    state = Matrix([1, 0])
    # Relative phase of the two orders, fixed initial target.
    a, b = B*A*state, A*B*state
    overlap = expand((b.H*a)[0])
    assert overlap == (1+I)/2
    x, y, z = symbols("x y z", real=True)
    s = (x - I*y)/2
    table = Matrix([(1+z)/2, (1+x)/2, R(1,2) + expand(s*overlap).as_real_imag()[0]])
    assert table.jacobian([x, y, z]).det() == R(1,16)
    assert table[:2, :].jacobian([x, y, z]).rank() == 2
    assert table.subs({x:0, y:1, z:0})[2] == R(3,4)
    bad = {x:R(1,2), y:0, z:1}
    assert list(table.subs(bad)) == [1, R(3,4), R(5,8)]
    # At (d0,d1,s)=(1,0,1/4) the native opposite-sign response
    # to amplitudes (exp(-1),1) equals t*(2t-1)/4, t=1/e.
    # exp(1) > 1+1+1/2, by the strictly positive series tail.
    t = symbols("t", positive=True)
    assert expand(t*t/2 - t/4 - t*(2*t-1)/4) == 0
    assert 1/(1+1+R(1,2)) < R(1,2)
    # Marginal after (project onto 0, bit flip) versus selection on 0.
    proj = Matrix.diag(1, 0)
    masses = [((u*state).H*(u*state))[0]/2 for u in (X*proj, proj*X)]
    assert masses == [R(1,2), 0]
    assert [v/sum(masses) for v in masses] == [1, 0]
    assert [m+((u*state).H*(u*state))[0]/2 for m, u in
            zip(masses,(X*(eye(2)-proj), (eye(2)-proj)*X))] == [R(1,2)]*2


def local_settings():
    # Flatten entries by i,j. Solve for coefficients instead of using the
    # supplied dual frame. The native selected event has scale 1/2 per slot.
    es = [eye(4)[:, i] for i in range(4)]
    vs = es + [es[i]+phase*es[j] for phase in (1,I)
               for i,j in combinations(range(4),2)]
    matrices = [v*v.H/(2*(v.H*v)[0]) for v in vs]
    for m in matrices:
        assert m.H == m and m.trace() == R(1,2) and 2*m*m == m
    synthesis = Matrix.hstack(*(m.reshape(16, 1) for m in matrices))
    assert synthesis.rank() == 16
    # trace(M X) = sum_ij M[j,i] X[i,j]
    evaluation = Matrix.vstack(*(m.T.reshape(1, 16) for m in matrices))
    return synthesis, evaluation


def flatten(m):
    # A_I A_O | B_I B_O | F_t F_c
    return {tuple(4*((i>>d)&3)+((j>>d)&3) for d in (4,2,0)):v
            for (i,j),v in m.todok().items()}


def transform(m, data):
    # Apply the same 16x16 matrix in each of the three tensor coordinates.
    cols = [[(i, m[i,j]) for i in range(16) if m[i,j]] for j in range(16)]
    for axis in range(3):
        transformed = defaultdict(int)
        for key, v in data.items():
            for i, a in cols[key[axis]]:
                transformed[key[:axis]+(i,)+key[axis+1:]] += a*v
        data = {k:expand(v) for k,v in transformed.items() if expand(v) != 0}
    return data


def calibrated_frame():
    a, b = zeros(64, 1), zeros(64, 1)
    for x,y in product(range(2), repeat=2):
        a[24*x+6*y] = 1      # (0,x,x,y,y,0)
        b[36*x+18*y+1] = 1   # (x,y,0,x,y,1)
    gamma = Matrix.hstack(a,b)
    assert gamma.H*gamma == 4*eye(2)
    states = [(a+b)*(a+b).H/2, gamma*gamma.H/2, (a+I*b)*(a+I*b).H/2]
    S = R(63,64)*eye(64)-states[0]/4
    synth, evaluate = local_settings()
    scores = transform(synth.inv(), flatten(S))
    assert transform(synth, scores) == flatten(S)
    n = 16**3
    assert all(v.is_real for v in scores.values())
    print(f"{n} settings, {len(scores)} nonzero weights, {1+5*n} primitive calls")
    norm = sum(abs(v) for v in scores.values())
    print("Sum of absolute weights", norm)
    print("Sufficient uniform error for a strict negative expectation is less than", 1/(16*norm))
    for label, state, expected in zip(("coherent", "dephased", "imaginary"),states,
                                      (-R(1,16), R(31,16), R(31,16))):
        assert state.trace() == 4
        probs = transform(evaluate, flatten(state))
        assert all(v.is_real and 0 <= v <= 1 for v in probs.values())
        observed = sum(w*probs.get(k,0) for k,w in scores.items())
        assert observed == expected == (S*state).trace()
        # Auxiliary sampling model: one independent trial per setting,
        # scoring only 000. Neither independence nor this precision follows
        # from a budget of primitive invocations.
        var = sum(w*w*p*(1-p) for k,w in scores.items() if (p:=probs.get(k,0)))
        assert var > 0
        print(f"{label} score {observed}, one-trial-per-setting variance {var}")
    # Original gap, and a negative score that disappears well before
    # coherence vanishes along the linear dephasing segment.
    g = symbols("g", real=True)
    interp = g*states[0] + (1-g)*states[1]
    assert expand((S*interp).trace()) == R(31,16) - 2*g
    assert (S*interp.subs(g,R(31,32))).trace() == 0


if __name__ == "__main__":
    histories()
    calibrated_frame()
    print("PASS")
