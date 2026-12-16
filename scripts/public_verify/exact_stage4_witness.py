#!/usr/bin/env python3
"""Standalone exact symbolic check for the Stage 4 buffered 48-level witness radical.

Computes the exact reduced two-qubit density matrix of the 48-level Stage 4
positive witness (Lean lower bound N >= 527/5000 in Verdict/Positive/Output.lean),
verifies the Rayleigh lower bound 527/5000 > 11/1000, and verifies the exact
partial-transpose negativity radical (sqrt(1833026) - 674) / 5000 (~0.1360).
No private paths or external project imports are used.
"""
import sympy as sp
from sympy import I, Matrix, Rational as q, diag, eye, kronecker_product as kron, sqrt

X = Matrix([[0, 1], [1, 0]])
Z = diag(1, -1)
Y = I * X * Z
II = eye(2)
P = [II, X, Z, Y]
AB = eye(4)
Q = eye(16)
omega = (AB + kron(X, X)) / 4
native = [0, 1, 2, 3, 4, 3, 2, 1, 0]


def exact(M):
    return M.applyfunc(sp.expand)


def basis(k):
    return kron(*(P[(k >> (2 * i)) & 3] for i in range(4)))


def swap(i, j, cz=False):
    U = sp.zeros(16)
    for x in range(16):
        a, b = (x >> (3 - i)) & 1, (x >> (3 - j)) & 1
        U[x ^ ((a ^ b) * ((8 >> i) + (8 >> j))), x] = (-1) ** (a * b * cz)
    return U


def gates(c=q(4, 5), r=q(3, 5)):
    assert c * c + r * r == 1
    sx = (1 + I) / 2 * (Q + I * basis(1))
    R = (II + I * X) * (X + Z) / 2
    cz = swap(0, 2, True) * swap(0, 2)
    u = swap(1, 2, True)
    return [
        exact(sx * (c * Q + I * r * basis(17))),
        u * swap(2, 3),
        exact(cz * kron(R, II, AB)),
        u,
        exact(sx * (c * Q + I * r * basis(193))),
    ]


def blocks(gs, n, s):
    if s == n:
        return s + 1, gs[n]
    if s == n + 1:
        return s - 1, gs[n].H
    return s, Q


def circuit(gs, word, s):
    U = Q
    for n in word:
        s, V = blocks(gs, n, s)
        U = exact(V * U)
    return s, U


def matter(M):
    return Matrix(4, 4, lambda i, j: sum(M[4 * i + k, 4 * j + k] for k in range(4)))


def pt(M):
    return Matrix(4, 4, lambda i, j: M[2 * (i // 2) + j % 2, 2 * (j // 2) + i % 2])


def verify_stage4_witness_radical():
    gs = gates()
    T5 = circuit(gs, native, 5)[1]
    T11 = circuit(gs, native, 11)[1]
    initial = kron(omega, diag(1, 0, 0, 0))
    rho = exact((matter(exact(T5 * initial * T5.H)) + matter(exact(T11 * initial * T11.H))) / 2)
    assert rho.trace() == 1 and rho.H == rho

    rho_pt = pt(rho)
    # Lean-proved Rayleigh lower bound
    v = Matrix([1, 0, 0, I])
    rayleigh = sp.expand(-(v.H * rho_pt * v)[0] / (v.H * v)[0])
    assert rayleigh == q(527, 5000)
    assert rayleigh > q(11, 1000)

    # Exact partial-transpose eigenvalues & negativity radical
    eigs = list(rho_pt.eigenvals().keys())
    neg_eigs = [e for e in eigs if sp.N(e) < 0]
    assert len(neg_eigs) == 1
    negativity = sp.simplify(-neg_eigs[0])
    expected = (sqrt(1833026) - 674) / 5000
    assert sp.simplify(negativity - expected) == 0
    assert sp.N(negativity) > q(527, 5000)
    print(f"Stage 4 witness Rayleigh lower bound = {rayleigh}")
    print(f"Stage 4 witness exact negativity     = {expected} (~{float(sp.N(expected)):.6f})")


if __name__ == "__main__":
    verify_stage4_witness_radical()
    print("PASS")
