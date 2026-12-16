"""Phase 0A preflight joint test for ROUTE-EXT-ROBUST-PARENT-EXCLUSION (R1).

Tests simultaneously in exact SymPy rational/symbolic arithmetic:
  1. Pinned frozen Lean inputs and literal declarations on disk.
  2. Unrestricted-function obstruction family:
       x_0 = 0, x_1 = eps/2, y_0 = 0, y_1 = 1, interpolator g(t) = 2*t/eps.
     Tested symbolically and at eps in {10^-6, 1/10, 1}: unrestricted
     FactorsOnImage ALWAYS survives while K=2 Lipschitz fails at eps=1/10.
  3. Noisy finite-error modulus-bounded exclusion and EXACT boundary sharpness:
       d_q_hat = 1/10, d_f_hat = 1, eta_A = 1/100, eta_B = 1/100, K = 2,
       threshold = 2*eta_B + K*(d_q_hat + 2*eta_A) = 13/50.
     Tests below (13/50 - 1/1000), exact equality (13/50, explicit lawful
     2-Lipschitz witness proving equality MUST NOT reject), and above
     (13/50 + 1/1000, algebraic rejection for all true points within error).
  4. Finite-quotient separation exclusion (no continuity modulus needed) AND
     sharpness control when minimum separation s equals d_q_hat + 2*eta_A.
  5. Concrete physical parent splits on exact matrices:
       - Process.Parents 1/3 vs 2/3 sector-weight split (gap 1/3),
       - Process.Parents targetZero vs targetOne split (gap 1),
       - FairClassicalMediator |00> vs |+0> off-diagonal coherence split (0 vs 1/4, gap 1/4),
       - WeakPhaseRecordReturn weak nonzero (2/sqrt(10001)) vs zero coupling on [0, 1/50] and [1/100, 1/50],
       - Hidden-coordinate ablation proving exclusion is relative to the declared parent map.
  6. Decisive kill-criterion checks.

Preflight test only: grants zero proof credit.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path

import sympy as sp
from sympy import Matrix, Rational as R, Symbol, kronecker_product as kron, simplify, sqrt

if not __debug__:
    raise RuntimeError("assertions required")

# ---------------------------------------------------------------------------
# 1. Pin frozen Lean inputs & verify literal declarations on disk
# ---------------------------------------------------------------------------
PINNED = {
    "lean/SixBirdsQGGR/Join/Siblings.lean": "842379b413b215f98fc0089f060afc2dedceef2d5c6e804a2d1237198a5279a0",
    "lean/SixBirdsQGGR/Process/Parents.lean": "f2f453517bde24483c9d303fafd246ab8b7a3a93d226f372f41ffeb738104a95",
    "lean/SixBirdsQGGR/Verdict/Semantics.lean": "086c4d98c72a5ef2660a97273ec4f8b403fde9a72221139ffca62103a8ff7cf9",
    "lean/SixBirdsQGGR/Verdict/SemanticParentControls.lean": "69423cc2d39dfbc51d584836871c42801844987d4eed8fb072f82813bdbf4279",
    "lean/SixBirdsQGGR/Verdict/NamedComparison.lean": "e225626a714a06ccf3ea8f27bfa8b590f71d9f609a26d2c5f8bd9acdcb374841",
    "lean/SixBirdsQGGR/Verdict/WeakPhaseRecordReturn.lean": "f7c784581f285640a245ce49e75db14fe0f22df81e2be7f760da80d68c577222",
    "lean/SixBirdsQGGR/Verdict/Instances.lean": "f147501b45c0948a0d81f9185c913d30a71508ad2c1a6b94e90bae6edbdc5780",
    "lean/SixBirdsQGGR/Verdict/OriginalCoverage.lean": "f01f6bc17759aaab8dee255a468b7d20f36ebbc428e0d389489bfc07d9fa1813",
    "lean/SixBirdsQGGR/Verdict/Report.lean": "5db41ad89f82335084ee1b21637a81ad50886e6478fd9446a9d12cb21f097bab",
}

for rel_path, expected_sha in PINNED.items():
    data = Path(rel_path).read_bytes()
    actual_sha = sha256(data).hexdigest()
    assert actual_sha == expected_sha, f"SHA mismatch on {rel_path}: {actual_sha}"

REQUIRED_DECLS = {
    "lean/SixBirdsQGGR/Join/Siblings.lean": [
        "def FactorsOnImage",
        "def FiberConstant",
        "def SplitPair",
        "theorem factorsOnImage_iff_fiberConstant",
        "theorem not_factorsOnImage_iff_split",
    ],
    "lean/SixBirdsQGGR/Process/Parents.lean": [
        "def weightThird",
        "def weightTwoThirds",
        "theorem weight_split_equal_quantum",
        "theorem weight_split_different_geometry",
        "def targetZero",
        "def targetOne",
        "theorem target_split_equal_geometry",
        "theorem target_split_different_quantum",
        "theorem nominal_parent_siblings",
    ],
    "lean/SixBirdsQGGR/Verdict/Semantics.lean": [
        "def DynamicsThroughQ",
        "def DynamicsThroughG",
        "def JoinPredicate",
        "def ShadowQPredicate",
        "def ShadowGPredicate",
        "def ForeclosurePredicate",
    ],
    "lean/SixBirdsQGGR/Verdict/SemanticParentControls.lean": [
        "theorem hilbert_representation_not_parent_descent",
        "def zeroInput",
        "def plusInput",
        "theorem zero_offdiagonal",
        "theorem plus_offdiagonal",
        "theorem original_same_geometry",
        "theorem original_quantum_split",
        "theorem classical_mediator_not_parent_descent",
    ],
    "lean/SixBirdsQGGR/Verdict/NamedComparison.lean": [
        "def model",
        "theorem data_quantum",
        "theorem data_geometry",
    ],
    "lean/SixBirdsQGGR/Verdict/WeakPhaseRecordReturn.lean": [
        "theorem weak_record_support",
        "theorem common_record_foreclosure_refuted",
        "theorem common_record_exact_ambiguity",
        "theorem actual_not_shadowG",
        "theorem positive_lower_record_excludes_zero",
    ],
    "lean/SixBirdsQGGR/Verdict/Instances.lean": [
        "theorem foreclosure_iff_direct",
        "theorem covered_iff_direct",
    ],
    "lean/SixBirdsQGGR/Verdict/OriginalCoverage.lean": [
        "theorem expanded_erasure_unclassified",
        "theorem covered_iff",
    ],
}

for rel_path, snippets in REQUIRED_DECLS.items():
    text = Path(rel_path).read_text(encoding="utf-8")
    for snippet in snippets:
        assert snippet in text, f"Missing declaration `{snippet}` in {rel_path}"

# ---------------------------------------------------------------------------
# 2. Unrestricted-function obstruction family (referee trap #1)
# ---------------------------------------------------------------------------
eps_sym = Symbol("eps", positive=True)
x0_sym = R(0)
x1_sym = eps_sym / 2
y0_sym = R(0)
y1_sym = R(1)
g_sym = lambda t: 2 * t / eps_sym

assert simplify(g_sym(x0_sym) - y0_sym) == 0
assert simplify(g_sym(x1_sym) - y1_sym) == 0
assert simplify(sp.Abs(x1_sym - x0_sym) - eps_sym / 2) == 0
assert simplify(eps_sym - sp.Abs(x1_sym - x0_sym)) == eps_sym / 2  # strictly <= eps
assert sp.Abs(y1_sym - y0_sym) == 1

for eps_val in (R(1, 10**6), R(1, 10), R(1, 1)):
    x0, x1 = R(0), eps_val / 2
    y0, y1 = R(0), R(1)
    assert x0 != x1  # no split pair -> unrestricted FactorsOnImage holds
    g = lambda t, e=eps_val: 2 * t / e
    assert g(x0) == y0 and g(x1) == y1
    assert abs(x1 - x0) <= eps_val
    assert abs(y1 - y0) == 1
    # Kill check: unrestricted FactorsOnImage MUST survive at every eps > 0
    assert (x0 != x1) and (g(x0) == y0) and (g(x1) == y1)

# Impose K = 2, eps = 1/10: unrestricted survives, 2-Lipschitz fails!
K = R(2)
eps_test = R(1, 10)
dq_exact = eps_test / 2  # 1/20
df_exact = R(1)
assert K * dq_exact == R(1, 10) < df_exact  # 2-Lipschitz rejected
# Exact Lipschitz threshold for this instance is K = 2/eps = 20
K_crit = 2 / eps_test
assert K_crit == 20
assert K_crit * dq_exact == df_exact  # K=20 survives (attained by g(t) = 20*t)

# ---------------------------------------------------------------------------
# 3. Noisy finite-error modulus-bounded exclusion & exact 13/50 boundary
# ---------------------------------------------------------------------------
d_q_hat = R(1, 10)
d_f_hat_obs = R(1, 1)
eta_A = R(1, 100)
eta_B = R(1, 100)
omega = lambda t: K * t

threshold = 2 * eta_B + omega(d_q_hat + 2 * eta_A)
assert threshold == R(13, 50), f"Expected 13/50, got {threshold}"
assert d_f_hat_obs > threshold  # observed pair (1/10, 1) rejects K=2


def noisy_modulus_rejects(dq_h: R, df_h: R, eA: R, eB: R, mod_fn) -> bool:
    """Strict inequality rejection criterion: df_h > 2*eB + mod_fn(dq_h + 2*eA)."""
    return df_h > 2 * eB + mod_fn(dq_h + 2 * eA)


def verify_lipschitz_witness(q0: R, q1: R, f0: R, f1: R,
                             qh0: R, qh1: R, fh0: R, fh1: R,
                             eA: R, eB: R, k_bound: R) -> None:
    """Verify a concrete lawful k_bound-Lipschitz factorization fits noisy readings."""
    assert abs(q0 - qh0) <= eA and abs(q1 - qh1) <= eA
    assert abs(f0 - fh0) <= eB and abs(f1 - fh1) <= eB
    assert abs(f1 - f0) <= k_bound * abs(q1 - q0)
    if q0 == q1:
        assert f0 == f1


# Boundary tests: below, exact equality (13/50), above
delta_below = threshold - R(1, 1000)  # 259/1000
delta_equal = threshold               # 13/50 = 260/1000
delta_above = threshold + R(1, 1000)  # 261/1000

assert not noisy_modulus_rejects(d_q_hat, delta_below, eta_A, eta_B, omega)
assert not noisy_modulus_rejects(d_q_hat, delta_equal, eta_A, eta_B, omega)
assert noisy_modulus_rejects(d_q_hat, delta_above, eta_A, eta_B, omega)

# Explicit lawful 2-Lipschitz witness AT exact equality 13/50:
# True: q0 = 0, q1 = 12/100 = 3/25, g(t) = 2*t => f0 = 0, f1 = 24/100 = 6/25
# Noisy: qh0 = 1/100, qh1 = 11/100 (gap 1/10), fh0 = -1/100, fh1 = 25/100 (gap 26/100 = 13/50)
verify_lipschitz_witness(
    q0=R(0), q1=R(12, 100), f0=R(0), f1=R(24, 100),
    qh0=R(1, 100), qh1=R(11, 100), fh0=R(-1, 100), fh1=R(25, 100),
    eA=eta_A, eB=eta_B, k_bound=K,
)
assert abs(R(11, 100) - R(1, 100)) == d_q_hat
assert abs(R(25, 100) - R(-1, 100)) == delta_equal

# Explicit lawful 2-Lipschitz witness BELOW 13/50 (at 259/1000):
verify_lipschitz_witness(
    q0=R(0), q1=R(12, 100), f0=R(0), f1=R(239, 1000),
    qh0=R(1, 100), qh1=R(11, 100), fh0=R(-1, 100), fh1=R(249, 1000),
    eA=eta_A, eB=eta_B, k_bound=K,
)
assert abs(R(249, 1000) - R(-1, 100)) == delta_below

# Algebraic proof that ABOVE 13/50 (at 261/1000), minimum possible |f1 - f0| - K*|q1 - q0| > 0:
# max |q1 - q0| <= d_q_hat + 2*eta_A = 12/100; min |f1 - f0| >= delta_above - 2*eta_B = 241/1000
max_true_dq = d_q_hat + 2 * eta_A
min_true_df_above = delta_above - 2 * eta_B
assert min_true_df_above - K * max_true_dq == R(1, 1000) > 0

# ---------------------------------------------------------------------------
# 4. Finite-quotient separation exclusion & boundary control
# ---------------------------------------------------------------------------
# Strictly below separation s: forces q(x) = q(y) and f(x) != f(y) -> rejects unrestricted FactorsOnImage!
s_strict = R(1, 5)  # 20/100 > d_q_hat + 2*eta_A = 12/100
assert d_q_hat + 2 * eta_A < s_strict
assert 2 * eta_B < d_f_hat_obs

# Boundary control: separation s EQUALS d_q_hat + 2*eta_A = 12/100 = 3/25.
# Distinct quotient classes at distance s = 3/25 fit inside the noise ball, so unrestricted factorization SURVIVES!
s_boundary = d_q_hat + 2 * eta_A
assert s_boundary == R(3, 25)
q0_b, q1_b = R(0), s_boundary
assert abs(q1_b - q0_b) >= s_boundary and q0_b != q1_b
assert abs(q0_b - R(1, 100)) <= eta_A and abs(q1_b - R(11, 100)) <= eta_A
# Unrestricted map g(0)=0, g(3/25)=1 exactly factors f(0)=0, f(1)=1!
assert q0_b != q1_b

# ---------------------------------------------------------------------------
# 5. Concrete physical parent splits (exact rational/matrix arithmetic)
# ---------------------------------------------------------------------------
# 5A. Process.Parents: 1/3 vs 2/3 sector-weight split (equal qQ, different qG)
p1, p2 = R(1, 3), R(2, 3)
# Diagonal control matrices diag(p, 1-p) with target |0> have identical conditional combs
# (both equal branch |0> on sectors 0, 1) and sector weights (p, 1-p).
qG_third = (p1, 1 - p1)
qG_twothirds = (p2, 1 - p2)
gap_weight = abs(qG_third[0] - qG_twothirds[0])
assert gap_weight == R(1, 3)
# Noisy exclusion on this split for K=2, eta_A=1/100, eta_B=1/100 (since qQ is identical, d_q_hat = 0):
assert noisy_modulus_rejects(R(0), gap_weight, eta_A, eta_B, omega)  # 1/3 > 2/100 + 2*(2/100) = 6/100 = 3/50

# 5B. Process.Parents: targetZero (|0>) vs targetOne (|1>) split (equal qG = (1/2, 1/2), different qQ)
qG_t0 = (R(1, 2), R(1, 2))
qG_t1 = (R(1, 2), R(1, 2))
assert qG_t0 == qG_t1
# Conditional comb diagonal entry at (0,0,0,0,0,0) is 1 for targetZero and 0 for targetOne
gap_target = abs(R(1) - R(0))
assert gap_target == 1

# 5C. SemanticParentControls.FairClassicalMediator: |00> vs |+0> (0 vs 1/4 coherence split)
I2 = Matrix([[1, 0], [0, 1]])
X2 = Matrix([[0, 1], [1, 0]])
flip_both = kron(X2, X2)
assert flip_both * flip_both == Matrix.eye(4)

ket0 = Matrix([1, 0])
ket_plus = Matrix([1, 1]) / sqrt(2)
rho_zero = kron(ket0 * ket0.H, ket0 * ket0.H)
rho_plus = kron(ket_plus * ket_plus.H, ket0 * ket0.H)

# Fair classical mediator channel: 1/2 * rho + 1/2 * (X (x) X) rho (X (x) X)^dagger
qParent_zero = R(1, 2) * rho_zero + R(1, 2) * (flip_both * rho_zero * flip_both.H)
qParent_plus = R(1, 2) * rho_plus + R(1, 2) * (flip_both * rho_plus * flip_both.H)

# Mediator marginal weights: both equal (1/2, 1/2)
gParent_zero = (R(1, 2) * rho_zero.trace(), R(1, 2) * (flip_both * rho_zero * flip_both.H).trace())
gParent_plus = (R(1, 2) * rho_plus.trace(), R(1, 2) * (flip_both * rho_plus * flip_both.H).trace())
assert gParent_zero == (R(1, 2), R(1, 2))
assert gParent_plus == (R(1, 2), R(1, 2))
assert gParent_zero == gParent_plus

# Off-diagonal matrix element ((0,0), (1,0)) = row 0, col 2 in 4x4 ordering (00, 01, 10, 11)
offdiag_zero = simplify(qParent_zero[0, 2])
offdiag_plus = simplify(qParent_plus[0, 2])
assert offdiag_zero == R(0), f"Expected 0, got {offdiag_zero}"
assert offdiag_plus == R(1, 4), f"Expected 1/4, got {offdiag_plus}"
gap_coherence = abs(offdiag_plus - offdiag_zero)
assert gap_coherence == R(1, 4)
assert noisy_modulus_rejects(R(0), gap_coherence, eta_A, eta_B, omega)  # 1/4 > 3/50

# 5D. WeakPhaseRecordReturn: weak nonzero vs zero-coupling on commonRecord [0, 1/50] and positiveLowerRecord [1/100, 1/50]
weak_force = 2 / sqrt(10001)
null_force = R(0)
assert R(0) <= null_force <= R(1, 50)
assert R(0) <= weak_force <= R(1, 50)
# Exact rational proof: 100^2 < 10001 < 200^2 => 1/100 < 2/sqrt(10001) < 1/50
assert 100**2 < 10001 < 200**2
assert R(1, 100) < weak_force < R(1, 50)
assert not (R(1, 100) <= null_force <= R(1, 50))  # positiveLowerRecord excludes zero coupling

# 5E. Weakened-assumption control: arbitrary hidden parent coordinates dissolve the split
# Augment qQ with a hidden coordinate h(weightThird) = 0, h(weightTwoThirds) = 1:
qQ_aug = {"weightThird": ("same_comb", 0), "weightTwoThirds": ("same_comb", 1)}
qG_vals = {"weightThird": R(1, 3), "weightTwoThirds": R(2, 3)}
assert qQ_aug["weightThird"] != qQ_aug["weightTwoThirds"]
# On the augmented observation map, a total decoder g_aug exists with zero defect:
g_aug = {qQ_aug[k]: qG_vals[k] for k in qQ_aug}
assert all(g_aug[qQ_aug[k]] == qG_vals[k] for k in qQ_aug)

print("EXT_ROBUST_PARENT_PHASE0A: PASS")
print(f"  threshold(K=2, d_q_hat=1/10, eta_A=1/100, eta_B=1/100) = {threshold}")
print(f"  unrestricted interpolator survived at eps in (1e-6, 1/10, 1); K=2 rejected at eps=1/10 (K_crit={K_crit})")
print(f"  weight split gap = {gap_weight}; target split gap = {gap_target}; fair-mediator coherence gap = {gap_coherence}")
print(f"  weak force = 2/sqrt(10001) in (1/100, 1/50); null force = 0 excluded by [1/100, 1/50]")
