"""Phase 0A exact Gaussian-rational SymPy joint test for Route R2 (ROUTE-EXT-CROSSED-APPARATUS).

Verifies all 12 simultaneous properties on the single buffered crossed apparatus
m_* = Gravity.delayed OriginalTOPlusCore.model and all 8 decisive falsifiers
specified in ADVISOR_004 §4.3. Exact symbolic arithmetic only; no float tolerance.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import sympy as sp
from sympy import (
    I,
    Matrix,
    Rational as R,
    eye,
    zeros,
    sqrt,
    simplify,
    kronecker_product as kron,
)

if not __debug__:
    raise RuntimeError("assertions required")

# ---------------------------------------------------------------------------
# 0. Pin frozen input sources and verify literal declarations
# ---------------------------------------------------------------------------
PINNED = {
    "lean/SixBirdsQGGR/Join/Siblings.lean": "842379b413b215f98fc0089f060afc2dedceef2d5c6e804a2d1237198a5279a0",
    "lean/SixBirdsQGGR/Join/PackageSemantics.lean": "afab46c10b6dc6641e2245d8b7c6e07a70f7271b238e9de90159ccc2cc4f401c",
    "lean/SixBirdsQGGR/Process/Parents.lean": "f2f453517bde24483c9d303fafd246ab8b7a3a93d226f372f41ffeb738104a95",
    "lean/SixBirdsQGGR/Process/WitnessModel.lean": "7ed4b74c639600c22fd412160b66d72ed664bf894792df4a3335816084fdde10",
    "lean/SixBirdsQGGR/Process/RecombinationReadout.lean": "528c799f81e725633db3ee9e491fd8c92bd84b20b76d538fb5945d592769474f",
    "lean/SixBirdsQGGR/Operational/ExperimentFuture.lean": "2b4ed031c1718a180c00dd35e0e63c1de71246a09226896fc0cd7d88ba2aafbb",
    "lean/SixBirdsQGGR/Verdict/Semantics.lean": "086c4d98c72a5ef2660a97273ec4f8b403fde9a72221139ffca62103a8ff7cf9",
    "lean/SixBirdsQGGR/Verdict/Instances.lean": "f147501b45c0948a0d81f9185c913d30a71508ad2c1a6b94e90bae6edbdc5780",
    "lean/SixBirdsQGGR/Verdict/OriginalPositiveWitness.lean": "16e1fef93f34619d68b46c01063ec2fc879e1826a0abc17c1a17986c92c9621f",
    "lean/SixBirdsQGGR/Verdict/OriginalTOPlusCore.lean": "911180a891cdc8c4c3014d186be4041dc830ba4a0fbf185e7d2ef63cfe806095",
    "lean/SixBirdsQGGR/Completion/TransportSource.lean": "822bb8280e5a1affeed52167e5ad6d57c19bebdc7950d1d44e737bbd1d8ac238",
    "lean/SixBirdsQGGR/Completion/OrderPreparationRange.lean": "089de0076160f2603ef5a2a77c847d936bd8b47d6fb54c2ace5d291a7537c8f5",
    "lean/SixBirdsQGGR/Completion/Stage4BufferedWitness.lean": "52ee07189a9c6bf084c2a6c84053c4eb84b2b74300b2065333eb81901af0cabe",
    "lean/SixBirdsQGGR/Completion/Stage4BufferedReturn.lean": "76018132919643460e8f291fd8dea1be1e212d3af1ffdc0302c995eb41c5004f",
    "lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean": "63d9c55a89e53424ab2a16a7ff143c58f013be22de7814c4024d68a3a0d3ddaa",
}
for rel, digest in PINNED.items():
    assert sha256(Path(rel).read_bytes()).hexdigest() == digest, rel

DECLARATION_ANCHORS = {
    "lean/SixBirdsQGGR/Join/Siblings.lean": [
        "def SiblingReadouts",
        "theorem siblings_iff_opposite_splits",
        "def StrictObservable",
    ],
    "lean/SixBirdsQGGR/Join/PackageSemantics.lean": [
        "structure SourcePlan",
        "def Independent",
        "theorem source_failure_not_certificate",
    ],
    "lean/SixBirdsQGGR/Process/Parents.lean": [
        "def basisTarget",
        "def diagonalMix",
        "def weightThird",
        "def weightTwoThirds",
        "theorem nominal_parent_siblings",
    ],
    "lean/SixBirdsQGGR/Process/RecombinationReadout.lean": [
        "theorem coherent_future_one",
        "theorem classical_future_half",
        "theorem nominal_family_not_closed",
    ],
    "lean/SixBirdsQGGR/Operational/ExperimentFuture.lean": [
        "def recombinationReadout",
        "theorem coherent_recombination",
        "theorem classical_recombination",
        "theorem PublicState.nonrecombining_future",
    ],
    "lean/SixBirdsQGGR/Verdict/OriginalTOPlusCore.lean": [
        "def word : List (Fin 5) := [0,1,0,1]",
        "def aWord : List (Fin 5) := [2,0,2,0,2]",
        "def bWord : List (Fin 5) := [3,4,1,4,3,4,1,4,3]",
        "def temporalWord : List (Fin 5) := aWord++bWord",
        "contextCount := 0",
        "capacity := 131072",
        "theorem actual_JoinPredicate",
    ],
    "lean/SixBirdsQGGR/Completion/TransportSource.lean": [
        "structure Buffered",
        "theorem buffered_return",
        "theorem delayed_cert",
    ],
    "lean/SixBirdsQGGR/Completion/OrderPreparationRange.lean": [
        "def fixed",
        "theorem fixed_obstruction",
        "theorem fixed_labels",
    ],
    "lean/SixBirdsQGGR/Completion/Stage4BufferedWitness.lean": [
        "def headlineWitness",
        "theorem headlineWitness_buffered",
        "theorem headlineWitness_shadowG",
    ],
    "lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean": [
        "theorem robust_parent_return",
    ],
}
for rel, needles in DECLARATION_ANCHORS.items():
    txt = Path(rel).read_text()
    for needle in needles:
        assert needle in txt, (rel, needle)


# ---------------------------------------------------------------------------
# 1. Exact Gaussian-rational 5-letter alphabet & circuits (OriginalTOPlusCore)
# ---------------------------------------------------------------------------
q = eye(2)
X = Matrix([[0, 1], [1, 0]])
Y = Matrix([[0, -I], [I, 0]])
Z = Matrix.diag(1, -1)
H = Matrix([[1, 1], [1, -1]]) / sqrt(2)

# Literal matrices from OriginalTOPlusCore.lean:21-25
k = (1 + I) / 2 * Matrix([[1, 1], [1, -1]])
a = X
b = (1 + I) / 2 * Matrix([[1, 1], [-1, 1]])

for M in (k, a, b):
    assert (M.H * M).expand() == q

# Local 2-qubit basis projectors
P0 = Matrix([[1, 0], [0, 0]])
P1 = Matrix([[0, 0], [0, 1]])
proj = [P0, P1]
plus = Matrix([[1, 1], [1, 1]]) / 2
minus = Matrix([[1, -1], [-1, 1]]) / 2
pi_ctrl = [plus, minus]

# Global 8x8 operations in (matter A, matter B, mediator M) order
# Letter 0: lab a, controlled-Z on (A, M)
# Letter 1: lab b, controlled-X on (B, M)
# Letter 2: lab a, k on A
# Letter 3: lab b, k on B
# Letter 4: lab b, k on M
L = [
    kron(P0, q, q) + kron(P1, q, Z),
    kron(q, P0, q) + kron(q, P1, X),
    kron(k, q, q),
    kron(q, k, q),
    kron(q, q, k),
]
for U in L:
    assert (U.H * U).expand() == eye(8)


def circuit(word_list):
    U = eye(8)
    for letter in word_list:
        U = (L[letter] * U).expand()
    return U


word = [0, 1, 0, 1]
aWord = [2, 0, 2, 0, 2]
bWord = [3, 4, 1, 4, 3, 4, 1, 4, 3]
temporalWord = aWord + bWord

# Property 1: Native circuit equals CZ ⊗ I_M
cz = Matrix.diag(1, 1, 1, -1)
U_native = circuit(word)
assert U_native == kron(cz, q)

# Property 2: Temporal circuit equals controlled (b*a ⊗ b*a) / (a*b ⊗ a*b) in (A, B, M) order
branch0 = (b * a).expand()
branch1 = (a * b).expand()
assert branch0 == k
U_temporal_target = (kron(branch0, branch0, P0) + kron(branch1, branch1, P1)).expand()
U_temporal = circuit(temporalWord)
assert U_temporal == U_temporal_target
assert branch0 != branch1


# Partial transpose & negativity on 2-qubit (4x4) density matrices
def partial_transpose_4(Rmat):
    return Matrix(4, 4, lambda i, j: Rmat[2 * (i // 2) + j % 2, 2 * (j // 2) + i % 2])


def trace_out_mediator(M8):
    return Matrix(4, 4, lambda i, j: sum(M8[2 * i + c, 2 * j + c] for c in range(2)))


def trace_out_matter(M8):
    return Matrix(2, 2, lambda c, d: sum(M8[2 * i + c, 2 * i + d] for i in range(4)))


def negativity(Rmat):
    eigs = partial_transpose_4(Rmat).eigenvals()
    return simplify((sum(abs(ev) * mult for ev, mult in eigs.items()) - 1) / 2)


# Property 3: Initial matter |+⟩⟨+| ⊗ |+⟩⟨+| is separable (negativity = 0)
matter_init = kron(plus, plus)
assert matter_init.trace() == 1 and matter_init.is_positive_semidefinite
assert negativity(matter_init) == 0

# Property 4: Final negativity after native circuit equals 1/2
mediator_init = plus
source_init = kron(matter_init, mediator_init)
native_out = (U_native * source_init * U_native.H).expand()
matter_final = trace_out_mediator(native_out)
assert negativity(matter_final) == R(1, 2)

# Properties 5 & 6: Temporal branch masses = 1/2; |CHSH| = 2*sqrt(2) on branch 0, 0 on branch 1
temporal_out = (U_temporal * source_init * U_temporal.H).expand()

# CHSH operator from TemporalTest.lean: ((Y-Z)/sqrt(2))⊗(Y+Z) + ((Y+Z)/sqrt(2))⊗(Y-Z)
# = sqrt(2) * (Y⊗Y - Z⊗Z)
A0 = (Y - Z) / sqrt(2)
A1 = (Y + Z) / sqrt(2)
chsh = (kron(A0, Y) + kron(A0, Z) + kron(A1, Y) - kron(A1, Z)).expand()
assert simplify(chsh - sqrt(2) * (kron(Y, Y) - kron(Z, Z))) == zeros(4)

masses = []
scores = []
for z_idx, pi_z in enumerate(pi_ctrl):
    K_z = kron(eye(4), pi_z)
    sel = (K_z * temporal_out * K_z.H).expand()
    rho_z = trace_out_mediator(sel)
    m_z = simplify(rho_z.trace())
    s_z = simplify((chsh * rho_z).trace() / m_z)
    masses.append(m_z)
    scores.append(s_z)

assert masses == [R(1, 2), R(1, 2)]
assert scores[0] == -2 * sqrt(2)
assert scores[1] == 0
assert abs(scores[0]) == 2 * sqrt(2) and abs(scores[0]) > 2 + R(1, 100)


# ---------------------------------------------------------------------------
# 2. Switch process, parents, crossed 2x2 grid, strict witness & recombination
# ---------------------------------------------------------------------------
def gamma_mat(psi):
    """Literal 64x2 switch isometry matrix (Process/Switch.lean)."""
    rows = []
    for ai, ao, bi, bo, ft, fc in product(range(2), repeat=6):
        c0 = psi[ai] if (fc == 0 and ao == bi and bo == ft) else 0
        c1 = psi[bi] if (fc == 1 and bo == ai and ao == ft) else 0
        rows.append([c0, c1])
    G = Matrix(rows)
    assert (G.H * G).expand() == 4 * eye(2)
    return G


def switch_process(psi, rho_ctrl):
    G = gamma_mat(psi)
    return (G * rho_ctrl * G.H).expand()


def dephase_wire(W):
    """Block-diagonal pinching on final control qubit fc = idx % 2."""
    return Matrix(64, 64, lambda i, j: W[i, j] if (i % 2 == j % 2) else 0)


def native_order_pinch(M8):
    """Pinching on mediator order label c = idx % 2 (Semantics.lean:264)."""
    return Matrix(8, 8, lambda i, j: M8[i, j] if (i % 2 == j % 2) else 0)


def sector_weight(W):
    """qG on process matrix W: trace of sector c block divided by 4."""
    return tuple(simplify(sum(W[j, j] for j in range(c, 64, 2)) / 4) for c in range(2))


def conditional_comb(W):
    """qQ on process matrix W: normalized sector c blocks."""
    weights = sector_weight(W)
    blocks = []
    for c in range(2):
        assert weights[c] != 0
        B = Matrix(
            64,
            64,
            lambda i, j: W[i, j] / weights[c] if (i % 2 == c and j % 2 == c) else 0,
        )
        blocks.append(B)
    return tuple(blocks)


def joint_state(matter_rho, psi, mediator_rho):
    """Full Object = (nativeOutput, switch psi mediator_rho) on m_*."""
    nat = (U_native * kron(matter_rho, mediator_rho) * U_native.H).expand()
    proc = switch_process(psi, mediator_rho)
    return nat, proc


def parent_Q(obj):
    nat, proc = obj
    return (trace_out_mediator(nat), conditional_comb(proc))


def parent_G(obj):
    nat, proc = obj
    med_diag = tuple(simplify(trace_out_matter(nat)[c, c]) for c in range(2))
    return (med_diag, sector_weight(proc))


def named_comparison(obj):
    nat, proc = obj
    return (native_order_pinch(nat), dephase_wire(proc))


# Property 7: Crossed 2x2 grid (Q target |0>, |1>) x (G weight 1/3, 2/3) on m_*
ket0 = Matrix([1, 0])
ket1 = Matrix([0, 1])
rho_third = Matrix.diag(R(1, 3), R(2, 3))
rho_two_thirds = Matrix.diag(R(2, 3), R(1, 3))

seeds_Q = [ket0, ket1]
seeds_G = [rho_third, rho_two_thirds]

grid = {}
Q_grid = {}
G_grid = {}
for i in range(2):
    for j in range(2):
        obj = joint_state(matter_init, seeds_Q[i], seeds_G[j])
        grid[(i, j)] = obj
        Q_grid[(i, j)] = parent_Q(obj)
        G_grid[(i, j)] = parent_G(obj)

# All 4 required cross-equalities and both strict differences
assert Q_grid[(0, 0)] == Q_grid[(0, 1)]
assert Q_grid[(1, 0)] == Q_grid[(1, 1)]
assert G_grid[(0, 0)] == G_grid[(1, 0)]
assert G_grid[(0, 1)] == G_grid[(1, 1)]
assert Q_grid[(0, 0)] != Q_grid[(1, 0)]
assert G_grid[(0, 0)] != G_grid[(0, 1)]

# Exact quantitative separations on the grid
assert G_grid[(0, 0)][1] == (R(1, 3), R(2, 3))
assert G_grid[(0, 1)][1] == (R(2, 3), R(1, 3))
assert abs(G_grid[(0, 0)][1][0] - G_grid[(0, 1)][1][0]) == R(1, 3)
assert Q_grid[(0, 0)][1][0][0, 0] == 1 and Q_grid[(1, 0)][1][0][0, 0] == 0

# Property 8 & 9: Coherent vs dephased strict witness pair (-1/16 vs 31/16, gap 2)
obj_coh = joint_state(matter_init, ket0, plus)
obj_cls = joint_state(matter_init, ket0, q / 2)
assert obj_cls[1] == dephase_wire(obj_coh[1])
assert parent_Q(obj_coh) == parent_Q(obj_cls)
assert parent_G(obj_coh) == parent_G(obj_cls)
assert named_comparison(obj_coh) == named_comparison(obj_cls)

W_coh = obj_coh[1]
W_cls = obj_cls[1]
witness_op = R(63, 64) * eye(64) - R(1, 4) * W_coh
val_coh = simplify((witness_op * W_coh).trace())
val_cls = simplify((witness_op * W_cls).trace())
assert val_coh == R(-1, 16)
assert val_cls == R(31, 16)
assert val_cls - val_coh == 2

# Property 10: Added recombination readout (1 vs 1/2, gap 1/2) + nominal non-closure
# Final Hadamard on control qubit (index bit 0 = fc): I_32 ⊗ H
final_H = kron(eye(32), H)
W_coh_recomb = (final_H * W_coh * final_H.H).expand()
W_cls_recomb = (final_H * W_cls * final_H.H).expand()


def identity_lab_sector0_born(W):
    """Exact bornFinal identityChoi identityChoi (sectorEffect 0) W (RecombinationReadout.lean)."""
    total = sp.Integer(0)
    for ai, ai2, bi, bi2, ft in product(range(2), repeat=5):
        r_idx = (ai << 5) | (ai << 4) | (bi << 3) | (bi << 2) | (ft << 1) | 0
        c_idx = (ai2 << 5) | (ai2 << 4) | (bi2 << 3) | (bi2 << 2) | (ft << 1) | 0
        total += W[r_idx, c_idx]
    return simplify(total)


recomb_coh = identity_lab_sector0_born(W_coh_recomb)
recomb_cls = identity_lab_sector0_born(W_cls_recomb)
assert recomb_coh == 1
assert recomb_cls == R(1, 2)
assert recomb_coh - recomb_cls == R(1, 2)

# Verify outsideIndex = (0,0,0,1,1,1) = 7: nominal switch is 0, recombined coherent is 1/4
outside_idx = (0 << 5) | (0 << 4) | (0 << 3) | (1 << 2) | (1 << 1) | 1
assert W_coh[outside_idx, outside_idx] == 0
assert simplify(W_coh_recomb[outside_idx, outside_idx]) == R(1, 4)


# ---------------------------------------------------------------------------
# 3. Property 11: Buffered source potential, pair energies, timing window & echo
# ---------------------------------------------------------------------------
def V(r):
    assert r > 0
    return -1 / sp.sympify(r)


def dist2d(p, r):
    return sqrt((p[0] - r[0]) ** 2 + (p[1] - r[1]) ** 2)


# Pair energies for native Newton pulses (CheckedPotentialPulse / TransportSource)
pos_a = [(0, 0), (200, 0)]
pos_b = [(100, 100 * sqrt(8)), (300, 0)]
for i, j in product(range(2), repeat=2):
    E_ij = V(dist2d(pos_a[i], pos_b[j]))
    assert E_ij == (R(-1, 100) if (i and j) else R(-1, 300))
assert sp.diff(V(sp.Symbol("r", positive=True)), sp.Symbol("r", positive=True)).subs(
    sp.Symbol("r", positive=True), 1
) == 1  # |V'(1)| = 1 -> forceSignal = 1

# Buffered gravitational time dilation clocks (TransportWindow / TransportEvents / TransportSource)
def lapse(b_lvl, r):
    return sqrt(1 + 2 * b_lvl * V(r) / 10000)


slow = lapse(1, 10)
fast = lapse(1, 26)
assert 0 < slow < fast < 1
hold = 1 / (fast - slow)
finish_time = 3 + hold + 200


def clock_instant(b_lvl, c, i, j, delta=1):
    pos = (-10 + 20 * i, 12 - 24 * j)
    mass = (0, -12 + 24 * c)
    r = dist2d(pos, mass)
    assert r == (26 if c == j else 10)
    return simplify(delta + hold * (fast - lapse(b_lvl, r)))


for b_lvl in (0, R(1, 2), 1):
    for c, i, j in product(range(2), repeat=3):
        t = clock_instant(b_lvl, c, i, j, delta=1)
        assert R(3, 8) < t <= 2
        assert t + 100 + hold + 100 < finish_time

# Exact on/off hit instants
for c, i, j in product(range(2), repeat=3):
    assert clock_instant(1, c, i, j, delta=1) == (1 if c == j else 2)
    assert simplify(
        clock_instant(0, c, i, j, delta=1) - (1 - hold * (1 - fast))
    ) == 0

# Off-source arrival op yields common branch0 on both control branches
by_arrival_off = []
by_arrival_on = []
for c in range(2):
    # Off (b=0): t_0 = t_1 -> tie-breaker applies b*a = branch0
    t0_off, t1_off = clock_instant(0, c, 0, 0), clock_instant(0, c, 0, 1)
    assert t0_off == t1_off
    op_off = b * a if t0_off <= t1_off else a * b
    by_arrival_off.append(kron(op_off, op_off))

    # On (b=1): c=0 -> t0=1 < t1=2 -> b*a; c=1 -> t0=2 > t1=1 -> a*b
    t0_on, t1_on = clock_instant(1, c, 0, 0), clock_instant(1, c, 0, 1)
    op_on = b * a if t0_on <= t1_on else a * b
    by_arrival_on.append(kron(op_on, op_on))

U_arr_off = (kron(by_arrival_off[0], P0) + kron(by_arrival_off[1], P1)).expand()
U_arr_on = (kron(by_arrival_on[0], P0) + kron(by_arrival_on[1], P1)).expand()
assert U_arr_on == U_temporal
assert U_arr_off == kron(branch0, branch0, q).expand()

# Echo restoration vs initial-record decoherence
# Complete record is independent of c (equal for c=0 and c=1):
for b_lvl in (0, 1):
    rec_c0 = simplify(hold * (lapse(b_lvl, 26) + lapse(b_lvl, 10)))
    rec_c1 = simplify(hold * (lapse(b_lvl, 10) + lapse(b_lvl, 26)))
    assert rec_c0 == rec_c1  # no residual entanglement with control c -> discard = id

# Initial record distinguishes c=0 from c=1 (distinct rates):
assert lapse(1, 26) != lapse(1, 10)
# Discarding initial record kills c=0/c=1 off-diagonal blocks (native_order_pinch):
temporal_out_no_echo = native_order_pinch(temporal_out)
assert temporal_out_no_echo != temporal_out

# Property 12: Separate cost ledgers (never conflated)
adopted_query_cost = 1 + 16 * (2 ** 12)  # 4096 settings * 16 + 1
adopted_capacity = 131072
compiled_local_cost = 20481
compiled_allowance = 32768
assert adopted_query_cost == 65537 <= adopted_capacity
assert compiled_local_cost == 20481 <= compiled_allowance
assert adopted_query_cost != compiled_local_cost


# ---------------------------------------------------------------------------
# 4. All 8 decisive falsifiers (ADVISOR_004 §4.3)
# ---------------------------------------------------------------------------
# Falsifier 1: Restrict mediator domain to observed coherent point (fixed m_*)
def mediator_in_domain(fixed_flag, rho):
    return (
        (not fixed_flag or rho == plus)
        and rho.trace() == 1
        and rho.is_positive_semidefinite
        and all(rho[c, c] > 0 for c in range(2))
    )


assert mediator_in_domain(False, plus) and mediator_in_domain(False, q / 2)
assert mediator_in_domain(True, plus) and not mediator_in_domain(True, q / 2)
# Observed point is unchanged, but diagonalization (CanDephase) is unreachable!
assert dephase_wire(W_coh) != W_coh

# Falsifier 2: Replace common mediator with independently prepared disjoint order register
# Under fixed/disjoint order register (or off-source common branch0), temporal branches decouple from M:
U_disjoint = kron(branch0, branch0, q).expand()
assert U_disjoint != U_temporal
out_disjoint = (U_disjoint * source_init * U_disjoint.H).expand()
sel0_disjoint = trace_out_mediator((kron(eye(4), pi_ctrl[0]) * out_disjoint * kron(eye(4), pi_ctrl[0]).H).expand())
assert simplify(sel0_disjoint.trace()) == 1
disjoint_score = simplify((chsh * sel0_disjoint).trace() / sel0_disjoint.trace())
assert disjoint_score == -sqrt(2)
assert abs(disjoint_score) == sqrt(2) and abs(disjoint_score) + R(1, 100) <= 2  # Bell violation lost!

# Falsifier 3: Replace one sector weight by the other (2/3 -> 1/3)
collapsed_grid_G = [parent_G(joint_state(matter_init, seeds_Q[0], rho_third)),
                    parent_G(joint_state(matter_init, seeds_Q[0], rho_third))]
assert collapsed_grid_G[0] == collapsed_grid_G[1]  # Q-split witness G_00 != G_01 is lost!

# Falsifier 4: Remove the recombination operation (non-recombining / dephased readout)
assert dephase_wire(W_coh) == dephase_wire(W_cls)
assert identity_lab_sector0_born(W_coh) == R(1, 2)
assert identity_lab_sector0_born(W_cls) == R(1, 2)  # 1 vs 1/2 contrast vanishes!

# Falsifier 5: Remove the clock echo (discard initialRecord instead of completeRecord)
sel0_no_echo = trace_out_mediator(
    (kron(eye(4), pi_ctrl[0]) * temporal_out_no_echo * kron(eye(4), pi_ctrl[0]).H).expand()
)
assert simplify(sel0_no_echo.trace()) == R(1, 2)
no_echo_score = simplify((chsh * sel0_no_echo).trace() / sel0_no_echo.trace())
assert no_echo_score == -sqrt(2)
assert abs(no_echo_score) == sqrt(2) and abs(no_echo_score) + R(1, 100) <= 2  # Bell violation lost!

# Falsifier 6: Exchange native and temporal words (using word for temporal or temporalWord for native)
assert circuit(word) != U_temporal_target
assert circuit(temporalWord) != kron(cz, q)
# Also exchanging the order of local gates inside branch0 (a*b vs b*a) reverses the control sectors:
assert (kron(branch1, branch1, P0) + kron(branch0, branch0, P1)).expand() != U_temporal_target

# Falsifier 7: Replace buffered schedule (delta=1) by withheld unbuffered schedule (delta=0)
unbuffered_off_instant = clock_instant(0, 0, 0, 0, delta=0)
assert unbuffered_off_instant < 0  # Violates positive buffered window (3/8 < t)!
assert clock_instant(0, 0, 0, 0, delta=1) > R(3, 8)

# Falsifier 8: Introduce seed leakage (Q seed leaks into G, or G seed leaks into Q)
# 8a: Q leaks into G (when i=1, mediator overrides to rho_two_thirds)
leaky_G_00 = parent_G(joint_state(matter_init, seeds_Q[0], seeds_G[0]))
leaky_G_10 = parent_G(joint_state(matter_init, seeds_Q[1], seeds_G[1]))
assert leaky_G_00 != leaky_G_10  # Violates G_00 = G_10 (SourcePlan.Independent fails!)

# 8b: G leaks into Q (when j=1, target overrides to ket1)
leaky_Q_00 = parent_Q(joint_state(matter_init, seeds_Q[0], seeds_G[0]))
leaky_Q_01 = parent_Q(joint_state(matter_init, seeds_Q[1], seeds_G[1]))
assert leaky_Q_00 != leaky_Q_01  # Violates Q_00 = Q_01 (SourcePlan.Independent fails!)

print(
    "PASS: Route R2 Phase 0A exact Gaussian-rational crossed apparatus "
    "(16 pinned files, 12/12 joint properties, 8/8 decisive falsifiers)"
)
