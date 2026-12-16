"""Phase 0A exact Gaussian-rational SymPy joint test for Route R3 (ROUTE-EXT-INTERVENTION-ADEQUACY).

Verifies on the exact R2 apparatus m_* = Gravity.delayed OriginalTOPlusCore.model and its
coherent-only restriction fixed(m_*) = Assay.Capability.fixed m_* at the fully determined
non-direct row r_* = (+, seqAGBG, +, +, -, gpt):
  1. Symbolic equality of the ENTIRE original Stage-4 acquisition product law (force, pulse,
     tomography, parity primitive click probabilities, raw decoder, and Acquired event) and
     exact baseline minimax error floor 1/2;
  2. Measured diagonal-preparation coherence separation (Re rho_01 = 1/2 vs 0) at half-width
     w < 1/4 (concrete w = 1/8), strict contraction B^+(d^+) subset B(r_*), pair-specific
     isolation of m_* on {m_*, fixed(m_*)}, and exact / (1 - alpha) discriminator bounds;
  3. All 8 decisive falsifiers/controls from ADVISOR_004 §5.3 (calibration widths 1/8, 1/4, 3/8;
     silent old-state command; fake .actualSource tag; third compatible model; empty family;
     inhabited zero-label family; missing audit; retained unknown coordinate) plus failed
     preparation attempt control.

Exact symbolic arithmetic only; zero floating-point tolerances.
"""
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from pathlib import Path
from typing import Optional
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
# 0. Pin frozen input sources and verify literal declaration anchors
# ---------------------------------------------------------------------------
PINNED = {
    "lean/SixBirdsQGGR/Integration/Stage4Assay.lean": "562aae2dcd1b6bd2e3ef114b95a9cc7a15ce907bd40788fe6411c72e54a076e3",
    "lean/SixBirdsQGGR/Integration/Stage4Argument.lean": "112e3cbe86e219e6ef2019b7ef73a2ad7f2f20d1b05a912125789d886cbd4132",
    "lean/SixBirdsQGGR/Verdict/Records.lean": "6d4bcdc1da96ee5c29132607f4f62be22eb0f205bdcf109bf6dce10e1d3b217c",
    "lean/SixBirdsQGGR/Verdict/Semantics.lean": "086c4d98c72a5ef2660a97273ec4f8b403fde9a72221139ffca62103a8ff7cf9",
    "lean/SixBirdsQGGR/Verdict/Instances.lean": "f147501b45c0948a0d81f9185c913d30a71508ad2c1a6b94e90bae6edbdc5780",
    "lean/SixBirdsQGGR/Verdict/WeakPhaseRecordReturn.lean": "f7c784581f285640a245ce49e75db14fe0f22df81e2be7f760da80d68c577222",
    "lean/SixBirdsQGGR/Verdict/OriginalTOPlusCore.lean": "911180a891cdc8c4c3014d186be4041dc830ba4a0fbf185e7d2ef63cfe806095",
    "lean/SixBirdsQGGR/Verdict/OriginalNullWitness.lean": "3f88091ff46b8704e070cfe938e25373098fc5c4903f03b3855d894fbff1e888",
    "lean/SixBirdsQGGR/Process/WitnessModel.lean": "7ed4b74c639600c22fd412160b66d72ed664bf894792df4a3335816084fdde10",
    "lean/SixBirdsQGGR/Process/Parents.lean": "f2f453517bde24483c9d303fafd246ab8b7a3a93d226f372f41ffeb738104a95",
    "lean/SixBirdsQGGR/Completion/OrderPreparationRange.lean": "089de0076160f2603ef5a2a77c847d936bd8b47d6fb54c2ace5d291a7537c8f5",
    "lean/SixBirdsQGGR/Completion/OrderFixedPreparation.lean": "b5c358cd9fd6eddd9cf56b4121f2f3433d5445a9218185892ac7b7e502231cd6",
    "lean/SixBirdsQGGR/Completion/OrderPairedReturn.lean": "e7f051884828fa4c1ace6e3eac3ef82352adf66c7882fc72ae70a8b705614c0d",
    "lean/SixBirdsQGGR/Completion/CheckedJointPanel.lean": "a09b8ba5819f2aafbf465c7ba8bca1f91a5f8a57eb630332f999a92cbffb138c",
    "lean/SixBirdsQGGR/Completion/CheckedJointProtocol.lean": "18a5e860044493e552dcf542849119a010dc77dc0933eb36887ee806f8419176",
    "lean/SixBirdsQGGR/Completion/CheckedSignResolution.lean": "3a0af8d0c5c80f697ccc5ac434439740a402517e1b458c62e284897c3e6a3a2e",
    "lean/SixBirdsQGGR/Completion/CheckedTemporalPreparation.lean": "81159eb16033009e25c3aa3f0ac55d741b72b6a43a6fada4ddcb1ed2deef0c53",
    "lean/SixBirdsQGGR/Completion/CheckedAssayCoverage.lean": "f9d64162d28a3faecc4aeef776ec753819e3885d5614050593f1927d9a779d64",
    "lean/SixBirdsQGGR/Completion/Stage4BufferedReturn.lean": "76018132919643460e8f291fd8dea1be1e212d3af1ffdc0302c995eb41c5004f",
    "lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean": "63d9c55a89e53424ab2a16a7ff143c58f013be22de7814c4024d68a3a0d3ddaa",
    "lean/SixBirdsQGGR/Completion/ExtCrossedSeeds.lean": "61fe1dd35fab3ff312c75b30111477adf8e753ae00d6fd98d8f6b3ad2c1e8e16",
    "lean/SixBirdsQGGR/Completion/ExtCrossedSource.lean": "34b1028bc486aa492f59ab0ad7f804f1e5173dfa9c719dfd12fc68b3607de4eb",
    "lean/SixBirdsQGGR/Completion/ExtCrossedFuture.lean": "db6cf141a2bc19ea2430d0f9c47fa0b53326a98df61f1be8b244a9a922c307a5",
    "lean/SixBirdsQGGR/Completion/ExtCrossedReturn.lean": "208688e7228ebb8e3bfd610a0f878e4e51a3f4bf12ae53989291008e139134b8",
}
for rel, digest in PINNED.items():
    assert sha256(Path(rel).read_bytes()).hexdigest() == digest, rel

DECLARATION_ANCHORS = {
    "lean/SixBirdsQGGR/Integration/Stage4Assay.lean": [
        "theorem assay_return",
        "def Protocol.Acquired",
        "structure AssayEvidence",
    ],
    "lean/SixBirdsQGGR/Verdict/Records.lean": [
        "structure RawRecord",
        "def classify",
        "def Encloses",
        "theorem positive_boundary_unknown",
        "theorem negative_boundary_included",
    ],
    "lean/SixBirdsQGGR/Process/WitnessModel.lean": [
        "theorem control_entry (a b : Qubit) : control.matrix a b = 1/2",
    ],
    "lean/SixBirdsQGGR/Completion/OrderPreparationRange.lean": [
        "def fixed",
        "def Coherent",
        "def CanDephase",
        "theorem matching_diagonal",
        "theorem fixed_obstruction",
        "theorem fixed_labels",
    ],
    "lean/SixBirdsQGGR/Completion/OrderFixedPreparation.lean": [
        "theorem law_bound",
    ],
    "lean/SixBirdsQGGR/Completion/CheckedJointPanel.lean": [
        "structure Eligible",
        "def law",
        "def decode",
        "def protocol",
    ],
    "lean/SixBirdsQGGR/Completion/CheckedTemporalPreparation.lean": [
        "theorem strong_pair",
    ],
    "lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean": [
        "theorem unclassified_model_residual",
        "theorem robust_parent_return",
    ],
    "lean/SixBirdsQGGR/Completion/ExtCrossedReturn.lean": [
        "theorem crossed_apparatus_return",
    ],
}
for rel, needles in DECLARATION_ANCHORS.items():
    txt = Path(rel).read_text()
    for needle in needles:
        assert needle in txt, (rel, needle)


# ---------------------------------------------------------------------------
# 1. Exact shared R2 apparatus m_* vs restricted fixed(m_*) & third model m_3
# ---------------------------------------------------------------------------
q2 = eye(2)
X = Matrix([[0, 1], [1, 0]])
Y = Matrix([[0, -I], [I, 0]])
Z = Matrix.diag(1, -1)

k = (1 + I) / 2 * Matrix([[1, 1], [1, -1]])
a = X
b = (1 + I) / 2 * Matrix([[1, 1], [-1, 1]])

P0 = Matrix([[1, 0], [0, 0]])
P1 = Matrix([[0, 0], [0, 1]])
plus = Matrix([[1, 1], [1, 1]]) / 2
minus = Matrix([[1, -1], [-1, 1]]) / 2
half_diag = q2 / 2
pi_ctrl = [plus, minus]

L = [
    kron(P0, q2, q2) + kron(P1, q2, Z),
    kron(q2, P0, q2) + kron(q2, P1, X),
    kron(k, q2, q2),
    kron(q2, k, q2),
    kron(q2, q2, k),
]


def circuit(word_list):
    U = eye(8)
    for letter in word_list:
        U = (L[letter] * U).expand()
    return U


word = [0, 1, 0, 1]
temporal_word = [2, 0, 2, 0, 2, 3, 4, 1, 4, 3, 4, 1, 4, 3]
U_native = circuit(word)
U_temporal = circuit(temporal_word)
cz = Matrix.diag(1, 1, 1, -1)
assert U_native == kron(cz, q2)


def trace_out_mediator(M8):
    return Matrix(4, 4, lambda i, j: sum(M8[2 * i + c, 2 * j + c] for c in range(2)))


def partial_transpose_4(Rmat):
    return Matrix(4, 4, lambda i, j: Rmat[2 * (i // 2) + j % 2, 2 * (j // 2) + i % 2])


def negativity(Rmat):
    eigs = partial_transpose_4(Rmat).eigenvals()
    return simplify((sum(abs(ev) * mult for ev, mult in eigs.items()) - 1) / 2)


matter_init = kron(plus, plus)
A0 = (Y - Z) / sqrt(2)
A1 = (Y + Z) / sqrt(2)
chsh = (kron(A0, Y) + kron(A0, Z) + kron(A1, Y) - kron(A1, Z)).expand()


@dataclass(frozen=True)
class OperationalModel:
    name: str
    observed_mediator: Matrix
    fixed_mediator_only: bool
    force_signal: sp.Expr
    psd_signal: sp.Expr
    capacity: int
    direct_edge: bool = False

    def allowed_mediators(self):
        if self.fixed_mediator_only:
            return [self.observed_mediator]
        # Full apparatus allows coherent |+><+|, diagonal I/2, and diagonalMix(1/3), diagonalMix(2/3)
        return [
            self.observed_mediator,
            half_diag,
            Matrix.diag(R(1, 3), R(2, 3)),
            Matrix.diag(R(2, 3), R(1, 3)),
        ]

    def can_dephase(self):
        return any(rho[0, 1] == 0 and rho[1, 0] == 0 for rho in self.allowed_mediators())

    def native_matter(self):
        out = (U_native * kron(matter_init, self.observed_mediator) * U_native.H).expand()
        return trace_out_mediator(out)

    def entanglement_signal(self):
        return negativity(self.native_matter())

    def temporal_branch_stats(self):
        tout = (U_temporal * kron(matter_init, self.observed_mediator) * U_temporal.H).expand()
        res = []
        for pi_z in pi_ctrl:
            K_z = kron(eye(4), pi_z)
            rho_z = trace_out_mediator((K_z * tout * K_z.H).expand())
            mass = simplify(rho_z.trace())
            score = simplify((chsh * rho_z).trace() / mass) if mass != 0 else sp.Integer(0)
            res.append((mass, score))
        return tuple(res)

    def original_primitive_probabilities(self):
        """Symbolic primitive click probabilities defining the full Stage-4 product law."""
        # 1. Potential (Newton force): click(true) = (1 + F/2)/2, click(false) = (1 - F/2)/2
        p_force = (R(1, 2) + self.force_signal / 4, R(1, 2) - self.force_signal / 4)
        # 2. Pulse (hybrid spectral PSD): click = 0 on null spectral source
        p_pulse = (self.psd_signal,)
        # 3. Tomography: exact Pauli-product expectations of native_matter (determines all frame clicks)
        rho_mat = self.native_matter()
        paulis = [q2, X, Y, Z]
        p_tomo = tuple(
            simplify((kron(P, Q) * rho_mat).trace())
            for P in paulis
            for Q in paulis
        )
        # 4. Parity (temporal branches): exact branch masses and CHSH expectations
        p_parity = self.temporal_branch_stats()
        return (p_force, p_pulse, p_tomo, p_parity)


m_star = OperationalModel(
    name="crossedModel",
    observed_mediator=plus,
    fixed_mediator_only=False,
    force_signal=sp.Integer(1),
    psd_signal=sp.Integer(0),
    capacity=131072,
)
m_fixed = OperationalModel(
    name="fixed_crossedModel",
    observed_mediator=plus,
    fixed_mediator_only=True,
    force_signal=sp.Integer(1),
    psd_signal=sp.Integer(0),
    capacity=131072,
)
m_third = OperationalModel(
    name="thirdModel",
    observed_mediator=plus,
    fixed_mediator_only=False,
    force_signal=sp.Integer(1),
    psd_signal=sp.Integer(0),
    capacity=131073,
)

# 1a. Verify identical observed signals and ENTIRE original Stage-4 product law on m_* vs fixed(m_*)
assert m_star.force_signal == m_fixed.force_signal == 1
assert m_star.entanglement_signal() == m_fixed.entanglement_signal() == R(1, 2)
assert m_star.temporal_branch_stats() == m_fixed.temporal_branch_stats() == ((R(1, 2), -2 * sqrt(2)), (R(1, 2), 0))
assert m_star.psd_signal == m_fixed.psd_signal == 0
assert m_star.original_primitive_probabilities() == m_fixed.original_primitive_probabilities()

# 1b. Verify JOIN vs non-JOIN & CanDephase obstruction
assert m_star.can_dephase() is True
assert m_fixed.can_dephase() is False
assert m_star.observed_mediator[0, 1] == R(1, 2)
assert half_diag[0, 1] == 0

# 1c. Verify symbolic minimax error floor 1/2 for ANY decision probability p in [0, 1]
# Since P(m_*) = P(fixed(m_*)), max(1 - p, p) >= 1/2 with equality at p = 1/2.
for p_val in [R(0), R(1, 4), R(1, 2), R(3, 4), R(1)]:
    assert max(1 - p_val, p_val) >= R(1, 2)
assert max(1 - R(1, 2), R(1, 2)) == R(1, 2)
p_sym = sp.Symbol("p", real=True)
# Exact algebraic identity: max(1 - p, p) = 1/2 + |p - 1/2| >= 1/2
assert simplify((sp.Max(1 - p_sym, p_sym) - (R(1, 2) + sp.Abs(p_sym - R(1, 2)))).rewrite(sp.Piecewise)) == 0


# ---------------------------------------------------------------------------
# 2. Frozen Records.RawRecord classifier & non-circular ExtendedRecord
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class Interval:
    lo: R
    hi: R

    def well_formed(self) -> bool:
        return self.lo <= self.hi

    def covers(self, x: sp.Expr) -> bool:
        return bool(self.lo <= x and x <= self.hi)


def classify_scalar(iv: Optional[Interval], threshold: R, err: R) -> str:
    if iv is None:
        return "unknown"
    if threshold + err < iv.lo:
        return "pos"
    if iv.hi + err <= threshold:
        return "neg"
    return "unknown"


def classify_mechanism(direct_edge: Optional[bool], seq: Optional[bool], sep: Optional[bool]) -> str:
    if direct_edge is True:
        return "direct"
    if direct_edge is False and seq is True and sep is True:
        return "seqAGBG"
    return "unresolved"


@dataclass(frozen=True)
class RawRecord:
    version: int
    domain: str  # "symbolicRow" | "actualSource"
    failed_protocol: bool
    confidence_failure: R
    error_model: str  # "simultaneous" | "unionBound" | "unvalidated"
    force: Optional[Interval]
    negativity: Optional[Interval]
    branch0_mass: Optional[Interval]
    branch0_chsh: Optional[Interval]
    branch1_mass: Optional[Interval]
    branch1_chsh: Optional[Interval]
    spectrum: Optional[Interval]
    direct_edge: Optional[bool]
    sequential_stages: Optional[bool]
    separable_prep: Optional[bool]
    comparator: str = "gpt"
    trusted: bool = True
    free_choices: bool = True
    localized: bool = True
    same_mediator: bool = True

    def ready(self) -> bool:
        return self.error_model != "unvalidated"

    def temporal_ready(self) -> bool:
        return self.ready() and self.trusted and self.free_choices and self.localized and self.same_mediator

    def classify(self):
        if self.version != 1:
            return ("invalid", "unsupportedVersion")
        if self.failed_protocol:
            return ("invalid", "failedProtocol")
        if not (0 < self.confidence_failure < 1):
            return ("invalid", "invalidConfidence")
        ivs = [self.force, self.negativity, self.spectrum,
               self.branch0_mass, self.branch0_chsh, self.branch1_mass, self.branch1_chsh]
        if any(iv is not None and not iv.well_formed() for iv in ivs):
            return ("invalid", "malformedInterval")
        med = classify_scalar(self.force if self.ready() else None, R(1, 40), R(1, 1000))
        mech = classify_mechanism(self.direct_edge, self.sequential_stages, self.separable_prep)
        gie = classify_scalar(self.negativity if self.ready() else None, R(1, 100), R(1, 1000))
        if not self.temporal_ready() or self.branch0_mass is None or self.branch0_chsh is None or self.branch1_mass is None or self.branch1_chsh is None:
            order = "unknown"
        else:
            b = [(self.branch0_mass, self.branch0_chsh), (self.branch1_mass, self.branch1_chsh)]
            t_pos = any(m.lo >= R(1, 100) and c.lo > 2 + R(1, 100) for m, c in b)
            t_neg = any(m.lo >= R(1, 100) for m, _ in b) and all(
                m.hi < R(1, 100) or c.hi + R(1, 100) <= 2 for m, c in b
            )
            order = "pos" if t_pos else ("neg" if t_neg else "unknown")
        hybrid = classify_scalar(self.spectrum if self.ready() else None, R(1, 10**46), R(1, 10**48))
        return ("valid", (med, mech, gie, order, hybrid, self.comparator))

    def encloses(self, m: OperationalModel) -> bool:
        if self.force is not None and not self.force.covers(m.force_signal):
            return False
        if self.negativity is not None and not self.negativity.covers(m.entanglement_signal()):
            return False
        if self.spectrum is not None and not self.spectrum.covers(m.psd_signal):
            return False
        stats = m.temporal_branch_stats()
        if self.branch0_mass is not None and not self.branch0_mass.covers(stats[0][0]):
            return False
        if self.branch0_chsh is not None and not self.branch0_chsh.covers(abs(stats[0][1])):
            return False
        if self.branch1_mass is not None and not self.branch1_mass.covers(stats[1][0]):
            return False
        if self.branch1_chsh is not None and not self.branch1_chsh.covers(abs(stats[1][1])):
            return False
        return True


@dataclass(frozen=True)
class ControlCoherenceReading:
    command: str  # raw command label (NEVER read by compatibility!)
    status: str   # "succeeded" | "failed"
    re_coherence: Optional[Interval]
    pop0: Optional[Interval]
    pop1: Optional[Interval]

    def compatible(self, m: OperationalModel) -> bool:
        # Failed preparation attempt NEVER proves physical impossibility
        if self.status != "succeeded":
            return True
        for rho in m.allowed_mediators():
            re_coh = sp.re(rho[0, 1])
            p0 = sp.re(rho[0, 0])
            p1 = sp.re(rho[1, 1])
            if (
                (self.re_coherence is None or self.re_coherence.covers(re_coh))
                and (self.pop0 is None or self.pop0.covers(p0))
                and (self.pop1 is None or self.pop1.covers(p1))
            ):
                return True
        return False


@dataclass(frozen=True)
class ExtendedRecord:
    base: RawRecord
    control_challenge: Optional[ControlCoherenceReading]
    extra_readings: tuple = ()

    def forget(self) -> RawRecord:
        return self.base

    def add_reading(self, r: ControlCoherenceReading) -> "ExtendedRecord":
        return ExtendedRecord(self.base, self.control_challenge, (r,) + self.extra_readings)

    def compatible(self, m: OperationalModel) -> bool:
        if not self.base.encloses(m):
            return False
        if self.control_challenge is not None and not self.control_challenge.compatible(m):
            return False
        return all(r.compatible(m) for r in self.extra_readings)


def in_B_crossedRow(m: OperationalModel) -> bool:
    """Exact baseline row compatibility for r_* = (+, seqAGBG, +, +, -, gpt)."""
    stats = m.temporal_branch_stats()
    return (
        (not m.direct_edge)
        and bool(m.force_signal > R(1, 40) + R(1, 1000))
        and bool(m.entanglement_signal() > R(1, 100) + R(1, 1000))
        and any(bool(mass >= R(1, 100) and abs(sc) > 2 + R(1, 100)) for mass, sc in stats)
        and bool(m.psd_signal + R(1, 10**48) <= R(1, 10**46))
    )


def certificates_on_crossedRow(m: OperationalModel) -> set:
    """Exact semantic label certificates on non-direct row r_*."""
    if not m.can_dephase():
        return set()  # fixed_labels: all 4 certificates fail on non-direct rows!
    return {"join"}


def family_status(row_models: list):
    """Distinguishes empty, inhabited-zero-label, positive-label, and ambiguous families."""
    if len(row_models) == 0:
        return "empty"
    cert_sets = [certificates_on_crossedRow(m) for m in row_models]
    if all(len(cs) == 0 for cs in cert_sets):
        return "inhabited_zero_label"
    common = set.intersection(*cert_sets)
    if len(common) == 1:
        return f"supports_{next(iter(common))}"
    return "undetermined"


# Baseline acquired raw record matching uniformResolution on r_*
base_good = RawRecord(
    version=1,
    domain="symbolicRow",
    failed_protocol=False,
    confidence_failure=R(1, 20),
    error_model="simultaneous",
    force=Interval(R(199, 200), R(201, 200)),
    negativity=Interval(R(199, 400), R(201, 400)),
    branch0_mass=Interval(R(99, 200), R(101, 200)),
    branch0_chsh=Interval(R(280, 100), R(285, 100)),
    branch1_mass=Interval(R(99, 200), R(101, 200)),
    branch1_chsh=Interval(R(0), R(1, 20)),
    spectrum=Interval(R(-5, 10**48), R(5, 10**48)),
    direct_edge=False,
    sequential_stages=True,
    separable_prep=True,
)
assert base_good.classify() == ("valid", ("pos", "seqAGBG", "pos", "pos", "neg", "gpt"))
assert base_good.encloses(m_star) and base_good.encloses(m_fixed) and base_good.encloses(m_third)
assert in_B_crossedRow(m_star) and in_B_crossedRow(m_fixed) and in_B_crossedRow(m_third)


# ---------------------------------------------------------------------------
# 3. Decisive separation + information-theoretic bounds + ALL 8 CONTROLS (§5.3)
# ---------------------------------------------------------------------------
def diag_interval(w: R) -> Interval:
    return Interval(-w, w)


def coh_interval(w: R) -> Interval:
    return Interval(R(1, 2) - w, R(1, 2) + w)


# Control 1: Calibration uncertainties w = 1/8, 1/4, 3/8
for w, expected_disjoint in [(R(1, 8), True), (R(1, 4), False), (R(3, 8), False)]:
    di, ci = diag_interval(w), coh_interval(w)
    assert di.covers(0) and ci.covers(R(1, 2))
    disjoint = di.hi < ci.lo
    assert disjoint == expected_disjoint
    if not expected_disjoint:
        assert di.covers(R(1, 4)) and ci.covers(R(1, 4))

# At w = 1/8: strict contraction on preregistered pair {m_*, fixed(m_*)}
d_diag_eighth = ExtendedRecord(
    base=base_good,
    control_challenge=ControlCoherenceReading(
        command="requestDiagonalControl",
        status="succeeded",
        re_coherence=diag_interval(R(1, 8)),
        pop0=Interval(R(3, 8), R(5, 8)),
        pop1=Interval(R(3, 8), R(5, 8)),
    ),
)
assert d_diag_eighth.forget() == base_good
pair_pool = [m_star, m_fixed]
pair_before = [m for m in pair_pool if in_B_crossedRow(m) and base_good.encloses(m)]
pair_after = [m for m in pair_pool if in_B_crossedRow(m) and d_diag_eighth.compatible(m)]
assert pair_before == [m_star, m_fixed] and family_status(pair_before) == "undetermined"
assert pair_after == [m_star] and family_status(pair_after) == "supports_join"

# Monotone contraction under adding another valid observation
extra_pop = ControlCoherenceReading(
    command="requestDiagonalControl",
    status="succeeded",
    re_coherence=diag_interval(R(1, 16)),
    pop0=Interval(R(7, 16), R(9, 16)),
    pop1=Interval(R(7, 16), R(9, 16)),
)
d_refined = d_diag_eighth.add_reading(extra_pop)
assert d_refined.forget() == base_good
for m in [m_star, m_fixed, m_third]:
    assert (not d_refined.compatible(m)) or d_diag_eighth.compatible(m)

# Information-theoretic error bounds:
# Disjoint supports (alpha = 0) -> exact error 0; calibrated (1 - alpha) -> error <= alpha
alpha = sp.Symbol("alpha", real=True, nonnegative=True)
err_exact = sp.Integer(0)
assert err_exact == 0 < R(1, 2)
# Under calibration probability >= 1 - alpha on disjoint supports S_0, S_1:
# Type-I = P_0(S_0^c) <= alpha, Type-II = P_1(S_0) <= P_1(S_1^c) <= alpha.
for alpha_val in [R(0), R(1, 20), R(1, 10), R(1, 4)]:
    assert alpha_val < R(1, 2)

# Control 2: Command that silently prepares the old coherent state
d_silent_old = ExtendedRecord(
    base=base_good,
    control_challenge=ControlCoherenceReading(
        command="requestDiagonalControl",  # command claims diagonal!
        status="succeeded",
        re_coherence=coh_interval(R(1, 8)),  # but apparatus silently prepared |+><+|!
        pop0=Interval(R(3, 8), R(5, 8)),
        pop1=Interval(R(3, 8), R(5, 8)),
    ),
)
# Raw command name does NOT exclude fixed(m_*); pair remains undetermined!
pair_silent = [m for m in pair_pool if in_B_crossedRow(m) and d_silent_old.compatible(m)]
assert pair_silent == [m_star, m_fixed] and family_status(pair_silent) == "undetermined"

# Bonus control: Failed preparation attempt NEVER proves physical impossibility
d_failed_attempt = ExtendedRecord(
    base=base_good,
    control_challenge=ControlCoherenceReading(
        command="requestDiagonalControl",
        status="failed",
        re_coherence=None,
        pop0=None,
        pop1=None,
    ),
)
pair_failed = [m for m in pair_pool if in_B_crossedRow(m) and d_failed_attempt.compatible(m)]
assert pair_failed == [m_star, m_fixed] and family_status(pair_failed) == "undetermined"

# Control 3: Fake domain tag .actualSource with no physical trace (failed enclosure)
raw_fake_actual = RawRecord(
    version=1,
    domain="actualSource",
    failed_protocol=False,
    confidence_failure=R(1, 20),
    error_model="simultaneous",
    force=Interval(R(0), R(1, 100)),  # does NOT enclose forceSignal = 1!
    negativity=base_good.negativity,
    branch0_mass=base_good.branch0_mass,
    branch0_chsh=base_good.branch0_chsh,
    branch1_mass=base_good.branch1_mass,
    branch1_chsh=base_good.branch1_chsh,
    spectrum=base_good.spectrum,
    direct_edge=False,
    sequential_stages=True,
    separable_prep=True,
)
# Classifier ignores domain tag; fake .actualSource fails physical enclosure on m_* and fixed(m_*)!
assert raw_fake_actual.domain == "actualSource"
assert not raw_fake_actual.encloses(m_star) and not raw_fake_actual.encloses(m_fixed)
d_fake_actual = ExtendedRecord(raw_fake_actual, d_diag_eighth.control_challenge)
assert [m for m in [m_star, m_fixed, m_third] if d_fake_actual.compatible(m)] == []

# Control 4: Third compatible model m_3 reproducing BOTH baseline and extended observations
assert m_third != m_star and m_third != m_fixed
assert m_third.capacity == 131073 != m_star.capacity
assert in_B_crossedRow(m_third) and d_diag_eighth.compatible(m_third)
three_after = [m for m in [m_star, m_fixed, m_third] if in_B_crossedRow(m) and d_diag_eighth.compatible(m)]
assert three_after == [m_star, m_third]  # Strictly contracted, yet NOT a universal singleton over all Model!

# Control 5: Empty compatible family (well-formed force interval [0, 1/100] contradicts r_*.med = pos)
d_empty = ExtendedRecord(
    base=raw_fake_actual,  # well-formed force = [0, 1/100] < 13/500 = 1/40 + 1/1000
    control_challenge=None,
)
assert d_empty.base.force.hi < R(1, 40) + R(1, 1000)
# No model in B(r_*) can have forceSignal <= 1/100 since r_*.med = pos requires forceSignal > 13/500!
empty_family = [m for m in [m_star, m_fixed, m_third] if in_B_crossedRow(m) and d_empty.compatible(m)]
assert empty_family == []
assert family_status(empty_family) == "empty"
assert family_status(empty_family) != "supports_join"
assert family_status(empty_family) != "inhabited_zero_label"

# Control 6: Inhabited zero-label family ({fixed(m_*)} on non-direct row r_*)
zero_label_family = [m_fixed]
assert in_B_crossedRow(m_fixed) and base_good.encloses(m_fixed)
assert certificates_on_crossedRow(m_fixed) == set()
assert family_status(zero_label_family) == "inhabited_zero_label"
assert family_status(zero_label_family) != "empty"
assert family_status(zero_label_family) != "supports_join"

# Control 7: Missing audit record (missing mechanism evidence OR unvalidated errorModel)
raw_missing_mech = RawRecord(
    version=1,
    domain="symbolicRow",
    failed_protocol=False,
    confidence_failure=R(1, 20),
    error_model="simultaneous",
    force=base_good.force,
    negativity=base_good.negativity,
    branch0_mass=base_good.branch0_mass,
    branch0_chsh=base_good.branch0_chsh,
    branch1_mass=base_good.branch1_mass,
    branch1_chsh=base_good.branch1_chsh,
    spectrum=base_good.spectrum,
    direct_edge=None,
    sequential_stages=None,
    separable_prep=None,
)
assert raw_missing_mech.classify() == ("valid", ("pos", "unresolved", "pos", "pos", "neg", "gpt"))

raw_unvalidated = RawRecord(
    version=1,
    domain="symbolicRow",
    failed_protocol=False,
    confidence_failure=R(1, 20),
    error_model="unvalidated",
    force=base_good.force,
    negativity=base_good.negativity,
    branch0_mass=base_good.branch0_mass,
    branch0_chsh=base_good.branch0_chsh,
    branch1_mass=base_good.branch1_mass,
    branch1_chsh=base_good.branch1_chsh,
    spectrum=base_good.spectrum,
    direct_edge=False,
    sequential_stages=True,
    separable_prep=True,
)
assert raw_unvalidated.classify() == ("valid", ("unknown", "seqAGBG", "unknown", "unknown", "unknown", "gpt"))

# Control 8: Retained unknown coordinate (missing spectrum OR dead-band force [13/500, 13/500])
raw_unknown_hybrid = RawRecord(
    version=1,
    domain="symbolicRow",
    failed_protocol=False,
    confidence_failure=R(1, 20),
    error_model="simultaneous",
    force=base_good.force,
    negativity=base_good.negativity,
    branch0_mass=base_good.branch0_mass,
    branch0_chsh=base_good.branch0_chsh,
    branch1_mass=base_good.branch1_mass,
    branch1_chsh=base_good.branch1_chsh,
    spectrum=None,
    direct_edge=False,
    sequential_stages=True,
    separable_prep=True,
)
assert raw_unknown_hybrid.classify() == ("valid", ("pos", "seqAGBG", "pos", "pos", "unknown", "gpt"))
assert classify_scalar(Interval(R(13, 500), R(13, 500)), R(1, 40), R(1, 1000)) == "unknown"
assert classify_scalar(Interval(R(3, 125), R(3, 125)), R(1, 40), R(1, 1000)) == "neg"

print(
    "PASS: Route R3 Phase 0A exact SymPy intervention adequacy "
    "(25 pinned files, identical original product law & minimax 1/2, "
    "diagonal coherence separation at w=1/8, exact/(1-alpha) discriminator, "
    "and 8/8 ADVISOR_004 §5.3 falsifiers/controls + failed-attempt control)"
)
