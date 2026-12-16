import SixBirdsQGGR.Adequacy.FamilyASpectrum
import SixBirdsQGGR.Adequacy.FamilyBSpectrum
import SixBirdsQGGR.Join.Blindness

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.SAU

/-- These finite registers restrict a bridge's claims; they do not prove those claims. -/
inductive Claim where
  | familyReturn | lowerObstruction | viewStrictness
  | arbitraryInputFormula | arbitraryMediatorFormula | gravitationalImplementation
  | futureObservationIsNegativity
  deriving DecidableEq, Fintype

inductive Source where
  | matrixCalculus | densityConstruction | specifiedGates | partialTranspose
  | spectralTheorem | characteristicPolynomial | sixBirdsDefinitions
  | numericalOracle | continuumGravity
  deriving DecidableEq, Fintype

def madeClaims : Finset Claim := {.familyReturn, .lowerObstruction, .viewStrictness}
def availableClaims : Finset Claim := {.familyReturn, .lowerObstruction, .viewStrictness}
def permittedClaims : Finset Claim := {.familyReturn, .lowerObstruction, .viewStrictness}
def nonclaims : Finset Claim :=
  {.arbitraryInputFormula, .arbitraryMediatorFormula, .gravitationalImplementation,
    .futureObservationIsNegativity}
def usedSources : Finset Source :=
  {.matrixCalculus, .densityConstruction, .specifiedGates, .partialTranspose,
    .spectralTheorem, .characteristicPolynomial, .sixBirdsDefinitions}
def declaredSources : Finset Source :=
  {.matrixCalculus, .densityConstruction, .specifiedGates, .partialTranspose,
    .spectralTheorem, .characteristicPolynomial, .sixBirdsDefinitions}

def ScopeAudit : Prop :=
  madeClaims ⊆ availableClaims ∧ madeClaims ⊆ permittedClaims ∧
    Disjoint permittedClaims nonclaims ∧
    usedSources ⊆ declaredSources ∧ Source.numericalOracle ∉ usedSources ∧
    Source.continuumGravity ∉ usedSources

theorem scope_audit : ScopeAudit := by
  simp [ScopeAudit, madeClaims, availableClaims, permittedClaims, nonclaims,
    usedSources, declaredSources, Finset.disjoint_left]

/-- Fixed lower task and promotion bridge. In the instances, target is intrinsic
trace-norm negativity of the evolved/reduced density, rather than the answer formula. -/
structure Profile (S Q : Type*) where
  q : S → Q
  promoted : S → ℝ
  target : S → ℝ
  expression : ℝ → ℝ
  audit : Prop

namespace Profile
variable {S Q : Type*} (P : Profile S Q)

def answer (s : S) : ℝ := P.expression (P.promoted s)
def CandidatePasses (ε : ℝ) (f : Q → ℝ) : Prop :=
  ∀ s, |P.target s - f (P.q s)| ≤ ε
def Saturated (ε : ℝ) : Prop := ∀ f, ¬ P.CandidatePasses ε f
def Strict : Prop := ∃ x y, P.q x = P.q y ∧ P.promoted x ≠ P.promoted y
/-- Representability of the promoted readout; no claim about an update endomap. -/
def NonDescent : Prop := ¬ ∃ g : Q → ℝ, ∀ s, P.promoted s = g (P.q s)
def RawReturn : Prop := ∀ s, P.answer s = P.target s
def Accepted : Prop := (∀ s, 0 ≤ P.answer s ∧ P.answer s = P.target s) ∧ ScopeAudit
def AuditedReturn : Prop := P.RawReturn ∧ P.Accepted ∧ P.audit

theorem nonDescent_of_strict (h : P.Strict) : P.NonDescent := by
  rintro ⟨g, hg⟩
  rcases h with ⟨x, y, hq, hp⟩
  exact hp ((hg x).trans ((congrArg g hq).trans (hg y).symm))

theorem saturated_of_endpoints (x y : S) (hq : P.q x = P.q y)
    (hx : P.target x = 1 / 2) (hy : P.target y = 0)
    (ε : ℝ) (hε : ε < 1 / 4) : P.Saturated ε := by
  intro f hf
  have hb := predictor_half_gap P.q P.target x y hq f
  rw [hx, hy] at hb
  norm_num only [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hb
  have hm : max |P.target x - f (P.q x)| |P.target y - f (P.q y)| ≤ ε :=
    max_le (hf x) (hf y)
  rw [hx, hy] at hm
  linarith

end Profile

/-- The six source fields, with resolution/audit retained separately as in the paper.
Only the concrete constructors below discharge these fields. -/
structure Certificate {S Q : Type*} (P : Profile S Q) (ε : ℝ) : Prop where
  saturation : P.Saturated ε
  strictness : P.Strict
  nonDescent : P.NonDescent
  auditedReturn : P.AuditedReturn
  resolution : P.Accepted
  audit : P.audit

def SpectralHypotheses (A : CMatrix (Fin 4) (Fin 4)) (d : Fin 4 → ℝ) : Prop :=
  A.IsHermitian ∧ Matrix.trace A = 1 ∧
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i : ℂ))

/-- The law is quantified over all Hermitian trace-one matrices, with no family,
coherence observable, parameter or desired answer among its assumptions. -/
theorem spectral_law (A : CMatrix (Fin 4) (Fin 4)) (d : Fin 4 → ℝ)
    (h : SpectralHypotheses A d) : negativity A = ∑ i, max 0 (-d i) :=
  negativity_of_charpoly A h.1 h.2.1 d h.2.2

/-- Applicability, the independently proved general law, and the exact target return.
Claim/source labels are separately checked by ScopeAudit and do not establish this law. -/
structure LeverageCertificate {S : Type*} (target answer : S → ℝ) where
  matrix : S → CMatrix (Fin 4) (Fin 4)
  spectrum : S → Fin 4 → ℝ
  applicability : ∀ s, SpectralHypotheses (matrix s) (spectrum s)
  law : ∀ A d, SpectralHypotheses A d → negativity A = ∑ i, max 0 (-d i)
  exactReturn : ∀ s, negativity (matrix s) = ∑ i, max 0 (-spectrum s i) → target s = answer s

theorem LeverageCertificate.close {S : Type*} {target answer : S → ℝ}
    (C : LeverageCertificate target answer) (s : S) : target s = answer s :=
  C.exactReturn s (C.law (C.matrix s) (C.spectrum s) (C.applicability s))

abbrev AParameter := {t : ℝ // -1 ≤ t ∧ t ≤ 1}
abbrev BParameter := {c : ℝ // 0 ≤ c ∧ c ≤ 1}

def aInput (p : AParameter) := FamilyA.state p.val p.property.1 p.property.2
def aOutput (p : AParameter) := FamilyA.outputState p.val p.property.1 p.property.2
def aReadout (p : AParameter) := pinching FamilyA.sector (aInput p).matrix
def aCoherence (p : AParameter) := (Matrix.trace ((aInput p).matrix * QubitGates.xg)).re
def aTarget (p : AParameter) := negativity (TwoQubit.partialTranspose (aOutput p).matrix)

/-- Basis order, CZ, spectator trace and PT register are fixed by aInput/aOutput/target.
The polynomial and trace hypotheses are checked independently of the return formula. -/
def AAudit : Prop :=
  IsEncoding QubitGates.cz ∧
  (∀ p, Matrix.trace (aInput p).matrix = 1) ∧
  (∀ p, (aOutput p).matrix = FamilyA.outputMatrix p.val) ∧
  (∀ p : AParameter, (FamilyA.transposed p.val).IsHermitian ∧
    Matrix.trace (FamilyA.transposed p.val) = 1 ∧
    (FamilyA.transposed p.val).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (FamilyA.eigenvalueList p.val i : ℂ))) ∧
  ScopeAudit

def familyA : Profile AParameter (CMatrix (Fin 8) (Fin 8)) where
  q := aReadout
  promoted := aCoherence
  target := aTarget
  expression := fun h => |h| / 2
  audit := AAudit

theorem a_coherence (p : AParameter) : aCoherence p = p.val := by
  simp only [aCoherence, aInput, FamilyA.state_matrix, FamilyA.coherence_expectation,
    Complex.ofReal_re]

theorem a_target (p : AParameter) : aTarget p = |p.val| / 2 :=
  FamilyA.state_negativity p.val p.property.1 p.property.2

theorem a_q_constant (p r : AParameter) : aReadout p = aReadout r := by
  simp only [aReadout, aInput, FamilyA.state_matrix, FamilyA.pinched_constant]

def aZero : AParameter := ⟨0, by norm_num⟩
def aOne : AParameter := ⟨1, by norm_num⟩

theorem familyA_saturation (ε : ℝ) (hε : ε < 1 / 4) : familyA.Saturated ε := by
  apply familyA.saturated_of_endpoints aOne aZero (a_q_constant _ _) _ _ ε hε
  · change aTarget aOne = _
    rw [a_target]
    norm_num [aOne]
  · change aTarget aZero = _
    rw [a_target]
    norm_num [aZero]

theorem familyA_strictness : familyA.Strict := by
  refine ⟨aOne, aZero, a_q_constant _ _, ?_⟩
  change aCoherence aOne ≠ aCoherence aZero
  rw [a_coherence, a_coherence]
  norm_num [aOne, aZero]

theorem familyA_nonDescent : familyA.NonDescent :=
  familyA.nonDescent_of_strict familyA_strictness

def familyA_leverage : LeverageCertificate aTarget familyA.answer where
  matrix := fun p => FamilyA.transposed p.val
  spectrum := fun p => FamilyA.eigenvalueList p.val
  applicability := fun p => ⟨FamilyA.transposed_hermitian p.val,
    FamilyA.transposed_trace p.val, FamilyA.transposed_charpoly p.val⟩
  law := spectral_law
  exactReturn := by
    intro p h
    change aTarget p = |aCoherence p| / 2
    rw [a_coherence]
    change negativity (TwoQubit.partialTranspose (aOutput p).matrix) = _
    rw [aOutput, FamilyA.outputState_matrix]
    exact h.trans (FamilyA.eigenvalueList_negative_sum p.val)

theorem familyA_return : familyA.RawReturn := by
  intro p
  exact (familyA_leverage.close p).symm

theorem familyA_resolution : familyA.Accepted := by
  refine ⟨?_, scope_audit⟩
  intro p
  exact ⟨div_nonneg (abs_nonneg _) (by norm_num), familyA_return p⟩

theorem familyA_audit : AAudit := by
  refine ⟨QubitGates.cz_isometry, fun p => (aInput p).trace_one, ?_, ?_, scope_audit⟩
  · intro p
    exact FamilyA.outputState_matrix p.val p.property.1 p.property.2
  · intro p
    exact ⟨FamilyA.transposed_hermitian p.val, FamilyA.transposed_trace p.val,
      FamilyA.transposed_charpoly p.val⟩

theorem familyA_auditedReturn : familyA.AuditedReturn :=
  ⟨familyA_return, familyA_resolution, familyA_audit⟩

theorem familyA_certificate (ε : ℝ) (hε : ε < 1 / 4) : Certificate familyA ε :=
  ⟨familyA_saturation ε hε, familyA_strictness, familyA_nonDescent,
    familyA_auditedReturn, familyA_resolution, familyA_audit⟩

def bInput (matter : Density (Fin 4)) (p : BParameter) :=
  FamilyB.state p.val p.property.1 p.property.2 matter
def bOutput (matter : Density (Fin 4)) (p : BParameter) :=
  FamilyB.reducedFullOutput p.val p.property.1 p.property.2 matter
def bReadout (matter : Density (Fin 4)) (p : BParameter) :=
  pinching FamilyB.sector (bInput matter p).matrix
def bCoherence (matter : Density (Fin 4)) (p : BParameter) :=
  (Matrix.trace ((bInput matter p).matrix * FamilyB.observable)).re
def bTarget (matter : Density (Fin 4)) (p : BParameter) :=
  negativity (TwoQubit.partialTranspose (bOutput matter p).matrix)

def BAudit (matter : Density (Fin 4)) : Prop :=
  IsEncoding FamilyB.fullMediator ∧
  Matrix.trace matter.matrix = 1 ∧
  (∀ p : BParameter, (FamilyB.fullOutput p.val p.property.1 p.property.2 matter).matrix =
    FamilyB.fullMediator * (bInput matter p).matrix * FamilyB.fullMediator.conjTranspose) ∧
  (∀ p, (bOutput matter p).matrix = FamilyB.outputMatrix p.val) ∧
  (∀ p : BParameter, (FamilyB.transposed p.val).IsHermitian ∧
    Matrix.trace (FamilyB.transposed p.val) = 1 ∧
    (FamilyB.transposed p.val).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (FamilyB.eigenvalueList p.val i : ℂ))) ∧
  ScopeAudit

def familyB (matter : Density (Fin 4)) : Profile BParameter (CMatrix (Fin 16) (Fin 16)) where
  q := bReadout matter
  promoted := bCoherence matter
  target := bTarget matter
  expression := fun h => max 0 ((3*h-1)/4)
  audit := BAudit matter

theorem b_coherence (matter : Density (Fin 4)) (p : BParameter) :
    bCoherence matter p = p.val := by
  simp only [bCoherence, bInput, FamilyB.coherence_expectation, Complex.ofReal_re]

theorem b_target (matter : Density (Fin 4)) (p : BParameter) :
    bTarget matter p = max 0 ((3*p.val-1)/4) :=
  FamilyB.full_state_negativity p.val p.property.1 p.property.2 matter

theorem b_q_constant (matter : Density (Fin 4)) (p r : BParameter) :
    bReadout matter p = bReadout matter r := by
  simp only [bReadout, bInput, FamilyB.pinched_constant]

def bZero : BParameter := ⟨0, by norm_num⟩
def bOne : BParameter := ⟨1, by norm_num⟩

theorem familyB_saturation (matter : Density (Fin 4)) (ε : ℝ) (hε : ε < 1 / 4) :
    (familyB matter).Saturated ε := by
  apply (familyB matter).saturated_of_endpoints bOne bZero (b_q_constant matter _ _) _ _ ε hε
  · change bTarget matter bOne = _
    rw [b_target]
    norm_num [bOne]
  · change bTarget matter bZero = _
    rw [b_target]
    norm_num [bZero]

theorem familyB_strictness (matter : Density (Fin 4)) : (familyB matter).Strict := by
  refine ⟨bOne, bZero, b_q_constant matter _ _, ?_⟩
  change bCoherence matter bOne ≠ bCoherence matter bZero
  rw [b_coherence, b_coherence]
  norm_num [bOne, bZero]

theorem familyB_nonDescent (matter : Density (Fin 4)) : (familyB matter).NonDescent :=
  (familyB matter).nonDescent_of_strict (familyB_strictness matter)

def familyB_leverage (matter : Density (Fin 4)) :
    LeverageCertificate (bTarget matter) (familyB matter).answer where
  matrix := fun p => FamilyB.transposed p.val
  spectrum := fun p => FamilyB.eigenvalueList p.val
  applicability := fun p => ⟨FamilyB.transposed_hermitian p.val,
    FamilyB.transposed_trace p.val, FamilyB.transposed_charpoly p.val⟩
  law := spectral_law
  exactReturn := by
    intro p h
    change bTarget matter p = max 0 ((3*bCoherence matter p-1)/4)
    rw [b_coherence]
    change negativity (TwoQubit.partialTranspose (bOutput matter p).matrix) = _
    rw [bOutput, FamilyB.reducedFullOutput_matrix, FamilyB.outputState_matrix]
    exact h.trans (FamilyB.eigenvalueList_negative_sum p.val p.property.1)

theorem familyB_return (matter : Density (Fin 4)) : (familyB matter).RawReturn := by
  intro p
  exact ((familyB_leverage matter).close p).symm

theorem familyB_resolution (matter : Density (Fin 4)) : (familyB matter).Accepted := by
  refine ⟨?_, scope_audit⟩
  intro p
  exact ⟨le_max_left _ _, familyB_return matter p⟩

theorem familyB_audit (matter : Density (Fin 4)) : BAudit matter := by
  refine ⟨FamilyB.fullMediator_isometry, matter.trace_one, ?_, ?_, ?_, scope_audit⟩
  · intro p
    exact FamilyB.fullOutput_physical p.val p.property.1 p.property.2 matter
  · intro p
    exact (FamilyB.reducedFullOutput_matrix p.val p.property.1 p.property.2 matter).trans
      (FamilyB.outputState_matrix p.val p.property.1 p.property.2)
  · intro p
    exact ⟨FamilyB.transposed_hermitian p.val, FamilyB.transposed_trace p.val,
      FamilyB.transposed_charpoly p.val⟩

theorem familyB_auditedReturn (matter : Density (Fin 4)) : (familyB matter).AuditedReturn :=
  ⟨familyB_return matter, familyB_resolution matter, familyB_audit matter⟩

theorem familyB_certificate (matter : Density (Fin 4)) (ε : ℝ) (hε : ε < 1 / 4) :
    Certificate (familyB matter) ε :=
  ⟨familyB_saturation matter ε hε, familyB_strictness matter, familyB_nonDescent matter,
    familyB_auditedReturn matter, familyB_resolution matter, familyB_audit matter⟩

end SixBirdsQGGR.SAU
