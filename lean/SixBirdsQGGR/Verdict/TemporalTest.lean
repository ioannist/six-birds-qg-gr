import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.FrozenCarrier
import SixBirdsQGGR.Mediation.Classification

/-! Concrete mathematical E2 test choice for the original temporal-Bell
coordinate. SOURCE ONLY. The CHSH operator below is distinct from the switch
causal witness. The native-state test becomes an original temporal-order
inference ONLY with the Zych source/protocol/maintained-assumption adapter.
That adapter is an explicit remaining duty, not an assumed certificate field.
The empirical record/confidence decoder remains V.RECORDS / V.ADEQUACY.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.TemporalTest
open Process Mediation FrozenCarrier

def y : CMatrix Qubit Qubit := fun i j =>
  if i=j then 0 else if i=0 then -Complex.I else Complex.I
def z : CMatrix Qubit Qubit := Classification.pauliZ

def c10 : CMatrix Qubit Qubit := ((Real.sqrt 2 : ℂ)⁻¹) • (y-z)
def c11 : CMatrix Qubit Qubit := ((Real.sqrt 2 : ℂ)⁻¹) • (y+z)
def c20 : CMatrix Qubit Qubit := y
def c21 : CMatrix Qubit Qubit := z

/-- Zych Appendix B's four-setting conditional CHSH operator. No causal
nonseparability witness or temporal causal-inequality score is substituted. -/
def chshOperator : CMatrix Classification.Path Classification.Path :=
  c10 ⊗ₖ c20 + c10 ⊗ₖ c21 + c11 ⊗ₖ c20 - c11 ⊗ₖ c21

/-- Raw plus/minus eigenprojectors of the order register's X measurement. -/
def orderProjector (outcome : Qubit) : CMatrix Qubit Qubit :=
  if outcome=0 then Classification.plusDensity.matrix
  else 1-Classification.plusDensity.matrix

/-- Actual order measurement on the explicitly shared mediator subsystem.
For a disjoint order source this test has no same-system interpreter. -/
def mediatorProjector (T : Theory) (outcome : Qubit) :
    Option (CMatrix (Fin T.mediatorSize) (Fin T.mediatorSize)) :=
  match T.order with
  | .shared rest e => some
      ((orderProjector outcome ⊗ₖ (1 : CMatrix (Fin rest) (Fin rest))).submatrix e e)
  | .disjoint _ => none

def selectedAB (T : Theory) (p : Preparation T) (outcome : Qubit) :
    Option (CMatrix Classification.Path Classification.Path) :=
  (mediatorProjector T outcome).map fun P =>
    partialTraceRight
      (((1 : CMatrix Classification.Path Classification.Path) ⊗ₖ P) * (nativeOutput T p).matrix *
        ((1 : CMatrix Classification.Path Classification.Path) ⊗ₖ P)ᴴ)

def mass (X : CMatrix Classification.Path Classification.Path) : ℝ := (Matrix.trace X).re
def conditionalCHSH (X : CMatrix Classification.Path Classification.Path) : ℝ :=
  (Matrix.trace (chshOperator*X)).re / mass X

/-- A fixed mathematical protocol choice, before signs are evaluated.
Both D outcomes are retained. A branch below the declared mass sensitivity
is not silently normalized or converted into a no-violation conclusion. -/
def branchSensitivity : ℝ := 1/100
def scoreError : ℝ := 1/100

def observedViolation (T : Theory) (p : Preparation T) : Prop :=
  ∃ outcome X, selectedAB T p outcome = some X ∧
    branchSensitivity ≤ mass X ∧ 2 < |conditionalCHSH X|-scoreError

def testedNoViolation (T : Theory) (p : Preparation T) : Prop :=
  (∃ outcome X, selectedAB T p outcome = some X ∧ branchSensitivity ≤ mass X) ∧
  ∀ outcome X, selectedAB T p outcome = some X → branchSensitivity ≤ mass X →
    |conditionalCHSH X|+scoreError ≤ 2

/-- Observation relation for THIS explicit mathematical test, before any
temporal-order interpretation. Unknown is an unmeasured/insensitive coordinate,
not proof of fixed order or proof of the opposite inequality. -/
def testCompatible (observation : Tri) (T : Theory) (p : Preparation T) : Prop :=
  match observation with
  | .pos => observedViolation T p
  | .neg => testedNoViolation T p
  | .unknown => True

theorem disjoint_has_no_shared_test (T : Theory) (p : Preparation T) (ρ : Density Qubit)
    (h : T.order = .disjoint ρ) (outcome : Qubit) :
    selectedAB T p outcome=none := by
  simp [selectedAB,mediatorProjector,h]

theorem positive_test_has_actual_branch (T : Theory) (p : Preparation T)
    (h : testCompatible .pos T p) :
    ∃ outcome X, selectedAB T p outcome = some X ∧ 0 < mass X := by
  obtain ⟨o,X,ho,hm,_⟩ := h
  exact ⟨o,X,ho,lt_of_lt_of_le (by norm_num [branchSensitivity]) hm⟩

end SixBirdsQGGR.Verdict.TemporalTest

end

#print axioms SixBirdsQGGR.Verdict.TemporalTest.disjoint_has_no_shared_test
#print axioms SixBirdsQGGR.Verdict.TemporalTest.positive_test_has_actual_branch
