import SixBirdsQGGR.Operational.L0.ExportedMemory
import SixBirdsQGGR.Operational.HistoryOutputLimits

/-! Actual leaf-typed compiler applicability. Both laboratories' terminal
memories and the external shared memory remain quantum outputs. Raw operators
are constructed recursively from the independent finite alphabets, not supplied
as representation assumptions. Every original public leaf is retained. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.LocalMemory.Exported
open Process History History.ExportedMemory
variable {A B : Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type*} [Fintype γ]

def output (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  History.ExportedMemory.family s ψ (rawOperator T l) (rawOperator U m) σ

def choi {A : Alphabet} {i : Fin A.states} (T : Program A i) (l : Leaves T) :=
  sourceChoi (rawOperator T l)

theorem choi_positive {A : Alphabet} {i : Fin A.states} (T : Program A i) (l : Leaves T) :
    (choi T l).PosSemidef := sourceChoi_positive _

/-- Actual full matrix return on each pair of public reports, at their own
terminal memory types, including entries between distinct memory basis values. -/
theorem native_output_return (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    output s ψ T U l m σ =
      processOutput (switch ψ (History.matrix s)) (choi T l) (choi U m) σ :=
  (family_return s ψ _ _ σ).symm

/-- The same source and compiler work for every tested local word/program:
programs and report lengths do not appear in the source datum. -/
theorem all_programs_return (s : History.Data) (ψ : Qubit → ℂ) :
    ∀ (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
      (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)),
    output s ψ T U l m σ =
      processOutput (switch ψ (History.matrix s)) (choi T l) (choi U m) σ :=
  native_output_return s ψ

/-- Any actual later joint CP operation acts on all exported systems. No
restriction to product observables or present effects is imposed. -/
theorem future_return {O R : Type*} [Fintype O] [Fintype R]
    (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (G : R → CMatrix O (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ)) :
    krausMap G (output s ψ T U l m σ) =
      krausMap G (processOutput (switch ψ (History.matrix s)) (choi T l) (choi U m) σ) := by
  rw [native_output_return]

/-- Arbitrary joint final effects, with their actual trace readout. -/
theorem measured_return (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (E : CMatrix (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ)
      (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ)) :
    Matrix.trace (E * output s ψ T U l m σ) =
      Matrix.trace (E * processOutput (switch ψ (History.matrix s)) (choi T l) (choi U m) σ) := by
  rw [native_output_return]

/-- Input/output memory may change with each public path; the recursive
compiler is nevertheless complete before terminal memory is forgotten. -/
theorem compiler_complete {A : Alphabet} {i : Fin A.states} (T : Program A i) :
    (∑ l : Leaves T, ∑ h : RawHidden T l,
      (rawOperator T l h).conjTranspose * rawOperator T l h) = 1 := raw_complete T

/-- Restricting to a canonical operational geometry state requires no extra
representation promise, and uses its already constructed native data. -/
theorem canonical_return (s : History.CanonicalState) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    output (canonicalNative s) ψ T U l m σ =
      processOutput (switch ψ (canonicalGeometryRepresentation s).matrix)
        (choi T l) (choi U m) σ := by
  exact native_output_return _ ψ T U l m σ

end SixBirdsQGGR.Operational.LocalMemory.Exported
