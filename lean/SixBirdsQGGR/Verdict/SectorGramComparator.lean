import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.SectorNative

/-! Original kappa_sec is a PATH-sector Gram test. Its applicability is equality
of the SAME physical matter channel on ALL complex matrices. General native
words are not declared Schur. Neither algebra commutation, separability nor a
semantic label is an input to the test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.SectorGramComparator
open Mediation
universe u v
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- Same full native circuit, same mixed M input, same discarded right factor. -/
def nativeChannel (U : CMatrix (Classification.Path × M) (Classification.Path × M)) (sigma : Density M)
    (R : CMatrix Classification.Path Classification.Path) : CMatrix Classification.Path Classification.Path :=
  partialTraceRight (U*(R ⊗ₖ sigma.matrix)*Uᴴ)

/-- Reconstructed from actual matrix-unit responses; no Gram is supplied. -/
def actualGram (U : CMatrix (Classification.Path × M) (Classification.Path × M)) (sigma : Density M) :
    CMatrix Classification.Path Classification.Path :=
  fun x y => nativeChannel U sigma (Matrix.single x y (1 : ℂ)) x y

/-- This is an all-input channel equation, including complex offdiagonal units.
It can fail for general native words. Equality on one output state is insufficient. -/
def SchurApplicable (U : CMatrix (Classification.Path × M) (Classification.Path × M)) (sigma : Density M) : Prop :=
  ∀ R : CMatrix Classification.Path Classification.Path,
    nativeChannel U sigma R=ControlledSchur.schur (actualGram U sigma) R

def Test {S : Type v} (pathSector : Classification.Path → S)
    (U : CMatrix (Classification.Path × M) (Classification.Path × M)) (sigma : Density M) : Prop :=
  SchurApplicable U sigma ∧ SectorNative.SectorDiagonal pathSector (actualGram U sigma)

/-- Independent actual channel dictionaries identify the reconstructed Gram. -/
theorem actualGram_eq_of_channel (U : CMatrix (Classification.Path × M) (Classification.Path × M))
    (sigma : Density M) (G : CMatrix Classification.Path Classification.Path)
    (h : ∀ R : CMatrix Classification.Path Classification.Path, nativeChannel U sigma R=ControlledSchur.schur G R) :
    actualGram U sigma=G := by
  ext x y
  change nativeChannel U sigma (Matrix.single x y (1 : ℂ)) x y=G x y
  rw [h]
  simp [ControlledSchur.schur, Matrix.single_apply]

theorem test_of_actual_channel {S : Type v} (pathSector : Classification.Path → S)
    (U : CMatrix (Classification.Path × M) (Classification.Path × M)) (sigma : Density M) (G : CMatrix Classification.Path Classification.Path)
    (h : ∀ R : CMatrix Classification.Path Classification.Path, nativeChannel U sigma R=ControlledSchur.schur G R)
    (hsector : SectorNative.SectorDiagonal pathSector G) :
    Test pathSector U sigma := by
  have hg := actualGram_eq_of_channel U sigma G h
  constructor
  · intro R
    rw [hg]
    exact h R
  · rw [hg]
    exact hsector

/-- The original SAME17-step native counterinstance passes kappa_sec while
remaining nonSEP and having a noncommutative scheduled coupling algebra. -/
theorem original_sector_counterinstance :
    Test Classification.onePairRecordLabel
      (ProcessEmbedding.circuit SectorNative.alphabet SectorNative.schedule)
      Classification.onePairEnvironment ∧
    ¬ Classification.SeparableMatrix SectorNative.output.matrix ∧
    ¬ SectorNative.CommutativeCoupling SectorNative.alphabet SectorNative.schedule := by
  refine ⟨?_,SectorNative.output_entangled,SectorNative.full_coupling_not_commutative⟩
  exact test_of_actual_channel Classification.onePairRecordLabel
    (ProcessEmbedding.circuit SectorNative.alphabet SectorNative.schedule)
    Classification.onePairEnvironment
    (ControlledSchur.gram Classification.onePairEnvironment.matrix Classification.onePairBranch)
    (fun R => SectorNative.all_complex_channel_return R Classification.onePairEnvironment.matrix)
    SectorNative.sector_diagonal

end SixBirdsQGGR.Verdict.SectorGramComparator

end

#print axioms SixBirdsQGGR.Verdict.SectorGramComparator.actualGram_eq_of_channel
#print axioms SixBirdsQGGR.Verdict.SectorGramComparator.test_of_actual_channel
#print axioms SixBirdsQGGR.Verdict.SectorGramComparator.original_sector_counterinstance
