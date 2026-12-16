import SixBirdsQGGR.OperatorAlgebra.RelativeTransport
import SixBirdsQGGR.Foundation.BasisUnitary
import SixBirdsQGGR.Adequacy.FamilyA
import SixBirdsQGGR.Adequacy.FamilyB

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.RelativeCode

variable {L M ι : Type*} [Fintype L] [Fintype M] [Fintype ι]
  [DecidableEq L] [DecidableEq M] [DecidableEq ι]

theorem projectors_compatible (e : (L × M) ≃ ι) (g : L) :
    Sbtq.recordProjector (fun i => (e.symm i).1) g=
      unitaryPush (basisEncoding e) (RelativePackages.labelProjector L M g) := by
  rw [basisEncoding_push]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [RelativePackages.labelProjector,Sbtq.recordProjector]
  · have he : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp [RelativePackages.labelProjector,Sbtq.recordProjector,Matrix.submatrix_apply,
      Matrix.diagonal_apply,hij,he]

def identification8 : CMatrix (Fin 8) (Fin 2 × Fin 4) := basisEncoding finProdFinEquiv
def identification16 : CMatrix (Fin 16) (Fin 4 × Fin 4) := basisEncoding finProdFinEquiv
theorem identification8_isometry : IsEncoding identification8 := basisEncoding_isometry _ finProdFinEquiv.injective
theorem identification16_isometry : IsEncoding identification16 := basisEncoding_isometry _ finProdFinEquiv.injective
theorem identification8_onto : identification8*identification8ᴴ=1 := basisEncoding_onto finProdFinEquiv
theorem identification16_onto : identification16*identification16ᴴ=1 := basisEncoding_onto finProdFinEquiv

theorem sector8 (i : Fin 8) : (finProdFinEquiv.symm i : Fin 2 × Fin 4).1=FamilyA.sector i := by rfl
theorem sector16 (i : Fin 16) : (finProdFinEquiv.symm i : Fin 4 × Fin 4).1=FamilyB.sector i := by rfl

theorem projectors8 (g : Fin 2) :
    Sbtq.recordProjector FamilyA.sector g=
      unitaryPush identification8 (RelativePackages.labelProjector (Fin 2) (Fin 4) g) := by
  simpa only [identification8,sector8] using projectors_compatible (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8) g
theorem projectors16 (g : Fin 4) :
    Sbtq.recordProjector FamilyB.sector g=
      unitaryPush identification16 (RelativePackages.labelProjector (Fin 4) (Fin 4) g) := by
  simpa only [identification16,sector16] using projectors_compatible (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16) g

theorem siblings8 :
    ¬ Hierarchy.Factors
      (RelativePackages.Transport.labelState identification8 identification8_isometry identification8_onto)
      (RelativePackages.Transport.matterState identification8 identification8_isometry identification8_onto) ∧
    ¬ Hierarchy.Factors
      (RelativePackages.Transport.matterState identification8 identification8_isometry identification8_onto)
      (RelativePackages.Transport.labelState identification8 identification8_isometry identification8_onto) :=
  RelativePackages.Transport.siblings identification8 identification8_isometry identification8_onto (by decide) (by decide)

theorem siblings16 :
    ¬ Hierarchy.Factors
      (RelativePackages.Transport.labelState identification16 identification16_isometry identification16_onto)
      (RelativePackages.Transport.matterState identification16 identification16_isometry identification16_onto) ∧
    ¬ Hierarchy.Factors
      (RelativePackages.Transport.matterState identification16 identification16_isometry identification16_onto)
      (RelativePackages.Transport.labelState identification16 identification16_isometry identification16_onto) :=
  RelativePackages.Transport.siblings identification16 identification16_isometry identification16_onto (by decide) (by decide)

theorem q8 (N : CMatrix (Fin 8) (Fin 8)) :
    krausMap (RelativePackages.Transport.qChannel identification8 identification8_isometry identification8_onto).operator N=
      pinching FamilyA.sector N := by
  rw [RelativePackages.Transport.native_q_formula identification8 identification8_isometry identification8_onto _ projectors8]
  exact (Sbtq.recordPinch_eq_sum FamilyA.sector N).symm

theorem q16 (N : CMatrix (Fin 16) (Fin 16)) :
    krausMap (RelativePackages.Transport.qChannel identification16 identification16_isometry identification16_onto).operator N=
      pinching FamilyB.sector N := by
  rw [RelativePackages.Transport.native_q_formula identification16 identification16_isometry identification16_onto _ projectors16]
  exact (Sbtq.recordPinch_eq_sum FamilyB.sector N).symm

end SixBirdsQGGR.RelativeCode
