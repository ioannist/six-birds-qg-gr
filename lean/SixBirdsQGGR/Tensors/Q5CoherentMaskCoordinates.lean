import SixBirdsQGGR.Tensors.Q5ComplementPurity
import SixBirdsQGGR.Tensors.Q5CoherentReadouts

/-! Explicit full-coordinate equivalences between the six named coherent
regions and the generic physical masks. No support coordinate is substituted
for the original 81-dimensional physical carrier. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def fourPiEquiv : (Fin 4 → Fin 3) ≃ PairCopy where
  toFun x := ((x 0,x 1),(x 2,x 3))
  invFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

def coherentLabel (j : Fin 3) (opposite : Bool) : Fin 4 → Fin 8 :=
  if opposite then
    ![leftTerminal ((pairPermutation j) 2),3,rightTerminal ((pairPermutation j) 2),7]
  else ![leftTerminal ((pairPermutation j) 0),leftTerminal ((pairPermutation j) 1),
    rightTerminal ((pairPermutation j) 0),rightTerminal ((pairPermutation j) 1)]

theorem coherentLabel_mem (j : Fin 3) (opposite : Bool) (k : Fin 4) :
    coherentLabel j opposite k∈sixCoherentTerminals j opposite := by
  have hc : ∀ (j : Fin 3) (b : Bool) (k : Fin 4),
      coherentLabel j b k∈sixCoherentTerminals j b := by decide
  exact hc j opposite k

def coherentLabelMap (j : Fin 3) (opposite : Bool) (k : Fin 4) :
    MaskIndex (sixCoherentTerminals j opposite) :=
  ⟨coherentLabel j opposite k,coherentLabel_mem j opposite k⟩

theorem coherentLabel_bijective (j : Fin 3) (opposite : Bool) :
    Function.Bijective (coherentLabelMap j opposite) := by
  have hc : ∀ (j : Fin 3) (b : Bool),Function.Bijective (coherentLabelMap j b) := by decide
  exact hc j opposite

def coherentLabelEquiv (j : Fin 3) (opposite : Bool) :
    Fin 4 ≃ MaskIndex (sixCoherentTerminals j opposite) :=
  Equiv.ofBijective (coherentLabelMap j opposite) (coherentLabel_bijective j opposite)

def coherentMaskCoordinates (j : Fin 3) (opposite : Bool) :
    MaskCoordinates (sixCoherentTerminals j opposite) ≃ PairCopy :=
  (Equiv.arrowCongr (coherentLabelEquiv j opposite).symm (Equiv.refl (Fin 3))).trans fourPiEquiv

theorem coherent_mask_selected_coordinates (j : Fin 3) (opposite : Bool)
    (b : HalfBoundary × HalfBoundary) :
    coherentMaskCoordinates j opposite ((maskRegion (sixCoherentTerminals j opposite) b).1)=
      (sixCoherentRegion j opposite b).1 := by
  fin_cases j <;> cases opposite <;> rfl

theorem sixCoherentTerminals_compl (j : Fin 3) (opposite : Bool) :
    (sixCoherentTerminals j opposite)ᶜ=sixCoherentTerminals j (!opposite) := by
  cases opposite <;> simp [sixCoherentTerminals]

def coherentMaskComplementCoordinates (j : Fin 3) (opposite : Bool) :
    MaskCoordinates (sixCoherentTerminals j opposite)ᶜ ≃ PairCopy :=
  (maskCoordinateCast (sixCoherentTerminals_compl j opposite)).trans (coherentMaskCoordinates j (!opposite))

theorem coherent_mask_complement_coordinates (j : Fin 3) (opposite : Bool)
    (b : HalfBoundary × HalfBoundary) :
    coherentMaskComplementCoordinates j opposite ((maskRegion (sixCoherentTerminals j opposite) b).2)=
      (sixCoherentRegion j opposite b).2 := by
  change coherentMaskCoordinates j (!opposite)
    (maskCoordinateCast (sixCoherentTerminals_compl j opposite) (fun i => physicalCoordinates b i.val))=_
  rw [maskCoordinateCast_restriction]
  change coherentMaskCoordinates j (!opposite)
    ((maskRegion (sixCoherentTerminals j (!opposite)) b).1)=_
  rw [coherent_mask_selected_coordinates]
  cases opposite <;> rfl

theorem coherent_mask_region_return (j : Fin 3) (opposite : Bool) :
    (maskRegion (sixCoherentTerminals j opposite)).trans
      (Equiv.prodCongr (coherentMaskCoordinates j opposite) (coherentMaskComplementCoordinates j opposite))=
        sixCoherentRegion j opposite := by
  apply Equiv.ext
  intro b
  exact Prod.ext (coherent_mask_selected_coordinates j opposite b)
    (coherent_mask_complement_coordinates j opposite b)

theorem coherent_mask_ket_return (j : Fin 3) (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet (sixCoherentRegion j opposite) lam=
      (regionalKet (maskRegion (sixCoherentTerminals j opposite)) lam).submatrix
        (coherentMaskCoordinates j opposite).symm (coherentMaskComplementCoordinates j opposite).symm := by
  rw [← coherent_mask_region_return]
  rfl

theorem coherent_mask_density_return (j : Fin 3) (opposite : Bool) (t : ℝ) :
    (regionalState (sixCoherentRegion j opposite) t).marginalRight.matrix=
      ((regionalState (maskRegion (sixCoherentTerminals j opposite)) t).marginalRight.matrix).submatrix
        (coherentMaskCoordinates j opposite).symm (coherentMaskCoordinates j opposite).symm := by
  simp only [regionalState_reduction,regional_reduction_return,coherent_mask_ket_return]
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]

theorem coherent_mask_purity_return (j : Fin 3) (opposite : Bool) (t : ℝ) :
    matrixPurity (regionalState (maskRegion (sixCoherentTerminals j opposite)) t).marginalRight.matrix=
      matrixPurity (regionalState (sixCoherentRegion j opposite) t).marginalRight.matrix := by
  rw [coherent_mask_density_return,matrixPurity_submatrix_equiv]

end SixBirdsQGGR.Q5
