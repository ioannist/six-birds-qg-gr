import SixBirdsQGGR.Adequacy.XiImports
import SixBirdsQGGR.Foundation.Traceless

noncomputable section
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Adequacy
open SixBirdsNeedles.XiCore

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

theorem native_adjoint (labels : ι → X) : (native labels).adjoint = native labels :=
  (HS.pinchTraceless_isSymmetricProjection labels).isSymmetric.clm_adjoint_eq

/-- The row space is exactly the traceless block-diagonal Hermitian observables.
The trace-zero condition is carried by v's type, rather than added as an assumption. -/
theorem native_row_range_iff (labels : ι → X) (v : HS.TracelessSpace ι) :
    v ∈ (native labels).adjoint.range ↔
      ∀ i j, labels i ≠ labels j → HS.toMatrix v.val i j = 0 := by
  rw [native_adjoint]
  constructor
  · rintro ⟨w, rfl⟩
    apply (HS.mem_range_pinch_iff labels _).mp
    exact ⟨w.val, rfl⟩
  · intro h
    refine ⟨v, ?_⟩
    apply Subtype.ext
    apply HS.toMatrix_injective
    ext i j
    change (if labels i = labels j then HS.toMatrix v.val i j else 0) = HS.toMatrix v.val i j
    split_ifs with hij
    · rfl
    · exact (h i j hij).symm

/-- A fully hidden scalar probe has precisely its squared HS norm as residual currency. -/
theorem scalar_residual_of_native_zero (labels : ι → X) (h : HS.TracelessSpace ι)
    (hhidden : native labels h = 0) :
    residual labels (innerSL ℝ h) 1 = inner ℝ h h := by
  have hz : innerSL ℝ h ∘L (native labels).adjoint = 0 := by
    ext x
    change inner ℝ h ((native labels).adjoint x) = 0
    rw [native_adjoint, ← (native labels).adjoint_inner_left, native_adjoint, hhidden,
      inner_zero_left]
  have hdec : decoder (innerSL ℝ h) (native labels) = 0 := by
    rw [decoder, ← ContinuousLinearMap.comp_assoc, hz, ContinuousLinearMap.zero_comp]
  simp only [residual, xi, hdec, ContinuousLinearMap.zero_comp, sub_zero,
    gram, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_innerSL_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply]

namespace FamilyAProbe

/-- X_g tensor I_ab, with logical order 4*g+2*a+b. -/
def matrix : CMatrix (Fin 8) (Fin 8) := fun i j =>
  if i.val / 4 ≠ j.val / 4 ∧ i.val % 4 = j.val % 4 then 1 else 0

theorem matrix_hermitian : matrix.conjTranspose = matrix := by
  ext i j
  change star (if j.val / 4 ≠ i.val / 4 ∧ j.val % 4 = i.val % 4 then (1 : ℂ) else 0) =
    if i.val / 4 ≠ j.val / 4 ∧ i.val % 4 = j.val % 4 then 1 else 0
  by_cases h : i.val / 4 ≠ j.val / 4 ∧ i.val % 4 = j.val % 4
  · have hs : j.val / 4 ≠ i.val / 4 ∧ j.val % 4 = i.val % 4 := ⟨Ne.symm h.1, h.2.symm⟩
    rw [if_pos h, if_pos hs, star_one]
  · have hs : ¬(j.val / 4 ≠ i.val / 4 ∧ j.val % 4 = i.val % 4) := by
      intro hs
      exact h ⟨Ne.symm hs.1, hs.2.symm⟩
    rw [if_neg h, if_neg hs, star_zero]

def observable : HS.HermitianSpace (Fin 8) :=
  HS.hermitianEquiv (Fin 8) ⟨matrix, matrix_hermitian⟩

theorem observable_traceless : HS.realTrace (Fin 8) observable = 0 := by
  change (Matrix.trace matrix).re = 0
  simp [Matrix.trace, matrix]

def perturbation : HS.TracelessSpace (Fin 8) := ⟨observable, observable_traceless⟩

def sector (i : Fin 8) : Fin 2 := ⟨i.val / 4, by omega⟩

theorem hidden : native sector perturbation = 0 := by
  apply Subtype.ext
  apply HS.toMatrix_injective
  ext i j
  change (if sector i = sector j then matrix i j else 0) = 0
  by_cases h : sector i = sector j
  · have hv : i.val / 4 = j.val / 4 := congrArg Fin.val h
    rw [if_pos h]
    simp [matrix, hv]
  · rw [if_neg h]

theorem norm_squared : inner ℝ perturbation perturbation = 8 := by
  change inner ℝ observable observable = 8
  rw [HS.inner_eq_sum]
  norm_num [HS.toMatrix, observable, HS.hermitianEquiv, matrix, Fin.sum_univ_succ]

/-- The ordinary-trace/HS normalization gives Xi=8, with no normalized trace factor. -/
theorem xi_eight : residual sector (innerSL ℝ perturbation) 1 = 8 := by
  rw [scalar_residual_of_native_zero sector perturbation hidden, norm_squared]

end FamilyAProbe
end SixBirdsQGGR.Adequacy
