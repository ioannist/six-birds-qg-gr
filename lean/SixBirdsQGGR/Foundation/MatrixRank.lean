import SixBirdsQGGR.Foundation.States
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank and actual kernel dimension on full complex matrix carriers.
The support of a positive diagonal is counted only after an actual matrix
identity; an isometric sandwich preserves rank while retaining ambient zeros. -/
noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR
variable {A B U : Type*} [Fintype A] [Fintype B] [Fintype U]
  [DecidableEq A] [DecidableEq B]

theorem matrix_rank_pure_complement (Z : CMatrix A B) :
    (Z*Zᴴ).rank=(Zᵀ*(Zᵀ)ᴴ).rank := by
  rw [Matrix.rank_self_mul_conjTranspose,Matrix.rank_self_mul_conjTranspose,Matrix.rank_transpose]

theorem matrix_rank_isometric_sandwich (E : CMatrix A B) (hE : Eᴴ*E=1) (M : CMatrix B B) :
    (E*M*Eᴴ).rank=M.rank := by
  have hr : Eᴴ*(E*M*Eᴴ)*E=M := by
    simp only [← Matrix.mul_assoc,hE,Matrix.one_mul]
    simp only [Matrix.mul_assoc,hE,Matrix.mul_one]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc
      M.rank=(Eᴴ*(E*M*Eᴴ)*E).rank := congrArg Matrix.rank hr.symm
      _ ≤ (E*M*Eᴴ).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem matrix_rank_positive_diagonal (q : A → ℝ) (hp : ∀ a,0<q a) :
    (Matrix.diagonal (fun a => (q a:ℂ))).rank=Fintype.card A := by
  classical
  rw [Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv
    (fun a => Complex.ofReal_ne_zero.mpr (ne_of_gt (hp a))))

theorem matrix_rank_positive_diagonal_range (f : U → A) (q : A → ℝ)
    (hp : ∀ a,a∈Set.range f → 0<q a)
    (hz : ∀ a,a∉Set.range f → q a=0) :
    (Matrix.diagonal (fun a => (q a:ℂ))).rank=Fintype.card (Set.range f) := by
  classical
  rw [Matrix.rank_diagonal]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  constructor
  · intro hn
    by_contra ha
    exact hn (by rw [hz a ha]; rfl)
  · intro ha
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hp a ha))

def matrixNullity (M : CMatrix A A) : ℕ := Module.finrank ℂ (LinearMap.ker M.mulVecLin)

theorem matrix_rank_add_nullity (M : CMatrix A A) :
    M.rank+matrixNullity M=Fintype.card A := by
  simpa only [Matrix.rank,matrixNullity,Module.finrank_pi,Module.finrank_self,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
      LinearMap.finrank_range_add_finrank_ker M.mulVecLin

theorem matrix_nullity_eq_sub_rank (M : CMatrix A A) :
    matrixNullity M=Fintype.card A-M.rank := by
  have h := matrix_rank_add_nullity M
  omega

end SixBirdsQGGR
