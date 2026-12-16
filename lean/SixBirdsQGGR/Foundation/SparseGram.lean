import SixBirdsQGGR.Foundation.BasisEncoding
import SixBirdsQGGR.Foundation.RowSynthesis

/-! Exact fiber sums and sparse-ket Grams. The retained coordinate map may
identify several source labels; no false isometry assumption is imposed on it. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR
variable {U A B : Type*} [Fintype U] [DecidableEq A] [DecidableEq B]

def fiberSum {R : Type*} [AddCommMonoid R] (f : U → A) (w : U → R) (a : A) : R :=
  ∑ u, if f u=a then w u else 0

theorem fiberSum_total {R : Type*} [AddCommMonoid R] [Fintype A] (f : U → A) (w : U → R) :
    ∑ a,fiberSum f w a=∑ u,w u := by
  unfold fiberSum
  rw [Finset.sum_comm]
  simp

theorem fiberSum_zero_of_not_range {R : Type*} [AddCommMonoid R] (f : U → A) (w : U → R)
    (a : A) (ha : a∉Set.range f) : fiberSum f w a=0 := by
  apply Finset.sum_eq_zero
  intro u _
  have hu : f u≠a := fun h => ha ⟨u,h⟩
  simp [hu]

theorem fiberSum_nonneg (f : U → A) (w : U → ℝ) (hw : ∀ u,0≤w u) (a : A) : 0≤fiberSum f w a := by
  apply Finset.sum_nonneg
  intro u _
  split_ifs
  · exact hw u
  · exact le_rfl

theorem fiberSum_pos_of_range (f : U → A) (w : U → ℝ) (hw : ∀ u,0<w u)
    (a : A) (ha : a∈Set.range f) : 0 < fiberSum f w a := by
  obtain ⟨u,rfl⟩ := ha
  have hl : w u≤fiberSum f w (f u) := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun v => if f v=f u then w v else 0)
      (fun v _ => by
        change 0 ≤ (if f v=f u then w v else 0)
        split_ifs
        · exact le_of_lt (hw v)
        · exact le_rfl) (Finset.mem_univ u)
    simpa [fiberSum] using h
  exact (hw u).trans_le hl

variable [DecidableEq U]

theorem sparse_synthesis_apply (f : U → A) (g : U → B) (d : U → ℂ) (a : A) (b : B) :
    (basisEncoding f*Matrix.diagonal d*(basisEncoding g)ᵀ) a b=
      ∑ u,if a=f u ∧ b=g u then d u else 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  by_cases ha : a=f u <;> by_cases hb : b=g u <;>
    simp [Matrix.mul_diagonal,basisEncoding,Matrix.transpose_apply,ha,hb]

theorem sparse_diagonal_gram (f : U → A) (d : U → ℂ) :
    (basisEncoding f*Matrix.diagonal d)*(basisEncoding f*Matrix.diagonal d)ᴴ=
      Matrix.diagonal (fiberSum f (fun u => d u*star (d u))) := by
  have hc (a : A) (u : U) : (basisEncoding f*Matrix.diagonal d) a u=if a=f u then d u else 0 := by
    simp [Matrix.mul_diagonal,basisEncoding,ite_mul]
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,hc]
  by_cases hab : a=b
  · subst b
    simp only [Matrix.diagonal_apply_eq,fiberSum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases ha : a=f u
    · simp [ha]
    · simp [ha,Ne.symm ha]
  · rw [Matrix.diagonal_apply_ne _ hab]
    apply Finset.sum_eq_zero
    intro u _
    by_cases ha : a=f u <;> by_cases hb : b=f u <;> simp_all

theorem sparse_reduction_diagonal [Fintype A] [Fintype B]
    (f : U → A) (g : U → B) (hg : Function.Injective g) (d : U → ℂ) :
    (basisEncoding f*Matrix.diagonal d*(basisEncoding g)ᵀ)*
      (basisEncoding f*Matrix.diagonal d*(basisEncoding g)ᵀ)ᴴ=
        Matrix.diagonal (fiberSum f (fun u => d u*star (d u))) := by
  rw [row_synthesis_gram _ _ (basisEncoding_isometry g hg),sparse_diagonal_gram]

end SixBirdsQGGR
