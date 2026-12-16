import SixBirdsQGGR.Foundation.SparseGram

/-! The diagonal of an actual sparse pure reduction is a fiber probability
sum whenever the joint pair of physical projections is injective. Neither
single projection is required to be injective. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR
variable {U A B : Type*} [Fintype U] [Fintype A] [Fintype B]
  [DecidableEq U] [DecidableEq A] [DecidableEq B]

theorem sparse_entry_squared (f : U → A) (g : U → B)
    (hj : Function.Injective (fun u => (f u,g u))) (d : U → ℂ) (a : A) (b : B) :
    (∑ u,if a=f u ∧ b=g u then d u else 0)*star (∑ u,if a=f u ∧ b=g u then d u else 0)=
      ∑ u,if a=f u ∧ b=g u then d u*star (d u) else 0 := by
  rw [star_sum,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : a=f u ∧ b=g u
  · simp only [if_pos hu]
    rw [Finset.sum_eq_single u]
    · simp [hu]
    · intro v _ hv
      have hc : ¬(a=f v ∧ b=g v) := by
        intro hh
        exact hv (hj (Prod.ext (hh.1.symm.trans hu.1) (hh.2.symm.trans hu.2)))
      simp only [if_neg hc,star_zero,mul_zero]
    · simp
  · simp [hu]

theorem sparse_reduction_diagonal_entry (f : U → A) (g : U → B)
    (hj : Function.Injective (fun u => (f u,g u))) (d : U → ℂ) (a : A) :
    ((basisEncoding f*Matrix.diagonal d*(basisEncoding g)ᵀ)*
      (basisEncoding f*Matrix.diagonal d*(basisEncoding g)ᵀ)ᴴ) a a=
        fiberSum f (fun u => d u*star (d u)) a := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,sparse_synthesis_apply,starRingEnd_apply]
  simp_rw [sparse_entry_squared f g hj d a]
  rw [Finset.sum_comm]
  unfold fiberSum
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : f u=a
  · simp [hu]
  · simp [hu,Ne.symm hu]

theorem fiberSum_single_le (f : U → A) (w : U → ℝ) (hw : ∀ u,0 ≤ w u) (u : U) :
    w u ≤ fiberSum f w (f u) := by
  have hl := Finset.single_le_sum (s := Finset.univ)
    (f := fun v => if f v=f u then w v else 0)
    (fun v _ => by
      change 0 ≤ (if f v=f u then w v else 0)
      split_ifs
      · exact hw v
      · exact le_rfl) (Finset.mem_univ u)
  simpa [fiberSum] using hl

end SixBirdsQGGR
