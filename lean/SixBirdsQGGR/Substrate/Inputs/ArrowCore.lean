import SixBirdsQGGR.Substrate.Inputs.RetainedAction

/-! Finite-law KL with the owner's exact support conventions, in extended
natural-log units. No probability floor and no stationary-preparation premise.
This supplies the actual formula for the frozen horizon-one Notch arrow. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.NotchArrow
variable {A : Type*} [Fintype A]

def finitePart (p q : A → ℝ) : ℝ :=
  ∑ x,if p x=0 then 0 else p x*Real.log (p x/q x)

def divergence (p q : A → ℝ) : WithTop ℝ :=
  if ∃ x,0 < p x ∧ q x=0 then ⊤ else (finitePart p q : WithTop ℝ)

theorem support_infinite (p q : A → ℝ) (h : ∃ x,0 < p x ∧ q x=0) : divergence p q=⊤ := by
  simp only [divergence,if_pos h]

theorem finite_return (p q : A → ℝ) (h : ¬ ∃ x,0 < p x ∧ q x=0) :
    divergence p q=(finitePart p q : WithTop ℝ) := by simp only [divergence,if_neg h]

theorem finite_part_nonnegative (p q : A → ℝ)
    (hp : GeoSBT.IsDistribution p) (hq : GeoSBT.IsDistribution q)
    (hs : ¬ ∃ x,0 < p x ∧ q x=0) : 0 ≤ finitePart p q := by
  have hpoint : ∀ x,p x-q x ≤ if p x=0 then 0 else p x*Real.log (p x/q x) := by
    intro x
    by_cases hz : p x=0
    · simp only [hz,if_pos rfl,zero_sub]
      exact neg_nonpos.mpr (hq.1 x)
    · have hpx : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hz)
      have hqx : 0 < q x := lt_of_le_of_ne (hq.1 x) (by
        intro h;exact hs ⟨x,hpx,h.symm⟩)
      have hl := Real.log_le_sub_one_of_pos (div_pos hqx hpx)
      have hm := mul_le_mul_of_nonneg_left hl hpx.le
      have he : p x*(q x/p x-1)=q x-p x := by field_simp [hpx.ne']
      rw [he,Real.log_div hqx.ne' hpx.ne'] at hm
      rw [if_neg hz,Real.log_div hpx.ne' hqx.ne']
      nlinarith
  have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  simpa only [Finset.sum_sub_distrib,hp.2,hq.2,sub_self,finitePart] using h

theorem divergence_nonnegative (p q : A → ℝ)
    (hp : GeoSBT.IsDistribution p) (hq : GeoSBT.IsDistribution q) : 0 ≤ divergence p q := by
  unfold divergence
  split_ifs with h
  · exact le_top
  · exact_mod_cast finite_part_nonnegative p q hp hq h

end SixBirdsQGGR.Substrate.NotchArrow
