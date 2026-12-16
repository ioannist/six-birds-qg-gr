import SixBirdsQGGR.Process.Choi

/-! Finite channel contraction used by sequential circuits with memory.
All identities use ordinary, unnormalized matrix coordinates. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

variable {I O R D B : Type*} [Fintype I] [Fintype O] [Fintype R]
  [Fintype D] [Fintype B]

theorem complete_entry [DecidableEq I] (K : R → CMatrix O I)
    (hK : ∑ r, (K r).conjTranspose * K r = 1) (i j : I) :
    (∑ r, ∑ o, K r o i * star (K r o j)) = if i = j then 1 else 0 := by
  have h := congrArg (fun M : CMatrix I I => M j i) hK
  simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,mul_comm,eq_comm] using h

theorem sum_four_swap {A B C D : Type*} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (f : A → B → C → D → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]

/-- Completeness contracts the final channel, retaining the quantum memory
index coherently until its actual discarded output is summed. -/
theorem contract [DecidableEq B] [DecidableEq D]
    (K : R → CMatrix O (B × D))
    (hK : ∑ r, (K r).conjTranspose * K r = 1)
    (u v : D → ℂ) (b c : B) :
    (∑ r, ∑ o, (∑ d, u d * K r o (b,d)) *
      star (∑ e, v e * K r o (c,e))) =
      if b = c then ∑ d, u d * star (v d) else 0 := by
  simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_four_swap]
  have he (d e : D) :
      (∑ r, ∑ o, u d * K r o (b,d) * (star (K r o (c,e)) * star (v e))) =
      u d * star (v e) * (if (b,d) = (c,e) then 1 else 0) := by
    rw [← complete_entry K hK (b,d) (c,e),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  simp_rw [he]
  by_cases h : b = c
  · subst c
    simp
  · simp [h,Prod.ext_iff]

end SixBirdsQGGR.Process.Comb
