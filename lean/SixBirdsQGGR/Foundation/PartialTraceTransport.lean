import SixBirdsQGGR.Foundation.PartialTrace

/-! Actual mixed-state partial trace through two rectangular local maps.
Only the traced-side map must be isometric for the algebraic identity. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR
variable {L R P Q : Type*} [Fintype L] [Fintype R] [Fintype P] [Fintype Q]
  [DecidableEq L] [DecidableEq R] [DecidableEq P] [DecidableEq Q]

set_option maxHeartbeats 1000000 in
/-- Arbitrary complex mixed matrices, with every unused ambient coordinate
retained. The first factor is retained and the second is traced. -/
theorem partialTraceRight_local_isometry (U : CMatrix P L) (V : CMatrix Q R)
    (hV : IsEncoding V) (M : CMatrix (L × R) (L × R)) :
    partialTraceRight ((U ⊗ₖ V)*M*(U ⊗ₖ V)ᴴ)=U*partialTraceRight M*Uᴴ := by
  have hc (r r' : R) : (∑ q : Q, V q r*star (V q r'))=if r=r' then 1 else 0 := by
    have h := congrArg (fun N : CMatrix R R => N r' r) hV
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,mul_comm,eq_comm] using h
  ext p p'
  simp only [partialTraceRight,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,star_mul,Finset.sum_mul,Finset.mul_sum]
  calc
    (∑ q : Q, ∑ l' : L, ∑ r' : R, ∑ l : L, ∑ r : R,
        ((U p l*V q r)*M (l,r) (l',r'))*(star (V q r')*star (U p' l'))) =
      ∑ l' : L, ∑ r' : R, ∑ l : L, ∑ r : R, ∑ q : Q,
        ((U p l*V q r)*M (l,r) (l',r'))*(star (V q r')*star (U p' l')) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l' _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r' _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
    _ = ∑ l' : L, ∑ r' : R, ∑ l : L, ∑ r : R,
        (U p l*M (l,r) (l',r')*star (U p' l'))*(if r=r' then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l' _
      apply Finset.sum_congr rfl
      intro r' _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r _
      rw [← hc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ l' : L, ∑ r : R, ∑ l : L, U p l*M (l,r) (l',r)*star (U p' l') := by
      simp [mul_ite]
    _ = ∑ l' : L, ∑ l : L, ∑ r : R, U p l*M (l,r) (l',r)*star (U p' l') := by
      apply Finset.sum_congr rfl
      intro l' _
      exact Finset.sum_comm

/-- The actual product embedding is an isometry, without ambient surjectivity. -/
theorem local_product_isometry (U : CMatrix P L) (V : CMatrix Q R)
    (hU : IsEncoding U) (hV : IsEncoding V) : IsEncoding (U ⊗ₖ V) := by
  change (U ⊗ₖ V)ᴴ*(U ⊗ₖ V)=1
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hU,hV,Matrix.one_kronecker_one]

end SixBirdsQGGR
