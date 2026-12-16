import SixBirdsQGGR.Foundation.Quantum

/-! Exact range and overlap steps for a crossed temporal probe. -/

namespace SixBirdsQGGR.Mediation.TemporalPartialTransfer

open scoped Matrix ComplexOrder

variable {M B : Type*} [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]

theorem equal_trace_projection_of_orthogonal_complement (P Q : CMatrix M M)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (htrace : Matrix.trace P = Matrix.trace Q) (hcross : P * (1 - Q) = 0) :
    P = Q := by
  have hPQ : P * Q = P := by
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa only [Matrix.mul_sub, Matrix.mul_one] using hcross
  have hQP : Q * P = P := by
    simpa only [Matrix.conjTranspose_mul, hP, hQ] using
      congrArg Matrix.conjTranspose hPQ
  have hgram : (Q - P)ᴴ * (Q - P) = Q - P := by
    simp only [Matrix.conjTranspose_sub, hP, hQ, Matrix.sub_mul, Matrix.mul_sub,
      hPP, hQQ, hPQ, hQP, sub_self, sub_zero]
  have hz : Matrix.trace ((Q - P)ᴴ * (Q - P)) = 0 := by
    rw [hgram, Matrix.trace_sub, htrace, sub_self]
  exact (sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)).symm

theorem single_cross_aligns_partitions (P₀ P₁ Q₀ Q₁ : CMatrix M M)
    (hP : P₀ᴴ = P₀) (hQ : Q₀ᴴ = Q₀) (hPP : P₀ * P₀ = P₀)
    (hQQ : Q₀ * Q₀ = Q₀) (htrace : Matrix.trace P₀ = Matrix.trace Q₀)
    (hPpart : P₁ = 1 - P₀) (hQpart : Q₁ = 1 - Q₀) (hcross : P₀ * Q₁ = 0) :
    P₀ = Q₀ ∧ P₁ = Q₁ := by
  have h : P₀ = Q₀ := equal_trace_projection_of_orthogonal_complement
    P₀ Q₀ hP hQ hPP hQQ htrace (by simpa only [hQpart] using hcross)
  exact ⟨h, by rw [hPpart, hQpart, h]⟩

omit [DecidableEq M] in
theorem common_range_overlap_factors (J K : CMatrix M B) (α β : ℂ)
    (hK : Kᴴ * K = 1) (hrange : J * Jᴴ = K * Kᴴ) (hα : α ≠ 0)
    (hoverlap : α • (Jᴴ * K) = β • (1 : CMatrix B B)) :
    K = (β / α) • J := by
  have hJK : J * (Jᴴ * K) = K := by
    rw [← Matrix.mul_assoc, hrange, Matrix.mul_assoc, hK, Matrix.mul_one]
  have hs : α • K = β • J := calc
    α • K = J * (α • (Jᴴ * K)) := by rw [Matrix.mul_smul, hJK]
    _ = β • J := by rw [hoverlap, Matrix.mul_smul, Matrix.mul_one]
  calc
    K = α⁻¹ • (α • K) := by rw [← mul_smul, inv_mul_cancel₀ hα, one_smul]
    _ = (β / α) • J := by rw [hs, ← mul_smul, div_eq_mul_inv, mul_comm]

theorem two_ray_det (R : CMatrix (Fin 2) (Fin 2)) (a b : ℂ) :
    Matrix.det (R * Matrix.diagonal ![a, b] * Rᴴ) =
      Matrix.det R * Matrix.det Rᴴ * (a * b) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
  simp
  ring

end SixBirdsQGGR.Mediation.TemporalPartialTransfer

#print axioms SixBirdsQGGR.Mediation.TemporalPartialTransfer.equal_trace_projection_of_orthogonal_complement
#print axioms SixBirdsQGGR.Mediation.TemporalPartialTransfer.single_cross_aligns_partitions
#print axioms SixBirdsQGGR.Mediation.TemporalPartialTransfer.common_range_overlap_factors
#print axioms SixBirdsQGGR.Mediation.TemporalPartialTransfer.two_ray_det
