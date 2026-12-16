import SixBirdsQGGR.Foundation.Frobenius

/-! Full Gram and squared Frobenius defect of a flat-bond complementary
wedge. Normalization returns the defect to actual ordinary-trace purity. -/
noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

theorem scaled_transpose_gram (c : ℝ) (Z : CMatrix A B) :
    (c • Zᵀ)ᴴ*(c • Zᵀ)=c^2 • (Z*Zᴴ)ᵀ := by
  simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.transpose_mul,Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose,pow_two]

theorem flat_wedge_frobenius_defect (ρ : Density A) (Z : CMatrix A B)
    (he : ρ.matrix=Z*Zᴴ) (c : ℝ) (hc : c^2=(Fintype.card A : ℝ)) :
    frobeniusSq ((c • Zᵀ)ᴴ*(c • Zᵀ)-1)=
      (Fintype.card A : ℝ)^2*matrixPurity ρ.matrix-(Fintype.card A : ℝ) := by
  rw [scaled_transpose_gram,← he,hc]
  have ht : (Fintype.card A : ℝ) • ρ.matrixᵀ-1=((Fintype.card A : ℝ) • ρ.matrix-1)ᵀ := by
    simp [Matrix.transpose_sub,Matrix.transpose_smul]
  rw [ht,frobeniusSq_transpose,density_scaled_defect]
  ring

theorem gram_defect_zero_iff (W : CMatrix B A) : frobeniusSq (Wᴴ*W-1)=0 ↔ IsEncoding W := by
  rw [frobeniusSq_eq_zero_iff,sub_eq_zero]
  rfl

theorem gram_defect_pos_iff (W : CMatrix B A) : 0 < frobeniusSq (Wᴴ*W-1) ↔ ¬IsEncoding W := by
  rw [frobeniusSq_pos_iff,sub_ne_zero]
  rfl

end SixBirdsQGGR
