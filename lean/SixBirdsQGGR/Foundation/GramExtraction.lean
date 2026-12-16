import SixBirdsQGGR.Entropy.Rectangular

/-! Construct a rectangular isometry from equality of actual Gram matrices.
A full-row model is specified by a right inverse; no physical isometry is input. -/
noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR.GramExtraction
variable {I J P K : Type*} [Fintype I] [Fintype J] [Fintype P] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq P] [DecidableEq K]

theorem gram_zero_iff (T : CMatrix P I) : Tᴴ*T=0 ↔ T=0 := by
  constructor
  · intro h
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [h,Matrix.trace_zero]
  · rintro rfl
    simp

theorem sameGram_kernel (T : CMatrix P I) (M : CMatrix J I)
    (h : Tᴴ*T=Mᴴ*M) (Z : CMatrix I K) : T*Z=0 ↔ M*Z=0 := by
  have he : (T*Z)ᴴ*(T*Z)=(M*Z)ᴴ*(M*Z) := by
    calc
      _ = Zᴴ*(Tᴴ*T)*Z := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = Zᴴ*(Mᴴ*M)*Z := by rw [h]
      _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← gram_zero_iff (T*Z),← gram_zero_iff (M*Z),he]

/-- The physical embedding is explicitly constructed as T R. Its isometry
and its exact reconstruction of T are derived from the two matrix identities. -/
theorem isometry_of_sameGram (T : CMatrix P I) (M : CMatrix J I) (R : CMatrix I J)
    (h : Tᴴ*T=Mᴴ*M) (hR : M*R=1) :
    IsEncoding (T*R) ∧ T=(T*R)*M := by
  have hi : IsEncoding (T*R) := by
    change (T*R)ᴴ*(T*R)=1
    calc
      _ = Rᴴ*(Tᴴ*T)*R := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = Rᴴ*(Mᴴ*M)*R := by rw [h]
      _ = (M*R)ᴴ*(M*R) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hR]; simp
  have hm : M*((1 : CMatrix I I)-R*M)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hR,Matrix.one_mul,sub_self]
  have ht := (sameGram_kernel T M h ((1 : CMatrix I I)-R*M)).mpr hm
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at ht
  exact ⟨hi,ht⟩

theorem exists_isometry_of_sameGram (T : CMatrix P I) (M : CMatrix J I) (R : CMatrix I J)
    (h : Tᴴ*T=Mᴴ*M) (hR : M*R=1) :
    ∃ U : CMatrix P J, IsEncoding U ∧ T=U*M ∧ Fintype.card J ≤ Fintype.card P := by
  have hU := isometry_of_sameGram T M R h hR
  exact ⟨T*R,hU.1,hU.2,encoding_card_le (T*R) hU.1⟩

end SixBirdsQGGR.GramExtraction
