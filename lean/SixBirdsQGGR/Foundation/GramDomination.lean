import SixBirdsQGGR.Foundation.PositiveGramFactor
import SixBirdsQGGR.Entropy.Scaling

/-! Singular-safe finite Gram domination. All inequalities below are PSD
differences, never the entrywise order on matrices. No inverse on a zero
spectral mode and no assumed factorization theorem are used. -/
noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR.GramDomination
variable {I J P K : Type*} [Fintype I] [Fintype J] [Fintype P] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq P] [DecidableEq K]

theorem eq_zero_of_negative_gram (T : CMatrix P I)
    (h : (-(Tᴴ*T)).PosSemidef) : T=0 := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self T
  have hn := psd_real_trace_nonneg _ h
  simp only [Matrix.trace_neg,Complex.neg_re] at hn
  have hz : (Matrix.trace (Tᴴ*T)).re=0 :=
    le_antisymm (by linarith) (psd_real_trace_nonneg _ hp)
  exact (GramExtraction.gram_zero_iff T).mp ((psd_real_trace_zero_iff _ hp).mp hz)

theorem kernel (B : CMatrix J I) (G : CMatrix I P)
    (h : (Bᴴ*B-G*Gᴴ).PosSemidef) (Z : CMatrix I K) (hz : B*Z=0) : Gᴴ*Z=0 := by
  apply eq_zero_of_negative_gram
  have hc := h.conjTranspose_mul_mul_same Z
  have he : Zᴴ*(Bᴴ*B-G*Gᴴ)*Z = -((Gᴴ*Z)ᴴ*(Gᴴ*Z)) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [hz,Matrix.mul_zero,Matrix.mul_zero,zero_sub]
  rwa [he] at hc

theorem rightInverse_factor (B : CMatrix J I) (Q : CMatrix I J)
    (hQ : B*Q=1) (G : CMatrix I P) (h : (Bᴴ*B-G*Gᴴ).PosSemidef) :
    G=Bᴴ*(Qᴴ*G) := by
  have hz : B*((1 : CMatrix I I)-Q*B)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hQ,Matrix.one_mul,sub_self]
  have hk := kernel B G h _ hz
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hk
  have ha := congrArg Matrix.conjTranspose hk
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using ha

theorem rightInverse_contraction (B : CMatrix J I) (Q : CMatrix I J)
    (hQ : B*Q=1) (G : CMatrix I P) (h : (Bᴴ*B-G*Gᴴ).PosSemidef) :
    ((1 : CMatrix J J)-(Qᴴ*G)*(Qᴴ*G)ᴴ).PosSemidef := by
  have hc := h.conjTranspose_mul_mul_same Q
  have he : Qᴴ*(Bᴴ*B-G*Gᴴ)*Q = (1 : CMatrix J J)-(Qᴴ*G)*(Qᴴ*G)ᴴ := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hi : Qᴴ*(Bᴴ*B)*Q=1 := by
      calc
        _ = (B*Q)ᴴ*(B*Q) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
        _ = 1 := by rw [hQ]; simp
    rw [hi]
    simp only [Matrix.mul_assoc]
  rwa [he] at hc

theorem encoding_defect_positive (U : CMatrix I J) (hU : IsEncoding U) :
    ((1 : CMatrix I I)-U*Uᴴ).PosSemidef := by
  change Uᴴ*U=1 at hU
  have he : ((1 : CMatrix I I)-U*Uᴴ)ᴴ*((1 : CMatrix I I)-U*Uᴴ)=1-U*Uᴴ := by
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    have hp : U*Uᴴ*(U*Uᴴ)=U*Uᴴ := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U Uᴴ,hU,Matrix.one_mul]
    rw [hp]
    abel
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Finite contraction factorization, including singular and empty support.
The contraction is constructed from the positive spectral support of VV†. -/
theorem exists_contraction (V : CMatrix I J) (G : CMatrix I P)
    (h : (V*Vᴴ-G*Gᴴ).PosSemidef) :
    ∃ D : CMatrix J P, V*D=G ∧ ((1 : CMatrix J J)-D*Dᴴ).PosSemidef := by
  let R := V*Vᴴ
  have hR : R.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  let B := PositiveGramFactor.factor R hR
  let Q := PositiveGramFactor.rightInverse R hR
  have hB : Bᴴ*B=V*Vᴴ := PositiveGramFactor.factor_gram R hR
  have hQ : B*Q=1 := PositiveGramFactor.factor_rightInverse R hR
  have hd : (Bᴴ*B-G*Gᴴ).PosSemidef := by rwa [hB]
  have hsame : (Vᴴ)ᴴ*Vᴴ=Bᴴ*B := by simpa using hB.symm
  let U := Vᴴ*Q
  have hu := GramExtraction.isometry_of_sameGram Vᴴ B Q hsame hQ
  change IsEncoding U ∧ Vᴴ=U*B at hu
  let C := Qᴴ*G
  have hc : ((1 : CMatrix (PositiveGramFactor.Support R hR)
      (PositiveGramFactor.Support R hR))-C*Cᴴ).PosSemidef :=
    rightInverse_contraction B Q hQ G hd
  refine ⟨U*C,?_,?_⟩
  · have hv : V=Bᴴ*Uᴴ := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose hu.2
    rw [hv,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U C,hu.1,Matrix.one_mul]
    exact (rightInverse_factor B Q hQ G hd).symm
  · have he : (1 : CMatrix J J)-(U*C)*(U*C)ᴴ=
        (1-U*Uᴴ)+U*(1-C*Cᴴ)*Uᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
        Matrix.mul_one,Matrix.mul_assoc]
      abel
    rw [he]
    exact (encoding_defect_positive U hu.1).add (hc.mul_mul_conjTranspose_same U)

end SixBirdsQGGR.GramDomination
