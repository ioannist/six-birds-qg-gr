import SixBirdsQGGR.Foundation.GramExtraction

/-! Reduced positive-spectral-support factors of actual PSD matrices. The
factor has an explicit right inverse; zero eigenmodes are excluded. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.PositiveGramFactor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (H : CMatrix I I) (hH : H.PosSemidef)

abbrev Support := {i : I // 0 < hH.isHermitian.eigenvalues i}

/-- Eigenvector columns, restricted to the strictly positive spectrum. -/
def columns : CMatrix I (Support H hH) :=
  fun i e => hH.isHermitian.eigenvectorUnitary i e.1

def factor : CMatrix (Support H hH) I :=
  Matrix.diagonal (fun e => (Real.sqrt (hH.isHermitian.eigenvalues e.1) : ℂ)) *
    (columns H hH)ᴴ

def rightInverse : CMatrix I (Support H hH) := columns H hH *
  Matrix.diagonal (fun e => ((Real.sqrt (hH.isHermitian.eigenvalues e.1) : ℂ)⁻¹))

theorem columns_isometry : IsEncoding (columns H hH) := by
  ext e f
  have hu := congrArg (fun M : CMatrix I I => M e.1 f.1)
    (Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary)
  simpa [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    Subtype.ext_iff] using hu

theorem factor_rightInverse : factor H hH * rightInverse H hH=1 := by
  have hu := columns_isometry H hH
  change (columns H hH)ᴴ*columns H hH=1 at hu
  unfold factor rightInverse
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (columns H hH)ᴴ,hu,Matrix.one_mul,
    Matrix.diagonal_mul_diagonal]
  have hd : (fun e : Support H hH => (Real.sqrt (hH.isHermitian.eigenvalues e.1) : ℂ)*
      (Real.sqrt (hH.isHermitian.eigenvalues e.1) : ℂ)⁻¹)=fun _ => 1 := by
    funext e
    apply mul_inv_cancel₀
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 e.2))
  rw [hd,Matrix.diagonal_one]

theorem factor_gram : (factor H hH)ᴴ*factor H hH=H := by
  have hs : H=(hH.isHermitian.eigenvectorUnitary : CMatrix I I)*
      Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ))*
        (hH.isHermitian.eigenvectorUnitary : CMatrix I I)ᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
      hH.isHermitian.spectral_theorem
  conv_rhs => rw [hs]
  ext i j
  simp only [factor,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.diagonal_apply,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq',
    Finset.sum_ite_eq,Finset.mem_univ,if_true,star_mul',star_star,columns]
  apply (Finset.sum_congr_set {x : I | 0 < hH.isHermitian.eigenvalues x}
    (fun x => (hH.isHermitian.eigenvectorUnitary : CMatrix I I) i x *
      (hH.isHermitian.eigenvalues x : ℂ) *
        star ((hH.isHermitian.eigenvectorUnitary : CMatrix I I) j x)) _ _ _).symm
  · intro x hx
    have hsq : (Real.sqrt (hH.isHermitian.eigenvalues x) : ℂ)*
        (Real.sqrt (hH.isHermitian.eigenvalues x) : ℂ)=
          (hH.isHermitian.eigenvalues x : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hH.eigenvalues_nonneg x)
    simp only [Complex.star_def,Complex.conj_ofReal]
    rw [← hsq]
    ring
  · intro x hx
    have hz : hH.isHermitian.eigenvalues x=0 := le_antisymm (not_lt.mp hx)
      (hH.eigenvalues_nonneg x)
    simp [hz]

/-- The reduced row carrier has exactly the rank of the original PSD matrix. -/
theorem support_card_eq_rank : Fintype.card (Support H hH)=H.rank := by
  rw [hH.isHermitian.rank_eq_card_non_zero_eigs]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro i
  exact ⟨ne_of_gt,fun h => lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm h)⟩

end SixBirdsQGGR.PositiveGramFactor
