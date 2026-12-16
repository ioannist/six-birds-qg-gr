import SixBirdsQGGR.Foundation.PositiveGramFactor

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder
namespace SixBirdsQGGR.InstrumentEnvironment
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def stack (G : A → CMatrix I I) : CMatrix (A × I) I := fun p i => G p.1 p.2 i

theorem stack_gram (G : A → CMatrix I I) :
 (stack G)ᴴ * stack G = ∑ a, (G a)ᴴ * G a := by
 ext i j
 simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stack, Fintype.sum_prod_type,
   Matrix.sum_apply, Finset.sum_apply]

variable (J : A → CMatrix I I) (hJ : ∀ a, (J a).PosSemidef)
def total : CMatrix I I := ∑ a, J a

include hJ in
theorem total_positive : (total J).PosSemidef :=
 Matrix.posSemidef_sum _ (fun a _ => hJ a)

def branchRoot (a : A) : CMatrix I I := CFC.sqrt (J a)
def totalRoot : CMatrix I I := CFC.sqrt (total J)

theorem root_gram (M : CMatrix I I) (hM : M.PosSemidef) :
 (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
 rw [(Matrix.PosSemidef.posSemidef_sqrt (A:=M)).isHermitian.eq]
 exact hM.sqrt_mul_self

include hJ in
theorem branchRoot_gram (a : A) : (branchRoot J a)ᴴ * branchRoot J a = J a :=
 root_gram _ (hJ a)

include hJ in
theorem totalRoot_gram : (totalRoot J)ᴴ * totalRoot J = total J :=
 root_gram _ (total_positive J hJ)

include hJ in
theorem stacked_gram : (stack (branchRoot J))ᴴ * stack (branchRoot J) = total J := by
 rw [stack_gram]
 exact Finset.sum_congr rfl (fun a _ => branchRoot_gram J hJ a)

abbrev Support := PositiveGramFactor.Support (total J) (total_positive J hJ)
def reducedFactor : CMatrix (Support J hJ) I :=
 PositiveGramFactor.factor (total J) (total_positive J hJ)
def reducedInverse : CMatrix I (Support J hJ) :=
 PositiveGramFactor.rightInverse (total J) (total_positive J hJ)
def embedding : CMatrix I (Support J hJ) := totalRoot J * reducedInverse J hJ

theorem factor_gram : (reducedFactor J hJ)ᴴ * reducedFactor J hJ = total J :=
 PositiveGramFactor.factor_gram _ _
theorem factor_inverse : reducedFactor J hJ * reducedInverse J hJ = 1 :=
 PositiveGramFactor.factor_rightInverse _ _

theorem embedding_isometry : (embedding J hJ)ᴴ * embedding J hJ = 1 :=
 (GramExtraction.isometry_of_sameGram (totalRoot J) (reducedFactor J hJ)
 (reducedInverse J hJ) ((totalRoot_gram J hJ).trans (factor_gram J hJ).symm)
 (factor_inverse J hJ)).1

theorem totalRoot_factor : totalRoot J = embedding J hJ * reducedFactor J hJ :=
 (GramExtraction.isometry_of_sameGram (totalRoot J) (reducedFactor J hJ)
 (reducedInverse J hJ) ((totalRoot_gram J hJ).trans (factor_gram J hJ).symm)
 (factor_inverse J hJ)).2

theorem stack_factor : stack (branchRoot J) =
 (stack (branchRoot J) * reducedInverse J hJ) * reducedFactor J hJ :=
 (GramExtraction.isometry_of_sameGram (stack (branchRoot J)) (reducedFactor J hJ)
 (reducedInverse J hJ) ((stacked_gram J hJ).trans (factor_gram J hJ).symm)
 (factor_inverse J hJ)).2

theorem branch_factor (a : A) : branchRoot J a =
 (branchRoot J a * reducedInverse J hJ) * reducedFactor J hJ := by
 ext i j
 exact congrArg (fun M : CMatrix (A×I) I => M (a,i) j) (stack_factor J hJ)

def reducedEffect (a : A) : CMatrix (Support J hJ) (Support J hJ) :=
 (reducedInverse J hJ)ᴴ * J a * reducedInverse J hJ

theorem reducedEffect_positive (a : A) : (reducedEffect J hJ a).PosSemidef :=
 (hJ a).conjTranspose_mul_mul_same _

theorem reducedEffect_sum : ∑ a, reducedEffect J hJ a = 1 := by
 simp only [reducedEffect, ← Matrix.mul_sum, ← Matrix.sum_mul]
 change (reducedInverse J hJ)ᴴ * total J * reducedInverse J hJ = 1
 calc
  _ = (reducedInverse J hJ)ᴴ * ((reducedFactor J hJ)ᴴ * reducedFactor J hJ) * reducedInverse J hJ := by
      rw [factor_gram]
  _ = (reducedFactor J hJ * reducedInverse J hJ)ᴴ *
    (reducedFactor J hJ * reducedInverse J hJ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  _ = 1 := by rw [factor_inverse]; simp

theorem reducedEffect_return (a : A) :
 (reducedFactor J hJ)ᴴ * reducedEffect J hJ a * reducedFactor J hJ = J a := by
 calc
  _ = (reducedFactor J hJ)ᴴ *
   ((reducedInverse J hJ)ᴴ * ((branchRoot J a)ᴴ * branchRoot J a) * reducedInverse J hJ) *
    reducedFactor J hJ := by rw [branchRoot_gram J hJ a]; rfl
  _ = ((branchRoot J a * reducedInverse J hJ) * reducedFactor J hJ)ᴴ *
      ((branchRoot J a * reducedInverse J hJ) * reducedFactor J hJ) := by
       simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  _ = J a := by rw [← branch_factor J hJ a, branchRoot_gram J hJ a]

def coreEffect (a : A) : CMatrix I I :=
 embedding J hJ * reducedEffect J hJ a * (embedding J hJ)ᴴ

def complement : CMatrix I I := 1 - embedding J hJ * (embedding J hJ)ᴴ

theorem complement_adjoint : (complement J hJ)ᴴ = complement J hJ := by
 simp [complement, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

theorem complement_embedding : complement J hJ * embedding J hJ = 0 := by
 rw [complement, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
   embedding_isometry, Matrix.mul_one, sub_self]

theorem complement_sq : complement J hJ * complement J hJ = complement J hJ := by
 conv_lhs => rhs; unfold complement
 rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, complement_embedding,
  Matrix.zero_mul, sub_zero]

theorem complement_positive : (complement J hJ).PosSemidef := by
 have h := Matrix.posSemidef_conjTranspose_mul_self (complement J hJ)
 rwa [complement_adjoint, complement_sq] at h

theorem coreEffect_positive (a : A) : (coreEffect J hJ a).PosSemidef :=
 (reducedEffect_positive J hJ a).mul_mul_conjTranspose_same _

theorem coreEffect_sum : ∑ a, coreEffect J hJ a =
 embedding J hJ * (embedding J hJ)ᴴ := by
 simp only [coreEffect, ← Matrix.sum_mul, ← Matrix.mul_sum]
 rw [reducedEffect_sum, Matrix.mul_one]

theorem coreEffect_return (a : A) :
 (totalRoot J)ᴴ * coreEffect J hJ a * totalRoot J = J a := by
 rw [totalRoot_factor J hJ]
 simp only [coreEffect, Matrix.conjTranspose_mul]
 calc
  _ = (reducedFactor J hJ)ᴴ * ((embedding J hJ)ᴴ * embedding J hJ) *
     reducedEffect J hJ a * ((embedding J hJ)ᴴ * embedding J hJ) * reducedFactor J hJ := by
       simp only [Matrix.mul_assoc]
  _ = J a := by simpa only [embedding_isometry, Matrix.mul_one, Matrix.one_mul] using reducedEffect_return J hJ a

theorem complement_root : complement J hJ * totalRoot J = 0 := by
 rw [totalRoot_factor J hJ, ← Matrix.mul_assoc, complement_embedding, Matrix.zero_mul]

def effect (fallback a : A) : CMatrix I I :=
 coreEffect J hJ a + if a = fallback then complement J hJ else 0

theorem effect_positive (fallback a : A) : (effect J hJ fallback a).PosSemidef := by
 apply (coreEffect_positive J hJ a).add
 split_ifs
 · exact complement_positive J hJ
 · exact Matrix.PosSemidef.zero

theorem effect_complete (fallback : A) : ∑ a, effect J hJ fallback a = 1 := by
 simp only [effect, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
 rw [coreEffect_sum, complement, add_sub_cancel]

theorem effect_return (fallback a : A) :
 (totalRoot J)ᴴ * effect J hJ fallback a * totalRoot J = J a := by
 unfold effect
 rw [Matrix.mul_add, Matrix.add_mul, coreEffect_return]
 have hc : (totalRoot J)ᴴ * complement J hJ * totalRoot J = 0 := by
   rw [Matrix.mul_assoc, complement_root, Matrix.mul_zero]
 split_ifs
 · rw [hc, add_zero]
 · simp

include hJ in
theorem positive_sqrt_instrument_domination (fallback : A) :
 ∃ Q : A → CMatrix I I, (∀ a, (Q a).PosSemidef) ∧ (∑ a, Q a = 1) ∧
   ∀ a, J a = CFC.sqrt (∑ b, J b) * Q a * (CFC.sqrt (∑ b, J b))ᴴ := by
 refine ⟨effect J hJ fallback, effect_positive J hJ fallback,
   effect_complete J hJ fallback, ?_⟩
 intro a
 have h := (effect_return J hJ fallback a).symm
 have hs : (totalRoot J)ᴴ = totalRoot J :=
   (Matrix.PosSemidef.posSemidef_sqrt (A:=total J)).isHermitian.eq
 rw [hs] at h
 change J a = totalRoot J * effect J hJ fallback a * (totalRoot J)ᴴ
 rw [hs]
 exact h

end SixBirdsQGGR.InstrumentEnvironment
