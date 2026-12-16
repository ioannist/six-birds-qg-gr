import SixBirdsQGGR.Codes.OAQECAlgebra

/-! Strong physical recovery of both supplied logical wedge algebras for the
actual general sector encoder. These are intertwining equations on all columns. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

theorem left_action_entry (O : ∀ a, CMatrix (A a) (A a))
    (V : CMatrix (Left A E × Right B F) (Logical A B))
    (a : S) (i : A a) (e : E a) (r : Right B F) (q : Logical A B) :
    ((NormalForm.leftHom A E O ⊗ₖ (1 : CMatrix (Right B F) (Right B F)))*V)
        (⟨a,(i,e)⟩,r) q=
      ∑ k : A a, O a i k*V (⟨a,(k,e)⟩,r) q := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Fintype.sum_sigma,Fintype.sum_eq_single a]
  · simp [Fintype.sum_prod_type,NormalForm.leftHom_entry,ite_mul]
  · intro b hb
    simp [NormalForm.leftHom_apply,Matrix.blockDiagonal'_apply_ne _ _ _ hb.symm]

theorem right_action_entry (O : ∀ a, CMatrix (B a) (B a))
    (V : CMatrix (Left A E × Right B F) (Logical A B))
    (b : S) (j : B b) (f : F b) (l : Left A E) (q : Logical A B) :
    (((1 : CMatrix (Left A E) (Left A E)) ⊗ₖ NormalForm.leftHom B F O)*V)
        (l,⟨b,(j,f)⟩) q=
      ∑ k : B b, O b j k*V (l,⟨b,(k,f)⟩) q := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Fintype.sum_sigma,Fintype.sum_eq_single b]
  · simp [Fintype.sum_prod_type,NormalForm.leftHom_entry,ite_mul]
  · intro a ha
    simp [NormalForm.leftHom_apply,Matrix.blockDiagonal'_apply_ne _ _ _ ha.symm]

/-- Arbitrary left logical operators have actual physical left-side strong
recovery, with no diagonal-state or edge-Schmidt-basis restriction. -/
theorem left_strong_recovery (χ : ∀ a, E a × F a → ℂ)
    (O : ∀ a, CMatrix (A a) (A a)) :
    (NormalForm.leftHom A E O ⊗ₖ (1 : CMatrix (Right B F) (Right B F)))*encoding χ=
      encoding χ*NormalForm.leftHom A B O := by
  ext ⟨⟨a,i,e⟩,⟨b,j,f⟩⟩ q
  rw [left_action_entry]
  by_cases hab : a=b
  · subst b
    rw [Matrix.mul_apply]
    simp_rw [encoding_same]
    rcases q with ⟨b,k,l⟩
    by_cases hb : a=b
    · subst b
      by_cases hj : j=l <;>
        simp [NormalForm.leftHom_entry,Sigma.mk.inj_iff,Prod.mk.injEq,
          ite_and,mul_ite,ite_mul,eq_comm,hj,mul_comm]
    · simp [Sigma.mk.inj_iff,hb,Ne.symm hb,mul_ite,ite_mul,
        NormalForm.leftHom_apply,Matrix.blockDiagonal'_apply_ne _ _ _ hb]
  · rw [Matrix.mul_apply]
    simp [encoding_cross χ a b hab]

/-- The full right logical wedge has actual physical right-side strong recovery. -/
theorem right_strong_recovery (χ : ∀ a, E a × F a → ℂ)
    (O : ∀ a, CMatrix (B a) (B a)) :
    ((1 : CMatrix (Left A E) (Left A E)) ⊗ₖ NormalForm.leftHom B F O)*encoding χ=
      encoding χ*NormalForm.rightHom A B O := by
  ext ⟨⟨a,i,e⟩,⟨b,j,f⟩⟩ q
  rw [right_action_entry]
  by_cases hab : a=b
  · subst b
    rw [Matrix.mul_apply]
    simp_rw [encoding_same]
    rcases q with ⟨b,k,l⟩
    by_cases hb : a=b
    · subst b
      by_cases hi : i=k <;>
        simp [NormalForm.rightHom_entry,Sigma.mk.inj_iff,Prod.mk.injEq,
          ite_and,mul_ite,ite_mul,eq_comm,hi,mul_comm]
    · simp [Sigma.mk.inj_iff,hb,Ne.symm hb,mul_ite,ite_mul,
        NormalForm.rightHom_apply,Matrix.blockDiagonal'_apply_ne _ _ _ hb]
  · rw [Matrix.mul_apply]
    simp [encoding_cross χ a b hab]

theorem left_compression_recovery (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) (O : ∀ a, CMatrix (A a) (A a)) :
    (encoding χ (A := A) (B := B))ᴴ*
      (NormalForm.leftHom A E O ⊗ₖ (1 : CMatrix (Right B F) (Right B F)))*encoding χ=
        NormalForm.leftHom A B O := by
  rw [Matrix.mul_assoc,left_strong_recovery,← Matrix.mul_assoc,
    encoding_isometry χ hχ,Matrix.one_mul]

theorem right_compression_recovery (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) (O : ∀ a, CMatrix (B a) (B a)) :
    (encoding χ (A := A) (B := B))ᴴ*
      ((1 : CMatrix (Left A E) (Left A E)) ⊗ₖ NormalForm.leftHom B F O)*encoding χ=
        NormalForm.rightHom A B O := by
  rw [Matrix.mul_assoc,right_strong_recovery,← Matrix.mul_assoc,
    encoding_isometry χ hχ,Matrix.one_mul]

end SixBirdsQGGR.OAQEC
