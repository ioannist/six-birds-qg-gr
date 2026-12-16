import SixBirdsQGGR.Codes.OAQECEncoding

/-! Converse normalization: actual encoder-column norms determine the edge-ket
norms. Logical nonemptiness is used only to select an occupied column. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

theorem encoding_column_norm (χ : ∀ a, E a × F a → ℂ) (a : S) (i : A a) (j : B a) :
    (∑ p, star (encoding χ (A := A) (B := B) p ⟨a,(i,j)⟩)*
      encoding χ (A := A) (B := B) p ⟨a,(i,j)⟩)=∑ x, star (χ a x)*χ a x := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single a]
  · have hr : ∀ x : A a, ∀ e : E a,
        (∑ b, ∑ y : B b, ∑ f : F b,
          star (encoding χ (⟨a,(x,e)⟩,⟨b,(y,f)⟩) ⟨a,(i,j)⟩)*
            encoding χ (⟨a,(x,e)⟩,⟨b,(y,f)⟩) ⟨a,(i,j)⟩)=
        ∑ y : B a, ∑ f : F a,
          star (encoding χ (⟨a,(x,e)⟩,⟨a,(y,f)⟩) ⟨a,(i,j)⟩)*
            encoding χ (⟨a,(x,e)⟩,⟨a,(y,f)⟩) ⟨a,(i,j)⟩ := by
      intro x e
      apply Fintype.sum_eq_single a
      intro b hb
      simp [encoding_cross χ a b hb.symm]
    simp_rw [hr,encoding_same]
    simp [Sigma.mk.inj_iff,Prod.mk.injEq,ite_and,mul_ite,ite_mul,eq_comm]
  · intro b hb
    simp [encoding,hb]

theorem edge_normalized_of_encoding [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
    (χ : ∀ a, E a × F a → ℂ) (hχ : IsEncoding (encoding χ (A := A) (B := B))) :
    ∀ a, ∑ x, χ a x*star (χ a x)=1 := by
  intro a
  let i : A a := Classical.choice (inferInstance : Nonempty (A a))
  let j : B a := Classical.choice (inferInstance : Nonempty (B a))
  have he := congrArg (fun M : CMatrix (Logical A B) (Logical A B) => M ⟨a,(i,j)⟩ ⟨a,(i,j)⟩) hχ
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,if_pos rfl] at he
  rw [encoding_column_norm] at he
  simpa only [mul_comm] using he

end SixBirdsQGGR.OAQEC
