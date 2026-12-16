import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Foundation.States
import Mathlib.Data.Matrix.Block

/-! An actual finite sector edge-code encoder. The logical normal form and the
normalized edge kets are supplied data. No recovery classification or physical
reduced-state formula is assumed. -/
noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.OAQEC

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

abbrev Logical (A B : S → Type*) := Σ a, A a × B a
abbrev Left (A E : S → Type*) := Σ a, A a × E a
abbrev Right (B F : S → Type*) := Σ a, B a × F a

/-- Both physical sides copy the logical sector label. Casts only identify
fibers after actual equality of those labels has been checked. -/
def encoding (χ : ∀ a, E a × F a → ℂ) :
    CMatrix (Left A E × Right B F) (Logical A B) := fun p q =>
  if h : p.1.1=q.1 then
    if k : p.2.1=q.1 then
      if (h ▸ p.1.2.1,k ▸ p.2.2.1)=q.2 then χ q.1 (h ▸ p.1.2.2,k ▸ p.2.2.2) else 0
    else 0
  else 0

theorem encoding_same (χ : ∀ a, E a × F a → ℂ) (a : S)
    (i : A a) (j : B a) (e : E a) (f : F a) (q : Logical A B) :
    encoding χ (⟨a,(i,e)⟩,⟨a,(j,f)⟩) q=
      if q=⟨a,(i,j)⟩ then χ a (e,f) else 0 := by
  rcases q with ⟨b,k,l⟩
  by_cases h : a=b
  · subst b
    simp [encoding,Sigma.mk.inj_iff,eq_comm]
  · simp [encoding,h,Ne.symm h,Sigma.mk.inj_iff]

theorem encoding_cross (χ : ∀ a, E a × F a → ℂ) (a b : S) (hab : a≠b)
    (i : A a) (j : B b) (e : E a) (f : F b) (q : Logical A B) :
    encoding χ (⟨a,(i,e)⟩,⟨b,(j,f)⟩) q=0 := by
  rcases q with ⟨c,k,l⟩
  by_cases h : a=c
  · subst c
    simp [encoding,Ne.symm hab]
  · simp [encoding,h]

theorem encoding_isometry (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) : IsEncoding (encoding χ (A := A) (B := B)) := by
  ext ⟨a,i,j⟩ q
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single a]
  · have hr : ∀ x : A a, ∀ e : E a,
        (∑ b, ∑ y : B b, ∑ f : F b,
          star (encoding χ (⟨a,(x,e)⟩,⟨b,(y,f)⟩) ⟨a,(i,j)⟩)*
            encoding χ (⟨a,(x,e)⟩,⟨b,(y,f)⟩) q)=
        ∑ y : B a, ∑ f : F a,
          star (encoding χ (⟨a,(x,e)⟩,⟨a,(y,f)⟩) ⟨a,(i,j)⟩)*
            encoding χ (⟨a,(x,e)⟩,⟨a,(y,f)⟩) q := by
      intro x e
      apply Fintype.sum_eq_single a
      intro b hb
      simp [encoding_cross χ a b hb.symm]
    simp_rw [hr,encoding_same]
    rcases q with ⟨b,k,l⟩
    by_cases hab : a=b
    · subst b
      simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and,Prod.mk.injEq,ite_and]
      by_cases hi : i=k <;> by_cases hj : j=l
      · subst k; subst l
        simpa [apply_ite,ite_mul,mul_ite,eq_comm,Fintype.sum_prod_type,mul_comm] using hχ a
      · simp [apply_ite,ite_mul,mul_ite,eq_comm,hi,hj]
      · simp [apply_ite,ite_mul,mul_ite,eq_comm,hi,hj]
      · simp [apply_ite,ite_mul,mul_ite,eq_comm,hi,hj]
    · simp [hab,Ne.symm hab,ite_mul,mul_ite]
  · intro b hb
    simp [encoding,hb]

end SixBirdsQGGR.OAQEC
