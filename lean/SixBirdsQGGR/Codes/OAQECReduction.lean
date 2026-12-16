import SixBirdsQGGR.Codes.OAQECEncoding

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

theorem encoded_entry (χ : ∀ a, E a × F a → ℂ) (N : CMatrix (Logical A B) (Logical A B))
    (a b : S) (i : A a) (j : B a) (e : E a) (f : F a)
    (k : A b) (l : B b) (g : E b) (h : F b) :
    (encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ) (⟨a,(i,e)⟩,⟨a,(j,f)⟩) (⟨b,(k,g)⟩,⟨b,(l,h)⟩)=
      χ a (e,f)*N ⟨a,(i,j)⟩ ⟨b,(k,l)⟩*star (χ b (g,h)) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,encoding_same,apply_ite,ite_mul,mul_ite]

theorem encoded_row_cross (χ : ∀ a, E a × F a → ℂ)
    (N : CMatrix (Logical A B) (Logical A B)) (a b : S) (hab : a≠b)
    (i : A a) (j : B b) (e : E a) (f : F b) (p : Left A E × Right B F) :
    (encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ) (⟨a,(i,e)⟩,⟨b,(j,f)⟩) p=0 := by
  simp [Matrix.mul_apply,encoding_cross χ a b hab]

theorem encoded_col_cross (χ : ∀ a, E a × F a → ℂ)
    (N : CMatrix (Logical A B) (Logical A B)) (a b : S) (hab : a≠b)
    (i : A a) (j : B b) (e : E a) (f : F b) (p : Left A E × Right B F) :
    (encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ) p (⟨a,(i,e)⟩,⟨b,(j,f)⟩)=0 := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,encoding_cross χ a b hab]

/-- Actual unnormalized logical sector marginal. No conditional density at a
zero-probability sector is chosen. -/
def logicalMarginal (N : CMatrix (Logical A B) (Logical A B)) (a : S) : CMatrix (A a) (A a) :=
  partialTraceRight (N.submatrix (fun x : A a × B a => ⟨a,x⟩) (fun x => ⟨a,x⟩))

theorem logicalMarginal_apply (N : CMatrix (Logical A B) (Logical A B)) (a : S)
    (i k : A a) : logicalMarginal N a i k=∑ j, N ⟨a,(i,j)⟩ ⟨a,(k,j)⟩ := rfl

def edgeDensity (χ : ∀ a, E a × F a → ℂ) (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (a : S) : Density (E a) := (Density.pure (χ a) (hχ a)).marginalRight

theorem edgeDensity_apply (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) (a : S) (e g : E a) :
    (edgeDensity χ hχ a).matrix e g=∑ f, χ a (e,f)*star (χ a (g,f)) := rfl

/-- The cross-sector entries vanish after tracing the actual copied label on
the right. The logical input N may have arbitrary cross-sector coherences. -/
theorem reduction_cross (χ : ∀ a, E a × F a → ℂ)
    (N : CMatrix (Logical A B) (Logical A B)) (a b : S) (hab : a≠b)
    (i : A a) (k : A b) (e : E a) (g : E b) :
    partialTraceRight (encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ) ⟨a,(i,e)⟩ ⟨b,(k,g)⟩=0 := by
  apply Finset.sum_eq_zero
  rintro ⟨c,j,f⟩ _
  by_cases hc : c=a
  · subst c
    exact encoded_col_cross χ N b a hab.symm k j g f _
  · exact encoded_row_cross χ N a c (Ne.symm hc) i j e f _

theorem reduction_same (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (N : CMatrix (Logical A B) (Logical A B)) (a : S)
    (i k : A a) (e g : E a) :
    partialTraceRight (encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ) ⟨a,(i,e)⟩ ⟨a,(k,g)⟩=
      logicalMarginal N a i k*(edgeDensity χ hχ a).matrix e g := by
  change (∑ p : Right B F, _)=_
  rw [Fintype.sum_sigma,Fintype.sum_eq_single a]
  · simp only [Fintype.sum_prod_type,encoded_entry,logicalMarginal_apply,edgeDensity_apply,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro f _
    ring
  · intro b hb
    apply Finset.sum_eq_zero
    rintro ⟨j,f⟩ _
    exact encoded_row_cross χ N a b hb.symm i j e f _

/-- Actual physical partial trace of the constructed encoder, for every
complex logical matrix; in particular no block-diagonality premise on states. -/
theorem reduction (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (N : CMatrix (Logical A B) (Logical A B)) :
    partialTraceRight (encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ)=
      Matrix.blockDiagonal' (fun a => logicalMarginal N a ⊗ₖ (edgeDensity χ hχ a).matrix) := by
  ext ⟨a,i,e⟩ ⟨b,k,g⟩
  by_cases h : a=b
  · subst b
    rw [reduction_same χ hχ N a i k e g,Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [reduction_cross χ N a b h i k e g,Matrix.blockDiagonal'_apply_ne _ _ _ h]

def encode (χ : ∀ a, E a × F a → ℂ) (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (ρ : Density (Logical A B)) : Density (Left A E × Right B F) :=
  ρ.encode (encoding χ) (encoding_isometry χ hχ)

theorem marginal_positive (ρ : Density (Logical A B)) (a : S) :
    (logicalMarginal ρ.matrix a).PosSemidef :=
  partialTraceRight_positive _ (ρ.positive.submatrix _)

end SixBirdsQGGR.OAQEC
