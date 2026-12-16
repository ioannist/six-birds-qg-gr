import SixBirdsQGGR.Codes.AbstractRecovery
import SixBirdsQGGR.Foundation.PartialTrace

/-! Derive the physical reference Gram block form from arbitrary strong
recovery. No physical sector factors, edge kets or embeddings are supplied. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq P] [DecidableEq Q]

theorem right_unit_compression_entry (W : CMatrix (P × Q) I) (q r : Q) (i j : I) :
    (Wᴴ*((1 : CMatrix P P) ⊗ₖ Matrix.single q r (1 : ℂ))*W) i j=
      ∑ p, star (W (p,q) i)*W (p,r) j := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.single_apply,
    ite_and,ite_mul,mul_ite,Finset.sum_mul,Finset.mul_sum,eq_comm]

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)] [∀ a, Nonempty (A a)]

abbrev Reference (A B : S → Type*) (Q : Type*) := Σ a, A a × (B a × Q)

def referenceMap (W : CMatrix (P × Q) (OAQEC.Logical A B)) : CMatrix P (Reference A B Q) :=
  fun p z => W (p,z.2.2.2) ⟨z.1,(z.2.1,z.2.2.1)⟩

def referenceGram (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (Reference A B Q) (Reference A B Q) := (referenceMap W)ᴴ*referenceMap W

def sectorMap (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) : CMatrix P (B a × Q) :=
  fun p z => W (p,z.2) ⟨a,(Classical.choice (inferInstance : Nonempty (A a)),z.1)⟩

def sectorGram (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) :
    CMatrix (B a × Q) (B a × Q) := (sectorMap W a)ᴴ*sectorMap W a

theorem referenceGram_apply (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (a b : S) (i : A a) (k : A b) (j : B a) (l : B b) (q r : Q) :
    referenceGram W ⟨a,(i,(j,q))⟩ ⟨b,(k,(l,r))⟩=
      ∑ p, star (W (p,q) ⟨a,(i,j)⟩)*W (p,r) ⟨b,(k,l)⟩ := rfl

theorem sectorGram_apply (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (a : S) (j l : B a) (q r : Q) :
    sectorGram W a (j,q) (l,r)=
      ∑ p, star (W (p,q) ⟨a,(Classical.choice (inferInstance : Nonempty (A a)),j)⟩)*
        W (p,r) ⟨a,(Classical.choice (inferInstance : Nonempty (A a)),l)⟩ := rfl

theorem referenceGram_positive (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    (referenceGram W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

theorem sectorGram_positive (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) :
    (sectorGram W a).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

theorem referenceGram_same (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (a : S) (i k : A a) (j l : B a) (q r : Q) :
    referenceGram W ⟨a,(i,(j,q))⟩ ⟨a,(k,(l,r))⟩=
      if i=k then sectorGram W a (j,q) (l,r) else 0 := by
  obtain ⟨M,hM⟩ := right_compression_mem W h (Matrix.single q r (1 : ℂ))
  change NormalForm.rightHom A B M = _ at hM
  have hs : sectorGram W a (j,q) (l,r)=M a j l := by
    rw [sectorGram_apply,← right_unit_compression_entry W q r,← hM,NormalForm.rightHom_entry]
    simp
  rw [referenceGram_apply,← right_unit_compression_entry W q r,← hM,NormalForm.rightHom_entry,hs]

theorem referenceGram_cross (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (a b : S) (hab : a≠b) (i : A a) (k : A b) (j : B a) (l : B b) (q r : Q) :
    referenceGram W ⟨a,(i,(j,q))⟩ ⟨b,(k,(l,r))⟩=0 := by
  obtain ⟨M,hM⟩ := right_compression_mem W h (Matrix.single q r (1 : ℂ))
  change NormalForm.rightHom A B M = _ at hM
  rw [referenceGram_apply,← right_unit_compression_entry W q r,← hM,NormalForm.rightHom_apply,
    Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- The unnormalized form of Harlow (5.17), proved for the actual arbitrary
encoding coefficients from adjoint-compatible physical recovery. -/
theorem referenceGram_normal (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) :
    referenceGram W=Matrix.blockDiagonal' (fun a => (1 : CMatrix (A a) (A a)) ⊗ₖ sectorGram W a) := by
  ext ⟨a,i,j,q⟩ ⟨b,k,l,r⟩
  by_cases hab : a=b
  · subst b
    rw [referenceGram_same W h,Matrix.blockDiagonal'_apply_eq]
    simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  · rw [referenceGram_cross W h a b hab,Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Actual reference marginal normalization, derived from the original
encoding isometry rather than assumed as a field of a purification. -/
theorem sectorGram_marginal (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (a : S) : partialTraceRight (sectorGram W a)=(1 : CMatrix (B a) (B a)) := by
  ext j l
  have he := congrArg (fun N : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B) =>
    N ⟨a,(Classical.choice (inferInstance : Nonempty (A a)),j)⟩
      ⟨a,(Classical.choice (inferInstance : Nonempty (A a)),l)⟩) hW
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] at he
  change (∑ q, ∑ p, _)=_
  rw [Finset.sum_comm]
  simpa [Matrix.one_apply] using he

theorem sectorGram_trace (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (a : S) : Matrix.trace (sectorGram W a)=(Fintype.card (B a) : ℂ) := by
  rw [← trace_partialTraceRight (sectorGram W a),sectorGram_marginal W hW a,Matrix.trace_one]

end SixBirdsQGGR.AbstractRecovery
