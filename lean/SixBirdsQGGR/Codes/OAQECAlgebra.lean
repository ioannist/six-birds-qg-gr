import SixBirdsQGGR.Entropy.OAQEC

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

/-- The actual unnormalized marginals represent every expectation on the
declared full logical left algebra, including coherent logical inputs. -/
theorem logical_expectation (N : CMatrix (Logical A B) (Logical A B))
    (O : ∀ a, CMatrix (A a) (A a)) :
    Matrix.trace (N*NormalForm.leftHom A B O)=
      ∑ a, Matrix.trace (logicalMarginal N a*O a) := by
  have row (a : S) (i : A a) (j : B a) :
      (N*NormalForm.leftHom A B O) ⟨a,(i,j)⟩ ⟨a,(i,j)⟩=
        ∑ k : A a, N ⟨a,(i,j)⟩ ⟨a,(k,j)⟩*O a k i := by
    rw [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_eq_single a]
    · simp [Fintype.sum_prod_type,NormalForm.leftHom_entry,mul_ite]
    · intro b hb
      apply Finset.sum_eq_zero
      rintro ⟨k,l⟩ _
      rw [NormalForm.leftHom_apply,Matrix.blockDiagonal'_apply_ne _ _ _ hb,mul_zero]
  calc
    _ = ∑ a, ∑ i : A a, ∑ j : B a, ∑ k : A a,
        N ⟨a,(i,j)⟩ ⟨a,(k,j)⟩*O a k i := by
      change (∑ q : Logical A B, (N*NormalForm.leftHom A B O) q q)=_
      rw [Fintype.sum_sigma]
      simp_rw [Fintype.sum_prod_type,row]
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,logicalMarginal_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm (f := fun (j : B a) (k : A a) =>
        N ⟨a,(i,j)⟩ ⟨a,(k,j)⟩*O a k i)

/-- The canonical density really represents the same state on the left
algebra in its faithful one-copy-per-block representation. -/
theorem algebraDensity_expectation (ρ : Density (Logical A B))
    (O : ∀ a, CMatrix (A a) (A a)) :
    Matrix.trace ((algebraDensity ρ).matrix*Matrix.blockDiagonal' O)=
      Matrix.trace (ρ.matrix*NormalForm.leftHom A B O) := by
  change Matrix.trace (Matrix.blockDiagonal' (logicalMarginal ρ.matrix)*Matrix.blockDiagonal' O)=_
  rw [← Matrix.blockDiagonal'_mul,Matrix.trace_blockDiagonal',logical_expectation]

variable {E F : S → Type*} [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

theorem area_central [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
    (χ : ∀ a, E a × F a → ℂ) (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) :
    area χ hχ (A := A) (B := B) ∈ NormalForm.ambientCenter (NormalForm.leftAlgebra A B) := by
  rw [NormalForm.left_center_eq_block_center]
  let f : Set.range (Sigma.fst : Logical A B → S) → ℂ :=
    fun a => (vonNeumannEntropy (edgeDensity χ hχ a.val).matrix : ℂ)
  exact ⟨⟨_,BlockCenter.scalarMatrix_mem Sigma.fst f⟩,
    BlockCenter.scalarMatrix_central Sigma.fst f,rfl⟩

end SixBirdsQGGR.OAQEC
