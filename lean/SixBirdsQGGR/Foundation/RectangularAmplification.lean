import SixBirdsQGGR.Foundation.KrausAmplification
import SixBirdsQGGR.Foundation.PartialTraceTransport

/-! Arbitrary finite ancillary amplification for rectangular Kraus maps.
The first product coordinate is the system, the second is the ancilla.
Ordinary trace; all finite carriers, including empty ones. No protocol or
region/tangent family is selected by these infrastructure identities. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.RectangularAmplification

variable {ι κ α γ : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype γ]

/-- Apply a heterogeneous system map to every ancilla block, including the
ancilla off-diagonal blocks. -/
def block (Φ : CMatrix ι ι → CMatrix κ κ)
    (M : CMatrix (ι × α) (ι × α)) : CMatrix (κ × α) (κ × α) :=
  fun i j => Φ (fun p q => M (p,i.2) (q,j.2)) i.1 j.1

/-- The old square API has exactly the same product-coordinate convention. -/
theorem square_eq [DecidableEq ι] [DecidableEq α]
    (Φ : CMatrix ι ι → CMatrix ι ι) (M : CMatrix (ι × α) (ι × α)) :
    block Φ M = matrixAmplification Φ M := rfl

theorem block_kraus [DecidableEq α] (K : γ → CMatrix κ ι)
    (M : CMatrix (ι × α) (ι × α)) :
    block (krausMap K) M = krausMap (fun r => K r ⊗ₖ (1 : CMatrix α α)) M := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [block, krausMap, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_mul]

/-- Genuine complete positivity: every finite ancillary carrier, without
completeness, trace normalization or a nonempty hypothesis. -/
theorem completely_positive (K : γ → CMatrix κ ι)
    (M : CMatrix (ι × α) (ι × α)) (hM : M.PosSemidef) :
    (block (krausMap K) M).PosSemidef := by
  classical
  rw [block_kraus]
  exact krausMap_positive _ M hM

theorem amplified_complete [DecidableEq ι] [DecidableEq α]
    (K : γ → CMatrix κ ι) (hK : ∑ r, (K r)ᴴ*K r=1) :
    ∑ r, (K r ⊗ₖ (1 : CMatrix α α))ᴴ*(K r ⊗ₖ (1 : CMatrix α α))=1 := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  calc
    (∑ r, ((K r)ᴴ*K r) ⊗ₖ (1 : CMatrix α α)) =
        (∑ r, (K r)ᴴ*K r) ⊗ₖ (1 : CMatrix α α) := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    _ = 1 := by rw [hK, Matrix.one_kronecker_one]

theorem trace_preserving [DecidableEq ι] (K : γ → CMatrix κ ι)
    (hK : ∑ r, (K r)ᴴ*K r=1) (M : CMatrix (ι × α) (ι × α)) :
    Matrix.trace (block (krausMap K) M) = Matrix.trace M := by
  classical
  rw [block_kraus]
  exact trace_krausMap _ (amplified_complete K hK) M

/-- Construct the amplified density from actual positivity and trace proofs. -/
def density [DecidableEq ι] (K : γ → CMatrix κ ι)
    (hK : ∑ r, (K r)ᴴ*K r=1) (ρ : Density (ι × α)) : Density (κ × α) where
  matrix := block (krausMap K) ρ.matrix
  positive := completely_positive K ρ.matrix ρ.positive
  trace_one := (trace_preserving K hK ρ.matrix).trans ρ.trace_one

/-- Tracing the ancillary register commutes with the rectangular local map.
No completeness or positivity hypothesis is used by this algebraic identity. -/
theorem partial_trace (K : γ → CMatrix κ ι)
    (M : CMatrix (ι × α) (ι × α)) :
    partialTraceRight (block (krausMap K) M) = krausMap K (partialTraceRight M) := by
  classical
  rw [block_kraus]
  have hs (X : γ → CMatrix (κ × α) (κ × α)) :
      partialTraceRight (∑ r, X r) = ∑ r, partialTraceRight (X r) := by
    ext i j
    simp only [partialTraceRight, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [krausMap, hs]
  apply Finset.sum_congr rfl
  intro r _
  exact partialTraceRight_local_isometry (K r) (1 : CMatrix α α)
    (by simp [IsEncoding]) M

/-- Tensor-factor swap is an explicit reindexing, never an implicit change
in which matrix coordinate the system map acts on. -/
theorem swap_entry (Φ : CMatrix ι ι → CMatrix κ κ)
    (M : CMatrix (ι × α) (ι × α)) (a b : α) (i j : κ) :
    (block Φ M).submatrix (Equiv.prodComm α κ) (Equiv.prodComm α κ) (a,i) (b,j) =
      Φ (fun p q => M (p,a) (q,b)) i j := rfl

/-- An empty ancilla is supported exactly, not ruled out by a hidden premise. -/
theorem empty_ancilla (Φ : CMatrix ι ι → CMatrix κ κ)
    (M : CMatrix (ι × Fin 0) (ι × Fin 0)) : block Φ M = 0 := by
  ext i j
  exact Fin.elim0 i.2

end SixBirdsQGGR.RectangularAmplification
