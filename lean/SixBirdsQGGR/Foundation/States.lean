import SixBirdsQGGR.Foundation.Quantum

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Density

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def pure (v : ι → ℂ) (hv : ∑ i, v i * star (v i) = 1) : Density ι where
  matrix := Matrix.vecMulVec v (star v)
  positive := Matrix.posSemidef_vecMulVec_self_star v
  trace_one := by simpa [Matrix.trace_vecMulVec, dotProduct] using hv

/-- An actual convex mixture, including both endpoint probabilities. -/
def mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ σ : Density ι) : Density ι where
  matrix := p • ρ.matrix + (1 - p) • σ.matrix
  positive := (ρ.positive.smul hp0).add (σ.positive.smul (sub_nonneg.mpr hp1))
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_one, σ.trace_one,
      ← add_smul]
    simp

def tensor (ρ : Density ι) (σ : Density κ) : Density (ι × κ) where
  matrix := ρ.matrix ⊗ₖ σ.matrix
  positive := ρ.positive.kronecker σ.positive
  trace_one := by rw [Matrix.trace_kronecker, ρ.trace_one, σ.trace_one, mul_one]

/-- Relabeling changes the basis index carrier while preserving the full density. -/
def reindex (e : ι ≃ κ) (ρ : Density ι) : Density κ where
  matrix := ρ.matrix.submatrix e.symm e.symm
  positive := ρ.positive.submatrix e.symm
  trace_one := by
    change (∑ i, ρ.matrix (e.symm i) (e.symm i)) = 1
    exact (Equiv.sum_comp e.symm (fun i => ρ.matrix i i)).trans ρ.trace_one

/-- Tensor convention: first register most significant, i.e. n*i+j. -/
def tensorFlat {m n : ℕ} (ρ : Density (Fin m)) (σ : Density (Fin n)) :
    Density (Fin (m * n)) := (ρ.tensor σ).reindex finProdFinEquiv

end SixBirdsQGGR.Density
