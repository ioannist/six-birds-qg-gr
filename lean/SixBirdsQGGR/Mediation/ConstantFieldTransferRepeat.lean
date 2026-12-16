import SixBirdsQGGR.Foundation.Quantum

/-! The common matter normal cancels between the two order-transfer maps.
When a hidden physical order transition shares that normal, its initial
population projection must act on the original bus alone. -/

namespace SixBirdsQGGR.Mediation.ConstantFieldTransferRepeat

open scoped Matrix Kronecker

variable {A M : Type*} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]

theorem pull_same_factor (N₀ N₁ E : CMatrix (A × M) (A × M))
    (H : CMatrix A A) (K C : CMatrix M M)
    (hN₁ : N₁ * N₁ᴴ = 1) (hH : Hᴴ * H = 1)
    (hrel : N₁ᴴ * N₀ = H ⊗ₖ K) (hcross : N₁ᴴ * E * N₀ = H ⊗ₖ C) :
    N₀ᴴ * E * N₀ = (1 : CMatrix A A) ⊗ₖ (Kᴴ * C) := by
  calc
    N₀ᴴ * E * N₀ = (N₁ᴴ * N₀)ᴴ * (N₁ᴴ * E * N₀) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc N₁ N₁ᴴ (E * N₀), hN₁,
        Matrix.one_mul]
    _ = _ := by
      rw [hrel, hcross, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hH]

theorem pull_initial_projection (N E : CMatrix (A × M) (A × M)) (C : CMatrix M M)
    (hN : N * Nᴴ = 1) (hpull : Nᴴ * E * N = (1 : CMatrix A A) ⊗ₖ C) :
    Nᴴ * (Eᴴ * E) * N = (1 : CMatrix A A) ⊗ₖ (Cᴴ * C) := by
  calc
    Nᴴ * (Eᴴ * E) * N = (Nᴴ * E * N)ᴴ * (Nᴴ * E * N) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc N Nᴴ (E * N), hN, Matrix.one_mul]
    _ = _ := by
      rw [hpull, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul]

end SixBirdsQGGR.Mediation.ConstantFieldTransferRepeat

#print axioms SixBirdsQGGR.Mediation.ConstantFieldTransferRepeat.pull_same_factor
#print axioms SixBirdsQGGR.Mediation.ConstantFieldTransferRepeat.pull_initial_projection
