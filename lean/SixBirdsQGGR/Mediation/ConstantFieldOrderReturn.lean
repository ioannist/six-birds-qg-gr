import SixBirdsQGGR.Foundation.PartialTrace

/-! Source-order residual and continuation formula for the original fixed
matter channel. The two order components in the application are the
literal source weights of the constant-field verdict. -/

namespace SixBirdsQGGR.Mediation.ConstantFieldOrderReturn

noncomputable section
open scoped Matrix Kronecker

variable {A M : Type*} [Fintype A] [Fintype M]

def weight (P X : CMatrix M M) : ℂ := Matrix.trace (P * X)

/-- Subtract the two constant order components from an actual pulled effect. -/
def residual (P₀ P₁ Y : CMatrix M M) (d : ℂ) : CMatrix M M :=
  Y - (weight P₀ Y / d) • P₀ - (weight P₁ Y / d) • P₁

theorem residual_has_zero_weights (P₀ P₁ Y : CMatrix M M) (d : ℂ)
    (hd : d ≠ 0) (h₀ : P₀ * P₀ = P₀) (h₁ : P₁ * P₁ = P₁)
    (h₀₁ : P₀ * P₁ = 0) (h₁₀ : P₁ * P₀ = 0)
    (ht₀ : P₀.trace = d) (ht₁ : P₁.trace = d) :
    weight P₀ (residual P₀ P₁ Y d) = 0 ∧
      weight P₁ (residual P₀ P₁ Y d) = 0 := by
  constructor <;>
    simp [residual, weight, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, h₀, h₁, h₀₁, h₁₀, ht₀, ht₁, hd]

theorem residual_own_contrast (P₀ P₁ Y : CMatrix M M) (d : ℂ)
    (h₀ : weight P₀ (residual P₀ P₁ Y d) = 0)
    (h₁ : weight P₁ (residual P₀ P₁ Y d) = 0) :
    weight Y (residual P₀ P₁ Y d) =
      weight (residual P₀ P₁ Y d) (residual P₀ P₁ Y d) := by
  let X := residual P₀ P₁ Y d
  have hs : Y = X + (weight P₀ Y / d) • P₀ + (weight P₁ Y / d) • P₁ := by
    dsimp [X, residual]
    abel
  change weight Y X = weight X X
  calc
    weight Y X = weight (X + (weight P₀ Y / d) • P₀ + (weight P₁ Y / d) • P₁) X :=
      congrArg (fun Z => weight Z X) hs
    _ = weight X X := by
      change weight P₀ X = 0 at h₀
      change weight P₁ X = 0 at h₁
      unfold weight at *
      simp [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, h₀, h₁]

def matterReturn (ω : CMatrix A A) (W : CMatrix (A × M) (A × M))
    (X : CMatrix M M) : CMatrix A A :=
  partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)

/-- A source return with zero initial weights and a nonzero rotated
order contrast forces the two future matter outputs equal. -/
theorem two_order_outputs_equal (ω σ₀ σ₁ : CMatrix A A)
    (W R : CMatrix (A × M) (A × M)) (V P₀ P₁ X : CMatrix M M)
    (hreturn : R * (ω ⊗ₖ X) * Rᴴ = ω ⊗ₖ (V * X * Vᴴ))
    (hprofile : ∀ Y, matterReturn ω W Y =
      weight P₀ Y • σ₀ + weight P₁ Y • σ₁)
    (hblind : matterReturn ω (W * R) X = 0)
    (hcontrast : weight P₀ (V * X * Vᴴ) ≠ 0)
    (hsum : weight P₁ (V * X * Vᴴ) = -weight P₀ (V * X * Vᴴ)) :
    σ₀ = σ₁ := by
  have hcompose : matterReturn ω (W * R) X = matterReturn ω W (V * X * Vᴴ) := by
    unfold matterReturn
    rw [Matrix.conjTranspose_mul, ← hreturn]
    simp only [Matrix.mul_assoc]
  rw [hcompose, hprofile, hsum, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hblind
  exact sub_eq_zero.mp ((smul_eq_zero.mp hblind).resolve_left hcontrast)

end

end SixBirdsQGGR.Mediation.ConstantFieldOrderReturn

#print axioms SixBirdsQGGR.Mediation.ConstantFieldOrderReturn.residual_has_zero_weights
#print axioms SixBirdsQGGR.Mediation.ConstantFieldOrderReturn.residual_own_contrast
#print axioms SixBirdsQGGR.Mediation.ConstantFieldOrderReturn.two_order_outputs_equal
