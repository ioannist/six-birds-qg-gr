import SixBirdsQGGR.Foundation.Quantum

/-! A spectator that distinguishes the two source orders makes both phases
of a nonzero cross-order response observable in the joint matter readout. -/

namespace SixBirdsQGGR.Mediation.TemporalTagReadout

noncomputable section
open scoped BigOperators Kronecker Matrix

variable {A B : Type*} [Fintype B]

/-- The matter cross matrix after order-dependent spectator preparation. -/
def taggedCross (K : CMatrix A A) (b₀ b₁ : B → ℂ) : CMatrix (A × B) (A × B) :=
  K ⊗ₖ Matrix.vecMulVec b₀ (star b₁)

private def compress (u v : B → ℂ) (i j : A) : CMatrix (A × B) (A × B) →ₗ[ℂ] ℂ where
  toFun M := ∑ s, ∑ t, u s * M (i, s) (j, t) * v t
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring

private theorem compress_tagged (K : CMatrix A A) (b₀ b₁ u v : B → ℂ) (i j : A) :
    compress u v i j (taggedCross K b₀ b₁) =
      K i j * (∑ s, u s * b₀ s) * (∑ t, star (b₁ t) * v t) := by
  simp only [compress, LinearMap.coe_mk, AddHom.coe_mk, taggedCross, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Normalized orthogonal tags make the two real Hermitian phase directions
independent, for any finite spectator and any nonzero first matter response. -/
theorem tagged_quadratures_injective (K : CMatrix A A) (hK : K ≠ 0) (b₀ b₁ : B → ℂ)
    (h₀ : ∑ s, star (b₀ s) * b₀ s = 1) (h₁ : ∑ s, star (b₁ s) * b₁ s = 1)
    (horth : ∑ s, star (b₀ s) * b₁ s = 0) (x y : ℝ)
    (h : (x : ℂ) • (taggedCross K b₀ b₁ + (taggedCross K b₀ b₁)ᴴ) +
      (y : ℂ) • (Complex.I • (taggedCross K b₀ b₁ - (taggedCross K b₀ b₁)ᴴ)) = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, K i j ≠ 0 := by
    by_contra! hzero
    exact hK (Matrix.ext hzero)
  let read := compress (star b₀) b₁ i j
  have hforward : read (taggedCross K b₀ b₁) = K i j := by
    change compress (star b₀) b₁ i j (taggedCross K b₀ b₁) = _
    simp only [compress_tagged, Pi.star_apply, h₀, h₁, mul_one]
  have hreverse : read (taggedCross K b₀ b₁)ᴴ = 0 := by
    have hswap : (taggedCross K b₀ b₁)ᴴ = taggedCross Kᴴ b₁ b₀ := by
      simp only [taggedCross, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_vecMulVec,
        star_star]
    change compress (star b₀) b₁ i j _ = _
    simp only [hswap, compress_tagged, Pi.star_apply, horth, mul_zero]
  have heq := congrArg read h
  simp only [map_add, map_sub, map_smul, map_zero, hforward, hreverse, add_zero, sub_zero,
    smul_eq_mul] at heq
  have hcoef : ((x : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hij
    rwa [add_mul, mul_assoc]
  exact ⟨by simpa using congrArg Complex.re hcoef, by simpa using congrArg Complex.im hcoef⟩

/-- Whatever scalar phase coordinate the geometry keeps, some missed source
phase is visible in the joint matter matrix after the spectator tag. -/
theorem exists_invisible_phase (K : CMatrix A A) (hK : K ≠ 0) (b₀ b₁ : B → ℂ)
    (h₀ : ∑ s, star (b₀ s) * b₀ s = 1) (h₁ : ∑ s, star (b₁ s) * b₁ s = 1)
    (horth : ∑ s, star (b₀ s) * b₁ s = 0) (g₀ g₁ : ℝ) :
    ∃ x y : ℝ, g₀ * x + g₁ * y = 0 ∧
      (x : ℂ) • (taggedCross K b₀ b₁ + (taggedCross K b₀ b₁)ᴴ) +
        (y : ℂ) • (Complex.I • (taggedCross K b₀ b₁ - (taggedCross K b₀ b₁)ᴴ)) ≠ 0 := by
  by_cases hg : g₀ = 0 ∧ g₁ = 0
  · refine ⟨1, 0, by simp [hg.1, hg.2], ?_⟩
    intro h
    exact one_ne_zero (tagged_quadratures_injective K hK b₀ b₁ h₀ h₁ horth 1 0 h).1
  · refine ⟨g₁, -g₀, by ring, ?_⟩
    intro h
    obtain ⟨h₁zero, h₀zero⟩ := tagged_quadratures_injective K hK b₀ b₁ h₀ h₁ horth g₁ (-g₀) h
    exact hg ⟨neg_eq_zero.mp h₀zero, h₁zero⟩

end

end SixBirdsQGGR.Mediation.TemporalTagReadout
