import SixBirdsQGGR.Join.PhaseStates

noncomputable section
namespace SixBirdsQGGR.Strictness

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]

def BlockDiagonal (labels : ι → X) (H : CMatrix ι ι) : Prop :=
  ∀ i j, labels i ≠ labels j → H i j = 0

def expectation (H : CMatrix ι ι) (ρ : Density ι) : ℝ := (Matrix.trace (ρ.matrix * H)).re

/-- Factorization quantifies over all positive trace-one inputs and all readout functions. -/
def Factors (labels : ι → X) (H : CMatrix ι ι) : Prop :=
  ∃ f : CMatrix ι ι → ℝ, ∀ ρ : Density ι, expectation H ρ = f (pinching labels ρ.matrix)

def FiberConstant (labels : ι → X) (H : CMatrix ι ι) : Prop :=
  ∀ ρ σ : Density ι, pinching labels ρ.matrix = pinching labels σ.matrix →
    expectation H ρ = expectation H σ

theorem fiberConstant_of_factors (labels : ι → X) (H : CMatrix ι ι)
    (h : Factors labels H) : FiberConstant labels H := by
  rcases h with ⟨f, hf⟩
  intro ρ σ he
  rw [hf ρ, hf σ, he]

theorem factors_of_blockDiagonal (labels : ι → X) (H : CMatrix ι ι)
    (h : BlockDiagonal labels H) : Factors labels H := by
  have hfix : pinching labels H = H := (Sbtq.recordPinch_fixed_iff labels H).mpr h
  refine ⟨fun A => (Matrix.trace (A*H)).re, fun ρ => ?_⟩
  change (Matrix.trace (ρ.matrix*H)).re = _
  exact congrArg Complex.re (by
    calc
      Matrix.trace (ρ.matrix*H) = Matrix.trace (ρ.matrix*pinching labels H) := by rw [hfix]
      _ = Matrix.trace (pinching labels ρ.matrix*H) := trace_pinching_adjoint labels _ _)

theorem blockDiagonal_of_fiberConstant (labels : ι → X) (H : CMatrix ι ι)
    (hH : H.IsHermitian) (hc : FiberConstant labels H) : BlockDiagonal labels H := by
  intro i j hl
  have hij : i ≠ j := fun h => hl (congrArg labels h)
  have h1 : star (1 : ℂ)*1 = 1 := by norm_num
  have hn : star (-1 : ℂ)*(-1) = 1 := by norm_num
  have hI : star Complex.I*Complex.I = 1 := by simp [Complex.star_def]
  have hnI : star (-Complex.I)*(-Complex.I) = 1 := by simp [Complex.star_def]
  have er := hc (PhaseStates.state i j hij 1 h1) (PhaseStates.state i j hij (-1) hn)
    (PhaseStates.pinched_states labels i j hl hij 1 (-1) h1 hn)
  have ei := hc (PhaseStates.state i j hij Complex.I hI)
    (PhaseStates.state i j hij (-Complex.I) hnI)
    (PhaseStates.pinched_states labels i j hl hij Complex.I (-Complex.I) hI hnI)
  have hj : H j i = star (H i j) :=
    (congrArg (fun A : CMatrix ι ι => A j i) hH).symm
  dsimp only [expectation] at er ei
  rw [PhaseStates.trace_expectation, PhaseStates.trace_expectation, hj] at er ei
  norm_num [Complex.div_re, Complex.add_re, Complex.mul_re, Complex.star_def] at er ei
  apply Complex.ext
  · change (H i j).re = 0
    linarith [er]
  · change (H i j).im = 0
    linarith [ei]

theorem expectation_factors_iff_blockDiagonal (labels : ι → X) (H : CMatrix ι ι)
    (hH : H.IsHermitian) : Factors labels H ↔ BlockDiagonal labels H :=
  ⟨fun h => blockDiagonal_of_fiberConstant labels H hH (fiberConstant_of_factors labels H h),
    factors_of_blockDiagonal labels H⟩

theorem fiberConstant_iff_factors (labels : ι → X) (H : CMatrix ι ι) (hH : H.IsHermitian) :
    FiberConstant labels H ↔ Factors labels H :=
  ⟨fun h => factors_of_blockDiagonal labels H (blockDiagonal_of_fiberConstant labels H hH h),
    fiberConstant_of_factors labels H⟩

theorem strict_iff_cross_sector (labels : ι → X) (H : CMatrix ι ι) (hH : H.IsHermitian) :
    ¬ Factors labels H ↔ ∃ i j, labels i ≠ labels j ∧ H i j ≠ 0 := by
  classical
  rw [expectation_factors_iff_blockDiagonal labels H hH]
  simp only [BlockDiagonal, not_forall, exists_prop]

theorem strict_iff_split_pair (labels : ι → X) (H : CMatrix ι ι) (hH : H.IsHermitian) :
    ¬ Factors labels H ↔ ∃ ρ σ : Density ι,
      pinching labels ρ.matrix=pinching labels σ.matrix ∧ expectation H ρ ≠ expectation H σ := by
  classical
  rw [← fiberConstant_iff_factors labels H hH]
  simp only [FiberConstant, not_forall, exists_prop]

def exchange (i j : ι) : CMatrix ι ι := Matrix.single i j 1 + Matrix.single j i 1

theorem exchange_hermitian (i j : ι) : (exchange i j).IsHermitian := by
  simp [exchange, Matrix.IsHermitian, add_comm]

/-- Only occupied sector distinctions count; unused labels in X do not imply strictness. -/
theorem strict_expectation_exists_iff_two_sectors (labels : ι → X) :
    (∃ H : CMatrix ι ι, H.IsHermitian ∧ ¬ Factors labels H) ↔
      ∃ i j, labels i ≠ labels j := by
  constructor
  · rintro ⟨H, hH, hs⟩
    rcases (strict_iff_cross_sector labels H hH).mp hs with ⟨i, j, hl, _⟩
    exact ⟨i, j, hl⟩
  · rintro ⟨i, j, hl⟩
    have hij : i ≠ j := fun h => hl (congrArg labels h)
    refine ⟨exchange i j, exchange_hermitian i j,
      (strict_iff_cross_sector labels _ (exchange_hermitian i j)).mpr ⟨i, j, hl, ?_⟩⟩
    simp [exchange, Matrix.single_apply, hij, Ne.symm hij]

theorem identity_refinement (H : CMatrix ι ι) :
    ∃ f : Density ι → ℝ, ∀ ρ, expectation H ρ = f (id ρ) := ⟨expectation H, fun _ => rfl⟩

end SixBirdsQGGR.Strictness
