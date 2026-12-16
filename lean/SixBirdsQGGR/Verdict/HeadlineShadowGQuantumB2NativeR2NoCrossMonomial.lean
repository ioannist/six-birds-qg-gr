import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossContrast
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

/-! The population coefficient on a strict edge and its return to the
diagonal alternative. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMonomial

open FrozenCarrier Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private population_block_trace from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Every admitted population effect has a real diagonal part and a
real coefficient on the exact strict phase. -/
theorem ctx_strict_effects_collinear_H (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (k : Qubit × B) :
    ∃ (d : Qubit × B → ℝ) (c : ℝ),
      compressedEffect ctx.ω.matrix W k =
        Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H :=
  compressedEffect_in_L_real ctx H hH hd hn hk W hW k

/-- On any nonzero phase edge, vanishing of the terminal population
entry for every outcome is equivalent to the diagonal alternative.
The edge reads each effect's phase coefficient up to the nonzero factor
H i j. -/
theorem ctx_strict_isDiagonalB1_of_edge_coeff_zero (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Qubit × B) (he : H i j ≠ 0)
    (hZero : ∀ k, compressedEffect ctx.ω.matrix ctx.T k i j = 0) :
    IsDiagonalB1 ctx := by
  have hn : H ≠ 0 := fun h => he (by simp [h])
  have hij : i ≠ j := by
    rintro rfl
    exact he (hd i)
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k a b hab
  obtain ⟨d, c, hE⟩ := ctx_strict_effects_collinear_H ctx H hH hd hn hk ctx.T ctx.hT_mem k
  have h := hZero k
  rw [hE, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
    smul_eq_mul, zero_add] at h
  have hc : (c : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right he
  rw [hE, hc, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hab]

/-- A terminal in which distinct incoming labels never share an
outgoing mediator label has diagonal populations, with arbitrary
matter blocks at the supported entries. -/
theorem ctx_strict_isDiagonalB1_of_monomial_T (ctx : QuantumContext B)
    (hMono : ∀ (k i j : Qubit × B), i ≠ j →
      (∀ p q : Path, ctx.T (p,k) (q,i) = 0) ∨
      (∀ p q : Path, ctx.T (p,k) (q,j) = 0)) :
    IsDiagonalB1 ctx := by
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [population_block_trace]
  rcases hMono k i j hij with h | h
  · have hBlock : matterBlock ctx.T k i = 0 := by
      ext p q
      exact h p q
    simp [hBlock]
  · have hBlock : matterBlock ctx.T k j = 0 := by
      ext p q
      exact h p q
    simp [hBlock]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
