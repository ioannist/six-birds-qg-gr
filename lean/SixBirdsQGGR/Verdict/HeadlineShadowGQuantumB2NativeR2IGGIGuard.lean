import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOpAnn

/-! Return from support-level terminal routing to the native shadow kernel. -/

noncomputable section
set_option autoImplicit false

open scoped Classical ComplexOrder Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIGuard

open Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private population_block_trace from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A common injective label route on `ran ω` implies the stated row
condition. Only the row condition is needed to make the shadow diagonal. -/
theorem ctx_isDiagonalB1_of_support_row_disjoint (ctx : QuantumContext B)
    (hRoute : ∀ (k i j : Qubit × B), i ≠ j →
      matterBlock ctx.T k i * ctx.ω.matrix = 0 ∨
      matterBlock ctx.T k j * ctx.ω.matrix = 0) :
    IsDiagonalB1 ctx := by
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [population_block_trace]
  rcases hRoute k i j hij with hi | hj
  · have hAdj : ctx.ω.matrix * (matterBlock ctx.T k i)ᴴ = 0 := by
      simpa only [Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq,
        Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hi
    rw [Matrix.mul_assoc, hAdj, Matrix.mul_zero, Matrix.trace_zero]
  · rw [hj, Matrix.zero_mul, Matrix.trace_zero]

/-- On the exact strict kernel, support-level terminal routing is
incompatible with any nonzero phase anchor, for every finite bus. -/
theorem ctx_phase_zero_of_support_row_disjoint (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hRoute : ∀ (k i j : Qubit × B), i ≠ j →
      matterBlock ctx.T k i * ctx.ω.matrix = 0 ∨
      matterBlock ctx.T k j * ctx.ω.matrix = 0) : H = 0 := by
  have hB1 := ctx_isDiagonalB1_of_support_row_disjoint ctx hRoute
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.zero_apply] using hDiag i
  · simpa only [trace_mul_matUnit, Matrix.zero_apply] using ((hk _).mp (hB1 j i (Ne.symm hij))).2

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIGuard
