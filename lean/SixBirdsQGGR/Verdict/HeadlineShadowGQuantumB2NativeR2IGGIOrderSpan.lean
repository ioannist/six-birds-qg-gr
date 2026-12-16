import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClockSpan

/-! Positive-definite obstructions from signed order effects on the strict kernel. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

open Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2GraphDispatch

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private order_block_trace from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClockSpan
open private matrix_zero_of_posDef_trace_mul_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComplete

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Contract the pulled-back order observable with the mediator probe.
The result is a matter matrix whose pairing with the preparation is the
signed population readout. -/
def orderEffectOnProbe (W : Gate B) (X : BusMat B) : Matter :=
  ∑ r : Label B, ∑ s : Label B,
    X r s • matterBlock (Wᴴ * outputOrderSign Prod.fst * W) s r

/-- The order-effect span on the actual kernel. A generator may use any
phase-balanced probe, and linear combinations may use different probes. -/
def orderKernelSpan (ctx : QuantumContext B) : Submodule ℂ Matter :=
  Submodule.span ℂ (Set.range fun
    (p : ctx.G × {X : BusMat B // InQuantumShadowKernel ctx.ω.matrix ctx.T X}) =>
      orderEffectOnProbe (p.1 : Gate B) p.2)

omit [DecidableEq B] [Nonempty B] in
private theorem trace_pairing_sum (A X : BusMat B) :
    (∑ r : Label B, ∑ s : Label B, X r s * A s r) = (A * X).trace := by
  rw [Matrix.trace]
  change _ = ∑ s : Label B, ∑ r : Label B, A s r * X r s
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [Nonempty B] in
private theorem trace_orderEffectOnProbe (ω : Matter) (W : Gate B) (X : BusMat B) :
    (ω * orderEffectOnProbe W X).trace =
      ∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
        (compressedEffect ω W k * X).trace := by
  simp only [orderEffectOnProbe, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, order_block_trace]
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ r : Label B, ∑ k : Label B, ∑ s : Label B,
        X r s * ((if k.1 = 0 then (1 : ℂ) else -1) * compressedEffect ω W k s r) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Label B, ∑ r : Label B, ∑ s : Label B,
        X r s * ((if k.1 = 0 then (1 : ℂ) else -1) * compressedEffect ω W k s r) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [← trace_pairing_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Every signed word and exact kernel probe, and every linear combination
of their matter effects, is invisible to the preparation trace pairing. -/
theorem ctx_orderKernelSpan_trace_zero (ctx : QuantumContext B) {M : Matter}
    (hM : M ∈ orderKernelSpan ctx) : (ctx.ω.matrix * M).trace = 0 := by
  let L : Matter →ₗ[ℂ] ℂ :=
    { toFun := fun A => (ctx.ω.matrix * A).trace
      map_add' := fun A C => by simp only [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hLe : orderKernelSpan ctx ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨W, hW⟩, ⟨X, hX⟩⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (ctx.ω.matrix * orderEffectOnProbe W X).trace = 0
    rw [trace_orderEffectOnProbe]
    exact Finset.sum_eq_zero fun k _ => by rw [(ctx.hAnn W hW X hX).2 k, mul_zero]
  exact LinearMap.mem_ker.mp (hLe hM)

/-- A positive-definite signed order effect is impossible, even if the
preparation is singular and the identity is absent from the chosen span. -/
theorem ctx_orderKernelSpan_excludes_posDef (ctx : QuantumContext B) {M : Matter}
    (hM : M ∈ orderKernelSpan ctx) (hPos : M.PosDef) : False := by
  have hTrace := ctx_orderKernelSpan_trace_zero ctx hM
  rw [Matrix.trace_mul_comm] at hTrace
  have hZero :=
    matrix_zero_of_posDef_trace_mul_zero M ctx.ω.matrix hPos ctx.ω.positive hTrace
  have hOne := ctx.ω.trace_one
  rw [hZero, Matrix.trace_zero] at hOne
  exact zero_ne_one hOne

omit [Nonempty B] in
private theorem orderEffectOnProbe_matUnit (W : Gate B) (r s : Label B) :
    orderEffectOnProbe W (matUnit r s) = matterBlock (Wᴴ * outputOrderSign Prod.fst * W) s r := by
  rw [orderEffectOnProbe, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [matUnit]
    · intro k _ hne
      simp [matUnit, hne]
    · simp
  · intro j _ hne
    exact Finset.sum_eq_zero fun k _ => by simp [matUnit, hne]
  · simp

/-- At a missing phase edge, a positive-definite sum of two signed
order blocks gives a contradiction without a complementary projection
identity or a faithful preparation. -/
theorem ctx_two_order_blocks_sum_not_posDef (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hPhase : H s r = 0)
    (U V : ctx.G) :
    ¬ (matterBlock ((U : Gate B)ᴴ * outputOrderSign Prod.fst * (U : Gate B)) s r +
      matterBlock ((V : Gate B)ᴴ * outputOrderSign Prod.fst * (V : Gate B)) s r).PosDef := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s) := by
    apply (hk _).mpr
    refine ⟨fun i => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (i = r ∧ i = s) from fun h => hrs (h.1.symm.trans h.2)]
  have hMem (W : ctx.G) :
      matterBlock ((W : Gate B)ᴴ * outputOrderSign Prod.fst * (W : Gate B)) s r ∈
        orderKernelSpan ctx := by
    rw [← orderEffectOnProbe_matUnit]
    exact Submodule.subset_span ⟨(W, ⟨matUnit r s, hX⟩), rfl⟩
  exact ctx_orderKernelSpan_excludes_posDef ctx ((orderKernelSpan ctx).add_mem (hMem U) (hMem V))

/-- The native threshold return when the signed kernel-effect space has
a positive-definite witness. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_posDef_orderKernelSpan
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B) (M : Matter)
    (hM : M ∈ orderKernelSpan ctx) (hPos : M.PosDef) :
    ¬ ConcreteSemantics.thresholdCompatible .pos (ConcreteSemantics.entanglementSignal m)
      (1 / 100) (1 / 1000) :=
  (ctx_orderKernelSpan_excludes_posDef ctx hM hPos).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan
