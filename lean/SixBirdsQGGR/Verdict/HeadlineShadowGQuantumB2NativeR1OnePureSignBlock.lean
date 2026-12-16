import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureDirect
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureClose

/-! The reached sign excludes cross-sign phase edges, and each signed matter
readout factors through the diagonal and the single strict phase coordinate. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureSignBlock

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedClose HeadlineShadowGQuantumB2NativeR1CloseAll
open HeadlineShadowGQuantumB2NativeR1OnePureClose HeadlineShadowGQuantumB2R3

open private terminal_opposite_sign_kernel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureDirect
open private nativeMatterReadoutLinear from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

open private siteA_product_readout from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Every strict phase edge belongs to one reached sign block. -/
theorem ctx_strictPhase_sameSign (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∀ i j, H i j ≠ 0 → f i = f j := by
  intro i j hEdge
  by_contra hSigns
  have hx := terminal_opposite_sign_kernel ctx K hK hComm hSquare f hf hCompare i j hSigns
  exact hEdge (by simpa only [trace_mul_matUnit] using ((hKer _).mp hx).2)

/-- The matter output of every admitted signed operation kills the
opposite-sign matrix units. -/
theorem signed_matter_zero_of_opposite_sign (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (W : Gate B) (hW : W ∈ ctx.G) (i j : Label B) (hSigns : f i ≠ f j) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ) = 0 :=
  (ctx.hAnn W hW _ (terminal_opposite_sign_kernel ctx K hK hComm hSquare
    f hf hCompare i j hSigns)).1

/-- Annihilation of the exact terminal kernel gives a diagonal-plus-phase
representation. The adjoint in the phase lift also permits non-Hermitian H. -/
theorem signed_matter_phase_representation (ctx : QuantumContext B)
    (H : BusMat B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (X : BusMat B) :
    nativeMatterReadout W ctx.ω.matrix X =
      (∑ i, X i i • nativeMatterReadout W ctx.ω.matrix (matUnit i i)) +
        (H * X).trace • nativeMatterReadout W ctx.ω.matrix
          ((H * Hᴴ).trace⁻¹ • Hᴴ) := by
  let R := nativeMatterReadoutLinear W ctx.ω.matrix
  let D := Matrix.diagonal (fun i => X i i)
  let Y := (H * Hᴴ).trace⁻¹ • Hᴴ
  have hNorm : (H * Hᴴ).trace ≠ 0 :=
    fun h => hNe (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h)
  have hPhase : (H * Y).trace = 1 := by
    simp [Y, Matrix.trace_smul, hNorm]
  have hTraceD : (H * D).trace = 0 := by
    simp [D, Matrix.trace, Matrix.mul_diagonal, hDiag]
  have hRes : InQuantumShadowKernel ctx.ω.matrix ctx.T (X - (D + (H * X).trace • Y)) := by
    apply (hKer _).mpr
    constructor
    · intro i
      simp [D, Y, Matrix.conjTranspose_apply, hDiag]
    · simp [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_smul, hTraceD, hPhase]
  have hRead : R (X - (D + (H * X).trace • Y)) = 0 :=
    (ctx.hAnn W hW _ hRes).1
  have hD : D = ∑ i, X i i • matUnit i i := by
    change Matrix.diagonal (fun i => X i i) = _
    rw [← Matrix.sum_single_eq_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ext j k
    simp [matUnit, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, eq_comm]
  change R X = (∑ i, X i i • R (matUnit i i)) + (H * X).trace • R Y
  rw [map_sub, sub_eq_zero, map_add, hD, map_sum, map_smul] at hRead
  simpa only [map_smul] using hRead

section OrderReadouts

variable (ctx : QuantumContext B) (K : Matter) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)

include hK hComm hSquare hf hCompare hτ hω hKer

/-- The order-resolved cross-sign Gram and Bob readouts follow from
the reached comparison. -/
theorem onePure_cross_sign_order_readouts_of_reached_comparison
    (i j : Label B) (hij : f i ≠ f j) (c : Qubit) :
    (∀ g : LocalGate B, localLiftA g ∈ ctx.G →
      pureOrderRows g u i c * (pureOrderRows g u j c)ᴴ = 0) ∧
    (∀ g : LocalGate B, localLiftB g ∈ ctx.G → orderUnitReadout g τ i j c = 0) :=
  onePure_cross_sign_order_readouts ctx u τ hτ hω H hKer f
    (ctx_strictPhase_sameSign ctx K hK hComm hSquare f hf hCompare H hKer) i j hij c

end OrderReadouts

section TwoBus

variable (ctx : QuantumContext Qubit) (K : Matter) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label Qubit → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat Qubit)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat Qubit)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate Qubit) (hg : localLiftA g ∈ ctx.G) (c : Qubit)

include hK hComm hSquare hf hCompare hτ hω hKer hg

/-- A spanning pair of pure-site rows excludes every opposite-sign row. -/
theorem onePure_two_bus_independent_rows_exclude_opposite_sign_of_reached_comparison
    (i : Qubit → Label Qubit) (a : Qubit → Qubit) (j : Label Qubit)
    (hij : ∀ r, f (i r) ≠ f j)
    (hIndependent : IsUnit (Matrix.of fun r b => pureOrderRows g u (i r) c (a r) b : QMat)) :
    pureOrderRows g u j c = 0 :=
  onePure_two_bus_independent_rows_exclude_opposite_sign ctx u τ hτ hω H hKer f
    (ctx_strictPhase_sameSign ctx K hK hComm hSquare f hf hCompare H hKer)
    g hg c i a j hij hIndependent

/-- An occupied pure-site row forces opposite-sign rows into a common line. -/
theorem onePure_two_bus_rows_in_line_of_opposite_nonzero_of_reached_comparison
    (j : Label Qubit) (d : Qubit) (hv : pureOrderRows g u j c d ≠ 0) :
    ∃ v : Qubit → ℂ, v ≠ 0 ∧ ∀ i, f i ≠ f j → ∀ a,
      ∃ z : ℂ, pureOrderRows g u i c a = z • v :=
  onePure_two_bus_rows_in_line_of_opposite_nonzero ctx u τ hτ hω H hKer f
    (ctx_strictPhase_sameSign ctx K hK hComm hSquare f hf hCompare H hKer)
    g hg c j d hv

end TwoBus

/-- The native guard excludes collinear Alice clock images for a one-pure
source. This consumes a same-ray identity established on that source. -/
theorem onePure_clock_same_ray_false (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (μ : ℂ) (hSame : ctx.LA 0 *ᵥ u = μ • (ctx.LA 1 *ᵥ u)) : False := by
  apply ctx.hTO_not_same_ray_A (fun _ => u) (fun i => if i = 0 then τ else 0)
  · intro i
    by_cases hi : i = 0 <;> simp [hi, hτ, Matrix.PosSemidef.zero]
  · rw [hω, Fin.sum_univ_two]
    simp
  · exact fun _ => ⟨μ, hSame⟩

/-- A terminal that acts solely on Alice and the bus leaves Bob as a
positive tensor factor, for every positive mediator input. -/
theorem onePure_siteA_terminal_ppt (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (g : LocalGate B) (hT : ctx.T = localLiftA g)
    (X : BusMat B) (hX : X.PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx X)).PosSemidef := by
  change (Classification.partialTranspose (nativeMatterReadout ctx.T ctx.ω.matrix X)).PosSemidef
  rw [hT, hω, siteA_product_readout, Classification.partialTranspose_kronecker]
  exact (partialTraceRight_posSemidef
    (((Matrix.posSemidef_vecMulVec_self_star u).kronecker hX).mul_mul_conjTranspose_same g)).kronecker
      (Matrix.posSemidef_transpose_iff.mpr hτ)

/-- Native threshold exclusion for the one-site terminal family used in
the exact sign-block tests. -/
theorem onePure_siteA_terminal_not_gie (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (g : LocalGate B) (hT : ctx.T = localLiftA g)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact onePure_siteA_terminal_ppt ctx u τ hτ hω g hT ρ.matrix ρ.positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureSignBlock
