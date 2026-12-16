import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Uncond

/-!
Native component returns for the reached comparison and the actual preparation.

The comparison construction uses basis preparations mixed with a uniform coherent
state to stay in the positive-order domain. The comparison then fixes the basis
probes separately. The uniform coherent probe determines the relative signs,
and the original order readout makes the signs opposite at each bus label.

Exact finite control for the transport hypothesis. Take four bus labels and set
`f(c,b) = (-1)^(c + [b = 3])`. The positive sector contains the three labels
`C = {(0,0),(0,1),(0,2)}` and the label `(1,3)`. Let `P` flip order at bus 3,
`U` be the normalized three-point Fourier matrix on `C` and the identity
elsewhere, and `S` swap `(0,0)` with `(1,3)`. The terminal operator interchanges
two matter basis states carrying `P U` and its adjoint on the two legs. On the
third matter state it acts by `P S`. The fourth is idle. The matter weights are
`(1/10,1/10,4/5,0)`. Exact SymPy checks on the eight native labels give the
strict span of rank 9 with `H` supported on the triangle on `C`, both reached
comparison identities on the matrix units, and annihilation for all six
terminal powers. The three input labels use four output coordinates, including
a coordinate in the other source sign sector. This finite-group control leaves
the actual local alphabet realization and the temporal guards open.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2Ge3Closure HeadlineShadowGQuantumB2Ge3ZeroWrapper
open HeadlineShadowGQuantumB2R12ClockedGraphs

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The native matter marginal uses the entire terminal matrix on each input. -/
def terminalMatter (ctx : QuantumContext B) (X : CMatrix (Qubit × B) (Qubit × B)) :
    CMatrix Path Path :=
  partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)

private theorem terminalMatter_smul (ctx : QuantumContext B) (z : ℝ)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    terminalMatter ctx (z • X) = z • terminalMatter ctx X := by
  unfold terminalMatter
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp [partialTraceRight, Matrix.smul_apply, Finset.smul_sum]

private theorem terminalMatter_zero (ctx : QuantumContext B) :
    terminalMatter ctx 0 = 0 := by
  simpa using terminalMatter_smul ctx 0 0

private theorem terminalMatter_positive (ctx : QuantumContext B)
    {X : CMatrix (Qubit × B) (Qubit × B)} (hX : X.PosSemidef) :
    (terminalMatter ctx X).PosSemidef :=
  partialTraceRight_positive _ ((ctx.ω.positive.kronecker hX).mul_mul_conjTranspose_same _)

private theorem terminalMatter_trace (ctx : QuantumContext B)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    (terminalMatter ctx X).trace = X.trace := by
  rw [terminalMatter, trace_partialTraceRight, Matrix.trace_mul_cycle,
    (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul, Matrix.trace_kronecker, ctx.ω.trace_one, one_mul]

private theorem pt_hermitian {X : CMatrix Path Path} (hX : X.IsHermitian) :
    (Classification.partialTranspose X).IsHermitian := by
  ext ⟨a,b⟩ ⟨c,d⟩
  exact congrFun (congrFun hX.eq (a,d)) (c,b)

/-- The actual probability of the input graph component. -/
def componentWeight (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH) : ℝ :=
  (componentBlock (compOf H hH) c ρ.matrix).trace.re

omit [Nonempty B] in
private theorem componentWeight_cast (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (ρ : Density (Qubit × B)) (c : GraphComp H hH) :
    (componentWeight H hH ρ c : ℂ) = (componentBlock (compOf H hH) c ρ.matrix).trace :=
  Complex.ext rfl (by
    simpa only [Complex.ofReal_im] using
      (Complex.nonneg_iff.mp
        (componentBlock_posSemidef (compOf H hH) c ρ.matrix ρ.positive).trace_nonneg).2)

omit [Nonempty B] in
theorem componentWeight_nonnegative (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (ρ : Density (Qubit × B)) (c : GraphComp H hH) :
    0 ≤ componentWeight H hH ρ c :=
  (Complex.nonneg_iff.mp
    (componentBlock_posSemidef (compOf H hH) c ρ.matrix ρ.positive).trace_nonneg).1

omit [Nonempty B] in
theorem sum_componentWeight (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (ρ : Density (Qubit × B)) :
    ∑ c : GraphComp H hH, componentWeight H hH ρ c = 1 := by
  have he : (componentPinch (compOf H hH) ρ.matrix).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, componentPinch_apply] using ρ.trace_one
  simpa [componentPinch, componentWeight, Matrix.trace_sum, Complex.re_sum] using
    congrArg Complex.re he

/-- A positive-weight block, normalized on the original mediator carrier. -/
def normalizedComponent (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH)
    (hc : 0 < componentWeight H hH ρ c) : Density (Qubit × B) where
  matrix := (componentWeight H hH ρ c)⁻¹ • componentBlock (compOf H hH) c ρ.matrix
  positive := (componentBlock_posSemidef _ _ _ ρ.positive).smul (inv_nonneg.mpr hc.le)
  trace_one := by
    rw [Matrix.trace_smul, ← componentWeight_cast H hH ρ c, Complex.real_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]

/-- Component pinching preserves the full terminal matter output. -/
theorem ctx_terminalMatter_componentPinch (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ρ : Density (Qubit × B)) :
    terminalMatter ctx ρ.matrix =
      terminalMatter ctx (componentPinch (compOf H hH) ρ.matrix) ∧
    terminalMatter ctx ρ.matrix =
      ∑ c : GraphComp H hH, terminalMatter ctx (componentBlock (compOf H hH) c ρ.matrix) := by
  have he := strictB2_componentPinch_eq ctx H hH hKern _ ctx.hT_mem ρ.matrix
  have hp := strictB2_componentPinch_eq ctx H hH hKern _ ctx.hT_mem
    (componentPinch (compOf H hH) ρ.matrix)
  refine ⟨he.trans ?_, he⟩
  unfold terminalMatter
  rw [hp]
  refine Finset.sum_congr rfl fun c _ => ?_
  apply congrArg (fun X => terminalMatter ctx X)
  ext i j
  by_cases hi : compOf H hH i = c ∧ compOf H hH j = c
  · simp [componentBlock_apply, componentPinch_apply, hi]
  · simp [componentBlock_apply, hi]

omit [Nonempty B] in
private theorem component_block_eq_zero_of_weight_zero
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH)
    (hc : componentWeight H hH ρ c = 0) :
    componentBlock (compOf H hH) c ρ.matrix = 0 := by
  apply (componentBlock_posSemidef (compOf H hH) c ρ.matrix ρ.positive).trace_eq_zero_iff.mp
  rw [← componentWeight_cast H hH ρ c, hc, Complex.ofReal_zero]

omit [Nonempty B] in
private theorem component_block_eq_scale_normalized
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH)
    (hc : 0 < componentWeight H hH ρ c) :
    componentWeight H hH ρ c • (normalizedComponent H hH ρ c hc).matrix =
      componentBlock (compOf H hH) c ρ.matrix := by
  simp only [normalizedComponent, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The native matter output is the convex mixture of its positive-weight
normalized component outputs, including the actual zero-weight convention. -/
theorem ctx_terminalMatter_eq_weighted_components (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ρ : Density (Qubit × B)) :
    terminalMatter ctx ρ.matrix = ∑ c : GraphComp H hH,
      if hc : 0 < componentWeight H hH ρ c then
        componentWeight H hH ρ c • terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix
      else 0 := by
  rw [(ctx_terminalMatter_componentPinch ctx H hH hKern ρ).2]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : 0 < componentWeight H hH ρ c
  · rw [dif_pos hc, ← terminalMatter_smul, component_block_eq_scale_normalized]
  · have hz := le_antisymm (le_of_not_gt hc) (componentWeight_nonnegative H hH ρ c)
    rw [dif_neg hc, component_block_eq_zero_of_weight_zero H hH ρ c hz, terminalMatter_zero]

open private negativity_trace_test from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closure

/-- Each component can spend a different negativity budget. Zero-weight
components contribute zero and require no normalization. -/
theorem ctx_terminal_negativity_le_weighted (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ρ : Density (Qubit × B)) (ε : GraphComp H hH → ℝ)
    (hε : ∀ c (hc : 0 < componentWeight H hH ρ c),
      negativity (Classification.partialTranspose
        (terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix)) ≤ ε c) :
    negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) ≤
      ∑ c, componentWeight H hH ρ c * ε c := by
  let A := Classification.partialTranspose (terminalMatter ctx ρ.matrix)
  have hA : A.IsHermitian := pt_hermitian (terminalMatter_positive ctx ρ.positive).isHermitian
  have htr : A.trace = 1 := by
    rw [show A = _ from rfl, partialTranspose_trace, terminalMatter_trace, ρ.trace_one]
  obtain ⟨Q, hQ, hQc, hEq⟩ := (negativity_trace_test A hA htr).2
  have hDecomp : A = ∑ c : GraphComp H hH, Classification.partialTranspose
      (terminalMatter ctx (componentBlock (compOf H hH) c ρ.matrix)) := by
    dsimp only [A]
    rw [(ctx_terminalMatter_componentPinch ctx H hH hKern ρ).2,
      classification_partialTranspose_sum]
  conv at hEq => lhs; rw [hDecomp, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  change negativity A ≤ _
  rw [← neg_le_neg_iff, ← hEq, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro c _
  let X := componentBlock (compOf H hH) c ρ.matrix
  let p := componentWeight H hH ρ c
  by_cases hp : 0 < p
  · let Y := (normalizedComponent H hH ρ c hp).matrix
    have hYX : p • Y = X := component_block_eq_scale_normalized H hH ρ c hp
    let AY := Classification.partialTranspose (terminalMatter ctx Y)
    have hAY : AY.IsHermitian :=
      pt_hermitian (terminalMatter_positive ctx (normalizedComponent H hH ρ c hp).positive).isHermitian
    have hYtrace : AY.trace = 1 := by
      rw [show AY = _ from rfl, partialTranspose_trace, terminalMatter_trace]
      exact (normalizedComponent H hH ρ c hp).trace_one
    have hle : -ε c ≤ (Q * AY).trace.re :=
      (neg_le_neg (hε c hp)).trans ((negativity_trace_test AY hAY hYtrace).1 Q hQ hQc)
    change -(p * ε c) ≤ (Q * Classification.partialTranspose (terminalMatter ctx X)).trace.re
    rw [← hYX, terminalMatter_smul, Classification.partialTranspose_smul, Matrix.mul_smul,
      Matrix.trace_smul, Complex.real_smul, Complex.mul_re]
    simpa only [AY, ← neg_mul_eq_mul_neg, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_le_mul_of_nonneg_left hle hp.le
  · have hz : p = 0 := le_antisymm (le_of_not_gt hp) (componentWeight_nonnegative H hH ρ c)
    have hX : X = 0 := component_block_eq_zero_of_weight_zero H hH ρ c hz
    change -(p * ε c) ≤ (Q * Classification.partialTranspose (terminalMatter ctx X)).trace.re
    rw [hz, hX, terminalMatter_zero]
    rw [show Classification.partialTranspose (0 : CMatrix Path Path) = 0 from rfl]
    simp

/-- The weighted estimate applies to the literal native readout whenever the
context output is the extracted output of the model. -/
theorem ctx_not_gie_of_weighted_component_negativity
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (ε : GraphComp H hH → ℝ)
    (hε : ∀ c (hc : 0 < componentWeight H hH ρ c),
      negativity (Classification.partialTranspose
        (terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix)) ≤ ε c)
    (hBudget : ∑ c, componentWeight H hH ρ c * ε c ≤ 11 / 1000) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  change ¬ (1 / 100 : ℝ) + 1 / 1000 <
    negativity (Classification.partialTranspose (nativeOutput m.core m.point).marginalRight.matrix)
  rw [hOut]
  exact not_lt_of_ge ((ctx_terminal_negativity_le_weighted ctx H hH hKern ρ ε hε).trans
    (by linarith))


private theorem trace_square_eigenvalues (A : CMatrix Path Path) (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i, hA.eigenvalues i ^ 2 := by
  let U : CMatrix Path Path := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hs : A = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hA.spectral_theorem
  have hsq : A * A = U * (D * ((Uᴴ * U) * D)) * Uᴴ := by
    conv_lhs => rw [hs]
    simp only [Matrix.mul_assoc]
  dsimp only [D] at hsq ⊢
  rw [hsq, hU, one_mul, Matrix.trace_mul_cycle, hU, one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  simp [pow_two, Complex.mul_re]

private theorem trace_square_partialTranspose (A : CMatrix Path Path) :
    (Classification.partialTranspose A * Classification.partialTranspose A).trace =
      (A * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Classification.partialTranspose,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

/-- The partial transpose of any normalized two-qubit density has negativity
at most one half. -/
theorem two_qubit_negativity_le_half (ρ : Density Path) :
    negativity (Classification.partialTranspose ρ.matrix) ≤ 1 / 2 := by
  let A := Classification.partialTranspose ρ.matrix
  have hA : A.IsHermitian := pt_hermitian ρ.positive.isHermitian
  have hρ := ρ.positive.isHermitian
  have hsum : ∑ i, hρ.eigenvalues i = 1 := by
    simpa only [ρ.trace_one, Complex.one_re, Complex.re_sum, Complex.ofReal_re]
      using (congrArg Complex.re hρ.trace_eq_sum_eigenvalues).symm
  have hsq : ∑ i, hA.eigenvalues i ^ 2 ≤ 1 := by
    rw [← trace_square_eigenvalues A hA, show A = _ from rfl, trace_square_partialTranspose,
      trace_square_eigenvalues ρ.matrix hρ]
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (fun i _ => ρ.positive.eigenvalues_nonneg i)
    simpa only [hsum, one_pow] using h
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Path)
    (fun _ => (1 : ℝ)) (fun i => |hA.eigenvalues i|)
  have hCS' : (∑ i, |hA.eigenvalues i|) ^ 2 ≤ 4 * ∑ i, hA.eigenvalues i ^ 2 := by
    have hcard : Fintype.card Path = 4 := by change Fintype.card (Fin 2 × Fin 2) = 4; simp
    simpa [sq_abs, hcard] using hCS
  have hn : 0 ≤ ∑ i, |hA.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change negativity A ≤ _
  rw [negativity, traceNorm_hermitian A hA]
  nlinarith

/-- An arbitrary component of the original terminal word has the universal
two-qubit bound after normalization. -/
theorem ctx_normalized_component_negativity_le_half (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH) (hc : 0 < componentWeight H hH ρ c) :
    negativity (Classification.partialTranspose
      (terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix)) ≤ 1 / 2 :=
  two_qubit_negativity_le_half
    ⟨_, terminalMatter_positive ctx (normalizedComponent H hH ρ c hc).positive,
      (terminalMatter_trace ctx _).trans (normalizedComponent H hH ρ c hc).trace_one⟩

/-- A PPT certificate is required only on the declared covered components.
On the remaining components the two-qubit bound pays for their actual weight. -/
theorem ctx_not_gie_of_residual_component_weight
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (covered : Finset (GraphComp H hH))
    (hPPT : ∀ c ∈ covered, (Classification.partialTranspose
      (terminalMatter ctx (componentBlock (compOf H hH) c ρ.matrix))).PosSemidef)
    (hResidual : ∑ c ∈ Finset.univ.filter (fun c => c ∉ covered),
      componentWeight H hH ρ c ≤ 11 / 500) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply ctx_not_gie_of_weighted_component_negativity m ctx H hH hKern ρ hOut
    (fun c => if c ∈ covered then 0 else 1 / 2)
  · intro c hc
    by_cases h : c ∈ covered
    · rw [if_pos h]
      apply le_of_eq
      apply negativity_eq_zero_of_posSemidef
      · change (Classification.partialTranspose (terminalMatter ctx
          ((componentWeight H hH ρ c)⁻¹ • componentBlock (compOf H hH) c ρ.matrix))).PosSemidef
        rw [terminalMatter_smul, Classification.partialTranspose_smul]
        exact (hPPT c h).smul (inv_nonneg.mpr hc.le)
      · rw [partialTranspose_trace, terminalMatter_trace]
        exact (normalizedComponent H hH ρ c hc).trace_one
    · rw [if_neg h]
      exact ctx_normalized_component_negativity_le_half ctx H hH ρ c hc
  · simp only [mul_ite, mul_zero]
    have he : (∑ c : GraphComp H hH, if c ∈ covered then 0 else
        componentWeight H hH ρ c * (1 / 2 : ℝ)) =
        ∑ c ∈ Finset.univ.filter (fun c => c ∉ covered), componentWeight H hH ρ c * (1 / 2 : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by by_cases h : c ∈ covered <;> simp [h]
    rw [he, ← Finset.sum_mul]
    linarith


def outputOrderSign {M : Type*} [DecidableEq M] (order : M → Qubit) :
    CMatrix (Whole M) (Whole M) :=
  Matrix.diagonal fun i => if order i.2 = 0 then 1 else -1

private theorem outputOrderSign_hermitian {M : Type*} [DecidableEq M] (order : M → Qubit) :
    (outputOrderSign order).IsHermitian := by
  rw [Matrix.IsHermitian, outputOrderSign, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hi : order i.2 = 0 <;> simp [hi]

private theorem outputOrderSign_sq {M : Type*} [Fintype M] [DecidableEq M] (order : M → Qubit) :
    outputOrderSign order * outputOrderSign order = 1 := by
  rw [outputOrderSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> norm_num

private theorem outputOrderPinch_eq {M : Type*} [Fintype M] [DecidableEq M] (order : M → Qubit)
    (X : CMatrix (Whole M) (Whole M)) (i j : Whole M) :
    (if order i.2 = order j.2 then X i j else 0) =
      ((1 / 2 : ℂ) • (X + outputOrderSign order * X * outputOrderSign order)) i j := by
  simp only [outputOrderSign, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  generalize order i.2 = c
  generalize order j.2 = d
  fin_cases c <;> fin_cases d <;> norm_num <;> ring

private def comparisonReflection (ctx : QuantumContext B) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T

private theorem comparisonReflection_hermitian (ctx : QuantumContext B) :
    (comparisonReflection ctx).IsHermitian := by
  simp only [Matrix.IsHermitian, comparisonReflection, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (outputOrderSign_hermitian (M := Qubit × B) Prod.fst).eq,
    Matrix.mul_assoc]

private theorem comparisonReflection_sq (ctx : QuantumContext B) :
    comparisonReflection ctx * comparisonReflection ctx = 1 := by
  obtain ⟨hL, hR⟩ := ctx.hG_unit _ ctx.hT_mem
  calc
    _ = ctx.Tᴴ * (outputOrderSign Prod.fst * (ctx.T * ctx.Tᴴ) * outputOrderSign Prod.fst) * ctx.T := by
      simp only [comparisonReflection, Matrix.mul_assoc]
    _ = 1 := by rw [hR, Matrix.mul_one, outputOrderSign_sq, Matrix.mul_one, hL]

private theorem native_reindex_eq (m : ConcreteSemantics.Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hDirect : m.core.direct = none)
    (p : FrozenCarrier.Preparation m.core) :
    (nativeOutput m.core p).matrix.submatrix (Equiv.prodCongr (Equiv.refl Path) e.symm)
        (Equiv.prodCongr (Equiv.refl Path) e.symm) =
      reindexedCircuit m e m.core.word * (p.matter.matrix ⊗ₖ (p.mediator.reindex e).matrix) *
        (reindexedCircuit m e m.core.word)ᴴ := by
  unfold nativeOutput directInput
  rw [hDirect]
  let E := Equiv.prodCongr (Equiv.refl Path) e.symm
  let W := ProcessEmbedding.circuit m.core.alphabet m.core.word
  change (W * (p.matter.matrix ⊗ₖ p.mediator.matrix) * Wᴴ).submatrix E E =
    W.submatrix E E * (p.matter.matrix ⊗ₖ (p.mediator.reindex e).matrix) * (W.submatrix E E)ᴴ
  have hKr : p.matter.matrix ⊗ₖ (p.mediator.reindex e).matrix =
      (p.matter.matrix ⊗ₖ p.mediator.matrix).submatrix E E := rfl
  rw [hKr, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

private theorem reached_comparison_on_positive_orders (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (ρ : Density (Qubit × Fin rest)) (hOrd : ∀ c, 0 < (partialTraceRight ρ.matrix c c).re) :
    ∃ σ : Density (Qubit × Fin rest),
      comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρ.matrix) * comparisonReflection ctx =
        ctx.ω.matrix ⊗ₖ ((2 : ℂ) • σ.matrix - ρ.matrix) ∧
      (∀ i, σ.matrix i i = ρ.matrix i i) ∧
      partialTraceRight σ.matrix = diagonalControl (partialTraceRight ρ.matrix) := by
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨d, hd⟩ := hData.base_lawful
  obtain ⟨fixed, hFixed⟩ := hData.target_fixed
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ :=
    hB.1.2.1.2.1
  let p : FrozenCarrier.Preparation m.core := {m.point with mediator := ρ.reindex e.symm}
  have hρ : (p.mediator.reindex e).matrix = ρ.matrix := by
    ext i j
    simp [p, Density.reindex]
  have hpOrd : (orderControl m.core p).matrix = partialTraceRight ρ.matrix := by
    unfold orderControl
    rw [hOrder]
    change partialTraceRight (p.mediator.reindex e).matrix = _
    rw [hρ]
  have hp : allowed m p := by
    refine ⟨hMatterSel, hTargetSel, ?_, ?_, ?_⟩
    · simp [selected, hData.mediator_free]
    · simp [hBg]
    · intro _ c
      exact congrArg (fun X : CMatrix Qubit Qubit => (X c c).re) hpOrd ▸ hOrd c
  let j := ConcreteSemantics.actualState m ⟨p, hp⟩
  let j' := Packages.runWord d.action d.routeWordA j
  have hL : d.L = represented m := hd.1.2.2.2.2.1
  have hRoute : d.laws.routeUA = dephaseObject m := hd.1.2.2.2.2.2.2.2.1
  have hReach := hd.2.2.2.2.1.1 j
  change d.laws.routeUA (d.L j) = d.L j' at hReach
  rw [hL, hRoute] at hReach
  obtain ⟨q, hq⟩ := j'.property
  change jointReadout m.core q.val = j'.val at hq
  change dephaseObject m (jointReadout m.core p) = j'.val at hReach
  rw [← hq] at hReach
  have hqm : q.val.matter = m.point.matter := by
    have h := q.property.1
    rw [hData.matter_fixed] at h
    exact h
  have hqt : q.val.target = p.target := by
    have h₁ := q.property.2.1
    have h₂ := hTargetSel
    rw [hFixed] at h₁ h₂
    exact congrArg Subtype.val (h₁.trans h₂.symm)
  let σ := q.val.mediator.reindex e
  have hσOrd : (orderControl m.core q.val).matrix = partialTraceRight σ.matrix := by
    unfold orderControl
    rw [hOrder]
    rfl
  have hOrdEq : partialTraceRight σ.matrix = diagonalControl (partialTraceRight ρ.matrix) := by
    have h := congrArg Prod.snd hReach
    change dephase (switch p.target (orderControl m.core p).matrix) =
      switch q.val.target (orderControl m.core q.val).matrix at h
    rw [hqt, dephase_switch, hpOrd, hσOrd] at h
    exact (switch_injective p.target p.target_normalized h).symm
  let E := Equiv.prodCongr (Equiv.refl Path) e.symm
  let R := ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ
  let S := ctx.T * (ctx.ω.matrix ⊗ₖ σ.matrix) * ctx.Tᴴ
  have hR : (nativeOutput m.core p).matrix.submatrix E E = R := by
    rw [native_reindex_eq m e hData.direct_none, hρ, ← hT, show p.matter = m.point.matter from rfl, ← hω]
  have hS : (nativeOutput m.core q.val).matrix.submatrix E E = S := by
    rw [native_reindex_eq m e hData.direct_none, ← hT, hqm, ← hω]
  have hNative : ∀ i j : Whole (Qubit × Fin rest), S i j =
      if i.2.1 = j.2.1 then R i j else 0 := by
    intro i j
    have he := congrFun (congrFun (congrArg Prod.fst hReach) (E i)) (E j)
    change nativeOrderPinch m (nativeOutput m.core p).matrix (E i) (E j) =
      (nativeOutput m.core q.val).matrix (E i) (E j) at he
    rw [nativeOrderPinch_entry] at he
    have hLabel (a : Whole (Qubit × Fin rest)) : mediatorOrderLabel m (E a).2 = a.2.1 := by
      simp [mediatorOrderLabel, hOrder, E]
    rw [hLabel, hLabel] at he
    change (if i.2.1 = j.2.1 then ((nativeOutput m.core p).matrix.submatrix E E) i j else 0) =
      ((nativeOutput m.core q.val).matrix.submatrix E E) i j at he
    rw [hR, hS] at he
    exact he.symm
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (σ.matrix - ρ.matrix) := by
    constructor
    · intro k
      rw [Matrix.mul_sub, Matrix.trace_sub, compressedEffect_trace_eq_diag_sum,
        compressedEffect_trace_eq_diag_sum]
      change (∑ a : Path, S (a,k) (a,k)) - ∑ a : Path, R (a,k) (a,k) = 0
      apply sub_eq_zero.mpr
      exact Finset.sum_congr rfl fun a _ => by rw [hNative, if_pos rfl]
    · intro c
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_orderProj_mul, trace_orderProj_mul]
      exact sub_eq_zero.mpr (by
        have h := congrFun (congrFun hOrdEq c) c
        simpa only [partialTraceRight, diagonalControl, Matrix.diagonal_apply_eq] using h)
  have hDiag : ∀ i, σ.matrix i i = ρ.matrix i i := fun i =>
    sub_eq_zero.mp (diag_eq_zero_of_inQuantumShadowKernel ctx _ hKer i)
  have hPinch : S = (1 / 2 : ℂ) • (R + outputOrderSign Prod.fst * R * outputOrderSign Prod.fst) := by
    ext i j
    rw [hNative, outputOrderPinch_eq]
  let J := comparisonReflection ctx
  obtain ⟨hU, _⟩ := ctx.hG_unit _ ctx.hT_mem
  have hUndo (X : CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest))) :
      ctx.Tᴴ * (ctx.T * X * ctx.Tᴴ) * ctx.T = X := by
    calc
      _ = (ctx.Tᴴ * ctx.T) * X * (ctx.Tᴴ * ctx.T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hRefl : ctx.Tᴴ * (outputOrderSign Prod.fst * R * outputOrderSign Prod.fst) * ctx.T =
      J * (ctx.ω.matrix ⊗ₖ ρ.matrix) * J := by
    simp only [R, J, comparisonReflection, Matrix.mul_assoc]
  have hh := congrArg (fun X : CMatrix _ _ => ctx.Tᴴ * X * ctx.T) hPinch
  change ctx.Tᴴ * S * ctx.T =
    ctx.Tᴴ * ((1 / 2 : ℂ) • (R + outputOrderSign Prod.fst * R * outputOrderSign Prod.fst)) * ctx.T at hh
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hRefl] at hh
  dsimp only [R, S] at hh
  rw [hUndo, hUndo] at hh
  refine ⟨σ, ?_, hDiag, hOrdEq⟩
  have hh' := congrArg (fun X : CMatrix _ _ => (2 : ℂ) • X) hh
  simp only [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at hh'
  have he : J * (ctx.ω.matrix ⊗ₖ ρ.matrix) * J =
      (2 : ℂ) • (ctx.ω.matrix ⊗ₖ σ.matrix) - ctx.ω.matrix ⊗ₖ ρ.matrix := by
    rw [hh', add_sub_cancel_left]
  rw [he, ← Matrix.kronecker_smul]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring


private def uniformCoherent (M : Type*) [Fintype M] [Nonempty M] : Density M where
  matrix := ((Fintype.card M : ℝ)⁻¹) • Matrix.vecMulVec 1 (star 1)
  positive := (Matrix.posSemidef_vecMulVec_self_star (1 : M → ℂ)).smul (by positivity)
  trace_one := by
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec]
    simp only [star_one, dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

private theorem uniformCoherent_apply {M : Type*} [Fintype M] [Nonempty M] (i j : M) :
    (uniformCoherent M).matrix i j = (((Fintype.card M : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp [uniformCoherent, Matrix.smul_apply, Complex.real_smul]

private def basisDensity {M : Type*} [Fintype M] [DecidableEq M] (i : M) : Density M where
  matrix := Matrix.diagonal (Pi.single i 1)
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun j => by
    rw [Pi.single_apply]
    split <;> simp)
  trace_one := by simp [Matrix.trace_diagonal]

private theorem basisDensity_diag {M : Type*} [Fintype M] [DecidableEq M] (i j : M) :
    (basisDensity i).matrix j j = if j = i then 1 else 0 := by
  simp [basisDensity, Pi.single_apply]

private theorem basisDensity_nonneg_order {B : Type} [Fintype B] [DecidableEq B]
    (i : Qubit × B) (c : Qubit) :
    0 ≤ (partialTraceRight (basisDensity i).matrix c c).re := by
  exact (Complex.nonneg_iff.mp
    ((partialTraceRight_positive _ (basisDensity i).positive).diag_nonneg (i := c))).1

private theorem comparison_fixes_basis (ctx : QuantumContext B)
    (reach : ∀ ρ : Density (Qubit × B), (∀ c, 0 < (partialTraceRight ρ.matrix c c).re) →
      ∃ σ : Density (Qubit × B),
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρ.matrix) * comparisonReflection ctx =
          ctx.ω.matrix ⊗ₖ ((2 : ℂ) • σ.matrix - ρ.matrix) ∧
        (∀ i, σ.matrix i i = ρ.matrix i i)) :
    ∀ i : Qubit × B, comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ (basisDensity i).matrix) *
      comparisonReflection ctx = ctx.ω.matrix ⊗ₖ (basisDensity i).matrix := by
  let u := uniformCoherent (Qubit × B)
  have hu c : 0 < (partialTraceRight u.matrix c c).re := by
    simp only [partialTraceRight, u, uniformCoherent_apply, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      Finset.univ_nonempty
  obtain ⟨σu, hEqU, hDiagU⟩ := reach u hu
  intro i
  let ρi := basisDensity i
  let d := Density.mix (1 / 2) (by norm_num) (by norm_num) ρi u
  have hdOrder c : 0 < (partialTraceRight d.matrix c c).re := by
    have h0 := basisDensity_nonneg_order i c
    have he : (partialTraceRight d.matrix c c).re =
        (1 / 2 : ℝ) * (partialTraceRight ρi.matrix c c).re +
        (1 - 1 / 2 : ℝ) * (partialTraceRight u.matrix c c).re := by
      simp [d, Density.mix, partialTraceRight, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, Complex.mul_re, Finset.sum_add_distrib, Finset.mul_sum]
    rw [he]
    change 0 ≤ (partialTraceRight ρi.matrix c c).re at h0
    linarith [hu c]
  obtain ⟨σd, hEqD, hDiagD⟩ := reach d hdOrder
  let J := comparisonReflection ctx
  let Y := (2 : ℝ) • ((2 : ℂ) • σd.matrix - d.matrix) -
    ((2 : ℂ) • σu.matrix - u.matrix)
  have hd : d.matrix = (1 / 2 : ℝ) • (ρi.matrix + u.matrix) := by
    change (1 / 2 : ℝ) • ρi.matrix + (1 - 1 / 2 : ℝ) • u.matrix = _
    rw [smul_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hR : J * (ctx.ω.matrix ⊗ₖ ρi.matrix) * J = ctx.ω.matrix ⊗ₖ Y := by
    have he : ρi.matrix = (2 : ℝ) • d.matrix - u.matrix := by
      rw [hd, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, add_sub_cancel_right]
    have hSub (A D : CMatrix (Qubit × B) (Qubit × B)) :
        ctx.ω.matrix ⊗ₖ (A - D) = ctx.ω.matrix ⊗ₖ A - ctx.ω.matrix ⊗ₖ D := by
      ext x y
      simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
    change comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρi.matrix) * comparisonReflection ctx = _
    dsimp only [Y]
    rw [he, hSub, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, hEqD, hEqU, hSub, Matrix.kronecker_smul]
    simp only [hSub, Matrix.kronecker_smul]
  have hYdiag j : Y j j = ρi.matrix j j := by
    simp only [Y, Matrix.sub_apply, Matrix.smul_apply, hDiagD, hDiagU, Complex.real_smul,
      smul_eq_mul, hd, Matrix.add_apply]
    norm_num [Complex.ofReal_div]
    ring
  have hYpos : Y.PosSemidef := by
    have h := (ctx.ω.positive.kronecker ρi.positive).mul_mul_conjTranspose_same J
    rw [show Jᴴ = J from (comparisonReflection_hermitian ctx).eq, hR] at h
    have hSub : partialTraceRight ((ctx.ω.matrix ⊗ₖ Y).submatrix
        (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm) = Y := by
      ext x y
      simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      change ctx.ω.matrix.trace * Y x y = Y x y
      rw [ctx.ω.trace_one, one_mul]
    rw [← hSub]
    exact partialTraceRight_positive _ (h.submatrix (Equiv.prodComm _ _).symm)
  have hY : Y = ρi.matrix := by
    ext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b; exact hYdiag i
      · have hb0 : Y b b = 0 := by rw [hYdiag, basisDensity_diag, if_neg hb]
        rw [(posSemidef_row_zero_of_diag_zero Y hYpos b hb0 i).2]
        simp [ρi, basisDensity, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · have ha0 : Y a a = 0 := by rw [hYdiag, basisDensity_diag, if_neg ha]
      rw [(posSemidef_row_zero_of_diag_zero Y hYpos a ha0 b).1]
      by_cases hab : a = b
      · subst b; simp [ρi, basisDensity_diag, ha]
      · simp [ρi, basisDensity, Matrix.diagonal_apply_ne _ hab]
  simpa only [hY] using hR

private def matterBlock {M : Type*} (A : CMatrix (Whole M) (Whole M)) (i j : M) :
    CMatrix Path Path :=
  A.submatrix (fun p => (p,i)) (fun p => (p,j))

private theorem matterBlock_mul {M : Type*} [Fintype M]
    (A D : CMatrix (Whole M) (Whole M)) (i j : M) :
    matterBlock (A * D) i j = ∑ k : M, matterBlock A i k * matterBlock D k j := by
  ext a b
  rw [Matrix.sum_apply]
  change (∑ x : Whole M, A (a,i) x * D x (b,j)) =
    ∑ k : M, ∑ p : Path, A (a,i) (p,k) * D (p,k) (b,j)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem matterBlock_kronecker {M : Type*} (ω : CMatrix Path Path)
    (X : CMatrix M M) (i j : M) :
    matterBlock (ω ⊗ₖ X) i j = X i j • ω := by
  ext a b
  simp [matterBlock, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem comparison_sign_factor (ctx : QuantumContext B)
    (reach : ∀ ρ : Density (Qubit × B), (∀ c, 0 < (partialTraceRight ρ.matrix c c).re) →
      ∃ σ : Density (Qubit × B),
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρ.matrix) * comparisonReflection ctx =
          ctx.ω.matrix ⊗ₖ ((2 : ℂ) • σ.matrix - ρ.matrix) ∧
        (∀ i, σ.matrix i i = ρ.matrix i i) ∧
        partialTraceRight σ.matrix = diagonalControl (partialTraceRight ρ.matrix)) :
    ∃ f : Qubit × B → ℂ, (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      (∀ X : CMatrix (Qubit × B) (Qubit × B),
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ X) * comparisonReflection ctx =
          ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f)) ∧
      (∃ K : CMatrix Path Path,
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
          K ⊗ₖ Matrix.diagonal f ∧
        (∀ v : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec v (star v) →
          K = ctx.ω.matrix ∨ K = -ctx.ω.matrix)) := by
  let M := Qubit × B
  let J := comparisonReflection ctx
  let ω := ctx.ω.matrix
  let Ji (i : M) := matterBlock J i i
  let E (i : M) := (basisDensity i).matrix
  have hJ := comparisonReflection_sq ctx
  have hFixed : ∀ i : M, J * (ω ⊗ₖ E i) * J = ω ⊗ₖ E i :=
    comparison_fixes_basis ctx (fun ρ hρ => by
      obtain ⟨σ, he, hd, _⟩ := reach ρ hρ
      exact ⟨σ, he, hd⟩)
  have hComm i : J * (ω ⊗ₖ E i) = (ω ⊗ₖ E i) * J := by
    calc
      _ = (J * (ω ⊗ₖ E i) * J) * J := by
        rw [Matrix.mul_assoc (J * _), hJ, Matrix.mul_one]
      _ = _ := by rw [hFixed]
  have hE i k l : E i k l = if k = i ∧ l = i then 1 else 0 := by
    change Matrix.diagonal (Pi.single i (1 : ℂ)) k l = _
    rw [Matrix.diagonal_single, Matrix.single_apply]
    simp only [eq_comm]
  have hLeft (X : CMatrix M M) (i j : M) :
      matterBlock (J * (ω ⊗ₖ X)) i j = ∑ k : M, X k j • (matterBlock J i k * ω) := by
    rw [matterBlock_mul]
    simp_rw [matterBlock_kronecker, Matrix.mul_smul]
    rfl
  have hL i k : matterBlock (J * (ω ⊗ₖ E i)) k i = matterBlock J k i * ω := by
    rw [hLeft, Finset.sum_eq_single i]
    · simp [hE]
    · intro l _ hl; simp [hE, hl]
    · simp
  have hR i k : matterBlock ((ω ⊗ₖ E i) * J) i k = ω * matterBlock J i k := by
    rw [matterBlock_mul, Finset.sum_eq_single i]
    · simp [matterBlock_kronecker, hE]
    · intro l _ hl; simp [matterBlock_kronecker, hE, hl]
    · simp
  have hLzero i k (hk : k ≠ i) : matterBlock J k i * ω = 0 := by
    rw [← hL i k, hComm, matterBlock_mul]
    apply Finset.sum_eq_zero
    intro l _
    simp [matterBlock_kronecker, hE, hk]
  have hRzero i k (hk : k ≠ i) : ω * matterBlock J i k = 0 := by
    rw [← hR i k, ← hComm, hLeft]
    apply Finset.sum_eq_zero
    intro l _
    simp [hE, hk]
  have hDiagComm i : Ji i * ω = ω * Ji i := by
    change matterBlock J i i * ω = ω * matterBlock J i i
    rw [← hL i i, hComm, hR i i]
  have hLeft' (X : CMatrix M M) (i j : M) :
      matterBlock (J * (ω ⊗ₖ X)) i j = X i j • (Ji i * ω) := by
    rw [hLeft, Finset.sum_eq_single i]
    · intro k _ hk; simp [hLzero k i (Ne.symm hk)]
    · simp
  have hBoth (X : CMatrix M M) (i j : M) :
      matterBlock (J * (ω ⊗ₖ X) * J) i j = X i j • (Ji i * ω * Ji j) := by
    rw [matterBlock_mul, Finset.sum_eq_single j]
    · rw [hLeft', Matrix.smul_mul]
    · intro k _ hk
      rw [hLeft', Matrix.smul_mul, Matrix.mul_assoc, hRzero k j (Ne.symm hk), Matrix.mul_zero, smul_zero]
    · simp
  have hInvol i : Ji i * ω * Ji i = ω := by
    have h := congrArg (fun A => matterBlock A i i) (hFixed i)
    simpa only [hBoth, matterBlock_kronecker, hE, eq_self, and_self, if_true, one_smul] using h
  let u := uniformCoherent M
  have hu c : 0 < (partialTraceRight u.matrix c c).re := by
    simp only [partialTraceRight, u, uniformCoherent_apply, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      Finset.univ_nonempty
  obtain ⟨σ, hσ, _, hσord⟩ := reach u hu
  let t : ℂ := (((Fintype.card M : ℝ)⁻¹ : ℝ) : ℂ)
  have htReal : 0 < (Fintype.card M : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr htReal.ne'
  let coeff (i j : M) := ((2 : ℂ) • σ.matrix - u.matrix) i j / t
  have hCoeff (i j : M) : Ji i * ω * Ji j = coeff i j • ω := by
    have h := congrArg (fun A => matterBlock A i j) hσ
    change matterBlock (J * (ω ⊗ₖ u.matrix) * J) i j =
      matterBlock (ω ⊗ₖ ((2 : ℂ) • σ.matrix - u.matrix)) i j at h
    rw [hBoth, matterBlock_kronecker, show u.matrix i j = t from uniformCoherent_apply _ _] at h
    have he := congrArg (fun A : CMatrix Path Path => t⁻¹ • A) h
    change t⁻¹ • (t • (Ji i * ω * Ji j)) =
      t⁻¹ • (((2 : ℂ) • σ.matrix - u.matrix) i j • ω) at he
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul, smul_smul, mul_comm t⁻¹] at he
    exact he
  let i₀ : M := Classical.arbitrary M
  let f (i : M) := coeff i i₀
  have hfMul (i : M) : Ji i * ω = f i • (Ji i₀ * ω) := by
    have h := congrArg (fun A : CMatrix Path Path => A * Ji i₀) (hCoeff i i₀)
    change (Ji i * ω * Ji i₀) * Ji i₀ = (f i • ω) * Ji i₀ at h
    rw [Matrix.smul_mul, ← hDiagComm i₀] at h
    calc
      Ji i * ω = (Ji i * ω * Ji i₀) * Ji i₀ := by
        rw [Matrix.mul_assoc (Ji i * ω), Matrix.mul_assoc (Ji i), ← Matrix.mul_assoc ω,
          ← hDiagComm i₀, hInvol]
      _ = _ := h
  have hfBoth (i j : M) : Ji i * ω * Ji j = (f i * f j) • ω := by
    rw [hfMul i, Matrix.smul_mul, Matrix.mul_assoc, ← hDiagComm j, hfMul j,
      Matrix.mul_smul, smul_smul]
    congr 1
    calc
      Ji i₀ * (Ji i₀ * ω) = Ji i₀ * ω * Ji i₀ := by
        rw [Matrix.mul_assoc, ← hDiagComm i₀]
      _ = ω := hInvol i₀
  have hfSign (i : M) : f i = 1 ∨ f i = -1 := by
    have h := congrArg Matrix.trace ((hInvol i).symm.trans (hfBoth i i))
    rw [Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one] at h
    exact mul_self_eq_one_iff.mp h.symm
  have hFactor (X : CMatrix M M) :
      J * (ω ⊗ₖ X) * J = ω ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have h := congrFun (congrFun (hBoth X i j) a) b
    rw [hfBoth] at h
    simpa only [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm, mul_assoc, mul_comm] using h
  have hσ' : (2 : ℂ) • σ.matrix - u.matrix = Matrix.diagonal f * u.matrix * Matrix.diagonal f := by
    have h := hσ.symm.trans (hFactor u.matrix)
    have htr (X : CMatrix M M) : partialTraceRight ((ω ⊗ₖ X).submatrix
        (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm) = X := by
      ext x y
      simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      change ctx.ω.matrix.trace * X x y = X x y
      rw [ctx.ω.trace_one, one_mul]
    exact (htr _).symm.trans ((congrArg (fun R : CMatrix (Whole M) (Whole M) =>
      partialTraceRight (R.submatrix (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm)) h).trans (htr _))
  have hσsum : ∑ b : B, (σ.matrix (0,b) (1,b)).re = 0 := by
    have h := congrFun (congrFun hσord (0 : Qubit)) (1 : Qubit)
    change (∑ b : B, σ.matrix (0,b) (1,b)) = _ at h
    rw [diagonalControl, Matrix.diagonal_apply_ne _ (by decide : (0 : Qubit) ≠ 1)] at h
    simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re h
  have hσentry b : (2 : ℂ) * σ.matrix (0,b) (1,b) = (1 + f (0,b) * f (1,b)) * t := by
    have h := congrFun (congrFun hσ' (0,b)) (1,b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul, show ∀ i j, u.matrix i j = t from fun i j => uniformCoherent_apply i j] at h
    linear_combination h
  have htPos : 0 < t.re := htReal
  have hσnonneg b : 0 ≤ (σ.matrix (0,b) (1,b)).re := by
    have h := congrArg Complex.re (hσentry b)
    rcases hfSign (0,b) with hf | hf <;> rcases hfSign (1,b) with hg | hg <;>
      rw [hf,hg] at h <;> norm_num [Complex.mul_re] at h <;> linarith
  have hOpp b : f (0,b) = -f (1,b) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hσnonneg b)).mp hσsum b (Finset.mem_univ b)
    have h := congrArg Complex.re (hσentry b)
    rcases hfSign (0,b) with hf | hf <;> rcases hfSign (1,b) with hg | hg <;>
      rw [hf,hg] at h ⊢ <;> norm_num [Complex.mul_re, hz] at h ⊢ <;> linarith
  refine ⟨f, hfSign, hOpp, hFactor, Ji i₀ * ω, ?_, ?_⟩
  · ext ⟨a,i⟩ ⟨b,j⟩
    have h := congrFun (congrFun (hLeft' (1 : CMatrix M M) i j) a) b
    rw [hfMul] at h
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul] at h ⊢
    by_cases hij : i = j
    · subst j
      simpa [mul_comm] using h
    · simpa [hij] using h
  · intro v hv
    change ω = _ at hv
    let z := star v ⬝ᵥ (Ji i₀).mulVec v
    have hNorm : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← Matrix.trace_vecMulVec, ← hv]
      exact ctx.ω.trace_one
    have hId : ω * ω = ω := by
      rw [hv, Matrix.vecMulVec_mul_vecMulVec, hNorm, one_smul]
    have hSandwich : ω * (Ji i₀ * ω) = z • ω := by
      rw [hv, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
      ext i j
      simp only [z, Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hZ : Ji i₀ * ω = z • ω := by
      calc
        Ji i₀ * ω = Ji i₀ * (ω * ω) := by rw [hId]
        _ = ω * (Ji i₀ * ω) := by
          calc
            _ = (Ji i₀ * ω) * ω := (Matrix.mul_assoc _ _ _).symm
            _ = (ω * Ji i₀) * ω := congrArg (fun A => A * ω) (hDiagComm i₀)
            _ = _ := Matrix.mul_assoc _ _ _
        _ = _ := hSandwich
    have hSq : Ji i₀ * ω * Ji i₀ = (z * z) • ω := by
      rw [hZ, Matrix.smul_mul, ← hDiagComm i₀, hZ, smul_smul]
    have h := congrArg Matrix.trace ((hInvol i₀).symm.trans hSq)
    rw [Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one] at h
    rcases mul_self_eq_one_iff.mp h.symm with hz | hz
    · left; rw [hZ, hz, one_smul]
    · right; rw [hZ, hz, neg_one_smul]


private theorem sign_card {B : Type} [Fintype B] [DecidableEq B]
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    Fintype.card {i : Qubit × B // f i = s} = Fintype.card B := by
  have hsNe : s ≠ -s := by rcases hs with rfl | rfl <;> norm_num
  have hUnique (b : B) (c d : Qubit) (hc : f (c,b) = s) (hd : f (d,b) = s) : c = d := by
    fin_cases c <;> fin_cases d
    · rfl
    · exact (hsNe (hc.symm.trans ((hOpp b).trans (congrArg Neg.neg hd)))).elim
    · exact (hsNe (hd.symm.trans ((hOpp b).trans (congrArg Neg.neg hc)))).elim
    · rfl
  have hExist (b : B) : ∃ c : Qubit, f (c,b) = s := by
    rcases hs with rfl | rfl
    · rcases hf (0,b) with h | h
      · exact ⟨0,h⟩
      · exact ⟨1, by simpa only [neg_neg] using congrArg Neg.neg ((hOpp b).symm.trans h)⟩
    · rcases hf (0,b) with h | h
      · exact ⟨1, by simpa only [neg_neg] using congrArg Neg.neg ((hOpp b).symm.trans h)⟩
      · exact ⟨0,h⟩
  apply Fintype.card_congr (Equiv.ofBijective (fun i : {i : Qubit × B // f i = s} => i.val.2) ?_)
  constructor
  · rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ (h : b = d)
    subst d
    exact Subtype.ext (Prod.ext (hUnique b a c ha hc) rfl)
  · intro b
    obtain ⟨c,hc⟩ := hExist b
    exact ⟨⟨(c,b),hc⟩,rfl⟩

private theorem diagonal_commute_entry {M : Type*} [Fintype M] [DecidableEq M]
    {f : M → ℂ} {A : CMatrix M M} (h : Commute (Matrix.diagonal f) A)
    {i j : M} (hij : A i j ≠ 0) : f i = f j := by
  apply mul_right_cancel₀ hij
  have he := congrFun (congrFun h.eq i) j
  simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (A i j)] using he

private theorem compressedEffect_commutes_of_reflection (ctx : QuantumContext B)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hFactor : ∀ X : CMatrix (Qubit × B) (Qubit × B),
      comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ X) * comparisonReflection ctx =
        ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f)) :
    ∀ k, Commute (Matrix.diagonal f) (compressedEffect ctx.ω.matrix ctx.T k) := by
  let F := Matrix.diagonal f
  let Z := outputOrderSign (M := Qubit × B) Prod.fst
  let J := comparisonReflection ctx
  obtain ⟨_,hU⟩ := ctx.hG_unit _ ctx.hT_mem
  have hLeft : ctx.T * J = Z * ctx.T := by
    change ctx.T * (ctx.Tᴴ * Z * ctx.T) = Z * ctx.T
    calc
      _ = (ctx.T * ctx.Tᴴ) * Z * ctx.T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul]
  have hRight : J * ctx.Tᴴ = ctx.Tᴴ * Z := by
    change ctx.Tᴴ * Z * ctx.T * ctx.Tᴴ = ctx.Tᴴ * Z
    rw [Matrix.mul_assoc (ctx.Tᴴ * Z), hU, Matrix.mul_one]
  intro k
  let D := compressedEffect ctx.ω.matrix ctx.T k
  have hTrace (X : CMatrix (Qubit × B) (Qubit × B)) :
      (D * (F * X * F)).trace = (D * X).trace := by
    have hT : ctx.T * (ctx.ω.matrix ⊗ₖ (F * X * F)) * ctx.Tᴴ =
        Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z := by
      rw [← hFactor X]
      change ctx.T * (J * (ctx.ω.matrix ⊗ₖ X) * J) * ctx.Tᴴ = _
      calc
        _ = (ctx.T * J) * (ctx.ω.matrix ⊗ₖ X) * (J * ctx.Tᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLeft,hRight]; simp only [Matrix.mul_assoc]
    dsimp only [D]
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum, hT]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Z, outputOrderSign, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split <;> ring
  show F * D = D * F
  ext i j
  have hMat : F * matUnit j i * F = (f j * f i) • matUnit j i := by
    ext a b
    simp only [F, matUnit, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul]
    by_cases h : a = j ∧ b = i
    · rcases h with ⟨rfl,rfl⟩
      simp
    · simp [h]
  have h := hTrace (matUnit j i)
  rw [hMat, Matrix.mul_smul, Matrix.trace_smul, trace_mul_matUnit, smul_eq_mul] at h
  have hsq : f j * f j = 1 := mul_self_eq_one_iff.mpr (hf j)
  simp only [F, Matrix.diagonal_mul, Matrix.mul_diagonal]
  calc
    f i * D i j = f j * ((f j * f i) * D i j) := by
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul]
    _ = D i j * f j := by rw [h, mul_comm]

/-- The literal reached comparison provides a diagonal source sign. Its
restriction on each original bus label has one plus and one minus entry.
The weighted intertwining identity records the constraint on the full word. -/
theorem ctx_reached_comparison_sign_commutes_H (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H ∈ actualShadowSubspace ctx) :
    ∃ f : Qubit × Fin rest → ℂ, ∃ F : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
      F = Matrix.diagonal f ∧ (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      Fintype.card {i // f i = 1} = rest ∧ Fintype.card {i // f i = -1} = rest ∧
      (∀ k, Commute F (compressedEffect ctx.ω.matrix ctx.T k)) ∧
      Commute F H ∧ (∀ i j, H i j ≠ 0 → F i i = F j j) ∧
      ∃ K : CMatrix Path Path,
        outputOrderSign Prod.fst * ctx.T *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          ctx.T * (K ⊗ₖ F) ∧
        (∀ v : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec v (star v) →
          K = ctx.ω.matrix ∨ K = -ctx.ω.matrix) := by
  obtain ⟨f, hf, hOpp, hFactor, K, hK, hPure⟩ := comparison_sign_factor ctx
    (reached_comparison_on_positive_orders kappa m hB hG hBg e hOrder ctx hω hT)
  let F := Matrix.diagonal f
  have hD := compressedEffect_commutes_of_reflection ctx f hf hFactor
  have hHF : Commute F H := by
    unfold actualShadowSubspace at hH
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hH
    · rintro A (⟨k,rfl⟩ | h)
      · exact hD k
      · have hA : A = orderProj (B := Fin rest) 0 := h
        subst A
        simp [Commute, SemiconjBy, F, orderProj, Matrix.diagonal_mul_diagonal, mul_comm]
    · simp
    · intro A D _ _ hA hD'
      show F * (A + D) = (A + D) * F
      rw [Matrix.mul_add, Matrix.add_mul, hA.eq, hD'.eq]
    · intro r A _ hA
      show F * (r • A) = (r • A) * F
      rw [Matrix.mul_smul, Matrix.smul_mul, hA.eq]
  refine ⟨f,F,rfl,hf,hOpp,?_,?_,hD,hHF,?_,K,?_,hPure⟩
  · simpa using sign_card f hf hOpp 1 (Or.inl rfl)
  · simpa using sign_card f hf hOpp (-1) (Or.inr rfl)
  · intro i j hij
    simpa [F] using diagonal_commute_entry hHF hij
  · obtain ⟨_, hu⟩ := ctx.hG_unit _ ctx.hT_mem
    rw [← hK]
    change _ = ctx.T * ((ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T) * _)
    calc
      _ = ((ctx.T * ctx.Tᴴ) * (outputOrderSign Prod.fst * ctx.T)) * _ := by rw [hu, one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]

omit [Nonempty B] in
/-- A connected graph component injects into one of the two balanced source
sign sectors via its original bus label. -/
theorem ctx_strictB2_component_subset_signSector
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (hComm : Commute (Matrix.diagonal f) H)
    (c : GraphComp H hH) :
    (∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ i, compOf H hH i = c → f i = s) ∧
      Fintype.card {i // compOf H hH i = c} ≤ Fintype.card B := by
  obtain ⟨i, rfl⟩ := compOf_surjective H hH c
  have hPathConst (a b : Qubit × B) (hPath : graphReach H a b) : f a = f b := by
    induction hPath with
    | refl => rfl
    | tail _ hEdge ih => exact ih.trans (diagonal_commute_entry hComm hEdge.2)
  have hSame (j : Qubit × B) (hj : compOf H hH j = compOf H hH i) : f j = f i :=
    hPathConst j i ((compOf_eq_iff H hH j i).mp hj)
  refine ⟨⟨f i,hf i,hSame⟩,?_⟩
  rw [← sign_card f hf hOpp (f i) (hf i)]
  exact Fintype.card_le_of_injective (fun j : {j // compOf H hH j = compOf H hH i} =>
    (⟨j.val,hSame j.val j.property⟩ : {j // f j = f i}))
    (fun _ _ he => Subtype.ext (congrArg (fun t : {j // f j = f i} => t.val) he))

/-- The opposite signs of the two orders at any bus label obstruct global
connectedness on the whole native carrier. -/
theorem ctx_reached_comparison_not_connected
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (hComm : Commute (Matrix.diagonal f) H) :
    ¬ IsConnectedGraph H := by
  intro hConn
  let b : B := Classical.arbitrary B
  have he : compOf H hH (0,b) = compOf H hH (1,b) :=
    (compOf_eq_iff H hH _ _).mpr (hConn _ _)
  obtain ⟨⟨s, hsSign, hs⟩, _⟩ := ctx_strictB2_component_subset_signSector H hH f hf hOpp hComm
    (compOf H hH (1,b))
  have h := ((hs (0,b) he).symm.trans (hOpp b)).trans (congrArg Neg.neg (hs (1,b) rfl))
  rcases hsSign with rfl | rfl <;> norm_num at h

omit [Nonempty B] in
/-- With only one bus label every component is a singleton. -/
theorem ctx_strictB2_cardB_eq_one_false
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (hComm : Commute (Matrix.diagonal f) H)
    (hCard : Fintype.card B = 1) : False := by
  obtain ⟨c,hc⟩ := exists_nonisolated_comp_of_H_ne_zero H hH hDiag hNe
  have he := (ctx_strictB2_component_subset_signSector H hH f hf hOpp hComm c).2
  omega

omit [Nonempty B] in
/-- A component with at least three labels requires at least three original
bus labels and therefore at least six native mediator labels. -/
theorem ctx_strictB2_cardB_ge_three_of_component
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (hComm : Commute (Matrix.diagonal f) H)
    (c : GraphComp H hH) (hc : 3 ≤ Fintype.card {i // compOf H hH i = c}) :
    3 ≤ Fintype.card B ∧ 6 ≤ Fintype.card (Qubit × B) := by
  have h := hc.trans (ctx_strictB2_component_subset_signSector H hH f hf hOpp hComm c).2
  refine ⟨h,?_⟩
  rw [Fintype.card_prod, show Fintype.card Qubit = 2 from Fintype.card_fin 2]
  omega

/-- The extraction in `quantum_model_to_context` with its chosen shared
layout retained in the conclusion. The physical comparison uses this same
layout to identify output order and the original bus. -/
theorem quantum_model_to_context_with_native_layout (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa)) (hG : ShadowGPredicate m)
    (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QuantumContext (Fin rest)) (wordLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e ∧ ctx.ω = m.point.matter ∧
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) ∧
        localCircuit wordLetters = ctx.T ∧
        ctx.T = reindexedCircuit m e m.core.word ∧
        partialTraceRight
          (ctx.T *
            (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
            ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨rest, e, hOrder, hTempCirc⟩ := hData.shared_word
  have hrest : 0 < rest := shared_rest_pos m e
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have htempKnown : temporalKnown (OriginalDisjointControl.row kappa) := by
    change (Tri.pos : Tri) ≠ .unknown; decide
  have hZych : ZychPrimitiveLaw m.temporal := (hB.2.1.2.2.2.1 htempKnown).1
  have hTO : temporalCompatible .pos m := hB.2.2.2.2.1
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ := hB.1.2.1.2.1
  have hLA_unit : ∀ c, (localBranchA m.temporal c)ᴴ * localBranchA m.temporal c = 1 ∧
      localBranchA m.temporal c * (localBranchA m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ * (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 ∧ _
      have h1 : (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ * (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b1.matrixᴴ,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal,
          Matrix.one_mul, show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ * (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 ∧ _
      have h1 : (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ * (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a1.matrixᴴ,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal,
          Matrix.one_mul, show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hLB_unit : ∀ c, (localBranchB m.temporal c)ᴴ * localBranchB m.temporal c = 1 ∧
      localBranchB m.temporal c * (localBranchB m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ * (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 ∧ _
      have h1 : (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ * (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b2.matrixᴴ,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal,
          Matrix.one_mul, show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ * (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 ∧ _
      have h1 : (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ * (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a2.matrixᴴ,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal,
          Matrix.one_mul, show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hD_eq : reindexedCircuit m e m.temporalWord =
      sharedTemporalOp (B := Fin rest) (localBranchA m.temporal) (localBranchB m.temporal) := by
    ext ⟨⟨a1, b1⟩, ⟨c1, s1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, s2⟩⟩
    simp only [reindexedCircuit, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, hTempCirc, sharedLayout, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodComm_apply, Equiv.apply_symm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
      hZych.1, ControlledSchur.controlled, Matrix.one_apply, sharedTemporalOp, Matrix.sum_apply,
      orderProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single c1]
    · by_cases hc : c1 = c2 <;> by_cases hs : s1 = s2
      · subst hc; subst hs
        simp [orderBranch_eq_kronecker, Matrix.kroneckerMap_apply]
      · subst hc; simp [hs]
      · simp [hc]
      · simp [hc]
    · intro c _ hcc1
      by_cases h1 : (c1, s1) = (c2, s2)
      · simp [Ne.symm hcc1]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ c1)).elim
  let ctx : QuantumContext (Fin rest) :=
    { ω := m.point.matter
      hSep := hData.matter_separable
      LA := localBranchA m.temporal
      LB := localBranchB m.temporal
      hLA_unit := hLA_unit
      hLB_unit := hLB_unit
      hLA_sim := ⟨m.temporal.a1.matrix, m.temporal.a1.legal, mul_eq_one_comm.mp m.temporal.a1.legal, by
        change m.temporal.a1.matrix * m.temporal.b1.matrix =
          m.temporal.a1.matrix * (m.temporal.b1.matrix * m.temporal.a1.matrix) * m.temporal.a1.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a1.legal, Matrix.mul_one]⟩
      hLB_sim := ⟨m.temporal.a2.matrix, m.temporal.a2.legal, mul_eq_one_comm.mp m.temporal.a2.legal, by
        change m.temporal.a2.matrix * m.temporal.b2.matrix =
          m.temporal.a2.matrix * (m.temporal.b2.matrix * m.temporal.a2.matrix) * m.temporal.a2.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a2.legal, Matrix.mul_one]⟩
      hTO_not_prop := toPlus_branches_not_proportional m hTO hZych hData.matter_separable
      hTO_not_same_ray_A := fun u τ hτ hω hSame =>
        toPlus_not_same_ray_A m hTO hZych u τ hτ hω hSame
      hTO_not_same_ray_B := fun σ v hσ hω hSame =>
        toPlus_not_same_ray_B m hTO hZych σ v hσ hω hSame
      G := Set.range (signedCircuit m e)
      hG_unit := by rintro _ ⟨s, rfl⟩; exact signedCircuit_unitary m e s
      hG_one := ⟨[], rfl⟩
      hG_mul := by
        rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
        exact ⟨s₂ ++ s₁, signedCircuit_append m e s₂ s₁⟩
      hG_adj := by
        rintro _ ⟨s, rfl⟩
        exact ⟨s.reverse.map fun p => (p.1, !p.2), signedCircuit_inv m e s⟩
      hD_mem := ⟨m.temporalWord.map fun c => (c, true), by
        rw [signedCircuit_all_true, hD_eq]⟩
      T := reindexedCircuit m e m.core.word
      hT_mem := ⟨m.core.word.map fun c => (c, true), by rw [signedCircuit_all_true]⟩
      hAnn := by
        rintro _ ⟨s, rfl⟩ X hX
        exact quantum_signed_word_annihilation m e hData.direct_none hBg hData.mediator_free
          hOrder hMatterSel hTargetSel hData.dynamics_through_G s X hX }
  let mkLetter : Fin m.core.primitiveCount → LocalLetter (Fin rest) := fun c =>
    let U := (m.core.alphabet.operation c).submatrix
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
    match m.core.alphabet.lab c with
    | .a => .siteA U
    | .b => .siteB U
  have hmkLetter : ∀ c : Fin m.core.primitiveCount,
      (mkLetter c).toMatrix = reindexedCircuit m e [c] := by
    intro c
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    dsimp only [mkLetter]
    simp only [reindexedCircuit, ProcessEmbedding.circuit, Matrix.one_mul,
      ProcessEmbedding.globalOperation]
    cases m.core.alphabet.lab c <;>
      simp [LocalLetter.toMatrix, localLiftA, localLiftB, agLayout, bgLayout,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hCirc : localCircuit (m.core.word.map mkLetter) = reindexedCircuit m e m.core.word := by
    induction m.core.word with
    | nil =>
      simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
    | cons c u ih =>
      simp only [List.map_cons, localCircuit, ih, hmkLetter c]
      have hsplit : c :: u = [c] ++ u := rfl
      rw [hsplit, reindexedCircuit_append]
  refine ⟨rest, hrest, e, ctx, m.core.word.map mkLetter, hOrder, rfl, ?_, hCirc, rfl, ?_⟩
  · intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    rw [hmkLetter c]
    exact ⟨[(c, true)], by simp [signedCircuit]⟩
  · have hNative := native_reindex_eq m e hData.direct_none m.point
    ext a b
    change (∑ i : Qubit × Fin rest,
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) (a,i) (b,i)) =
      ∑ i : Fin m.core.mediatorSize, (nativeOutput m.core m.point).matrix (a,i) (b,i)
    rw [show ctx.T = reindexedCircuit m e m.core.word from rfl,
      show ctx.ω = m.point.matter from rfl, ← hNative]
    exact Equiv.sum_comp e.symm (fun i => (nativeOutput m.core m.point).matrix (a,i) (b,i))

private theorem sum_over_embedding_of_support {M I : Type*} [Fintype M] [Fintype I]
    (e : I ↪ M) (f : M → ℂ) (hf : ∀ i ∉ Set.range e, f i = 0) :
    ∑ i, f i = ∑ i, f (e i) := by
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
  rintro ⟨k, rfl⟩
  exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)

/-- Restrict the input and output mediator coordinates of an actual word. -/
def componentRestriction {M I O : Type*} (eIn : I ↪ M) (eOut : O ↪ M)
    (W : CMatrix (Whole M) (Whole M)) : CMatrix (Whole O) (Whole I) :=
  fun p q => W (p.1, eOut p.2) (q.1, eIn q.2)

/-- Restrictions compose through the same intermediate coordinates when the
first leg sends the full input component into those coordinates. -/
theorem componentRestriction_mul {M I J O : Type*} [Fintype M] [Fintype J]
    (eIn : I ↪ M) (eMid : J ↪ M) (eOut : O ↪ M) (V W : CMatrix (Whole M) (Whole M))
    (hW : ∀ (p q : Path) (j : M) (k : I),
      j ∉ Set.range eMid → W (p,j) (q,eIn k) = 0) :
    componentRestriction eIn eOut (V * W) =
      componentRestriction eMid eOut V * componentRestriction eIn eMid W := by
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [componentRestriction, Matrix.mul_apply]
  rw [Fintype.sum_prod_type (f := fun x : Whole M => _),
    Fintype.sum_prod_type (f := fun x : Whole J => _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  apply sum_over_embedding_of_support eMid
  intro k hk
  rw [hW r q k j hk, mul_zero]

private theorem componentRestriction_isometry {M I O : Type*}
    [Fintype M] [Fintype O] [DecidableEq M] [DecidableEq I]
    (eIn : I ↪ M) (eOut : O ↪ M) (W : CMatrix (Whole M) (Whole M))
    (hU : Wᴴ * W = 1)
    (hW : ∀ (p q : Path) (j : M) (k : I),
      j ∉ Set.range eOut → W (p,j) (q,eIn k) = 0) :
    (componentRestriction eIn eOut W)ᴴ * componentRestriction eIn eOut W = 1 := by
  ext ⟨p,i⟩ ⟨q,j⟩
  have he := congrFun (congrFun hU (p,eIn i)) (q,eIn j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at he ⊢
  rw [Fintype.sum_prod_type (f := fun x : Whole M => _)] at he
  rw [Fintype.sum_prod_type (f := fun x : Whole O => _)]
  have heq : (∑ r : Path, ∑ m : M, star (W (r,m) (p,eIn i)) * W (r,m) (q,eIn j)) =
      ∑ r : Path, ∑ m : O, star (W (r,eOut m) (p,eIn i)) * W (r,eOut m) (q,eIn j) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    apply sum_over_embedding_of_support eOut
    intro m hm
    rw [hW r q m j hm, mul_zero]
  rw [heq] at he
  simpa [componentRestriction, Matrix.one_apply, eIn.injective.eq_iff] using he

private def extendComponentProbe {M I : Type*} [Nonempty I] (e : I ↪ M)
    (X : CMatrix I I) : CMatrix M M :=
  fun i j => if i ∈ Set.range e ∧ j ∈ Set.range e then
    X (Function.invFun e i) (Function.invFun e j) else 0

private theorem extendComponentProbe_submatrix {M I : Type*} [Nonempty I] (e : I ↪ M)
    (X : CMatrix I I) : (extendComponentProbe e X).submatrix e e = X := by
  ext i j
  have hInv := Function.leftInverse_invFun e.injective
  simp [Matrix.submatrix_apply, extendComponentProbe, hInv i, hInv j]

private theorem extendComponentProbe_support {M I : Type*} [Nonempty I] (e : I ↪ M)
    (X : CMatrix I I) (i j : M)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) : extendComponentProbe e X i j = 0 := by
  rcases h with hi | hj
  · simp [extendComponentProbe, hi]
  · simp [extendComponentProbe, hj]

private theorem trace_mul_extendComponentProbe {M I : Type*} [Fintype M] [Fintype I] [Nonempty I]
    (e : I ↪ M) (H : CMatrix M M) (X : CMatrix I I) :
    Matrix.trace (H * extendComponentProbe e X) = Matrix.trace (H.submatrix e e * X) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_over_embedding_of_support e]
  · apply Finset.sum_congr rfl
    intro j _
    rw [sum_over_embedding_of_support e]
    · apply Finset.sum_congr rfl
      intro i _
      rw [show extendComponentProbe e X (e i) (e j) = X i j from
        congrFun (congrFun (extendComponentProbe_submatrix e X) i) j]
      rfl
    · intro i hi
      rw [extendComponentProbe_support e X _ _ (Or.inl hi), mul_zero]
  · intro j hj
    exact Finset.sum_eq_zero fun i _ => by
      rw [extendComponentProbe_support e X _ _ (Or.inr hj), mul_zero]

private theorem componentRestriction_conj_entry {M I O : Type*} [Fintype M] [Fintype I]
    (eIn : I ↪ M) (eOut : O ↪ M) (W : CMatrix (Whole M) (Whole M))
    (ω : CMatrix Path Path) (X : CMatrix M M)
    (hSupp : ∀ i j, i ∉ Set.range eIn ∨ j ∉ Set.range eIn → X i j = 0)
    (p q : Path) (i j : O) :
    (W * (ω ⊗ₖ X) * Wᴴ) (p, eOut i) (q, eOut j) =
      (componentRestriction eIn eOut W * (ω ⊗ₖ X.submatrix eIn eIn) *
        (componentRestriction eIn eOut W)ᴴ) (p, i) (q, j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, componentRestriction, Matrix.submatrix_apply]
  simp_rw [Fintype.sum_prod_type (f := fun y : Path × M => _),
    Fintype.sum_prod_type (f := fun y : Path × I => _)]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_over_embedding_of_support eIn]
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [sum_over_embedding_of_support eIn]
    intro n hn
    rw [hSupp n _ (Or.inl hn), mul_zero, mul_zero]
  · intro k hk
    have hzero : (∑ r : Path, ∑ n : M,
        W (p, eOut i) (r, n) * (ω r t * X n k)) = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ => by
        rw [hSupp n k (Or.inr hk), mul_zero, mul_zero]
    rw [hzero, zero_mul]

/-- A restricted terminal product has the same matter marginal for every
input supported on the declared component. -/
theorem componentRestriction_partialTrace_eq {M I O : Type*}
    [Fintype M] [Fintype I] [Fintype O]
    (eIn : I ↪ M) (eOut : O ↪ M) (W : CMatrix (Whole M) (Whole M))
    (hW : ∀ (p q : Path) (j : M) (k : I),
      j ∉ Set.range eOut → W (p, j) (q, eIn k) = 0)
    (ω : CMatrix Path Path) (ρM : CMatrix M M)
    (hSupp : ∀ j k, j ∉ Set.range eIn ∨ k ∉ Set.range eIn → ρM j k = 0) :
    let W₂ := componentRestriction eIn eOut W
    partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ) =
      partialTraceRight (W₂ * (ω ⊗ₖ ρM.submatrix eIn eIn) * W₂ᴴ) := by
  intro W₂
  ext p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply]
  simp_rw [Fintype.sum_prod_type (f := fun y : Path × M => _),
    Fintype.sum_prod_type (f := fun y : Path × I => _)]
  rw [sum_over_embedding_of_support eOut]
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro t _
    rw [sum_over_embedding_of_support eIn]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sum_over_embedding_of_support eIn]
      · rfl
      · intro n hn
        rw [hSupp n (eIn j) (Or.inl hn), mul_zero, mul_zero]
    · intro j hj
      have hzero : (∑ r : Path, ∑ n : M,
          W (p, eOut k) (r, n) * (ω r t * ρM n j)) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ => by
          rw [hSupp n j (Or.inr hj), mul_zero, mul_zero]
      rw [hzero, zero_mul]
  · intro k hk
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ Set.range eIn
    · obtain ⟨r, rfl⟩ := hj
      rw [hW q t k r hk, star_zero, mul_zero]
    · have hzero : (∑ r : Path, ∑ n : M,
          W (p, k) (r, n) * (ω r t * ρM n j)) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ => by
          rw [hSupp n j (Or.inr hj), mul_zero, mul_zero]
      rw [hzero, zero_mul]

/-- The original kernel annihilation law descends along a directed restriction.
The destination retains its native population labels. -/
theorem ctx_componentRestriction_annihilation
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    {I O : Type*} [Fintype I] [Nonempty I] [Fintype O]
    (eIn : I ↪ Qubit × B) (eOut : O ↪ Qubit × B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (hSupport : ∀ (p q : Path) (j : Qubit × B) (k : I),
      j ∉ Set.range eOut → W (p,j) (q,eIn k) = 0)
    (X : CMatrix I I) (hDiag : ∀ i, X i i = 0)
    (hTr : Matrix.trace (H.submatrix eIn eIn * X) = 0) :
    let Y := componentRestriction eIn eOut W * (ctx.ω.matrix ⊗ₖ X) *
      (componentRestriction eIn eOut W)ᴴ
    partialTraceRight Y = 0 ∧ ∀ k : O, ∑ p : Path, Y (p,k) (p,k) = 0 := by
  intro Y
  let X₀ := extendComponentProbe eIn X
  have hsub : X₀.submatrix eIn eIn = X := extendComponentProbe_submatrix eIn X
  have hsupp := extendComponentProbe_support eIn X
  have hker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀ := by
    apply (hKern X₀).mpr
    refine ⟨?_, (trace_mul_extendComponentProbe eIn H X).trans hTr⟩
    intro i
    by_cases hi : i ∈ Set.range eIn
    · obtain ⟨j, rfl⟩ := hi
      exact (congrFun (congrFun hsub j) j).trans (hDiag j)
    · exact hsupp i i (Or.inl hi)
  obtain ⟨hMatter,hPop⟩ := ctx.hAnn W hW X₀ hker
  constructor
  · have he := componentRestriction_partialTrace_eq eIn eOut W hSupport ctx.ω.matrix X₀ hsupp
    dsimp only at he
    rw [hMatter, hsub] at he
    exact he.symm
  · intro k
    have hp := hPop (eOut k)
    rw [compressedEffect_trace_eq_diag_sum] at hp
    convert hp using 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have he := componentRestriction_conj_entry eIn eOut W ctx.ω.matrix X₀ hsupp p p k k
    rw [hsub] at he
    exact he.symm

/-- Restrict just the source component of the full terminal circuit. The
destination can be the full native mediator, which also covers mixing. -/
theorem ctx_terminal_component_restriction (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (c : GraphComp H hH)
    {O : Type*} [Fintype O]
    (eOut : O ↪ Qubit × B)
    (hSupport : ∀ (p q : Path) (j : Qubit × B) (k : {i // compOf H hH i = c}),
      j ∉ Set.range eOut → ctx.T (p,j) (q,k.val) = 0)
    (ρ : Density (Qubit × B)) :
    let eIn : {i // compOf H hH i = c} ↪ Qubit × B := ⟨Subtype.val, Subtype.val_injective⟩
    let V := componentRestriction eIn eOut ctx.T
    Vᴴ * V = 1 ∧
      terminalMatter ctx (componentBlock (compOf H hH) c ρ.matrix) =
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ.matrix.submatrix eIn eIn) * Vᴴ) := by
  intro eIn V
  refine ⟨componentRestriction_isometry eIn eOut ctx.T (ctx.hG_unit _ ctx.hT_mem).1 hSupport, ?_⟩
  let X := componentBlock (compOf H hH) c ρ.matrix
  have hRange (i : Qubit × B) : i ∈ Set.range eIn ↔ compOf H hH i = c := by
    constructor
    · rintro ⟨j,rfl⟩
      exact j.property
    · intro hi
      exact ⟨⟨i,hi⟩,rfl⟩
  have hSupp : ∀ i j, i ∉ Set.range eIn ∨ j ∉ Set.range eIn → X i j = 0 := by
    intro i j hij
    dsimp only [X]
    rw [componentBlock_apply]
    exact if_neg (fun h => hij.elim (fun hi => hi ((hRange i).mpr h.1))
      (fun hj => hj ((hRange j).mpr h.2)))
  have hSub : X.submatrix eIn eIn = ρ.matrix.submatrix eIn eIn := by
    ext i j
    simp only [X, Matrix.submatrix_apply, componentBlock_apply]
    exact if_pos ⟨i.property,j.property⟩
  have he := componentRestriction_partialTrace_eq eIn eOut ctx.T hSupport ctx.ω.matrix X hSupp
  dsimp only at he
  rw [hSub] at he
  exact he


/-- On the two-label literal carrier, the extracted shadow is diagonal. -/
theorem quantum_model_two_labels_isDiagonalB1 (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hSize : m.core.mediatorSize = 2) :
    ∃ (e : Fin m.core.mediatorSize ≃ Qubit × Fin 1)
      (ctx : QuantumContext (Fin 1)) (word : List (LocalLetter (Fin 1))),
      m.core.order = .shared 1 e ∧ ctx.ω = m.point.matter ∧
      (∀ l ∈ word, l.toMatrix ∈ ctx.G) ∧ localCircuit word = ctx.T ∧
      ctx.T = reindexedCircuit m e m.core.word ∧
      (nativeOutput m.core m.point).marginalRight.matrix =
        terminalMatter ctx (m.point.mediator.reindex e).matrix ∧ IsDiagonalB1 ctx := by
  obtain ⟨rest, hrest, e, ctx, word, hOrder, hω, hMem, hWord, hT, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  have hr := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, hSize] at hr
  have hr1 : rest = 1 := by omega
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hDiagCtx : IsDiagonalB1 ctx := by
    rcases quantum_shadow_dichotomy ctx with hD | ⟨H,hH,hDiag,hNe,hSpan,_,_⟩
    · exact hD
    · have hMemH : H ∈ actualShadowSubspace ctx := by
        rw [hSpan]
        exact (le_sup_right : Submodule.span ℝ {H} ≤ _ ) (Submodule.subset_span (Set.mem_singleton H))
      obtain ⟨f,F,rfl,hf,hOpp,_,_,_,hComm,_,_⟩ :=
        ctx_reached_comparison_sign_commutes_H kappa m hB hG hBg e hOrder ctx hω hT H hMemH
      exact (ctx_strictB2_cardB_eq_one_false H hH hDiag hNe f hf hOpp hComm
        ((Fintype.card_fin rest).trans hr1)).elim
  subst rest
  exact ⟨e,ctx,word,hOrder,hω,hMem,hWord,hT,hOut.symm,hDiagCtx⟩

/-- Opposite source signs have zero mixed readout for every admitted word.
For the terminal word this is simultaneous matter and population
orthogonality of the corresponding weighted input columns. -/
theorem ctx_cross_sign_annihilation (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (f : Qubit × B → ℂ)
    (hComm : Commute (Matrix.diagonal f) H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i j : Qubit × B) (hij : f i ≠ f j) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ) = 0 ∧
      (∀ k, compressedEffect ctx.ω.matrix W k i j = 0) := by
  have hH : H i j = 0 := by
    by_contra hn
    exact hij (diagonal_commute_entry hComm hn)
  have hn : j ≠ i := fun h => hij (congrArg f h.symm)
  have hX := (hKern (matUnit j i)).mpr ⟨fun l => by
    simp [matUnit, show ¬ (l = j ∧ l = i) from fun h => hn (h.1.symm.trans h.2)],
    by rwa [trace_mul_matUnit]⟩
  obtain ⟨hMatter,hPop⟩ := ctx.hAnn W hW _ hX
  exact ⟨hMatter, fun k => by simpa only [trace_mul_matUnit] using hPop k⟩

private theorem compressedEffect_zero_of_column
    {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M))
    (k i j : M) (hZero : ∀ p q : Path, W (p,k) (q,i) = 0) :
    compressedEffect ω W k i j = 0 := by
  unfold compressedEffect
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [Matrix.mul_apply]
  suffices hz : ∑ x : Whole M,
      (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ))) (q,i) x *
        W x (p,j) = 0 by rw [hz, mul_zero]
  refine Finset.sum_eq_zero fun ⟨r,l⟩ _ => ?_
  rw [Matrix.mul_apply]
  suffices hz : ∑ x : Whole M, Wᴴ (q,i) x *
      ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) x (r,l) = 0 by
    rw [hz, zero_mul]
  refine Finset.sum_eq_zero fun ⟨s,m⟩ _ => ?_
  by_cases hm : m = k
  · subst m
    simp [Matrix.conjTranspose_apply, hZero]
  · simp [Matrix.kroneckerMap_apply, Ne.symm hm]

/-- When the shadow has an edge in the chosen component and another outside
it, the full terminal word cannot transport this single component and its
complement to disjoint native coordinate sets. -/
theorem ctx_strictB2_terminal_no_separate_component_transport
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH)
    (a b u v : Qubit × B) (hab : H a b ≠ 0) (huv : H u v ≠ 0)
    (ha : compOf H hH a = c) (hu : compOf H hH u ≠ c)
    (out : Set (Qubit × B))
    (hTransport : ∀ (p q : Path) (k i : Qubit × B),
      (compOf H hH i = c ↔ k ∈ out) ∨ ctx.T (p,k) (q,i) = 0) :
    False := by
  have hNe : H ≠ 0 := fun e => hab (by rw [e]; rfl)
  have hab' : a ≠ b := fun e => hab (e ▸ hDiag b)
  have huv' : u ≠ v := fun e => huv (e ▸ hDiag v)
  have hDiagD (k i j : Qubit × B) (hij : i ≠ j) :
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    obtain ⟨d,z,hDz⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern ctx.T ctx.hT_mem k
    have hCoeff {x y : Qubit × B} (hxy : x ≠ y) :
        compressedEffect ctx.ω.matrix ctx.T k x y = (z : ℂ) * H x y := by
      rw [hDz]
      simp [Matrix.diagonal_apply_ne _ hxy, Matrix.smul_apply]
    have hz : (z : ℂ) = 0 := by
      by_cases hk : k ∈ out
      · have he := compressedEffect_zero_of_column ctx.ω.matrix ctx.T k u v
          (fun p q => (hTransport p q k u).resolve_left (fun he => hu (he.mpr hk)))
        exact (mul_eq_zero.mp ((hCoeff huv').symm.trans he)).resolve_right huv
      · have he := compressedEffect_zero_of_column ctx.ω.matrix ctx.T k a b
          (fun p q => (hTransport p q k a).resolve_left (fun he => hk (he.mp ha)))
        exact (mul_eq_zero.mp ((hCoeff hab').symm.trans he)).resolve_right hab
    rw [hCoeff hij, hz, zero_mul]
  have hB1 := (isDiagonalB1_iff_effects_diag ctx).mpr hDiagD
  exact hab (by simpa only [trace_mul_matUnit] using ((hKern _).mp (hB1 b a hab'.symm)).2)

open HeadlineShadowGQuantumB2Ge3Master

/-- A localized sector-monomial certificate pays zero negativity on the
chosen component of the original terminal word. -/
theorem ctx_terminal_component_ppt_of_localizedSectorMonomial
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (c : GraphComp H hH)
    {S : Type} [Fintype S] [DecidableEq S]
    (P_in P_out : S → CMatrix (Qubit × B) (Qubit × B))
    (hIn : ∑ s : S, P_in s = componentProj (compOf H hH) c)
    (hOutH : ∀ s, (P_out s)ᴴ = P_out s)
    (hOutO : ∀ s t, s ≠ t → P_out s * P_out t = 0)
    (hLoc : IsCompLocalizedSectorMonomial P_in P_out ctx.T)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose
      (terminalMatter ctx (componentBlock (compOf H hH) c ρ.matrix))).PosSemidef := by
  rw [terminalMatter, hω]
  exact isPSDProductSum_ppt (componentBlock_fullword_localizedSectorMonomial_sep
    (compOf H hH) c P_in P_out hIn hOutH hOutO ctx.T hLoc w hw ρ.matrix ρ.positive)


private theorem compressedEffect_zero_of_order_mismatch (ctx : QuantumContext B)
    (f : Qubit × B → ℂ) (κ : ℂ)
    (hZ : outputOrderSign Prod.fst * ctx.T *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      ctx.T * ((κ • ctx.ω.matrix) ⊗ₖ Matrix.diagonal f))
    (k i j : Qubit × B) (hMismatch : (if k.1 = 0 then (1 : ℂ) else -1) ≠ κ * f i) :
    compressedEffect ctx.ω.matrix ctx.T k j i = 0 := by
  let X := matUnit i j
  let F := Matrix.diagonal f
  let Z := outputOrderSign (M := Qubit × B) Prod.fst
  have hFX : F * X = f i • X := by
    ext a b
    simp only [F, X, matUnit, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases ha : a = i
    · subst a; rfl
    · simp [ha]
  have hMul (A : CMatrix Path Path) (D : CMatrix (Qubit × B) (Qubit × B)) :
      (A ⊗ₖ D) * ((1 : CMatrix Path Path) ⊗ₖ X) = A ⊗ₖ (D * X) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hZX :
      Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X)) = (κ * f i) • (ctx.T * (ctx.ω.matrix ⊗ₖ X)) := by
    have h := congrArg (fun A : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) =>
      A * ((1 : CMatrix Path Path) ⊗ₖ X)) hZ
    change (Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) *
        ((1 : CMatrix Path Path) ⊗ₖ X) =
      (ctx.T * ((κ • ctx.ω.matrix) ⊗ₖ F)) * ((1 : CMatrix Path Path) ⊗ₖ X) at h
    rw [Matrix.mul_assoc (Z * ctx.T), hMul, one_mul, Matrix.mul_assoc ctx.T, hMul, hFX,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_smul,
      Matrix.mul_assoc] at h
    exact h
  let R := ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ
  have hZR : Z * R = (κ * f i) • R := by
    change Z * ((ctx.T * (ctx.ω.matrix ⊗ₖ X)) * ctx.Tᴴ) = _
    rw [← Matrix.mul_assoc, hZX, Matrix.smul_mul]
  have hr (p : Path) : R (p,k) (p,k) = 0 := by
    have h := congrFun (congrFun hZR (p,k)) (p,k)
    simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h
    by_contra hr
    exact hMismatch (mul_right_cancel₀ hr h)
  rw [← trace_mul_matUnit (compressedEffect ctx.ω.matrix ctx.T k) i j,
    compressedEffect_trace_eq_diag_sum]
  exact Finset.sum_eq_zero fun p _ => hr p

private theorem shadow_edges_same_sign_of_single_matter_sign (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (f : Qubit × B → ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (hZ : outputOrderSign Prod.fst * ctx.T *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      ctx.T * ((κ • ctx.ω.matrix) ⊗ₖ Matrix.diagonal f))
    (a b u v : Qubit × B) (hab : H a b ≠ 0) (huv : H u v ≠ 0) : f a = f u := by
  by_contra hDiff
  have hNe : H ≠ 0 := fun e => hab (by rw [e]; rfl)
  have hab' : a ≠ b := fun e => hab (e ▸ hDiag b)
  have huv' : u ≠ v := fun e => huv (e ▸ hDiag v)
  have hFlip (i j : Qubit × B) (hij : H i j ≠ 0) : H j i ≠ 0 := by
    intro hz
    have h := congrFun (congrFun hH.eq i) j
    exact hij (by simpa [Matrix.conjTranspose_apply, hz] using h.symm)
  have hDiagD (k i j : Qubit × B) (hij : i ≠ j) :
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    obtain ⟨d,z,hDz⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern ctx.T ctx.hT_mem k
    have hCoeff {x y : Qubit × B} (hxy : x ≠ y) :
        compressedEffect ctx.ω.matrix ctx.T k x y = (z : ℂ) * H x y := by
      rw [hDz]
      simp [Matrix.diagonal_apply_ne _ hxy, Matrix.smul_apply]
    have hz : (z : ℂ) = 0 := by
      by_cases ha : (if k.1 = 0 then (1 : ℂ) else -1) = κ * f a
      · have hu : (if k.1 = 0 then (1 : ℂ) else -1) ≠ κ * f u := by
          rw [ha]
          exact fun he => hDiff (mul_left_cancel₀ hκ he)
        exact (mul_eq_zero.mp ((hCoeff huv'.symm).symm.trans
          (compressedEffect_zero_of_order_mismatch ctx f κ hZ k u v hu))).resolve_right
          (hFlip _ _ huv)
      · exact (mul_eq_zero.mp ((hCoeff hab'.symm).symm.trans
          (compressedEffect_zero_of_order_mismatch ctx f κ hZ k a b ha))).resolve_right
          (hFlip _ _ hab)
    rw [hCoeff hij, hz, zero_mul]
  have hB1 := (isDiagonalB1_iff_effects_diag ctx).mpr hDiagD
  exact hab (by simpa only [trace_mul_matUnit] using ((hKern _).mp (hB1 b a hab'.symm)).2)

/-- A pure fixed matter preparation occupies a single matter comparison
sign. Strict B2 edges must then all lie in the same source sign sector. -/
theorem ctx_reached_pure_matter_edges_same_sign (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian)
    (hMemH : H ∈ actualShadowSubspace ctx) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (v : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec v (star v)) :
    ∃ f : Qubit × Fin rest → ℂ, (∀ i, f i = 1 ∨ f i = -1) ∧
      (∀ b, f (0,b) = -f (1,b)) ∧ Commute (Matrix.diagonal f) H ∧
      ∀ a b u v, H a b ≠ 0 → H u v ≠ 0 → f a = f u := by
  obtain ⟨f,F,rfl,hf,hOpp,_,_,_,hComm,_,K,hK,hKpure⟩ :=
    ctx_reached_comparison_sign_commutes_H kappa m hB hG hBg e hOrder ctx hω hT H hMemH
  refine ⟨f,hf,hOpp,hComm,?_⟩
  rcases hKpure v hPure with h | h
  · apply shadow_edges_same_sign_of_single_matter_sign ctx H hH hDiag hKern f 1 one_ne_zero
    simpa [h] using hK
  · apply shadow_edges_same_sign_of_single_matter_sign ctx H hH hDiag hKern f (-1) (by norm_num)
    simpa [h] using hK


/-!
## Exact local-alphabet and temporal controls

For the eight-label triangle above let `V = P U` and take the square root
`Q` from the spectrum `1,i,-1,-i` with roots
`1,(1+i)/sqrt(2),i,(1-i)/sqrt(2)`. The full terminal matrix is synthesized
by three doubly controlled mediator operations and one matter controlled NOT.
The controls `00,01,10` carry `V,Vᴴ,P S`, respectively. A doubly controlled
operation uses three controlled-root letters and two matter controlled NOTs.
Each matter controlled NOT uses four local relay letters through the
physical order bit, including for a negative control. The resulting
37 local letters multiply to the specified terminal matrix. Starting with
the block for `01`, the first site-B letter is controlled `Qᴴ`. Its
population readout on the kernel probe `E02 - E01` has entries
`-sqrt(6)*i/60, sqrt(6)*i/60` on native labels 1 and 2. Its inverse
reverses these two entries.

Take the shared temporal branches `Z ⊗ Z` and `X ⊗ X`. The triangle control
passes at each of `T,Tᴴ,D,Dᴴ`. At `T D`, the cross-component probe
`E07` gives matter entries `-sqrt(3)/30` and `-4/5` at `(0,2)` and
`(2,0)`. These source labels have the same comparison sign. The same-ray
guards can be checked through the marginal Z biases: the relative local
unitary has Y eigenrays, all with zero Z expectation, while both source
marginals have nonzero Z expectation.

For the six-label controls order the native labels as `00,11,01,10,02,12`.
Extend the two four-label permutations to column destinations
`[0,2,1,3,4,5]` and `[1,3,0,2,5,4]`. Put the Hadamard on the first
pair for the first permutation and on the second pair for the second.
The pure and mixed involutions act on the same occupied matter rays as
the four-label comparisons, with the additional native labels carried
by those permutations. At `T D`, the pure probe `E12` has matter entry
`sqrt(2)/2` at `(3,1)`, and the rank-two probe `E45` has matter entry
`1/2` at `(1,1)`. In the site-A controlled Type-I and site-B controlled
Type-II local controls the adjoint population response on `E02` is
`(3,-3,1,-1,0,0)/8`. For the Type-II clock, temporal insertion on
`E45` also gives matter entry `3/4` at `(0,3)`. The Type-I and Type-II
prepared matter diagonals are `(3/4,0,0,1/4)` and
`(3/4,1/4,0,0)`. All corresponding biased marginals have a nonzero
Z expectation, which excludes decomposition into same-ray factors for
the tested Z and X branches. In a separate direct six-label triangle test
(order-major labels), take `C = {(0,0),(0,1),(1,2)}` and flip order at bus 2.
The forward Fourier leg has the pulled comparison sign. The reverse leg
has off-diagonal pullback entry `(1 - sqrt(3)*i)/3` at `(0,1)`, so the
two-leg construction fails the reached comparison on that carrier.

The conditional temporal exchange used below has compatible branch-level
controls. For the two varying product factors, use the rotations
`(I ± i X)/sqrt(2)` at both sites, whose shared squares swap `00,11`
with phase `-1` in both orders. For the shared-A-factor case use
`(I+i sqrt(3) X)/2` and `(I+i sqrt(3) Y)/2` at A, and
`(sqrt(3) I ± i X)/2` at B. Both A cubes are `-I`. The two shared
cubes swap `00,01` with order phases `(-i,+i)`. That order phase
scales a cross-order shadow generator by `-1`, preserving its kernel.
The fixed A ray has distinct first-step images and the relative B
unitary has X eigenrays. These are checks of the exchange and guard
conditions on the stated branch matrices.
-/

/-! ## Pure preparation and the dimension of each mediator row space -/

open scoped InnerProductSpace

private theorem infinite_unit_normSq : {z : ℂ | Complex.normSq z = 1}.Infinite := by
  let f (x : ℝ) : ℂ := ⟨(x ^ 2 - 1) / (x ^ 2 + 1), 2 * x / (x ^ 2 + 1)⟩
  have hden (x : ℝ) : x ^ 2 + 1 ≠ 0 := by positivity
  have hinv (x : ℝ) : (f x).im / (1 - (f x).re) = x := by
    change (2 * x / (x ^ 2 + 1)) / (1 - (x ^ 2 - 1) / (x ^ 2 + 1)) = x
    have he : 1 - (x ^ 2 - 1) / (x ^ 2 + 1) = 2 / (x ^ 2 + 1) := by
      field_simp [hden]
      ring
    rw [he, div_div_div_cancel_right₀ (hden x)]
    ring
  have hi : Function.Injective f := by
    intro x y he
    simpa only [hinv] using congrArg (fun z : ℂ => z.im / (1 - z.re)) he
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨x, rfl⟩
  change ((x ^ 2 - 1) / (x ^ 2 + 1)) * ((x ^ 2 - 1) / (x ^ 2 + 1)) +
    (2 * x / (x ^ 2 + 1)) * (2 * x / (x ^ 2 + 1)) = 1
  field_simp [hden]
  ring

private theorem exists_unit_phase_avoiding {I P : Type*} [Fintype I] [Fintype P]
    (a : I → P → ℂ) (ha : ∀ i, ∃ p, a i p ≠ 0) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧
      ∀ i, (∑ p, z ^ (Fintype.equivFin P p).val * a i p) ≠ 0 := by
  let e := Fintype.equivFin P
  let Q (i : I) := ∑ p : P, Polynomial.monomial (e p).val (a i p)
  have hQ (i : I) : Q i ≠ 0 := by
    obtain ⟨p, hp⟩ := ha i
    intro he
    have h := congrArg (fun q : Polynomial ℂ => q.coeff (e p).val) he
    change (Q i).coeff (e p).val = _ at h
    simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero, Fin.val_inj, e.injective.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    exact hp h
  let R : Set ℂ := ⋃ i : I, {z | (Q i).IsRoot z}
  have hR : R.Finite := Set.finite_iUnion (fun i => Polynomial.finite_setOf_isRoot (hQ i))
  obtain ⟨z,hz,hn⟩ := (infinite_unit_normSq.diff hR).nonempty
  refine ⟨z,hz,fun i hi => hn (Set.mem_iUnion.mpr ⟨i,?_⟩)⟩
  change (Q i).eval z = 0
  simpa [Q, Polynomial.eval_finset_sum, Polynomial.eval_monomial, mul_comm] using hi

private def pureInputColumn {M : Type*} [DecidableEq M]
    (ψ : Path → ℂ) (i : M) : Whole M → ℂ :=
  fun x => if x.2 = i then ψ x.1 else 0

/-- The matter-by-mediator coefficient matrix from a pure matter vector and
one mediator basis input after an admitted word. -/
def pureOutputRows {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Path → ℂ) (W : CMatrix (Whole M) (Whole M)) (i : M) : CMatrix Path M :=
  fun p k => (W *ᵥ pureInputColumn ψ i) (p,k)

private theorem pureOutputRows_ne_zero {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Path → ℂ) (hψ : ψ ≠ 0) (W : CMatrix (Whole M) (Whole M))
    (hW : Wᴴ * W = 1) (i : M) : pureOutputRows ψ W i ≠ 0 := by
  intro h
  have he : W *ᵥ pureInputColumn ψ i = 0 := by
    ext ⟨p,k⟩
    exact congrFun (congrFun h p) k
  have hh := congrArg Wᴴ.mulVec he
  rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  exact hψ (funext fun p => by simpa [pureInputColumn] using congrFun hh (p,i))

private theorem pureMatUnit_conjugation {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Path → ℂ) (W : CMatrix (Whole M) (Whole M)) (i j : M) :
    W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i j) * Wᴴ =
      Matrix.vecMulVec (W *ᵥ pureInputColumn ψ i) (star (W *ᵥ pureInputColumn ψ j)) := by
  have he : Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i j =
      Matrix.vecMulVec (pureInputColumn ψ i) (star (pureInputColumn ψ j)) := by
    ext ⟨p,k⟩ ⟨q,l⟩
    by_cases hk : k = i <;> by_cases hl : l = j <;>
      simp [pureInputColumn, Matrix.vecMulVec_apply, matUnit, Matrix.kroneckerMap_apply, hk, hl]
  rw [he, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

private theorem pureOutputRows_gram {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Path → ℂ) (W : CMatrix (Whole M) (Whole M)) (i j : M) :
    partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i j) * Wᴴ) =
      pureOutputRows ψ W i * (pureOutputRows ψ W j)ᴴ := by
  rw [pureMatUnit_conjugation]
  ext p q
  simp only [partialTraceRight, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, pureOutputRows]

omit [Nonempty B] in
private theorem pureOutputRows_gram_phase
    (ψ : Path → ℂ)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : Wᴴ * W = 1)
    (hAnn : ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (∀ i, X i i = 0) → (H * X).trace = 0 →
      partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ X) * Wᴴ) = 0) :
    ∃ G : CMatrix Path Path, G.IsHermitian ∧ G.trace = 0 ∧
      ∀ i j, i ≠ j →
        pureOutputRows ψ W i * (pureOutputRows ψ W j)ᴴ = H j i • G := by
  have hUnitDiag {i j : Qubit × B} (hij : i ≠ j) (k : Qubit × B) :
      matUnit i j k k = 0 := by
    simp [matUnit, show ¬ (k = i ∧ k = j) from fun h => hij (h.1.symm.trans h.2)]
  by_cases hNe : H = 0
  · refine ⟨0, Matrix.isHermitian_zero, by simp,?_⟩
    intro i j hij
    rw [← pureOutputRows_gram]
    simpa only [hNe, Matrix.zero_mul, Matrix.trace_zero, smul_zero] using
      hAnn (matUnit i j) (hUnitDiag hij) (by rw [hNe, Matrix.zero_mul, Matrix.trace_zero])
  have hs : ∃ a b, H b a ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext fun a b => h b a)
  obtain ⟨a,b,hab⟩ := hs
  have hba : b ≠ a := fun he => hab (he ▸ hDiag a)
  let G := (H b a)⁻¹ • (pureOutputRows ψ W a * (pureOutputRows ψ W b)ᴴ)
  have hr : ∀ i j, i ≠ j → pureOutputRows ψ W i * (pureOutputRows ψ W j)ᴴ = H j i • G := by
    intro i j hij
    let X := H b a • matUnit i j - H j i • matUnit a b
    have hX : ∀ k, X k k = 0 := by simp [X, hUnitDiag hij, hUnitDiag hba.symm]
    have hTrace : (H * X).trace = 0 := by
      simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        trace_mul_matUnit, smul_eq_mul]
      ring
    have h := hAnn X hX hTrace
    let ω := Matrix.vecMulVec ψ (star ψ)
    have hx : ω ⊗ₖ X = H b a • (ω ⊗ₖ matUnit i j) - H j i • (ω ⊗ₖ matUnit a b) := by
      ext k l
      simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    change partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) = 0 at h
    rw [hx, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul] at h
    ext p q
    have he := congrFun (congrFun h p) q
    simp only [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.zero_apply, sub_eq_zero] at he
    change H b a * (partialTraceRight (W * (ω ⊗ₖ matUnit i j) * Wᴴ)) p q =
      H j i * (partialTraceRight (W * (ω ⊗ₖ matUnit a b) * Wᴴ)) p q at he
    dsimp only [ω] at he
    rw [pureOutputRows_gram, pureOutputRows_gram] at he
    simp only [G, Matrix.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hab
    rw [he]
    field_simp
  refine ⟨G, ?_, ?_, hr⟩
  · have hc := congrArg Matrix.conjTranspose (hr a b hba.symm)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, hr b a hba] at hc
    have hh : star (H b a) = H a b := congrFun (congrFun hH.eq a) b
    rw [hh] at hc
    have hn : H a b ≠ 0 := hh ▸ star_ne_zero.mpr hab
    have hs : H a b • (G - Gᴴ) = 0 := by
      rw [smul_sub, hc, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left hn)).symm
  · dsimp only [G]
    rw [Matrix.trace_smul, ← pureOutputRows_gram, trace_partialTraceRight,
      Matrix.trace_mul_cycle, hW, Matrix.one_mul, Matrix.trace_kronecker]
    have hTr : (matUnit a b).trace = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, hUnitDiag hba.symm]
    rw [hTr, mul_zero, smul_zero]

private theorem null_gram_rows {M : Type*} [Fintype M] [DecidableEq M]
    (A : M → CMatrix Path M) (hA : ∀ i, A i ≠ 0)
    (G : CMatrix Path Path) (hG : G.IsHermitian) (hTr : G.trace = 0)
    (hGram : ∀ i j, i ≠ j → ∃ z : ℂ, A i * (A j)ᴴ = z • G) :
    ∃ r : Path → ℂ,
      (∀ i, r ᵥ* A i ≠ 0) ∧
      Pairwise fun i j => (r ᵥ* A j) ⬝ᵥ star (r ᵥ* A i) = 0 := by
  let U : CMatrix Path Path := hG.eigenvectorUnitary
  let Λ : CMatrix Path Path := Matrix.diagonal (fun p => (hG.eigenvalues p : ℂ))
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hS : G = U * Λ * Uᴴ := by
    simpa only [U, Λ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hG.spectral_theorem
  have hTrΛ : ∑ p, (hG.eigenvalues p : ℂ) = 0 :=
    hG.trace_eq_sum_eigenvalues.symm.trans hTr
  let L i := Uᴴ * A i
  have hL (i : M) : L i ≠ 0 := by
    intro he
    apply hA i
    have hh := congrArg (fun Q : CMatrix Path M => U * Q) he
    change U * (Uᴴ * A i) = U * 0 at hh
    rwa [← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_zero] at hh
  have hk : ∀ i, ∃ k : M, ∃ p : Path, L i p k ≠ 0 := by
    intro i
    by_contra! h
    exact hL i (Matrix.ext fun p k => h k p)
  choose k hk using hk
  obtain ⟨z,hz,hnz⟩ := exists_unit_phase_avoiding (fun i p => L i p (k i)) hk
  let v (p : Path) := z ^ (Fintype.equivFin Path p).val
  let r := v ᵥ* Uᴴ
  have hv p : v p * star (v p) = 1 := by
    have he : z * star z = 1 := by simpa [hz] using Complex.mul_conj z
    simp only [v, star_pow, ← mul_pow, he, one_pow]
  refine ⟨r, ?_, ?_⟩
  · intro i he
    apply hnz i
    have h := congrFun he (k i)
    rw [Matrix.vecMul_vecMul] at h
    exact h
  · intro i j hij
    obtain ⟨b,hb⟩ := hGram j i hij.symm
    have hstar : star (r ᵥ* A i) = (A i)ᴴ *ᵥ star r := by
      simpa only [Matrix.conjTranspose_conjTranspose, star_star] using
        (congrArg star (Matrix.star_mulVec (A i)ᴴ (star r))).symm
    rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hb]
    have hrstar : star r = U *ᵥ star v := by
      simpa only [Matrix.conjTranspose_conjTranspose, star_star] using
        (congrArg star (Matrix.star_mulVec U (star v))).symm
    rw [hrstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    change ((v ᵥ* Uᴴ) ᵥ* ((b • G) * U)) ⬝ᵥ star v = 0
    rw [Matrix.vecMul_vecMul, Matrix.smul_mul, Matrix.mul_smul, hS]
    have he : Uᴴ * (U * Λ * Uᴴ * U) = Λ := by
      calc
        _ = (Uᴴ * U) * Λ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [he]
    dsimp only [Λ]
    simp only [dotProduct, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_diagonal,
      Pi.star_apply]
    have he' (p : Path) : b * (v p * (hG.eigenvalues p : ℂ)) * star (v p) =
        b * (hG.eigenvalues p : ℂ) := by
      calc
        _ = b * (hG.eigenvalues p : ℂ) * (v p * star (v p)) := by ring
        _ = _ := by rw [hv, mul_one]
    simp_rw [he', ← Finset.mul_sum, hTrΛ, mul_zero]

/-- The span of all mediator rows of a component at a pure-input prefix. -/
def pureComponentRowSpace (ψ : Path → ℂ)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (c : GraphComp H hH) :
    Submodule ℂ (EuclideanSpace ℂ (Qubit × B)) :=
  Submodule.span ℂ {v | ∃ i p, compOf H hH i = c ∧
    v = WithLp.toLp 2 (pureOutputRows ψ W i p)}

private theorem mixRow_mem_span {M : Type*} [Fintype M]
    (A : CMatrix Path M) (r : Path → ℂ)
    (R : Submodule ℂ (EuclideanSpace ℂ M)) (hR : ∀ p, WithLp.toLp 2 (A p) ∈ R) :
    WithLp.toLp 2 (r ᵥ* A) ∈ R := by
  have he : WithLp.toLp 2 (r ᵥ* A) = ∑ p : Path, r p • WithLp.toLp 2 (A p) := by
    apply WithLp.ofLp_injective 2
    funext k
    change (r ᵥ* A) k = _
    simp [Matrix.vecMul, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul]
  rw [he]
  exact R.sum_mem fun p _ => R.smul_mem _ (hR p)

private theorem orthogonal_of_gram_zero {M : Type*} [Fintype M]
    (A D : CMatrix Path M) (h : D * Aᴴ = 0) (p q : Path) :
    inner ℂ (WithLp.toLp 2 (A p) : EuclideanSpace ℂ M) (WithLp.toLp 2 (D q)) = 0 := by
  have he := congrFun (congrFun h q) p
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, dotProduct, mul_comm,
    Matrix.zero_apply] using he

omit [Nonempty B] in
private theorem pure_component_rowSpace_finrank
    (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : Wᴴ * W = 1)
    (hAnn : ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (∀ i, X i i = 0) → (H * X).trace = 0 →
      partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ X) * Wᴴ) = 0) :
    (∀ c : GraphComp H hH, Module.finrank ℂ (pureComponentRowSpace ψ W H hH c) =
        Fintype.card {i // compOf H hH i = c}) ∧
      Pairwise fun c d => pureComponentRowSpace ψ W H hH c ⟂ pureComponentRowSpace ψ W H hH d := by
  let M := Qubit × B
  let A := pureOutputRows ψ W
  obtain ⟨G,hGh,hGt,hGram⟩ := pureOutputRows_gram_phase ψ H hH hDiag W hW hAnn
  obtain ⟨r,hr,hOrth⟩ := null_gram_rows A
    (pureOutputRows_ne_zero ψ hψ W hW) G hGh hGt
    (fun i j hij => ⟨H j i,hGram i j hij⟩)
  let v (i : M) : EuclideanSpace ℂ M := WithLp.toLp 2 (r ᵥ* A i)
  have hLin : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hv
      exact hr i (congrArg WithLp.ofLp hv)
    · intro i j hij
      simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct,
        mul_comm] using hOrth hij
  have hCross (i j : M) (hij : compOf H hH i ≠ compOf H hH j) (p q : Path) :
      inner ℂ (WithLp.toLp 2 (A i p) : EuclideanSpace ℂ M) (WithLp.toLp 2 (A j q)) = 0 := by
    apply orthogonal_of_gram_zero
    rw [hGram j i (fun h => hij (congrArg (compOf H hH) h.symm)),
      H_eq_zero_across_comp H hH hij, zero_smul]
  constructor
  · intro c
    let R := pureComponentRowSpace ψ W H hH c
    let J := {i : M // compOf H hH i ≠ c}
    let S : Submodule ℂ (EuclideanSpace ℂ M) := Submodule.span ℂ
      {w | ∃ i p, compOf H hH i ≠ c ∧ w = WithLp.toLp 2 (A i p)}
    have hDisj : Disjoint R S := by
      apply Submodule.IsOrtho.disjoint
      apply Submodule.isOrtho_span.mpr
      rintro _ ⟨i,p,hic,rfl⟩ _ ⟨j,q,hjc,rfl⟩
      exact hCross i j (fun h => hjc (h.symm.trans hic)) p q
    have hRank (Q : Submodule ℂ (EuclideanSpace ℂ M)) (P : M → Prop)
        [Fintype {i // P i}] (hMem : ∀ i, P i → ∀ p, WithLp.toLp 2 (A i p) ∈ Q) :
        Fintype.card {i // P i} ≤ Module.finrank ℂ Q := by
      let u (i : {i // P i}) : Q := ⟨v i.val, mixRow_mem_span _ _ _ (hMem i.val i.property)⟩
      have hu : LinearIndependent ℂ u :=
        (hLin.comp Subtype.val Subtype.val_injective).of_comp Q.subtype
      exact hu.fintype_card_le_finrank
    have hLo : Fintype.card {i // compOf H hH i = c} ≤ Module.finrank ℂ R :=
      hRank R _ (fun i hi p => Submodule.subset_span ⟨i,p,hi,rfl⟩)
    have hHi : Fintype.card J ≤ Module.finrank ℂ S :=
      hRank S _ (fun i hi p => Submodule.subset_span ⟨i,p,hi,rfl⟩)
    have hBound := Submodule.finrank_add_finrank_le_of_disjoint hDisj
    rw [(WithLp.linearEquiv 2 ℂ (M → ℂ)).finrank_eq, Module.finrank_pi] at hBound
    have hcard : Fintype.card J + Fintype.card {i // compOf H hH i = c} = Fintype.card M := by
      dsimp [J]
      rw [Fintype.card_subtype_compl]
      exact Nat.sub_add_cancel (Fintype.card_le_of_injective _ Subtype.val_injective)
    have hb := (Nat.add_le_add_left hHi (Module.finrank ℂ R)).trans hBound
    change Module.finrank ℂ R = _
    omega
  · intro c d hcd
    apply Submodule.isOrtho_span.mpr
    rintro _ ⟨i,p,hi,rfl⟩ _ ⟨j,q,hj,rfl⟩
    exact hCross i j (fun he => hcd (hi.symm.trans (he.trans hj))) p q

/-- At every admitted word, distinct pure-input component row spaces are
orthogonal. Each has dimension exactly the size of its source component.
The assertion applies to every legal prefix and its adjoint. -/
theorem ctx_pure_component_rowSpace_finrank (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hψ : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G) :
    (∀ c : GraphComp H hH, Module.finrank ℂ (pureComponentRowSpace ψ W H hH c) =
        Fintype.card {i // compOf H hH i = c}) ∧
      (Pairwise fun c d => pureComponentRowSpace ψ W H hH c ⟂ pureComponentRowSpace ψ W H hH d) ∧
      (∑ c : GraphComp H hH, Module.finrank ℂ (pureComponentRowSpace ψ W H hH c)) =
        Fintype.card (Qubit × B) := by
  have hψNe : ψ ≠ 0 := by
    intro he
    have h := ctx.ω.trace_one
    rw [hψ, he] at h
    simp at h
  obtain ⟨hr,ho⟩ := pure_component_rowSpace_finrank ψ hψNe H hH hDiag W
    (ctx.hG_unit W hW).1 (fun X hDX htX => by
      rw [← hψ]
      exact (ctx.hAnn W hW X ((hKern X).mpr ⟨hDX,htX⟩)).1)
  refine ⟨hr,ho,?_⟩
  simp_rw [hr]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (compOf H hH))


private theorem factor_rows_of_finrank_one {M : Type*} [Fintype M]
    (R : Submodule ℂ (EuclideanSpace ℂ M)) (hR : Module.finrank ℂ R = 1)
    (A : CMatrix Path M) (hA : ∀ p, WithLp.toLp 2 (A p) ∈ R) :
    ∃ u : Path → ℂ, ∃ v : M → ℂ, ∀ p k, A p k = u p * v k := by
  obtain ⟨⟨w,hw⟩,hn⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ R by omega)
  have hwne : w ≠ 0 := fun h => hn (Subtype.ext h)
  have he : Submodule.span ℂ {w} = R :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
      ((finrank_span_singleton hwne).trans hR.symm)
  have hscale (p : Path) : ∃ c : ℂ, WithLp.toLp 2 (A p) = c • w := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (he.symm ▸ hA p)
    exact ⟨c,hc.symm⟩
  choose u hu using hscale
  exact ⟨u,w.ofLp,fun p k => congrFun (congrArg WithLp.ofLp (hu p)) k⟩

private def nativeProductVector {M : Type*} (α β : Qubit → ℂ)
    (v : M → ℂ) : Whole M → ℂ :=
  fun x => α x.1.1 * β x.1.2 * v x.2

private theorem liftA_product_action {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (α β : Qubit → ℂ) (v : M → ℂ) (a b : Qubit) (k : M) :
    (localLiftA g *ᵥ nativeProductVector α β v) ((a,b),k) =
      (g *ᵥ (fun x : Qubit × M => α x.1 * v x.2)) (a,k) * β b := by
  simp only [nativeProductVector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, localLiftA_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k' _ => by simp; ring
  · intro b' _ hne
    exact Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hne]
  · simp

private theorem liftB_product_action {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (α β : Qubit → ℂ) (v : M → ℂ) (a b : Qubit) (k : M) :
    (localLiftB g *ᵥ nativeProductVector α β v) ((a,b),k) =
      α a * (g *ᵥ (fun x : Qubit × M => β x.1 * v x.2)) (b,k) := by
  simp only [nativeProductVector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, localLiftB_apply]
  rw [Finset.sum_eq_single a]
  · simp only [if_pos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun k' _ => by ring
  · intro a' _ hne
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hne]
  · simp

open private localCircuit_mem_ctx from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closure

private theorem native_isolate_product_output (ctx : QuantumContext B)
    (α₀ β₀ : Qubit → ℂ) (ψ : Path → ℂ) (hψ : ψ = fun p => α₀ p.1 * β₀ p.2)
    (hψNe : ψ ≠ 0)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hAnn : ∀ W ∈ ctx.G, ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (∀ i, X i i = 0) → (H * X).trace = 0 →
      partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ X) * Wᴴ) = 0)
    (i : Qubit × B) (hIso : ∀ j, compOf H hH j = compOf H hH i → j = i)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∃ α β v, localCircuit word *ᵥ pureInputColumn ψ i = nativeProductVector α β v := by
  let M := Qubit × B
  have hOne : Fintype.card {j // compOf H hH j = compOf H hH i} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i,rfl⟩, fun j => Subtype.ext (hIso j.val j.property)⟩
  induction word using List.reverseRecOn with
  | nil =>
    refine ⟨α₀,β₀,fun k => if k = i then 1 else 0,?_⟩
    ext ⟨⟨a,b⟩,k⟩
    by_cases hk : k = i <;>
      simp [localCircuit, pureInputColumn, nativeProductVector, hψ, hk]
  | append_singleton pre l ih =>
    obtain ⟨α,β,v,hpre⟩ := ih fun a ha => hMem a (List.mem_append_left _ ha)
    let W := localCircuit (pre ++ [l])
    have hW := localCircuit_mem_ctx ctx _ hMem
    have hUnit := (ctx.hG_unit W hW).1
    let R := pureComponentRowSpace ψ W H hH (compOf H hH i)
    have hr : Module.finrank ℂ R = 1 :=
      ((pure_component_rowSpace_finrank ψ hψNe H hH hDiag W hUnit (hAnn W hW)).1 _).trans hOne
    obtain ⟨u,t,hf⟩ := factor_rows_of_finrank_one R hr (pureOutputRows ψ W i)
      (fun p => Submodule.subset_span ⟨i,p,rfl,rfl⟩)
    have ht : ∃ k, t k ≠ 0 := by
      by_contra! h
      apply pureOutputRows_ne_zero ψ hψNe W hUnit i
      ext p k
      simp only [hf, h, mul_zero, Matrix.zero_apply]
    obtain ⟨k₀,hk₀⟩ := ht
    have hstep : W *ᵥ pureInputColumn ψ i = l.toMatrix *ᵥ nativeProductVector α β v := by
      simp only [W, localCircuit_append, localCircuit, Matrix.one_mul, ← Matrix.mulVec_mulVec, hpre]
    cases l with
    | siteA g =>
      let χ := g *ᵥ (fun x : Qubit × M => α x.1 * v x.2)
      have hSite (a b : Qubit) (k : M) :
          pureOutputRows ψ W i (a,b) k = χ (a,k) * β b :=
        (congrFun hstep ((a,b),k)).trans (liftA_product_action g α β v a b k)
      refine ⟨fun a => χ (a,k₀) / t k₀, β, t, ?_⟩
      ext ⟨⟨a,b⟩,k⟩
      have he : u (a,b) = χ (a,k₀) / t k₀ * β b := by
        field_simp
        exact (hf (a,b) k₀).symm.trans (hSite a b k₀)
      change pureOutputRows ψ W i (a,b) k = _
      rw [hf,he]
      rfl
    | siteB g =>
      let χ := g *ᵥ (fun x : Qubit × M => β x.1 * v x.2)
      have hSite (a b : Qubit) (k : M) :
          pureOutputRows ψ W i (a,b) k = α a * χ (b,k) :=
        (congrFun hstep ((a,b),k)).trans (liftB_product_action g α β v a b k)
      refine ⟨α, fun b => χ (b,k₀) / t k₀, t, ?_⟩
      ext ⟨⟨a,b⟩,k⟩
      have he : u (a,b) = α a * (χ (b,k₀) / t k₀) := by
        field_simp
        exact (hf (a,b) k₀).symm.trans (hSite a b k₀)
      change pureOutputRows ψ W i (a,b) k = _
      rw [hf,he]
      rfl

private theorem native_isolate_pure_slice_ppt (ctx : QuantumContext B)
    (α β : Qubit → ℂ) (ψ : Path → ℂ) (hψ : ψ = fun p => α p.1 * β p.2)
    (hψNe : ψ ≠ 0)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hAnn : ∀ W ∈ ctx.G, ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (∀ i, X i i = 0) → (H * X).trace = 0 →
      partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ X) * Wᴴ) = 0)
    (i : Qubit × B) (hIso : ∀ j, compOf H hH j = compOf H hH i → j = i)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i i) *
        (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨a,b,v,hProd⟩ := native_isolate_product_output ctx α β ψ hψ hψNe H hH hDiag hAnn
    i hIso word hMem
  rw [pureMatUnit_conjugation,hProd]
  apply isPSDProductSum_ppt
  let ξ (k : Qubit × B) (p : Qubit) := v k * a p
  refine ⟨Qubit × B, inferInstance, fun k => Matrix.vecMulVec (ξ k) (star (ξ k)),
    fun _ => Matrix.vecMulVec b (star b),
    fun _ => Matrix.posSemidef_vecMulVec_self_star _,
    fun _ => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  ext ⟨a₁,b₁⟩ ⟨a₂,b₂⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, nativeProductVector, ξ, star_mul']
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem vecMulVec_ne_zero_of_density {ψ : Path → ℂ} {ω : Density Path}
    (hω : ω.matrix = Matrix.vecMulVec ψ (star ψ)) : ψ ≠ 0 := by
  intro h
  have ht := ω.trace_one
  rw [hω,h] at ht
  simp at ht

/-- Every isolated mediator basis input returns PPT under the full local
terminal circuit for a pure product matter preparation. -/
theorem ctx_native_pure_product_isolate_ppt (ctx : QuantumContext B)
    (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (i : Qubit × B) (hIso : ∀ j, compOf H hH j = compOf H hH i → j = i)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    (Classification.partialTranspose (terminalMatter ctx (matUnit i i))).PosSemidef := by
  rw [terminalMatter, ← hT, hω]
  exact native_isolate_pure_slice_ppt ctx α β _ rfl (vecMulVec_ne_zero_of_density hω) H hH hDiag
    (fun W hW X hx ht => by
      rw [← hω]
      exact (ctx.hAnn W hW X ((hKern X).mpr ⟨hx,ht⟩)).1)
    i hIso word hMem

private theorem ctx_not_gie_of_small_nonsingleton_weight
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hPPT : ∀ i, (∀ j, compOf H hH j = compOf H hH i → j = i) →
      (Classification.partialTranspose (terminalMatter ctx (matUnit i i))).PosSemidef)
    (hBudget : ∑ c ∈ Finset.univ.filter (fun c : GraphComp H hH =>
        Fintype.card {i // compOf H hH i = c} ≠ 1),
      componentWeight H hH ρ c ≤ 11 / 500) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let covered := Finset.univ.filter (fun c : GraphComp H hH => Fintype.card {i // compOf H hH i = c} = 1)
  apply ctx_not_gie_of_residual_component_weight m ctx H hH hKern ρ hOut covered
  · intro c hc
    have hCard : Fintype.card {i // compOf H hH i = c} = 1 := (Finset.mem_filter.mp hc).2
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hCard
    have hIso (j : Qubit × B) (hj : compOf H hH j = c) : j = i.val :=
      congrArg Subtype.val (hi ⟨j,hj⟩)
    let w := (ρ.matrix i.val i.val).re
    have hw := Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := i.val))
    have hCast : (w : ℂ) = ρ.matrix i.val i.val :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hw.2)
    have he : componentBlock (compOf H hH) c ρ.matrix = w • matUnit i.val i.val := by
      ext j k
      simp only [componentBlock_apply, Matrix.smul_apply, Complex.real_smul, hCast, matUnit]
      by_cases h : j = i.val ∧ k = i.val
      · rcases h with ⟨rfl,rfl⟩
        simp [i.property]
      · have h' : ¬ (compOf H hH j = c ∧ compOf H hH k = c) :=
          fun hj => h ⟨hIso _ hj.1,hIso _ hj.2⟩
        simp [h,h']
    rw [he, terminalMatter_smul, Classification.partialTranspose_smul]
    exact (hPPT i.val (fun j hj => hIso j (hj.trans i.property))).smul hw.1
  · simpa [covered] using hBudget

/-- The weight on nonsingleton components alone bounds the pure-product
terminal negativity budget. The isolated inputs may move during the word. -/
theorem ctx_not_gie_of_small_pure_product_nonsingleton_weight
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hBudget : ∑ c ∈ Finset.univ.filter (fun c : GraphComp H hH =>
        Fintype.card {i // compOf H hH i = c} ≠ 1),
      componentWeight H hH ρ c ≤ 11 / 500) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  ctx_not_gie_of_small_nonsingleton_weight m ctx H hH hKern ρ hOut
    (fun i hi => ctx_native_pure_product_isolate_ppt ctx α β hω H hH hDiag hKern i hi word hMem hT)
    hBudget


/-! ## Splitting a biased rank-two preparation by an admitted temporal power -/

/-- The native matter readout with the input matter matrix displayed. -/
def nativeMatterReadout {M : Type*} [Fintype M]
    (W : CMatrix (Whole M) (Whole M)) (τ : CMatrix Path Path) (X : CMatrix M M) :
    CMatrix Path Path :=
  partialTraceRight (W * (τ ⊗ₖ X) * Wᴴ)

private theorem nativeMatterReadout_mix {M : Type*} [Fintype M]
    (W : CMatrix (Whole M) (Whole M)) (τ σ : CMatrix Path Path)
    (X : CMatrix M M) (p q : ℝ) :
    nativeMatterReadout W (p • τ + q • σ) X =
      p • nativeMatterReadout W τ X + q • nativeMatterReadout W σ X := by
  simp only [nativeMatterReadout, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp [partialTraceRight, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib,
    Finset.smul_sum]

private theorem sharedTemporalOp_entry (ctx : QuantumContext B)
    (p q : Path) (i j : Qubit × B) :
    sharedTemporalOp ctx.LA ctx.LB (p,i) (q,j) =
      if i = j then (ctx.LA i.1 ⊗ₖ ctx.LB i.1) p q else 0 := by
  simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem temporal_pow_block (ctx : QuantumContext B) (n : ℕ)
    (i j : Qubit × B) :
    matterBlock (sharedTemporalOp ctx.LA ctx.LB ^ n) i j =
      if i = j then (ctx.LA i.1 ⊗ₖ ctx.LB i.1) ^ n else 0 := by
  have hD (i j : Qubit × B) : matterBlock (sharedTemporalOp ctx.LA ctx.LB) i j =
      if i = j then ctx.LA i.1 ⊗ₖ ctx.LB i.1 else 0 := by
    ext p q
    by_cases h : i = j
    · simpa only [if_pos h] using sharedTemporalOp_entry ctx p q i j
    · simpa only [if_neg h, Matrix.zero_apply] using sharedTemporalOp_entry ctx p q i j
  induction n generalizing i j with
  | zero =>
    ext p q
    by_cases h : i = j <;> simp [matterBlock, Matrix.one_apply, h]
  | succ n ih =>
    rw [pow_succ, matterBlock_mul]
    simp_rw [ih, hD]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j <;> simp [h, pow_succ]
    · intro k _ hk; simp [Ne.symm hk]
    · simp

private def temporalInputPhase {B : Type} [DecidableEq B] (z : Qubit → ℂ) :
    CMatrix (Qubit × B) (Qubit × B) :=
  Matrix.diagonal (fun i => z i.1)

private theorem temporal_power_rotates_slice (ctx : QuantumContext B)
    (n : ℕ) (ψ χ : Path → ℂ) (z : Qubit → ℂ)
    (hRot : ∀ c, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ ψ = z c • χ)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    let V := sharedTemporalOp ctx.LA ctx.LB ^ n
    let R := temporalInputPhase (B := B) z
    V * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ X) * Vᴴ =
      Matrix.vecMulVec χ (star χ) ⊗ₖ (R * X * Rᴴ) := by
  intro V R
  let A := Matrix.vecMulVec ψ (star ψ)
  let L (i : Qubit × B) := (ctx.LA i.1 ⊗ₖ ctx.LB i.1) ^ n
  have hV (i j : Qubit × B) : matterBlock V i j = if i = j then L i else 0 :=
    temporal_pow_block ctx n i j
  have hVadj (i j : Qubit × B) : matterBlock Vᴴ i j = (matterBlock V j i)ᴴ := by
    ext p q
    rfl
  have hLeft (i j : Qubit × B) : matterBlock (V * (A ⊗ₖ X)) i j =
      L i * (X i j • A) := by
    rw [matterBlock_mul]
    simp_rw [hV, matterBlock_kronecker]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hAll (i j : Qubit × B) : matterBlock (V * (A ⊗ₖ X) * Vᴴ) i j =
      X i j • (L i * A * (L j)ᴴ) := by
    rw [matterBlock_mul]
    simp_rw [hLeft, hVadj, hV]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  ext ⟨p,i⟩ ⟨q,j⟩
  have h := congrFun (congrFun (hAll i j) p) q
  dsimp only [A] at h
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hRot i.1, hRot j.1] at h
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul'] at h
  rw [h]
  simp only [R, temporalInputPhase, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

omit [Nonempty B] in
private theorem temporal_phase_preserves_kernel_input
    (H : CMatrix (Qubit × B) (Qubit × B)) (z : Qubit → ℂ)
    (hNorm : ∀ c, star (z c) * z c = 1)
    (η : ℂ) (hH : temporalInputPhase (B := B) z * H *
      (temporalInputPhase (B := B) z)ᴴ = η • H)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, X i i = 0) (hTrace : (H * X).trace = 0) :
    let R := temporalInputPhase (B := B) z
    let Y := Rᴴ * X * R
    (∀ i, Y i i = 0) ∧ (H * Y).trace = 0 ∧ R * Y * Rᴴ = X := by
  intro R Y
  have hL : Rᴴ * R = 1 := by
    simp only [R, temporalInputPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Pi.star_apply, hNorm, Matrix.diagonal_one]
  have hR := mul_eq_one_comm.mp hL
  refine ⟨?_,?_,?_⟩
  · intro i
    simp [Y, R, temporalInputPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, hDiag]
  · calc
      (H * Y).trace = ((H * Rᴴ * X) * R).trace := by simp only [Y, Matrix.mul_assoc]
      _ = (R * (H * Rᴴ * X)).trace := Matrix.trace_mul_comm _ _
      _ = ((η • H) * X).trace := by
        rw [← hH]
        simp only [R, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.smul_mul, Matrix.trace_smul, hTrace, smul_zero]
  · calc
      R * Y * Rᴴ = (R * Rᴴ) * X * (R * Rᴴ) := by simp only [Y, Matrix.mul_assoc]
      _ = X := by rw [hR, Matrix.one_mul, Matrix.mul_one]

private theorem temporal_exchange_split_annihilation (ctx : QuantumContext B)
    (ψ χ : Path → ℂ) (p : ℝ) (hp : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hMatter : ∀ W ∈ ctx.G, ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (∀ i, X i i = 0) → (H * X).trace = 0 → nativeMatterReadout W ctx.ω.matrix X = 0)
    (n : ℕ) (z : Qubit → ℂ) (hNorm : ∀ c, star (z c) * z c = 1)
    (hSwap : ∀ c, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ ψ = z c • χ ∧
      ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ χ = z c • ψ)
    (η : ℂ) (hH : Matrix.diagonal (fun i : Qubit × B => z i.1) * H *
      (Matrix.diagonal (fun i : Qubit × B => z i.1))ᴴ = η • H)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, X i i = 0) (hTrace : (H * X).trace = 0) :
    nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0 ∧
    nativeMatterReadout W (Matrix.vecMulVec χ (star χ)) X = 0 := by
  let V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB ^ n
  have hPow (k : ℕ) : ((sharedTemporalOp ctx.LA ctx.LB : CMatrix
      (Whole (Qubit × B)) (Whole (Qubit × B))) ^ k) ∈ ctx.G := by
    induction k with
    | zero => exact ctx.hG_one
    | succ k ih =>
      rw [pow_succ]
      exact ctx.hG_mul _ ih _ ctx.hD_mem
  have hV : V ∈ ctx.G := hPow n
  let R := temporalInputPhase (B := B) z
  let Y := Rᴴ * X * R
  obtain ⟨hYD,hYT,hY⟩ := temporal_phase_preserves_kernel_input H z hNorm η hH X hDiag hTrace
  let A := Matrix.vecMulVec ψ (star ψ)
  let D := Matrix.vecMulVec χ (star χ)
  have hOriginal := hMatter W hW X hDiag hTrace
  rw [hω,nativeMatterReadout_mix] at hOriginal
  have hEx := hMatter (W * V) (ctx.hG_mul _ hW _ hV) Y hYD hYT
  unfold nativeMatterReadout at hEx
  have hΨ : V * (A ⊗ₖ Y) * Vᴴ = D ⊗ₖ X := by
    have he := temporal_power_rotates_slice ctx n ψ χ z (fun c => (hSwap c).1) Y
    dsimp only at he
    rwa [hY] at he
  have hΧ : V * (D ⊗ₖ Y) * Vᴴ = A ⊗ₖ X := by
    have he := temporal_power_rotates_slice ctx n χ ψ z (fun c => (hSwap c).2) Y
    dsimp only at he
    rwa [hY] at he
  have hAssemble : (W * V) * (ctx.ω.matrix ⊗ₖ Y) * (W * V)ᴴ =
      W * ((p • D + (1 - p) • A) ⊗ₖ X) * Wᴴ := by
    rw [hω, Matrix.add_kronecker, Matrix.add_kronecker, Matrix.conjTranspose_mul]
    calc
      _ = W * (V * ((p • A) ⊗ₖ Y + ((1 - p) • D) ⊗ₖ Y) * Vᴴ) * Wᴴ := by
        simp only [Matrix.mul_assoc]
        rfl
      _ = _ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.smul_kronecker, Matrix.smul_kronecker,
          Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hΨ, hΧ,
          Matrix.smul_kronecker, Matrix.smul_kronecker]
  rw [hAssemble] at hEx
  change nativeMatterReadout W (p • D + (1 - p) • A) X = 0 at hEx
  rw [nativeMatterReadout_mix] at hEx
  have hfine : nativeMatterReadout W A X + nativeMatterReadout W D X = 0 := by
    convert congrArg₂ (· + ·) hOriginal hEx using 1
    · module
    · simp
  have hn : (2 * p - 1 : ℝ) ≠ 0 := by
    intro h
    apply hp
    linarith
  have hA0 : nativeMatterReadout W A X = 0 := by
    apply (smul_eq_zero.mp (show (2 * p - 1 : ℝ) • nativeMatterReadout W A X = 0 from ?_)).resolve_left hn
    have he := congrArg₂ (fun a d : CMatrix Path Path => a - (1 - p) • d) hOriginal hfine
    convert he using 1
    · module
    · simp
  exact ⟨hA0,by simpa [hA0] using hfine⟩


/-- A temporal power that exchanges the two occupied matter slices with a
common order-dependent phase separates the annihilation equations of the two
slices. The phase must preserve the one-phase kernel. -/
theorem ctx_temporal_exchange_split_annihilation (ctx : QuantumContext B)
    (ψ χ : Path → ℂ) (p : ℝ) (hp : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (n : ℕ) (z : Qubit → ℂ) (hNorm : ∀ c, star (z c) * z c = 1)
    (hSwap : ∀ c, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ ψ = z c • χ ∧
      ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ χ = z c • ψ)
    (η : ℂ) (hH : Matrix.diagonal (fun i : Qubit × B => z i.1) * H *
      (Matrix.diagonal (fun i : Qubit × B => z i.1))ᴴ = η • H)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, X i i = 0) (hTrace : (H * X).trace = 0) :
    nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0 ∧
    nativeMatterReadout W (Matrix.vecMulVec χ (star χ)) X = 0 := by
  exact temporal_exchange_split_annihilation ctx ψ χ p hp hω H
    (fun U hU P hD hTr => (ctx.hAnn U hU P ((hKern P).mpr ⟨hD,hTr⟩)).1)
    n z hNorm hSwap η hH W hW X hDiag hTrace

/-- A biased mixture of two pure products with an admitted temporal exchange
returns PPT on every isolated component of the full terminal word. The same
argument covers two varying matter factors and a shared factor at either site. -/
theorem ctx_native_rank_two_exchange_isolate_ppt (ctx : QuantumContext B)
    (α β γ δ : Qubit → ℂ)
    (ψ χ : Path → ℂ) (hψ : ψ = fun a => α a.1 * β a.2)
    (hχ : χ = fun a => γ a.1 * δ a.2) (hψNe : ψ ≠ 0) (hχNe : χ ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hp : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (n : ℕ) (z : Qubit → ℂ) (hNorm : ∀ c, star (z c) * z c = 1)
    (hSwap : ∀ c, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ ψ = z c • χ ∧
      ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ χ = z c • ψ)
    (η : ℂ) (hPhase : Matrix.diagonal (fun i : Qubit × B => z i.1) * H *
      (Matrix.diagonal (fun i : Qubit × B => z i.1))ᴴ = η • H)
    (i : Qubit × B) (hIso : ∀ j, compOf H hH j = compOf H hH i → j = i)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    (Classification.partialTranspose (terminalMatter ctx (matUnit i i))).PosSemidef := by
  have hSplit := ctx_temporal_exchange_split_annihilation ctx ψ χ p hp hω H hKern n z hNorm
    hSwap η hPhase
  have hA := native_isolate_pure_slice_ppt ctx α β ψ hψ hψNe H hH hDiag
    (fun W hW X hD hTr => (hSplit W hW X hD hTr).1) i hIso word hMem
  have hD := native_isolate_pure_slice_ppt ctx γ δ χ hχ hχNe H hH hDiag
    (fun W hW X hD hTr => (hSplit W hW X hD hTr).2) i hIso word hMem
  rw [terminalMatter, ← hT]
  change (Classification.partialTranspose (nativeMatterReadout (localCircuit word) ctx.ω.matrix
    (matUnit i i))).PosSemidef
  rw [hω,nativeMatterReadout_mix]
  have hadd (A D : CMatrix Path Path) : Classification.partialTranspose (A + D) =
      Classification.partialTranspose A + Classification.partialTranspose D := rfl
  rw [hadd, Classification.partialTranspose_smul, Classification.partialTranspose_smul]
  exact (hA.smul hp₀).add (hD.smul (sub_nonneg.mpr hp₁))

/-- The original threshold is excluded for the biased two-product exchange
branch if the actual weight of nonsingleton components is at most `11/500`. -/
theorem ctx_not_gie_of_small_exchange_nonsingleton_weight
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (α β γ δ : Qubit → ℂ)
    (ψ χ : Path → ℂ) (hψ : ψ = fun a => α a.1 * β a.2)
    (hχ : χ = fun a => γ a.1 * δ a.2) (hψNe : ψ ≠ 0) (hχNe : χ ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hp : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (n : ℕ) (z : Qubit → ℂ) (hNorm : ∀ c, star (z c) * z c = 1)
    (hSwap : ∀ c, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ ψ = z c • χ ∧
      ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ χ = z c • ψ)
    (η : ℂ) (hPhase : Matrix.diagonal (fun i : Qubit × B => z i.1) * H *
      (Matrix.diagonal (fun i : Qubit × B => z i.1))ᴴ = η • H)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hBudget : ∑ c ∈ Finset.univ.filter (fun c : GraphComp H hH =>
        Fintype.card {i // compOf H hH i = c} ≠ 1),
      componentWeight H hH ρ c ≤ 11 / 500) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  ctx_not_gie_of_small_nonsingleton_weight m ctx H hH hKern ρ hOut
    (fun i hi => ctx_native_rank_two_exchange_isolate_ppt ctx α β γ δ ψ χ hψ hχ hψNe hχNe
      p hp₀ hp₁ hp hω H hH hDiag hKern n z hNorm hSwap η hPhase i hi word hMem hT)
    hBudget


/-- The component dual test uses the original terminal matrix and the
unnormalized input block. The component trace weight scales its budget. -/
theorem ctx_component_dual_trace_bound_iff (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH)
    (hc : 0 < componentWeight H hH ρ c) (ε : ℝ) :
    (∀ Q : CMatrix Path Path, Q.PosSemidef → (1 - Q).PosSemidef →
      -(componentWeight H hH ρ c * ε) ≤ (Matrix.trace
        (pullbackPTEffect ctx.ω.matrix Q ctx.T * componentBlock (compOf H hH) c ρ.matrix)).re) ↔
    negativity (Classification.partialTranspose
      (terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix)) ≤ ε := by
  let Y := (normalizedComponent H hH ρ c hc).matrix
  let A := Classification.partialTranspose (terminalMatter ctx Y)
  let p := componentWeight H hH ρ c
  have hA : A.IsHermitian :=
    pt_hermitian (terminalMatter_positive ctx (normalizedComponent H hH ρ c hc).positive).isHermitian
  have ht : A.trace = 1 := by
    change (Classification.partialTranspose (terminalMatter ctx Y)).trace = 1
    rw [partialTranspose_trace,terminalMatter_trace]
    exact (normalizedComponent H hH ρ c hc).trace_one
  have hDual (Q : CMatrix Path Path) :
      (Matrix.trace (pullbackPTEffect ctx.ω.matrix Q ctx.T * componentBlock
        (compOf H hH) c ρ.matrix)).re = p * (Q * A).trace.re := by
    rw [trace_pullbackPTEffect, ← component_block_eq_scale_normalized H hH ρ c hc]
    change (Q * Classification.partialTranspose (terminalMatter ctx (p • Y))).trace.re = _
    rw [terminalMatter_smul, Classification.partialTranspose_smul, Matrix.mul_smul,
      Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · intro h
    obtain ⟨Q,hQ,hQc,hEq⟩ := (negativity_trace_test A hA ht).2
    have he := h Q hQ hQc
    rw [hDual,hEq,neg_mul_eq_mul_neg] at he
    exact neg_le_neg_iff.mp ((mul_le_mul_iff_right₀ hc).mp he)
  · intro h Q hQ hQc
    have he := (neg_le_neg h).trans ((negativity_trace_test A hA ht).1 Q hQ hQc)
    rw [hDual,neg_mul_eq_mul_neg]
    exact mul_le_mul_of_nonneg_left he hc.le

/-- The component dual inequalities aggregate on the actual source and feed
the native threshold at the original comparison. -/
theorem ctx_not_gie_of_weighted_component_dual
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (ε : GraphComp H hH → ℝ)
    (hDual : ∀ c, 0 < componentWeight H hH ρ c →
      ∀ Q : CMatrix Path Path, Q.PosSemidef → (1 - Q).PosSemidef →
        -(componentWeight H hH ρ c * ε c) ≤ (Matrix.trace
          (pullbackPTEffect ctx.ω.matrix Q ctx.T * componentBlock (compOf H hH) c ρ.matrix)).re)
    (hBudget : ∑ c, componentWeight H hH ρ c * ε c ≤ 11 / 1000) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  ctx_not_gie_of_weighted_component_negativity m ctx H hH hKern ρ hOut ε
    (fun c hc => (ctx_component_dual_trace_bound_iff ctx H hH ρ c hc (ε c)).mp (hDual c hc))
    hBudget


/-- The pure component has unitary row coordinates on a carrier of precisely
its source size, at every admitted word. This identifies the output row
subspace of the occupied pure slice. -/
theorem ctx_pure_component_unitary_row_coordinates (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hψ : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (c : GraphComp H hH) :
    Nonempty (EuclideanSpace ℂ {i // compOf H hH i = c} ≃ₗᵢ[ℂ]
      pureComponentRowSpace ψ W H hH c) := by
  let R := pureComponentRowSpace ψ W H hH c
  have hr : Module.finrank ℂ R = Fintype.card {i // compOf H hH i = c} :=
    (ctx_pure_component_rowSpace_finrank ctx ψ hψ H hH hDiag hKern W hW).1 c
  let e := (finCongr hr).trans (Fintype.equivFin {i // compOf H hH i = c}).symm
  exact ⟨((stdOrthonormalBasis ℂ R).reindex e).repr.symm⟩

private def nativeMatterReadoutLinear {M : Type*} [Fintype M]
    (W : CMatrix (Whole M) (Whole M)) (τ : CMatrix Path Path) :
    CMatrix M M →ₗ[ℂ] CMatrix Path Path where
  toFun := nativeMatterReadout W τ
  map_add' X Y := by
    change partialTraceRightLinear M (W * (τ ⊗ₖ (X + Y)) * Wᴴ) = _
    rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, map_add]
    rfl
  map_smul' c X := by
    change partialTraceRightLinear M (W * (τ ⊗ₖ (c • X)) * Wᴴ) = _
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]
    rfl

private theorem native_readout_eq_diagonal_sum {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (τ : CMatrix Path Path)
    (hOff : ∀ i j : M, i ≠ j → nativeMatterReadout W τ (matUnit i j) = 0)
    (X : CMatrix M M) :
    nativeMatterReadout W τ X = ∑ i : M, X i i • nativeMatterReadout W τ (matUnit i i) := by
  let F := nativeMatterReadoutLinear W τ
  change F X = ∑ i : M, X i i • F (matUnit i i)
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hRes (j : M) : F (Matrix.single i j (X i j)) = X i j • F (matUnit i j) := by
    have he : Matrix.single i j (X i j) = X i j • matUnit i j := by
      ext k l
      simp [Matrix.single_apply, matUnit, Matrix.smul_apply, smul_eq_mul, eq_comm]
    rw [he,map_smul]
  simp_rw [hRes]
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [show F (matUnit i j) = 0 from hOff i j (Ne.symm hj), smul_zero]
  · simp

open private ctx_matter_matUnit_edge_ratio from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster

private theorem native_matUnit_diag_zero {M : Type*} [DecidableEq M]
    {i j : M} (hij : i ≠ j) (k : M) : matUnit i j k k = 0 := by
  simp [matUnit, show ¬ (k = i ∧ k = j) from fun h => hij (h.1.symm.trans h.2)]

private theorem ctx_no_matter_phase_annihilates_offdiag (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hPhase : ∀ W ∈ ctx.G, nativeMatterReadout W ctx.ω.matrix (matUnit b a) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : ∀ i, X i i = 0) :
    nativeMatterReadout W ctx.ω.matrix X = 0 := by
  have hOff (i j : Qubit × B) (hij : i ≠ j) : nativeMatterReadout W ctx.ω.matrix (matUnit i j) = 0 := by
    ext p q
    have hab' : a ≠ b := fun he => hab (he ▸ hDiag b)
    have he := ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW j i a b hij.symm hab' p q
    change H a b * (nativeMatterReadout W ctx.ω.matrix (matUnit i j)) p q =
      H j i * (nativeMatterReadout W ctx.ω.matrix (matUnit b a)) p q at he
    rw [hPhase W hW, Matrix.zero_apply, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hab
  rw [native_readout_eq_diagonal_sum _ _ hOff]
  simp only [hX,zero_smul,Finset.sum_const_zero]

private theorem native_pure_slice_no_matter_phase_ppt (ctx : QuantumContext B)
    (α β : Qubit → ℂ) (ψ : Path → ℂ) (hψ : ψ = fun a => α a.1 * β a.2)
    (hψNe : ψ ≠ 0)
    (hAnn : ∀ W ∈ ctx.G, ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (∀ i, X i i = 0) → nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : X.PosSemidef) :
    (Classification.partialTranspose (nativeMatterReadout (localCircuit word)
      (Matrix.vecMulVec ψ (star ψ)) X)).PosSemidef := by
  have hW := localCircuit_mem_ctx ctx word hMem
  have hOff i j (hij : i ≠ j) := hAnn (localCircuit word) hW (matUnit i j) (native_matUnit_diag_zero hij)
  rw [native_readout_eq_diagonal_sum _ _ hOff,classification_partialTranspose_sum]
  refine Matrix.posSemidef_sum _ (fun i _ => ?_)
  have hIso (j : Qubit × B) (hj : compOf (0 : CMatrix (Qubit × B) (Qubit × B)) Matrix.isHermitian_zero j =
      compOf (0 : CMatrix (Qubit × B) (Qubit × B)) Matrix.isHermitian_zero i) : j = i := by
    have h := (compOf_eq_iff _ _ _ _).mp hj
    cases h with
    | refl => rfl
    | tail _ he => exact (he.2 rfl).elim
  have hPpt := native_isolate_pure_slice_ppt ctx α β ψ hψ hψNe 0 Matrix.isHermitian_zero
    (fun _ => rfl) (fun W hW X hD _ => hAnn W hW X hD) i hIso word hMem
  have hw := Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))
  let p := (X i i).re
  have he : (p : ℂ) = X i i :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using hw.2)
  rw [← he]
  change (Classification.partialTranspose (p • nativeMatterReadout (localCircuit word)
    (Matrix.vecMulVec ψ (star ψ)) (matUnit i i))).PosSemidef
  rw [Classification.partialTranspose_smul]
  exact hPpt.smul hw.1

/-- With a temporal exchange and a reference edge invisible to matter at
every admitted word, any positive mediator input gives a PPT terminal
matter marginal. The conclusion covers every component, including those
that mix at intermediate prefixes. -/
theorem ctx_native_rank_two_exchange_no_matter_phase_ppt (ctx : QuantumContext B)
    (α β γ δ : Qubit → ℂ)
    (ψ χ : Path → ℂ) (hψ : ψ = fun a => α a.1 * β a.2)
    (hχ : χ = fun a => γ a.1 * δ a.2) (hψNe : ψ ≠ 0) (hχNe : χ ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hp : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hPhase : ∀ W ∈ ctx.G, nativeMatterReadout W ctx.ω.matrix (matUnit b a) = 0)
    (n : ℕ) (z : Qubit → ℂ) (hNorm : ∀ c, star (z c) * z c = 1)
    (hSwap : ∀ c, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ ψ = z c • χ ∧
      ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ χ = z c • ψ)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : X.PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx X)).PosSemidef := by
  have hSplit (W) (hW : W ∈ ctx.G) (Y) (hY : ∀ i, Y i i = 0) :=
    temporal_exchange_split_annihilation ctx ψ χ p hp hω 0
      (fun U hU P hd _ => ctx_no_matter_phase_annihilates_offdiag ctx H hDiag hKern
        a b hab hPhase U hU P hd) n z hNorm hSwap 0
      (by simp) W hW Y hY (by simp)
  have hA := native_pure_slice_no_matter_phase_ppt ctx α β ψ hψ hψNe
    (fun W hW Y hY => (hSplit W hW Y hY).1) word hMem X hX
  have hD := native_pure_slice_no_matter_phase_ppt ctx γ δ χ hχ hχNe
    (fun W hW Y hY => (hSplit W hW Y hY).2) word hMem X hX
  rw [terminalMatter, ← hT]
  change (Classification.partialTranspose (nativeMatterReadout (localCircuit word) ctx.ω.matrix X)).PosSemidef
  rw [hω,nativeMatterReadout_mix]
  have hadd (A D : CMatrix Path Path) : Classification.partialTranspose (A + D) =
      Classification.partialTranspose A + Classification.partialTranspose D := rfl
  rw [hadd,Classification.partialTranspose_smul,Classification.partialTranspose_smul]
  exact (hA.smul hp₀).add (hD.smul (sub_nonneg.mpr hp₁))


/-- A pure matter density admitted by a quantum context has a product ket.
A positive summand of the separable decomposition has the same one-dimensional
support as the pure density, and each of its columns is a product vector. -/
theorem ctx_pure_matter_ket_factors (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hψ : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ)) :
    ∃ α β : Qubit → ℂ, ψ = fun p => α p.1 * β p.2 := by
  obtain ⟨n,p,A,D,hp,hWeightSum,hω⟩ := ctx.hSep
  obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have he : ∀ j, p j = 0 := fun j => le_antisymm (h j) (hp j)
    simp [he] at hWeightSum
  let M (j : Fin n) := (A j).matrix ⊗ₖ (D j).matrix
  have hM (j : Fin n) : (M j).PosSemidef := (A j).positive.kronecker (D j).positive
  have hIdem : ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix := by
    have he : star ψ ⬝ᵥ ψ = 1 := by
      rw [dotProduct_comm,← Matrix.trace_vecMulVec,← hψ]
      exact ctx.ω.trace_one
    rw [hψ, Matrix.vecMulVec_mul_vecMulVec, he, one_smul]
  have hKill (w : Path → ℂ) (hw : ctx.ω.matrix *ᵥ w = 0) : M i *ᵥ w = 0 := by
    let f (j : Fin n) := (star w ⬝ᵥ M j *ᵥ w).re
    have hNonneg (j : Fin n) : 0 ≤ f j :=
      (Complex.nonneg_iff.mp ((hM j).dotProduct_mulVec_nonneg w)).1
    have hsum : ∑ j, p j * f j = 0 := by
      have h := congrArg (fun R : CMatrix Path Path => (star w ⬝ᵥ R *ᵥ w).re) hω
      change (star w ⬝ᵥ ctx.ω.matrix *ᵥ w).re =
        (star w ⬝ᵥ (∑ j, p j • M j) *ᵥ w).re at h
      rw [hw, dotProduct_zero, Complex.zero_re, Matrix.sum_mulVec, dotProduct_sum,
        Complex.re_sum] at h
      calc
        _ = ∑ j, (star w ⬝ᵥ (p j • M j) *ᵥ w).re := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_mulVec, dotProduct_smul]
          simp [f, Complex.real_smul, Complex.mul_re]
        _ = 0 := h.symm
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (hNonneg j))).mp
      hsum i (Finset.mem_univ i)
    have hf : f i = 0 := (mul_eq_zero.mp he).resolve_left hi.ne'
    have hIm := (Complex.nonneg_iff.mp ((hM i).dotProduct_mulVec_nonneg w)).2
    exact ((hM i).dotProduct_mulVec_zero_iff w).mp (Complex.ext hf hIm.symm)
  have he : M i = M i * ctx.ω.matrix := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec]
    have h := hKill (v - ctx.ω.matrix *ᵥ v) (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hIdem, sub_self])
    simpa only [Matrix.mulVec_sub,sub_eq_zero] using h
  have hAct : M i = ctx.ω.matrix * M i := by
    have h := congrArg Matrix.conjTranspose he
    simpa only [(hM i).isHermitian.eq,ctx.ω.positive.isHermitian.eq,Matrix.conjTranspose_mul] using h
  have hNonzero : M i ≠ 0 := by
    intro h
    have ht : (M i).trace = 1 := by dsimp [M]; rw [Matrix.trace_kronecker,(A i).trace_one,(D i).trace_one,one_mul]
    rw [h,Matrix.trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨r,c,hr⟩ : ∃ r c : Path, M i r c ≠ 0 := by
    by_contra! h
    exact hNonzero (Matrix.ext fun r c => h r c)
  let z := (star ψ ᵥ* M i) c
  have hColumn : ∀ a : Path, M i a c = ψ a * z := by
    intro a
    have h := congrFun (congrFun hAct a) c
    rwa [hψ,Matrix.vecMulVec_mul,Matrix.vecMulVec_apply] at h
  have hz : z ≠ 0 := fun h => hr (by rw [hColumn,h,mul_zero])
  refine ⟨fun a => (A i).matrix a c.1 / z, fun b => (D i).matrix b c.2, ?_⟩
  funext a
  have h := hColumn a
  change (A i).matrix a.1 c.1 * (D i).matrix a.2 c.2 = ψ a * z at h
  field_simp
  linear_combination -h

/-- At every native label outside the unique edge-bearing sign sector,
a pure fixed matter preparation gives a PPT basis-input return on the full
local terminal word. -/
theorem ctx_native_pure_away_from_edge_sign_ppt (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hψ : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Qubit × B → ℂ) (s : ℂ)
    (hEdges : ∀ i j, H i j ≠ 0 → f i = s)
    (i : Qubit × B) (hi : f i ≠ s)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    (Classification.partialTranspose (terminalMatter ctx (matUnit i i))).PosSemidef := by
  have hIso (j : Qubit × B) (hj : compOf H hH j = compOf H hH i) : j = i := by
    have h := (compOf_eq_iff H hH i j).mp hj.symm
    have h' : ∀ k, graphReach H i k → k = i := by
      intro k he
      induction he with
      | refl => rfl
      | tail _ hadj ih =>
        subst ih
        exact (hi (hEdges _ _ hadj.2)).elim
    exact h' j h
  obtain ⟨α,β,hProd⟩ := ctx_pure_matter_ket_factors ctx ψ hψ
  exact ctx_native_pure_product_isolate_ppt ctx α β (hψ.trans (by rw [hProd]))
    H hH hDiag hKern i hIso word hMem hT


private theorem rowCoordinate_dotProduct {M I : Type*} [Fintype M] [Fintype I]
    (R : Submodule ℂ (EuclideanSpace ℂ M))
    (e : R ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) (x y : R) :
    ((e y).ofLp ⬝ᵥ star (e x).ofLp) = y.val.ofLp ⬝ᵥ star x.val.ofLp := by
  letI : InnerProductSpace ℂ (EuclideanSpace ℂ M) :=
    PiLp.innerProductSpace (𝕜 := ℂ) (fun _ : M => ℂ)
  letI : InnerProductSpace ℂ (EuclideanSpace ℂ I) :=
    PiLp.innerProductSpace (𝕜 := ℂ) (fun _ : I => ℂ)
  letI : InnerProductSpace ℂ R := Submodule.innerProductSpace R
  exact @LinearIsometryEquiv.inner_map_map ℂ R _ _ _
    (EuclideanSpace ℂ I) _ _ e x y

set_option maxHeartbeats 900000 in
/-- On a pure source component, compressing the output mediator to the
unitary row coordinates preserves each matrix-unit matter response.
The resulting rectangular matrix is the isometry of the occupied input
slice, with the input component as its source. -/
theorem ctx_pure_component_channel_isometry (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hψ : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (c : GraphComp H hH) :
    let C := {i // compOf H hH i = c}
    ∃ V : CMatrix (Path × C) C, Vᴴ * V = 1 ∧ ∀ i j : C,
      nativeMatterReadout W ctx.ω.matrix (matUnit i.val j.val) =
        partialTraceRight (V * matUnit i j * Vᴴ) := by
  intro C
  obtain ⟨e⟩ := ctx_pure_component_unitary_row_coordinates ctx ψ hψ H hH hDiag hKern W hW c
  let row (i : C) (p : Path) : pureComponentRowSpace ψ W H hH c :=
    ⟨WithLp.toLp 2 (pureOutputRows ψ W i.val p),Submodule.subset_span ⟨i.val,p,i.property,rfl⟩⟩
  let V : CMatrix (Path × C) C := fun x i => (e.symm (row i x.1)).ofLp x.2
  have hGram (i j : C) (p q : Path) :
      ∑ k : C, V (p,k) i * star (V (q,k) j) =
        (pureOutputRows ψ W i.val * (pureOutputRows ψ W j.val)ᴴ) p q := by
    have h := rowCoordinate_dotProduct (pureComponentRowSpace ψ W H hH c) e.symm
      (row j q) (row i p)
    simpa only [V, row, WithLp.ofLp_toLp, Matrix.mul_apply,
      Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h
  have hRead (i j : C) :
      nativeMatterReadout W ctx.ω.matrix (matUnit i.val j.val) =
        partialTraceRight (V * matUnit i j * Vᴴ) := by
    unfold nativeMatterReadout
    rw [hψ,pureOutputRows_gram]
    ext p q
    rw [← hGram]
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    · intro l _ hl
      have hz : ∑ k' : C, V (p,k) k' * (if k' = i ∧ l = j then 1 else 0) = 0 := by
        simp [hl]
      rw [hz,zero_mul]
    · simp
  refine ⟨V,?_,hRead⟩
  ext i j
  have hTrace := congrArg Matrix.trace (hRead j i)
  unfold nativeMatterReadout at hTrace
  rw [trace_partialTraceRight, Matrix.trace_mul_cycle, (ctx.hG_unit W hW).1,
    Matrix.one_mul, Matrix.trace_kronecker, ctx.ω.trace_one, one_mul,
    trace_partialTraceRight, Matrix.trace_mul_cycle, trace_mul_matUnit] at hTrace
  have he : (matUnit j.val i.val).trace = (1 : CMatrix C C) i j := by
    rw [← Matrix.one_mul (matUnit j.val i.val),trace_mul_matUnit]
    by_cases h : i = j
    · subst j; simp
    · have hj : i.val ≠ j.val := fun h' => h (Subtype.ext h')
      simp [h, hj]
  exact hTrace.symm.trans he

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
