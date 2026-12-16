import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedComplete
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
import SixBirdsQGGR.Foundation.PartialTraceTransport

/-! A signed order-normalizing composite excludes a cross-order phase
for any reached matter reflection, including scalar and unbalanced ones. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedClose HeadlineShadowGQuantumB2NativeR12ActiveClose

open private diagonal_commute_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private reached_comparison_unweighted unitPopulation_zero_power_eq_effect from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private orderMatter temporalInput product_spectator_distinguished from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose

private abbrev Label (B : Type) := Qubit × B
private abbrev Mediator (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
private def labelProjection (k : Label B) : Gate B :=
  (1 : Matter) ⊗ₖ Matrix.single k k 1

omit [Nonempty B] in
private theorem commute_labelProjection_tensor
    (K : Matter) (f : Label B → ℂ) (k : Label B) :
    Commute (K ⊗ₖ Matrix.diagonal f) (labelProjection k) := by
  change (K ⊗ₖ Matrix.diagonal f) * ((1 : Matter) ⊗ₖ Matrix.single k k 1) =
    ((1 : Matter) ⊗ₖ Matrix.single k k 1) * (K ⊗ₖ Matrix.diagonal f)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j
    exact mul_comm _ _
  · rw [Matrix.single_apply_of_ne k k 1 i j (fun e => h (e.1.symm.trans e.2)),
      mul_zero, zero_mul]

omit [Nonempty B] in
private theorem conjugate_commute (U A J : Gate B) (hU : Uᴴ * U = 1)
    (h : Commute A J) : Commute (U * A * Uᴴ) (U * J * Uᴴ) := by
  have hMul (X Y : Gate B) :
      (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    calc
      _ = U * (X * (Uᴴ * U) * Y) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  show (U * A * Uᴴ) * (U * J * Uᴴ) = (U * J * Uᴴ) * (U * A * Uᴴ)
  rw [hMul, hMul, h.eq]

omit [Nonempty B] in
private theorem terminal_pullback_commutes_order
    (T C J P : Gate B) (hT : Tᴴ * T = 1 ∧ T * Tᴴ = 1)
    (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (hR : Commute (Tᴴ * J * T) P) (hCP : Commute C P)
    (s : ℂ) (hs : s ≠ 0)
    (hNorm : (T * C * T)ᴴ * J * (T * C * T) = s • J) :
    Commute J (Tᴴ * P * T) := by
  let W := T * C * T
  have hW : W * Wᴴ = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      _ = T * (C * (T * Tᴴ) * Cᴴ) * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT.2, Matrix.mul_one, hC.2, Matrix.mul_one, hT.2]
  have hBack : T * (Tᴴ * J * T) * Tᴴ = J := by
    calc
      _ = (T * Tᴴ) * J * (T * Tᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT.2, Matrix.one_mul, Matrix.mul_one]
  have hComm := conjugate_commute T (Tᴴ * J * T) P hT.1 hR
  rw [hBack] at hComm
  have hWith : Commute (Wᴴ * J * W) (Wᴴ * (T * P * Tᴴ) * W) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      conjugate_commute Wᴴ J (T * P * Tᴴ)
        (by rw [Matrix.conjTranspose_conjTranspose, hW]) hComm
  have hPull : Wᴴ * (T * P * Tᴴ) * W = Tᴴ * P * T := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      _ = Tᴴ * (Cᴴ * (Tᴴ * T) * P * (Tᴴ * T) * C) * T := by
        simp only [Matrix.mul_assoc]
      _ = Tᴴ * (Cᴴ * P * C) * T := by rw [hT.1, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_assoc Cᴴ P C, ← hCP.eq, ← Matrix.mul_assoc Cᴴ C P, hC.1, Matrix.one_mul]
  change Wᴴ * J * W = s • J at hNorm
  rw [hNorm, hPull] at hWith
  have h := hWith.eq
  rw [Matrix.smul_mul, Matrix.mul_smul] at h
  ext i j
  apply mul_left_cancel₀ hs
  simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h i) j

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem order_sign_ne {i j : Label B} (hij : i.1 ≠ j.1) :
    (if i.1 = 0 then (1 : ℂ) else -1) ≠ (if j.1 = 0 then (1 : ℂ) else -1) := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  change a ≠ b at hij
  fin_cases a <;> fin_cases b <;> simp_all <;> norm_num

/-- When a label-preserving middle unitary gives a signed order-normalizing
composite, the terminal population effects vanish across physical orders. -/
theorem ctx_cross_population_zero_of_order_normalizing_composite
    (ctx : QuantumContext B) (hInv : IsUnit ctx.ω.matrix)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (C : Gate B) (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (hLabels : ∀ k : Label B, Commute C ((1 : Matter) ⊗ₖ Matrix.single k k 1))
    (s : ℂ) (hs : s ≠ 0)
    (hNorm : (ctx.T * C * ctx.T)ᴴ * outputOrderSign (M := Label B) Prod.fst *
      (ctx.T * C * ctx.T) = s • outputOrderSign (M := Label B) Prod.fst)
    (i j : Label B) (hij : i.1 ≠ j.1) (k : Label B) :
    compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  let J := outputOrderSign (M := Label B) Prod.fst
  let P := labelProjection k
  have hR : Commute (ctx.Tᴴ * J * ctx.T) P := by
    change Commute (reachedOrderReflection ctx) P
    rw [reached_comparison_unweighted ctx hInv K f hCompare]
    exact commute_labelProjection_tensor K f k
  have hPull := terminal_pullback_commutes_order ctx.T C J P (ctx.hG_unit _ ctx.hT_mem)
    hC hR (hLabels k) s hs hNorm
  have hz (p q : Path) : (ctx.Tᴴ * P * ctx.T) (q,i) (p,j) = 0 := by
    by_contra hn
    exact order_sign_ne hij
      (diagonal_commute_entry (show Commute (Matrix.diagonal _) _ from hPull) hn)
  change (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (ctx.Tᴴ * P * ctx.T) (q,i) (p,j)) = 0
  simp only [hz, mul_zero, Finset.sum_const_zero]

/-- The same operator identity removes every cross-order phase edge on an
arbitrary finite bus. -/
theorem ctx_cross_phase_zero_of_order_normalizing_composite
    (ctx : QuantumContext B) (hInv : IsUnit ctx.ω.matrix)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (C : Gate B) (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (hLabels : ∀ k : Label B, Commute C ((1 : Matter) ⊗ₖ Matrix.single k k 1))
    (s : ℂ) (hs : s ≠ 0)
    (hNorm : (ctx.T * C * ctx.T)ᴴ * outputOrderSign (M := Label B) Prod.fst *
      (ctx.T * C * ctx.T) = s • outputOrderSign (M := Label B) Prod.fst)
    (H : Mediator B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i.1 ≠ j.1) : H i j = 0 := by
  apply ctx_phase_edge_zero_of_terminal_populations ctx H hH hKer i j
    (fun e => hij (congrArg Prod.fst e))
  intro k
  rw [unitPopulation_zero_power_eq_effect, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  exact ctx_cross_population_zero_of_order_normalizing_composite ctx hInv K f hCompare
    C hC hLabels s hs hNorm j i (Ne.symm hij) k

/-- On the literal two-bus carrier the cross-order return exhausts the
strict phase, independently of the multiplicities of the reached matter sign. -/
theorem quantum_model_two_bus_no_strict_phase_of_order_normalizing_composite
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hInv : IsUnit ctx.ω.matrix)
    (C : Gate (Fin 2)) (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (hLabels : ∀ k : Label (Fin 2), Commute C ((1 : Matter) ⊗ₖ Matrix.single k k 1))
    (s : ℂ) (hs : s ≠ 0)
    (hNorm : (ctx.T * C * ctx.T)ᴴ * outputOrderSign (M := Label (Fin 2)) Prod.fst *
      (ctx.T * C * ctx.T) = s • outputOrderSign (M := Label (Fin 2)) Prod.fst)
    (H : Mediator (Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) : False := by
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hB hG hBg
    e hOrder ctx hω hT H hDiag hNe hKer
  apply hNe
  ext i j
  by_contra h
  have hn : H i j ≠ 0 := h
  exact hn (ctx_cross_phase_zero_of_order_normalizing_composite ctx hInv K f hCompare
    C hC hLabels s hs hNorm H hH hKer i j (hCross i j hn))

private theorem clock_commutes_label_projection (ctx : QuantumContext B) (k : Label B) :
    Commute (sharedTemporalOp ctx.LA ctx.LB) (labelProjection k) := by
  change (∑ c : Qubit, (ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ orderProj c) * labelProjection k =
    labelProjection k * (∑ c : Qubit, (ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ orderProj c)
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ =>
    (commute_labelProjection_tensor (ctx.LA c ⊗ₖ ctx.LB c) _ k).eq

/-- Every literal strict two-bus terminal of faithful preparation must
break signed physical-order normalization at both (T^2) and (TDT). -/
theorem quantum_model_two_bus_strict_square_and_clock_break_order
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hInv : IsUnit ctx.ω.matrix)
    (H : Mediator (Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s : ℂ) (hs : s ≠ 0) :
    let J := outputOrderSign (M := Label (Fin 2)) Prod.fst
    let D := sharedTemporalOp ctx.LA ctx.LB
    ((ctx.T * ctx.T)ᴴ * J * (ctx.T * ctx.T) ≠ s • J) ∧
    ((ctx.T * D * ctx.T)ᴴ * J * (ctx.T * D * ctx.T) ≠ s • J) := by
  dsimp only
  constructor
  · intro h
    exact quantum_model_two_bus_no_strict_phase_of_order_normalizing_composite kappa m hB hG
      hBg e hOrder ctx hω hT hInv 1
      (by simp) (fun k => Commute.one_left _) s hs
      (by simpa only [Matrix.mul_one] using h) H hH hDiag hNe hKer
  · intro h
    exact quantum_model_two_bus_no_strict_phase_of_order_normalizing_composite kappa m hB hG
      hBg e hOrder ctx hω hT hInv (sharedTemporalOp ctx.LA ctx.LB) (ctx.hG_unit _ ctx.hD_mem)
      (clock_commutes_label_projection ctx) s hs h H hH hDiag hNe hKer

private abbrev QMat := CMatrix Qubit Qubit

/-- On a kernel probe, an inverse readout whose order-zero Alice marginal
has a nonzero component along the prepared Alice density is incompatible
with joint admission of the inverse and its left-clocked continuation. -/
theorem ctx_inverse_clock_excludes_affine_preparation_marginal
    (ctx : QuantumContext B)
    (σ τ : Density Qubit) (hω : ctx.ω.matrix = σ.matrix ⊗ₖ τ.matrix)
    (X : Mediator B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : ℂ) (hb : b ≠ 0)
    (hMarginal :
      let Y := ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ X) * ctx.T
      partialTraceRight (orderMatter Y 0) = a • (1 : QMat) + b • σ.matrix) : False := by
  let Y := ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ X) * ctx.T
  let L (c : Qubit) := ctx.LA c ⊗ₖ ctx.LB c
  have hAdj := ctx.hG_adj _ ctx.hT_mem
  have hSum (m : ℕ) :
      ∑ c : Qubit, L c ^ m * orderMatter Y c * (L c ^ m)ᴴ = 0 := by
    simpa only [Y, L, temporalInput, pow_zero, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.one_mul, Matrix.mul_one] using
      ctx_two_sided_order_sum ctx ctx.Tᴴ hAdj X hX m 0
  have hZero := hSum 0
  rw [Fin.sum_univ_two, pow_zero, pow_zero, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at hZero
  have hCancel : orderMatter Y 1 = -orderMatter Y 0 := eq_neg_of_add_eq_zero_right hZero
  have hOne := hSum 1
  rw [Fin.sum_univ_two, pow_one, pow_one, hCancel, mul_neg, neg_mul, ← sub_eq_add_neg] at hOne
  have he := congrArg (partialTraceRight (ι := Qubit) (κ := Qubit)) (sub_eq_zero.mp hOne)
  change partialTraceRight ((ctx.LA 0 ⊗ₖ ctx.LB 0) * orderMatter Y 0 *
      (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) =
    partialTraceRight ((ctx.LA 1 ⊗ₖ ctx.LB 1) * orderMatter Y 0 *
      (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) at he
  change partialTraceRight (orderMatter Y 0) = a • (1 : QMat) + b • σ.matrix at hMarginal
  rw [partialTraceRight_local_isometry _ _ (ctx.hLB_unit 0).1,
    partialTraceRight_local_isometry _ _ (ctx.hLB_unit 1).1, hMarginal] at he
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, (ctx.hLA_unit 0).2, (ctx.hLA_unit 1).2] at he
  have hbEq := add_left_cancel he
  have hSwap : ctx.swap.ω.matrix = τ.matrix ⊗ₖ σ.matrix := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]
  apply product_spectator_distinguished ctx.swap τ.matrix σ.matrix τ.positive σ.positive hSwap
  change ctx.LA 0 * σ.matrix * (ctx.LA 0)ᴴ = ctx.LA 1 * σ.matrix * (ctx.LA 1)ᴴ
  ext i j
  apply mul_left_cancel₀ hb
  simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hbEq i) j

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose
