import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

/-! Support grading of the exact reached comparison for strict B2. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinish

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12SingleOrderClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2NativeR2IICloseAll
open HeadlineShadowGQuantumB2NativeR1MixedUncond
open HeadlineShadowGQuantumB2R3EqMatchFinish HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Full

open private matterBlock matterBlock_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_mul_input_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2GraphDispatch

private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev Mediator (B : Type) := CMatrix (Label B) (Label B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The order reflection takes value +1 at order zero and -1 at order one. -/
def orderSign (a : Qubit) : ℂ := if a = 0 then 1 else -1

private theorem orderSign_injective : Function.Injective orderSign := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [orderSign] at h

/-- The positive and negative weighted pieces of an involution on the
prepared support. -/
def reachedMatterPiece (ω K : Matter) (ε : ℂ) : Matter :=
  (1 / 2 : ℂ) • (ω + ε • (K * ω))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem reachedMatterPiece_add (ω K : Matter) :
    reachedMatterPiece ω K 1 + reachedMatterPiece ω K (-1) = ω := by
  unfold reachedMatterPiece
  module

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem reachedMatterPiece_sign (ω K : Matter) (hSq : K * K * ω = ω)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    K * reachedMatterPiece ω K ε = ε • reachedMatterPiece ω K ε := by
  have h : K * (K * ω) = ω := by rw [← Matrix.mul_assoc, hSq]
  rcases hε with rfl | rfl <;>
    simp only [reachedMatterPiece, Matrix.mul_smul, Matrix.mul_add, h] <;> module

/-- Each weighted matter piece can enter only its prescribed output order.
This applies on singular supports and at every finite bus size. -/
theorem reached_comparison_split_blocks (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (k i : Label B) :
    orderSign k.1 ≠ ε * f i →
      matterBlock ctx.T k i * reachedMatterPiece ctx.ω.matrix K ε = 0 := by
  let W := matterBlock ctx.T k i
  let ω := ctx.ω.matrix
  let g := orderSign k.1
  let A := reachedMatterPiece ω K ε
  have h₁ : g • (W * ω) = f i • (W * (K * ω)) :=
    ctx_reached_comparison_terminal_block ctx K f hCompare k i
  have h₂ : g • (W * (K * ω)) = f i • (W * ω) := by
    have h := congrArg (· * K) h₁
    have hRight : (K * ω) * K = ω := by
      rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc]
      exact hSq
    have hComm' : ω * K = K * ω := hComm.eq.symm
    simp only [Matrix.smul_mul, Matrix.mul_assoc W, hRight] at h
    rwa [hComm'] at h
  intro hne
  have h : g • (W * A) = (ε * f i) • (W * A) := by
    rcases hε with rfl | rfl <;>
      simp only [A, reachedMatterPiece, Matrix.mul_smul, Matrix.mul_add,
        smul_add, smul_comm g, h₁, h₂] <;> module
  exact (smul_eq_zero.mp (show (g - ε * f i) • (W * A) = 0 by rw [sub_smul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

/-- A single matter sign routes the full occupied matter support to one
physical order for each mediator input. -/
theorem reached_comparison_single_sign_blocks (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hKω : K * ctx.ω.matrix = ε • ctx.ω.matrix) (k i : Label B)
    (hne : orderSign k.1 ≠ ε * f i) :
    matterBlock ctx.T k i * ctx.ω.matrix = 0 := by
  have h := ctx_reached_comparison_terminal_block ctx K f hCompare k i
  change orderSign k.1 • _ = _ at h
  rw [hKω, Matrix.mul_smul, smul_smul, mul_comm (f i)] at h
  exact (smul_eq_zero.mp (show (orderSign k.1 - ε * f i) •
      (matterBlock ctx.T k i * ctx.ω.matrix) = 0 by rw [sub_smul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

/-- An occupied sign piece is positive. The support involution suffices
even when the chosen extension of K outside the support is arbitrary. -/
theorem reachedMatterPiece_posSemidef (ω K : Matter) (hω : ω.PosSemidef)
    (hK : K.IsHermitian) (hComm : Commute K ω) (hSq : K * K * ω = ω)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) : (reachedMatterPiece ω K ε).PosSemidef := by
  let P : Matter := (1 / 2 : ℂ) • (1 + ε • K)
  let A := reachedMatterPiece ω K ε
  have hPω : P * ω = A := by
    simp only [P, A, reachedMatterPiece, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  have hP : Pᴴ = P := by
    rcases hε with rfl | rfl <;>
      simp [P, Matrix.conjTranspose_smul, hK.eq, Matrix.conjTranspose_add]
  have hAP : A * P = A := by
    have hAK : A * K = ε • A := by
      have hc : Commute K A := by
        dsimp only [A, reachedMatterPiece]
        exact (hComm.add_right ((Commute.refl K).mul_right hComm |>.smul_right ε)).smul_right _
      rw [← hc.eq]
      exact reachedMatterPiece_sign ω K hSq ε hε
    rcases hε with rfl | rfl <;>
      simp only [P, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hAK] <;> module
  have h := hω.mul_mul_conjTranspose_same P
  rwa [hPω, hP, hAP] at h

/-- At preparation rank two, a nonscalar comparison sign has exactly one
prepared dimension in each of its two eigenspaces. -/
theorem reachedMatterPiece_rank_one (ω K : Matter) (hRank : ω.rank = 2)
    (hComm : Commute K ω) (hSq : K * K * ω = ω)
    (hPlus : K * ω ≠ ω) (hMinus : K * ω ≠ -ω) :
    (reachedMatterPiece ω K 1).rank = 1 ∧ (reachedMatterPiece ω K (-1)).rank = 1 := by
  let A := reachedMatterPiece ω K 1
  let C := reachedMatterPiece ω K (-1)
  let R := LinearMap.range ω.mulVecLin
  let S := LinearMap.range A.mulVecLin
  let U := LinearMap.range C.mulVecLin
  have hs : K * A = A := by
    simpa only [A, one_smul] using reachedMatterPiece_sign ω K hSq 1 (Or.inl rfl)
  have hu : K * C = -C := by
    simpa only [C, neg_one_smul] using reachedMatterPiece_sign ω K hSq (-1) (Or.inr rfl)
  have hDis : Disjoint S U := by
    rw [disjoint_iff_inf_le]
    rintro v ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have h₁ : K.mulVecLin v = v := by
      rw [← hx, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hs]
    have h₂ : K.mulVecLin v = -v := by
      rw [← hy, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hu]
      simp only [Matrix.mulVecLin_apply, Matrix.neg_mulVec]
    have h : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      exact (congrArg (· + v) (h₁.symm.trans h₂)).trans (neg_add_cancel v)
    exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp h).resolve_left (by norm_num))
  have hLe (ε : ℂ) : LinearMap.range (reachedMatterPiece ω K ε).mulVecLin ≤ R := by
    have hEq : reachedMatterPiece ω K ε = ω * ((1 / 2 : ℂ) • (1 + ε • K)) := by
      simp [reachedMatterPiece, Matrix.mul_add, ← hComm.eq]
    rw [hEq, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hSup : R = S ⊔ U := by
    apply le_antisymm
    · have h := LinearMap.range_add_le A.mulVecLin C.mulVecLin
      rw [← Matrix.mulVecLin_add, reachedMatterPiece_add] at h
      exact h
    · exact sup_le (hLe 1) (hLe (-1))
  have hTotal := Submodule.finrank_sup_add_finrank_inf_eq S U
  rw [← hSup, hDis.eq_bot, finrank_bot, add_zero] at hTotal
  change ω.rank = A.rank + C.rank at hTotal
  rw [hRank] at hTotal
  have hRankPos (M : Matter) (hne : M ≠ 0) : 0 < M.rank := by
    by_contra! h
    have h0 : Module.finrank ℂ (LinearMap.range M.mulVecLin) = 0 := Nat.eq_zero_of_le_zero h
    have hr := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
    apply hne
    apply Matrix.mulVec_injective
    rw [← Matrix.coe_mulVecLin, ← Matrix.coe_mulVecLin, Matrix.mulVecLin_zero, hr]
  have hA : A ≠ 0 := by
    intro hz
    apply hMinus
    have hz' : ω + K * ω = 0 := by
      apply (smul_eq_zero.mp _).resolve_left (by norm_num : (1 / 2 : ℂ) ≠ 0)
      simpa only [A, reachedMatterPiece, one_smul] using hz
    exact eq_neg_of_add_eq_zero_right hz'
  have hC : C ≠ 0 := by
    intro hz
    apply hPlus
    have hz' : ω - K * ω = 0 := by
      apply (smul_eq_zero.mp _).resolve_left (by norm_num : (1 / 2 : ℂ) ≠ 0)
      simpa only [C, reachedMatterPiece, neg_one_smul, sub_eq_add_neg] using hz
    exact (sub_eq_zero.mp hz').symm
  have hApos := hRankPos A hA
  have hCpos := hRankPos C hC
  change A.rank = 1 ∧ C.rank = 1
  omega

/-- In the two-bus single-sign branch, skew weights and nonorthogonal
preparations are allowed. The exact terminal phase has one opposite-bus edge. -/
theorem strict_b2_ii_two_bus_single_sign_single_edge
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (K : Matter) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (H : Mediator (Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ t : Fin 2, ∀ i j, H i j ≠ 0 ↔
      (i = (0,t) ∧ j = (1,1-t)) ∨ (j = (0,t) ∧ i = (1,1-t)) :=
  quantum_model_two_bus_scalar_comparison_has_one_opposite_bus_edge kappa m hB hG hBg
    e hOrder ctx hω hT K hK hComm hSq f hf hOpp hCompare hUniform H hH hDiag hNe hKer

/-- A population effect that sees a strict phase on both mediator sign
sectors must receive a nonzero contribution from each matter sign piece. -/
theorem strict_phase_two_sign_population_pieces (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hEdges : ∀ s : ℂ, (s = 1 ∨ s = -1) → ∃ i j, H i j ≠ 0 ∧ f j = s) :
    ∃ k, ∀ ε : ℂ, (ε = 1 ∨ ε = -1) → ∃ i j, i ≠ j ∧
      f j = ε * orderSign k.1 ∧ compressedEffect (reachedMatterPiece ctx.ω.matrix K ε) ctx.T k i j ≠ 0 := by
  obtain ⟨k,u,v,huv,hRead⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
  obtain ⟨d,c,hE⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKer ctx.T ctx.hT_mem k
  have hc : (c : ℂ) ≠ 0 := by
    intro hz
    apply hRead
    rw [hE, hz, zero_smul, add_zero, Matrix.diagonal_apply_ne _ huv]
  refine ⟨k, fun ε hε => ?_⟩
  let s := orderSign k.1
  have hs : ε * s = 1 ∨ ε * s = -1 := by
    rcases hε with rfl | rfl <;> by_cases hk : k.1 = 0 <;> norm_num [s, orderSign, hk]
  obtain ⟨i,j,he,hf⟩ := hEdges _ hs
  have hij : i ≠ j := fun eq => he (eq ▸ hDiag i)
  have hRead' : compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0 := by
    rw [hE]
    simpa [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply] using
      mul_ne_zero hc he
  have hWeighted := reached_population_weighted_sign ctx (K * ctx.ω.matrix) f hCompare k
  have h := congrFun (congrFun hWeighted i) j
  change _ = s • (compressedEffect ctx.ω.matrix ctx.T k) i j at h
  rw [Matrix.mul_diagonal, hf, smul_eq_mul] at h
  have hs0 : s ≠ 0 := by by_cases hk : k.1 = 0 <;> simp [s, orderSign, hk]
  have hEq : ε * compressedEffect (K * ctx.ω.matrix) ctx.T k i j =
      compressedEffect ctx.ω.matrix ctx.T k i j := by
    apply mul_right_cancel₀ hs0
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  refine ⟨i,j,hij,hf,?_⟩
  have hPiece : compressedEffect (reachedMatterPiece ctx.ω.matrix K ε) ctx.T k i j =
      (1 / 2 : ℂ) * (compressedEffect ctx.ω.matrix ctx.T k i j +
        ε * compressedEffect (K * ctx.ω.matrix) ctx.T k i j) := by
    simp only [compressedEffect, reachedMatterPiece, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, add_mul, mul_assoc]
  rw [hPiece, hEq]
  exact fun hz => hRead' (by linear_combination hz)

/-- When the terminal acts as a separate mediator unitary on each occupied
matter projection, its literal adjoint acts there by the inverse. -/
private theorem adjoint_on_reached_projection (ctx : QuantumContext B)
    (P : Matter) (U : Mediator B) (hU : U * Uᴴ = 1)
    (h : ctx.T * (P ⊗ₖ (1 : Mediator B)) = P ⊗ₖ U) :
    ctx.Tᴴ * (P ⊗ₖ (1 : Mediator B)) = P ⊗ₖ Uᴴ := by
  let I : Matter := 1
  have h₁ : (P ⊗ₖ U) * (I ⊗ₖ Uᴴ) = P ⊗ₖ (1 : Mediator B) := by
    rw [← Matrix.mul_kronecker_mul, hU]
    simp [I]
  calc
    _ = ctx.Tᴴ * ((P ⊗ₖ U) * (I ⊗ₖ Uᴴ)) := by rw [h₁]
    _ = (ctx.Tᴴ * ctx.T) * ((P ⊗ₖ (1 : Mediator B)) * (I ⊗ₖ Uᴴ)) := by
      rw [← h]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [(ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]; simp [I]

omit [Nonempty B] in
private theorem conjugate_on_reached_projection
    (W : CMatrix (Whole (Label B)) (Whole (Label B)))
    (P : Matter) (hP : P.IsHermitian) (hPP : P * P = P)
    (U X : Mediator B) (h : W * (P ⊗ₖ (1 : Mediator B)) = P ⊗ₖ U) :
    W * (P ⊗ₖ X) * Wᴴ = P ⊗ₖ (U * X * Uᴴ) := by
  let I : Matter := 1
  have h₁ : (P ⊗ₖ (1 : Mediator B)) * (I ⊗ₖ X) * (P ⊗ₖ (1 : Mediator B)) =
      P ⊗ₖ X := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    simp [hPP]
  calc
    _ = (W * (P ⊗ₖ (1 : Mediator B))) * (I ⊗ₖ X) * (W * (P ⊗ₖ (1 : Mediator B)))ᴴ := by
      conv_lhs => rw [← h₁]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        hP.eq, Matrix.conjTranspose_one, Matrix.mul_assoc]
    _ = _ := by
      rw [h, Matrix.conjTranspose_kronecker, hP.eq, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul]
      simp [I, hPP]

omit [Nonempty B] in
private theorem conjugate_two_reached_projections
    (W : CMatrix (Whole (Label B)) (Whole (Label B))) (ω : Matter)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (w : Qubit → ℂ) (hω : ω = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hAct : ∀ a, W * (P a ⊗ₖ (1 : Mediator B)) = P a ⊗ₖ U a)
    (X : Mediator B) :
    W * (ω ⊗ₖ X) * Wᴴ = ∑ a, w a • (P a ⊗ₖ (U a * X * (U a)ᴴ)) := by
  have hKr : ω ⊗ₖ X = ∑ a, w a • (P a ⊗ₖ X) := by
    rw [hω, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.add_kronecker,
      Matrix.smul_kronecker, Matrix.smul_kronecker]
  simp only [hKr, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    conjugate_on_reached_projection _ _ (hP _) (hPP _) _ _ (hAct _)]

/-- Exact terminal return on an occupied-ray-preserving word, on any bus.
The matter factor is the original preparation, including when its spectral
rays individually are entangled. -/
theorem terminalMatter_eq_of_reached_projection_actions (ctx : QuantumContext B)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (w : Qubit → ℂ) (hω : ctx.ω.matrix = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = P a ⊗ₖ U a) (ρ : Density (Label B)) :
    terminalMatter ctx ρ.matrix = ctx.ω.matrix := by
  unfold terminalMatter
  rw [conjugate_two_reached_projections _ _ P hP hPP w hω U hAct]
  have hTr (a : Qubit) : (U a * ρ.matrix * (U a)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU a, Matrix.one_mul, ρ.trace_one]
  ext i j
  rw [hω]
  change (∑ k : Label B, (∑ a : Qubit, w a • (P a ⊗ₖ
    (U a * ρ.matrix * (U a)ᴴ))) (i,k) (j,k)) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← mul_assoc, ← Finset.mul_sum]
  change w a * P a i j * (U a * ρ.matrix * (U a)ᴴ).trace = w a * P a i j
  rw [hTr, mul_one]

/-- The occupied-ray-preserving return implies PPT on every finite bus. -/
theorem terminal_ppt_of_reached_projection_actions (ctx : QuantumContext B)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (w : Qubit → ℂ) (hω : ctx.ω.matrix = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = P a ⊗ₖ U a) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  rw [terminalMatter_eq_of_reached_projection_actions ctx P hP hPP w hω U hU hAct ρ]
  exact separableMatrix_partialTranspose_posSemidef _ ctx.hSep

omit [Nonempty B] in
private theorem compressedEffect_of_reached_projection_actions
    (W : CMatrix (Whole (Label B)) (Whole (Label B))) (ω : Matter)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (hTr : ∀ a, (P a).trace = 1) (w : Qubit → ℂ) (hω : ω = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hAct : ∀ a, W * (P a ⊗ₖ (1 : Mediator B)) = P a ⊗ₖ U a)
    (k i j : Label B) :
    compressedEffect ω W k i j = ∑ a, w a * (U a k j * star (U a k i)) := by
  have h := compressedEffect_trace_eq_diag_sum ω W k (Matrix.single j i 1)
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul,
    conjugate_two_reached_projections _ _ P hP hPP w hω U hAct] at h
  rw [h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hEntry : (U a * Matrix.single j i (1 : ℂ) * (U a)ᴴ : Mediator B) k k =
      U a k j * star (U a k i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]
    · simp
  simp only [hEntry, ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
  change (w a * (P a).trace) * U a k j * star (U a k i) = _
  rw [hTr, mul_one]

/-- On at most two buses with distinct reached signs inside each physical
order, a split-sign terminal preserving both occupied eigenrays cannot
carry a strict phase. The obstruction uses the actual admitted adjoint. -/
theorem strict_b2_false_of_split_projection_actions
    (ctx : QuantumContext B)
    (H : Mediator B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSign : ∀ i, f i = 1 ∨ f i = -1)
    (hInj : ∀ c : Qubit, Function.Injective (fun b : B => f (c,b)))
    (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (hTr : ∀ a, (P a).trace = 1) (w : Qubit → ℂ) (hw : ∀ a, w a ≠ 0)
    (hPiece : ∀ a, reachedMatterPiece ctx.ω.matrix K (orderSign a) = w a • P a)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = P a ⊗ₖ U a) :
    False := by
  have hω : ctx.ω.matrix = ∑ a, w a • P a := by
    rw [Fin.sum_univ_two, ← hPiece, ← hPiece]
    simpa [orderSign] using (reachedMatterPiece_add ctx.ω.matrix K).symm
  have hRoute (a : Qubit) (k i : Label B) (hne : U a k i ≠ 0) :
      orderSign k.1 = orderSign a * f i := by
    by_contra hh
    have he := reached_comparison_split_blocks ctx K f hComm hSq hCompare (orderSign a)
      (by by_cases h : a = 0 <;> simp [orderSign, h]) k i hh
    have hEntry := congrArg (fun W => matterBlock W k i) (hAct a)
    change matterBlock (ctx.T * (P a ⊗ₖ (1 : Mediator B))) k i =
      matterBlock (P a ⊗ₖ U a) k i at hEntry
    have hOne : (1 : Mediator B) = Matrix.diagonal (fun _ => 1) := Matrix.diagonal_one.symm
    conv at hEntry => lhs; rw [hOne, matterBlock_mul_input_diagonal, one_smul]
    rw [matterBlock_kronecker] at hEntry
    rw [hPiece, Matrix.mul_smul, hEntry, smul_smul] at he
    have hP0 : P a ≠ 0 := fun hz => by simpa [hz] using hTr a
    exact (mul_ne_zero (hw a) hne) ((smul_eq_zero.mp he).resolve_right hP0)
  have hRouteUnique (k i : Label B) :
      U 0 k i = 0 ∨ U 1 k i = 0 := by
    by_contra! h
    have h0 := hRoute 0 k i h.1
    have h1 := hRoute 1 k i h.2
    have hf0 : f i = -(f i) := by simpa [orderSign] using h0.symm.trans h1
    rcases hSign i with hf | hf <;> norm_num [hf] at hf0
  have hCross (i j : Label B) (hij : f i ≠ f j) (k : Label B) :
      compressedEffect ctx.ω.matrix ctx.Tᴴ k i j = 0 := by
    have hd : i ≠ j := fun eq => hij (congrArg f eq)
    let X : Mediator B := Matrix.single j i 1
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (hKer X).mpr
      refine ⟨fun k => ?_,?_⟩
      · simp [X, show ¬(j = k ∧ i = k) from
          fun h => hd (h.2.trans h.1.symm)]
      · have hz : H i j = 0 := by
          by_contra hn
          exact hij (hEdge i j hn)
        simp [X, Matrix.trace_mul_single, hz]
    have h := (ctx.hAnn ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem) X hX).2 k
    simpa [X, Matrix.trace_mul_single] using h
  have hRev (a : Qubit) := adjoint_on_reached_projection ctx (P a) (U a) (hU a).2 (hAct a)
  have hCol (a : Qubit) (k i j : Label B) (hne : i ≠ j) :
      U a i k = 0 ∨ U a j k = 0 := by
    by_contra! h
    have ho : i.1 = j.1 :=
      orderSign_injective ((hRoute a i k h.1).trans (hRoute a j k h.2).symm)
    have hf : f i ≠ f j := by
      rintro he
      rcases i with ⟨c,i⟩
      rcases j with ⟨d,j⟩
      change c = d at ho
      subst d
      exact hne (congrArg (fun b => (c,b)) (hInj c he))
    have hInv := hCross i j hf k
    rw [compressedEffect_of_reached_projection_actions _ _ P hP hPP hTr w hω _ hRev,
      Fin.sum_univ_two] at hInv
    simp only [Matrix.conjTranspose_apply, star_star] at hInv
    fin_cases a
    · have hz := (hRouteUnique i k).resolve_left h.1
      have hz' : w 0 * (star (U 0 j k) * U 0 i k) = 0 := by simpa [hz] using hInv
      exact (mul_ne_zero (hw 0) (mul_ne_zero (star_ne_zero.mpr h.2) h.1)) hz'
    · have hz := (hRouteUnique i k).resolve_right h.1
      have hz' : w 1 * (star (U 1 j k) * U 1 i k) = 0 := by simpa [hz] using hInv
      exact (mul_ne_zero (hw 1) (mul_ne_zero (star_ne_zero.mpr h.2) h.1)) hz'
  have hRow (a : Qubit) (k i j : Label B) (hne : i ≠ j) :
      U a k i = 0 ∨ U a k j = 0 := by
    by_contra! h
    have hEntry := congrFun (congrFun (hU a).1 i) j
    rw [Matrix.one_apply_ne hne, Matrix.mul_apply, Finset.sum_eq_single k] at hEntry
    · exact (mul_ne_zero (star_ne_zero.mpr h.1) h.2) hEntry
    · intro b _ hb
      rw [Matrix.conjTranspose_apply, (hCol a i b k hb).resolve_right h.1, star_zero, zero_mul]
    · simp
  obtain ⟨k,i,j,hij,hRead⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
  apply hRead
  rw [compressedEffect_of_reached_projection_actions _ _ P hP hPP hTr w hω _ hAct]
  apply Finset.sum_eq_zero
  intro a _
  rcases hRow a k i j hij with hz | hz <;> simp [hz]

/-- A nonscalar rank-two comparison splits the preparation into positive
orthogonal rank-one pieces. Strictness excludes equal spectral weights. -/
theorem strict_b2_rank_two_split_support (ctx : QuantumContext B) (K : Matter)
    (hRank : ctx.ω.matrix.rank = 2) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (hPlus : K * ctx.ω.matrix ≠ ctx.ω.matrix) (hMinus : K * ctx.ω.matrix ≠ -ctx.ω.matrix) :
    let A := reachedMatterPiece ctx.ω.matrix K 1
    let C := reachedMatterPiece ctx.ω.matrix K (-1)
    A + C = ctx.ω.matrix ∧ A.PosSemidef ∧ C.PosSemidef ∧
      A.rank = 1 ∧ C.rank = 1 ∧ A * C = 0 ∧ A.trace ≠ C.trace := by
  dsimp only
  let ω := ctx.ω.matrix
  let A := reachedMatterPiece ω K 1
  let C := reachedMatterPiece ω K (-1)
  obtain ⟨hA, hC⟩ := reachedMatterPiece_rank_one ω K hRank hComm hSq hPlus hMinus
  have hp := reachedMatterPiece_posSemidef ω K ctx.ω.positive hK hComm hSq 1 (Or.inl rfl)
  have hm := reachedMatterPiece_posSemidef ω K ctx.ω.positive hK hComm hSq (-1) (Or.inr rfl)
  have hKA : K * A = A := by
    simpa only [A, one_smul] using reachedMatterPiece_sign ω K hSq 1 (Or.inl rfl)
  have hAK : A * K = A := by
    have he := congrArg Matrix.conjTranspose hKA
    have hAH : Aᴴ = A := hp.isHermitian.eq
    simpa only [Matrix.conjTranspose_mul, hK.eq, hAH] using he
  have hKC : K * C = -C := by
    simpa only [C, neg_one_smul] using reachedMatterPiece_sign ω K hSq (-1) (Or.inr rfl)
  have hZero : A * C = 0 := by
    have he : A * C = -(A * C) := by
      calc
        _ = (A * K) * C := by rw [hAK]
        _ = _ := by rw [Matrix.mul_assoc, hKC, Matrix.mul_neg]
    have hz : (2 : ℂ) • (A * C) = 0 := by
      rw [two_smul]
      exact (congrArg (· + A * C) he).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  refine ⟨reachedMatterPiece_add ω K, hp, hm, hA, hC, hZero, ?_⟩
  intro hEq
  apply hStrict (ctx_zero_weighted_comparison_bias_isDiagonalB1 ctx (K * ω) f hCompare ?_)
  change A.trace = C.trace at hEq
  have hDiff : A - C = K * ω := by
    unfold A C reachedMatterPiece
    module
  rw [← hDiff, Matrix.trace_sub, hEq, sub_self]

/-- On two buses, any literal strict rank-two phase with more than one
edge must use both rank-one reached pieces, with unequal weights. -/
theorem strict_b2_ii_two_bus_single_edge_or_split_support
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hRank : ctx.ω.matrix.rank = 2)
    (H : Mediator (Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∃ t : Fin 2, ∀ i j, H i j ≠ 0 ↔
        (i = (0,t) ∧ j = (1,1-t)) ∨ (j = (0,t) ∧ i = (1,1-t))) ∨
      ∃ (K : Matter) (f : Label (Fin 2) → ℂ),
        (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
        K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator (Fin 2))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
        let A := reachedMatterPiece ctx.ω.matrix K 1
        let C := reachedMatterPiece ctx.ω.matrix K (-1)
        A + C = ctx.ω.matrix ∧ A.PosSemidef ∧ C.PosSemidef ∧ A.rank = 1 ∧ C.rank = 1 ∧
          A * C = 0 ∧ A.trace ≠ C.trace ∧ ∀ t : Fin 2, H (0,t) (1,1-t) ≠ 0 := by
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hSub := strict_b2_ii_two_bus_phase_submatching kappa m hB hG hBg e hOrder
    ctx hω hT H hH hDiag hNe hKer
  by_cases hBoth : ∀ t : Fin 2, H (0,t) (1,1-t) ≠ 0
  · have hUniform : ¬ (K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) := by
      intro hh
      obtain ⟨t,ht⟩ := strict_b2_ii_two_bus_single_sign_single_edge kappa m hB hG hBg e hOrder
        ctx hω hT K f hf hOpp hK hComm hSq hCompare hh H hH hDiag hNe hKer
      have he := (ht (0,1-t) (1,1-(1-t))).mp (hBoth (1-t))
      rcases he with ⟨he,_⟩ | ⟨he,_⟩
      · have hEq : (1 - t : Fin 2) = t := congrArg Prod.snd he
        have hn : ∀ v : Fin 2, 1 - v ≠ v := by decide
        exact hn t hEq
      · exact (by decide : (1 : Qubit) ≠ 0) (congrArg Prod.fst he)
    have hStrict : ¬ IsDiagonalB1 ctx := by
      intro h
      obtain ⟨k,i,j,hij,hPop⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
      exact hPop ((isDiagonalB1_iff_effects_diag ctx).mp h k i j hij)
    obtain ⟨hSum,hA,hC,hrA,hrC,hAC,hTrace⟩ :=
      strict_b2_rank_two_split_support ctx K hRank hK hComm hSq f hCompare hStrict
        (fun h => hUniform (Or.inl h)) (fun h => hUniform (Or.inr h))
    exact Or.inr ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare,hSum,hA,hC,hrA,hrC,hAC,hTrace,hBoth⟩
  · push_neg at hBoth
    obtain ⟨u,hu⟩ := hBoth
    obtain ⟨t,ht⟩ := hSub.1
    left
    refine ⟨t, fun i j => ?_⟩
    rw [hSub.2]
    constructor
    · rintro ⟨v,hv,hEndpoints⟩
      have htu : t ≠ u := fun he => ht (he ▸ hu)
      have hvu : v ≠ u := fun he => hv (he ▸ hu)
      have hv' : v = t := by omega
      simpa only [hv'] using hEndpoints
    · exact fun he => ⟨t,ht,he⟩

/-- The arbitrary-bus PPT return excludes the positive GIE threshold
when applied to the literal terminal matter output. -/
theorem quantum_model_not_gie_of_reached_projection_actions
    (m : Model) (ctx : QuantumContext B) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (w : Qubit → ℂ) (hω : ctx.ω.matrix = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = P a ⊗ₖ U a) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact terminal_ppt_of_reached_projection_actions ctx P hP hPP w hω U hU hAct ρ


/-- On two buses the reached comparison itself supplies the sign
injectivity and the edge condition for the adjoint obstruction. -/
theorem strict_b2_ii_two_bus_false_of_split_projection_actions
    (ctx : QuantumContext (Fin 2))
    (H : Mediator (Fin 2)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin 2) → ℂ) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (hTr : ∀ a, (P a).trace = 1) (w : Qubit → ℂ) (hw : ∀ a, w a ≠ 0)
    (hPiece : ∀ a, reachedMatterPiece ctx.ω.matrix K (orderSign a) = w a • P a)
    (U : Qubit → Mediator (Fin 2)) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator (Fin 2))) = P a ⊗ₖ U a) :
    False := by
  have hStrict : ¬ IsDiagonalB1 ctx := by
    intro h
    obtain ⟨k,i,j,hij,hPop⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
    exact hPop ((isDiagonalB1_iff_effects_diag ctx).mp h k i j hij)
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq,
      hComm.eq]
  have hInj (c : Qubit) : Function.Injective (fun b : Fin 2 => f (c,b)) := by
    intro b₀ b₁ he
    by_contra hne
    obtain ⟨u,v,huv⟩ := ctx_strict_terminal_comparison_sign_nonconstant ctx hStrict
      (K * ctx.ω.matrix) hA f hf hOpp hCompare c
    have hAll (b : Fin 2) : f (c,b) = f (c,b₀) := by
      by_cases hb : b = b₀
      · rw [hb]
      · have hb' : b = b₁ := by omega
        rw [hb']
        exact he.symm
    exact huv ((hAll u).trans (hAll v).symm)
  have hEdge := strict_phase_reached_sign_constant_on_edges ctx H hKer f hf
    (reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hCompare)
  exact strict_b2_false_of_split_projection_actions ctx H hDiag hNe hKer K f hComm hSq
    hCompare hf hInj hEdge P hP hPP hTr w hw hPiece U hU hAct

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinish
