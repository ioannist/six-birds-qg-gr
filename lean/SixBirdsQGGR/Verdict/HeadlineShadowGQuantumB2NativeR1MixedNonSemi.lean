import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedSpectral
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

/-! Signed order effects and mediator permutation transport on the literal
four-label strict phase. Both returns are independent of the forward
reflection's matter multiplicities. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedNonSemi

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR1MixedClose HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

open private diagonal_commute_entry matterBlock matterBlock_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private reached_comparison_unweighted from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private conjugate_commute commute_labelProjection_tensor labelProjection order_sign_ne from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose
open private orderEffectOnProbe_matUnit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

private abbrev Label (B : Type) := Qubit × B
private abbrev Probe (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

section Matrices

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
private theorem matUnit_diag_zero {i j : Label B} (hij : i ≠ j) (k : Label B) :
    matUnit i j k k = 0 := by
  simp [matUnit, show ¬ (k = i ∧ k = j) from fun h => hij (h.1.symm.trans h.2)]

omit [Fintype B] [Nonempty B] in
private theorem orderSign_kronecker :
    outputOrderSign (M := Label B) Prod.fst =
      (1 : Matter) ⊗ₖ Matrix.diagonal (fun i : Label B => if i.1 = 0 then (1 : ℂ) else -1) := by
  rw [← Matrix.diagonal_one (n := Path), Matrix.diagonal_kronecker_diagonal]
  simp [outputOrderSign]

private theorem kernel_matUnit_iff (ctx : QuantumContext B) (H : Probe B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) {i j : Label B} (hij : i ≠ j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) ↔ H j i = 0 := by
  rw [hKer, trace_mul_matUnit]
  exact ⟨And.right, fun hz => ⟨matUnit_diag_zero hij, hz⟩⟩

private theorem reverse_label_diagonal_excludes_strict (ctx : QuantumContext B)
    (H : Probe B) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, H i j ≠ 0 → i.1 ≠ j.1)
    (hLabel : ∀ k : Label B,
      Commute (ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ) (labelProjection k)) : False := by
  let J : Gate B := outputOrderSign Prod.fst
  have hU := ctx.hG_unit _ ctx.hT_mem
  have hBack : ctx.Tᴴ * (ctx.T * J * ctx.Tᴴ) * ctx.T = J := by
    calc
      _ = (ctx.Tᴴ * ctx.T) * J * (ctx.Tᴴ * ctx.T) := by simp only [mul_assoc]
      _ = _ := by rw [hU.1, one_mul, mul_one]
  apply hNe
  ext i j
  change H i j = 0
  by_contra hn
  have hij := hCross i j hn
  have hji : j ≠ i := fun h => hij (congrArg Prod.fst h.symm)
  apply hn
  apply (kernel_matUnit_iff ctx H hKer hji).mp
  refine ⟨?_, fun c => ?_⟩
  · intro k
    rw [trace_mul_matUnit]
    have hPull : Commute J (ctx.Tᴴ * labelProjection k * ctx.T) := by
      have hc := conjugate_commute ctx.Tᴴ (ctx.T * J * ctx.Tᴴ) (labelProjection k)
        (by rw [Matrix.conjTranspose_conjTranspose, hU.2]) (hLabel k)
      rw [Matrix.conjTranspose_conjTranspose, hBack] at hc
      exact hc
    have hz (p q : Path) : (ctx.Tᴴ * labelProjection k * ctx.T) (q,i) (p,j) = 0 := by
      by_contra he
      exact order_sign_ne hij (diagonal_commute_entry hPull he)
    change (∑ p : Path, ∑ q : Path,
      ctx.ω.matrix p q * (ctx.Tᴴ * labelProjection k * ctx.T) (q,i) (p,j)) = 0
    simp only [hz, mul_zero, Finset.sum_const_zero]
  · rw [trace_orderProj_mul]
    exact Finset.sum_eq_zero fun k _ => matUnit_diag_zero hji (c,k)

/-- A matter-independent reverse order reflection already precludes a
strict phase supported across physical orders. The forward reflection
only needs to commute with physical order. -/
theorem ctx_no_cross_order_strict_phase_of_reverse_order_factor
    (ctx : QuantumContext B) (H : Probe B) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, H i j ≠ 0 → i.1 ≠ j.1)
    (hForward : Commute (outputOrderSign Prod.fst) (reachedOrderReflection ctx))
    (V : Probe B)
    (hReverse : ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ = (1 : Matter) ⊗ₖ V) : False := by
  let J : Gate B := outputOrderSign Prod.fst
  have hU := ctx.hG_unit _ ctx.hT_mem
  have hBack : ctx.T * reachedOrderReflection ctx * ctx.Tᴴ = J := by
    change ctx.T * (ctx.Tᴴ * J * ctx.T) * ctx.Tᴴ = J
    calc
      _ = (ctx.T * ctx.Tᴴ) * J * (ctx.T * ctx.Tᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [hU.2, one_mul, mul_one]
  have hS := conjugate_commute ctx.T J (reachedOrderReflection ctx) hU.1 hForward
  rw [hBack, hReverse] at hS
  have hV (i j : Label B) (hij : i ≠ j) : V i j = 0 := by
    by_contra hn
    have hs : i.1 = j.1 := by
      by_contra he
      let p : Path := (0,0)
      have hn' : (((1 : Matter) ⊗ₖ V) : Gate B) (p,i) (p,j) ≠ 0 := by
        simpa [p, Matrix.kroneckerMap_apply] using hn
      exact order_sign_ne he (diagonal_commute_entry hS.symm hn')
    have hHz : H i j = 0 := by
      by_contra he
      exact hCross i j he hs
    have hK := (kernel_matUnit_iff ctx H hKer hij.symm).mpr hHz
    let W : ctx.G := ⟨ctx.Tᴴ, ctx.hG_adj _ ctx.hT_mem⟩
    have hMem : orderEffectOnProbe (W : Gate B) (matUnit j i) ∈ orderKernelSpan ctx :=
      Submodule.subset_span ⟨(W, ⟨matUnit j i,hK⟩), rfl⟩
    rw [orderEffectOnProbe_matUnit] at hMem
    change matterBlock (ctx.Tᴴᴴ * J * ctx.Tᴴ) i j ∈ orderKernelSpan ctx at hMem
    rw [Matrix.conjTranspose_conjTranspose, hReverse, matterBlock_kronecker] at hMem
    have hOne := (orderKernelSpan ctx).smul_mem (V i j)⁻¹ hMem
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at hOne
    exact ctx_orderKernelSpan_excludes_posDef ctx hOne Matrix.PosDef.one
  have hVdiag : V = Matrix.diagonal V.diag := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ h, hV i j h]
  apply reverse_label_diagonal_excludes_strict ctx H hNe hKer hCross
  intro k
  rw [hReverse, hVdiag]
  exact commute_labelProjection_tensor 1 V.diag k

omit [Fintype B] [Nonempty B] in
/-- Permutation matrix sending label `i` to label `π i`. -/
def mediatorPermutation (π : Equiv.Perm (Label B)) : Probe B :=
  fun r i => if r = π i then 1 else 0

omit [Nonempty B] in
private theorem mediatorPermutation_matUnit (π : Equiv.Perm (Label B)) (i j : Label B) :
    mediatorPermutation π * matUnit i j * (mediatorPermutation π)ᴴ = matUnit (π i) (π j) := by
  have hUnit : matUnit i j = Matrix.single i j (1 : ℂ) := by
    ext r s
    simp only [matUnit, Matrix.single_apply]
    exact if_congr (and_congr eq_comm eq_comm) rfl rfl
  rw [hUnit]
  have hFirst : mediatorPermutation π * Matrix.single i j 1 = Matrix.single (π i) j 1 := by
    ext r s
    by_cases h : s = j
    · subst s
      simp only [Matrix.mul_single_apply_same, mul_one, mediatorPermutation, Matrix.single_apply,
        and_true]
      exact if_congr eq_comm rfl rfl
    · rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j r s h, Matrix.single_apply]
      simp [Ne.symm h]
  rw [hFirst]
  ext r s
  by_cases h : r = π i
  · subst r
    simp [Matrix.single_mul_apply_same, Matrix.conjTranspose_apply, mediatorPermutation,
      matUnit]
  · rw [Matrix.single_mul_apply_of_ne (1 : ℂ) (π i) j r s h]
    simp [matUnit, h]

/-- An admitted permutation that preserves the prepared matter matrix
transports any forbidden matrix unit to another forbidden matrix unit. -/
theorem ctx_phase_zero_of_admitted_mediator_permutation
    (ctx : QuantumContext B) (H : Probe B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Matter) (π : Equiv.Perm (Label B))
    (hU : U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix)
    (hW : U ⊗ₖ mediatorPermutation π ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hz : H j i = 0) : H (π j) (π i) = 0 := by
  let W := U ⊗ₖ mediatorPermutation π
  have hMove : W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ =
      ctx.ω.matrix ⊗ₖ matUnit (π i) (π j) := by
    dsimp only [W]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hU, mediatorPermutation_matUnit]
  have hAnn := ctx.hAnn (ctx.T * W) (ctx.hG_mul _ ctx.hT_mem _ hW) _
    ((kernel_matUnit_iff ctx H hKer hij).mpr hz)
  have hNe := π.injective.ne hij
  apply (kernel_matUnit_iff ctx H hKer hNe).mp
  refine ⟨fun k => ?_, fun c => ?_⟩
  · have hPop := hAnn.2 k
    rw [compressedEffect_trace_eq_diag_sum] at hPop ⊢
    have he : (ctx.T * W) * (ctx.ω.matrix ⊗ₖ matUnit i j) * (ctx.T * W)ᴴ =
        ctx.T * (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ) * ctx.Tᴴ := by
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    rwa [he, hMove] at hPop
  · rw [trace_orderProj_mul]
    exact Finset.sum_eq_zero fun k _ => matUnit_diag_zero hNe (c,k)

end Matrices

private abbrev TwoLabel := Label (Fin 2)

/-- Swaps physical orders only at the second bus value. -/
def secondBusOrderSwap : Equiv.Perm TwoLabel := Equiv.swap (0,1) (1,1)

private theorem secondBusOrderSwap_same_order (i j : TwoLabel)
    (ho : i.1 ≠ j.1) (hb : i.2 ≠ j.2) :
    (secondBusOrderSwap i).1 = (secondBusOrderSwap j).1 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | contradiction | decide

/-- For two buses, an admitted preparation-stabilizing controlled order
swap eliminates both possible comparison-compatible phase edges. -/
theorem quantum_model_two_bus_no_strict_phase_of_second_bus_order_swap
    (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ TwoLabel) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (U : Matter) (hU : U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix)
    (hW : U ⊗ₖ mediatorPermutation secondBusOrderSwap ∈ ctx.G)
    (H : Probe (Fin 2)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) : False := by
  have hCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hB hG hBg
    e hOrder ctx hω hT H hDiag hNe hKer
  obtain ⟨f,hf,hOpp,_,hEdge⟩ := ctx_strict_reached_comparison_mixed_order_signs kappa m hB hG hBg
    e hOrder ctx hω hT H hDiag hNe hKer
  apply hNe
  ext i j
  change H i j = 0
  by_contra hn
  have ho := hCross i j hn
  have hb : i.2 ≠ j.2 := by
    rintro hb
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    change b = d at hb
    subst d
    have h := hEdge _ _ hn
    change a ≠ c at ho
    fin_cases a <;> fin_cases c
    · exact ho rfl
    · change f (0,b) = f (1,b) at h
      have he := hOpp b
      rw [h] at he
      rcases hf (1,b) with hz | hz <;> rw [hz] at he <;> norm_num at he
    · change f (1,b) = f (0,b) at h
      have he := hOpp b
      rw [← h] at he
      rcases hf (1,b) with hz | hz <;> rw [hz] at he <;> norm_num at he
    · exact ho rfl
  have hs := secondBusOrderSwap_same_order i j ho hb
  have hz : H (secondBusOrderSwap i) (secondBusOrderSwap j) = 0 := by
    by_contra h
    exact hCross _ _ h hs
  have hne : secondBusOrderSwap j ≠ secondBusOrderSwap i :=
    secondBusOrderSwap.injective.ne (fun h => ho (congrArg Prod.fst h.symm))
  have ht := ctx_phase_zero_of_admitted_mediator_permutation ctx H hKer U secondBusOrderSwap
    hU hW hne hz
  have hInv (k : TwoLabel) : secondBusOrderSwap (secondBusOrderSwap k) = k :=
    Equiv.swap_apply_self _ _ _
  exact hn (by simpa only [hInv] using ht)

/-- The order-span route returns the native threshold exclusion for a
matter-independent reverse order reflection, with no spectral restriction. -/
theorem quantum_strict_b2_r1_1c_two_bus_not_gie_of_reverse_order_factor
    (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ TwoLabel) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (σ τ : Density Qubit) (hσ : σ.matrix.PosDef) (hτ : τ.matrix.PosDef)
    (hProd : ctx.ω.matrix = σ.matrix ⊗ₖ τ.matrix)
    (V : Probe (Fin 2))
    (hReverse : ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ = (1 : Matter) ⊗ₖ V)
    (H : Probe (Fin 2)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hInv : IsUnit ctx.ω.matrix := hProd ▸ Matrix.IsUnit.kronecker hσ.isUnit hτ.isUnit
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hForward : Commute (outputOrderSign Prod.fst) (reachedOrderReflection ctx) := by
    rw [reached_comparison_unweighted ctx hInv K f hCompare, orderSign_kronecker]
    show _ * _ = _ * _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg (fun g : TwoLabel → ℂ => K ⊗ₖ Matrix.diagonal g)
      (funext fun _ => mul_comm _ _)
  have hCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hB hG hBg
    e hOrder ctx hω hT H hDiag hNe hKer
  exact (ctx_no_cross_order_strict_phase_of_reverse_order_factor ctx H hNe hKer
    hCross hForward V hReverse).elim

/-- The routing exclusion applies to the faithful product subcase and
also permits other normalized preparations preserved by the matter factor. -/
theorem quantum_strict_b2_r1_1c_two_bus_not_gie_of_second_bus_order_swap
    (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ TwoLabel) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (U : Matter) (hU : U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix)
    (hW : U ⊗ₖ mediatorPermutation secondBusOrderSwap ∈ ctx.G)
    (H : Probe (Fin 2)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (quantum_model_two_bus_no_strict_phase_of_second_bus_order_swap kappa m hB hG hBg e hOrder
    ctx hω hT U hU hW H hDiag hNe hKer).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedNonSemi
