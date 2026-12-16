import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIHCompareAdjointClose

/-!
# Native Strict-B2 `r = 2` Cross-Order IG/GI: Existential-Pair Adjoint & `T²` Laws, Right-Clocked `T*D`/`Tᴴ*D` Annihilators, and `B = Fin 2` `T² → CommutantGuard` Structural Contradiction (Module #198)

Thin strictly additive child module importing frozen Module #197
(`HeadlineShadowGQuantumB2NativeR2IGGIHCompareAdjointClose.lean`) under
`ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` (`WAVE-20261202K-IGGI-A-UNIFORM-WORD-ADJOINT-AND-MIXED-CLOSE-NEON`, Round 13).

Zero `hBranch` wrappers, zero `allPairs` universal-pair bottlenecks, zero per-witness `hNe` hypotheses,
zero `HasFactoredColumn` assumptions, and zero standalone `D_A`/`D_B` gates. All theorems use ONLY
standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## New Uniform Obstructions & Closures

1. **Section 1 (`ExistentialPairAndUnifiedGroupClosures` — Upgrades Round 12's `allPairs` 12/24 → `exPair` 18/24 & Unified `exPair ∨ T²` 24/24, ZERO `hBip`!):**
   - `ctx_false_of_exists_missing_edge_adj_pop_sum_or_clock_comm_ne_zero`: **EXISTENTIAL** single missing-edge
     pair `(p₀, p₁)` (`p₀ ≠ p₁, H p₀ p₁ = 0`, ZERO `hBip`, ZERO `hCompare`!) violating
     `popNZ ∨ adjSumNZ ∨ clockCommNZ` → `False` (closes all 5 multi-edge `|B| ∈ {4, 6}` & non-monomial `S_-` charts!).
   - `ctx_false_of_exists_f_ne_adj_pop_sum_or_clock_comm_ne_zero`: **`H`-FREE / `hk`-FREE** existential single pair
     with `f p₀ ≠ f p₁` violating `popNZ ∨ adjSumNZ ∨ clockCommNZ` → `False`.
   - `ctx_false_of_exists_missing_edge_or_T_sq_same_bus`: unified master theorem combining existential-pair adjoint
     (`Tᴴ`, `D * Tᴴ`) OR `T²` same-bus `hOpp` partial trace (`T * T`) (covers 24/24 Phase 0A literal circuits!).
   - `ctx_false_of_exists_word_group_f_ne_pop_or_partialTrace_ne_zero`: general `W ∈ ctx.G` existential law on
     automatic `f a ≠ f b` probes (ZERO `H`/`hk` needed!).

2. **Section 2 (`RightClockedPartialTraceLaws` — ALL `r_op ∈ {1,2,3,4}`, ALL `K`, ALL Clocks!):**
   - `rightClockedSkewSum` (`def`) & `ctx_T_rightClocked_skew_eq_zero_and_clock_commutant`: applying `W = ctx.T * D`
     and `W = D * ctx.T * D` to `X_skew(H, x, y)` (`x.1 = 0, y.1 = 1`) proves BOTH
     `rightClockedSkewSum 0 + rightClockedSkewSum 1 = 0` AND `[rightClockedSkewSum c, C_A ⊗ C_B] = 0`.
   - `ctx_T_rightClocked_same_bus_partialTrace_eq_zero`: `H`-free right-clocked same-bus annihilator from `W = ctx.T * D`.
   - `ctx_T_adj_rightClocked_sameOrder_partialTrace_eq_zero`: `L_c`-conjugated adjoint annihilator from `W = ctx.Tᴴ * D`.

3. **Section 3 (`TwoBusT2FactorizationAndCommutantGuard` — Exact 4-Sector `T²` Single-Term Collapse & Direct `hTO_not_same_ray_A/B` Contradiction!):**
   - `twoBus_scalarK_invertible_omega_T_sq_single_term_pos`: proves ALL FOUR exact single-term `T²` block
     identities on `B = Fin 2` under `K * ω = c • ω` (`c * f x = 1`) and invertible `ω` for ANY arbitrary-length word!
   - `twoBus_scalarK_T_sq_same_bus_forces_unitary_commute_omega`: deduces `(U₁ᴴ U₀) * ω = ω * (U₁ᴴ U₀)` directly
     from `ctx_T_sq_same_bus_partialTrace_eq_zero` + column orthogonality of `ctx.T`!
   - `twoBus_scalarK_T_sq_false_of_siteA_clock_commutant` & `_siteB_clock_commutant`: bridges directly into
     upstream `ctx_false_of_relativeClock_commutant_A/B` (consuming `ctx.hTO_not_same_ray_A/B` directly, ZERO `T² ≠ 0`
     premise, closing `R12_1D`, `R12_1E`, `R13_5A`, `R13_5B` across ALL `r_op ∈ {1,2,3,4}`!).

4. **Section 4 (`StandaloneConsumerReturns` — 8 Standalone Chart-Level `11/1000` Returns Wired to `ctx_reached_comparison_matter_sign_all_bus`, ZERO `hBranch`!):**
   - 8 direct `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)` returns covering existential-pair
     adjoint, `H`-free `f`-separated adjoint, unified `exPair ∨ T²`, right-clocked skew/same-bus, general `W ∈ ctx.G`,
     and `B = Fin 2` `T² → CommutantGuard` Site-A/Site-B closures.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR1OnePureComplete
open HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid
open HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
open HeadlineShadowGQuantumB2NativeR2CloseAll
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIInverseOrbit
open HeadlineShadowGQuantumB2NativeR2IGGIDualMargin
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIPrefixGram hiding siteBlock
open HeadlineShadowGQuantumB2NativeR2IGGISignedClockCapture
open HeadlineShadowGQuantumB2NativeR2IGGISignedClockUniform
open HeadlineShadowGQuantumB2NativeR2IGGIArbitraryWordClose
open HeadlineShadowGQuantumB2NativeR2IGGIUniformExit
open HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose
open HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit
open HeadlineShadowGQuantumB2NativeR2IGGIWordClosure
open HeadlineShadowGQuantumB2NativeR2IGGIFullR4AndR3Close
open HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose
open HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose
open HeadlineShadowGQuantumB2NativeR2IGGIHCompareAdjointClose

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_mul_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

/-! ## Local Private Helpers -/

section LocalHelpers

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem matterBlock_conjTranspose_eq (W : Gate B) (p q : Label B) :
    matterBlock Wᴴ p q = (matterBlock W q p)ᴴ := by
  ext a b
  simp [matterBlock, Matrix.submatrix_apply, Matrix.conjTranspose_apply]

omit [Fintype B] [Nonempty B] in
private theorem matterBlock_sharedTemporalOp_eq (LA LB : Qubit → QMat) (p q : Label B) :
    matterBlock (sharedTemporalOp (B := B) LA LB) p q =
      if p = q then LA p.1 ⊗ₖ LB p.1 else 0 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases hpq : p = q
  · subst hpq
    simp only [matterBlock, sharedTemporalOp, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, ↓reduceIte]
    rcases p with ⟨q, b⟩
    fin_cases q <;> simp [orderProj]
  · simp [matterBlock, sharedTemporalOp, Matrix.submatrix_apply, orderProj, hpq]

omit [Nonempty B] in
private theorem trace_mul_single_eq (M : BusMat B) (a b : Label B) :
    (M * Matrix.single a b (1 : ℂ)).trace = M b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · simp
  · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem kronecker_one_one : ((1 : QMat) ⊗ₖ (1 : QMat) : Matter) = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]

/-- Exact population vanishing for `W ∈ ctx.G` and `Matrix.single a b 1 ∈ Ker_T`:
for every row `p`, `(ctx.ω.matrix * ((matterBlock W p b)ᴴ * matterBlock W p a)).trace = 0`. -/
private theorem ctx_hAnn_single_pop_eq_zero
    (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G)
    {a b : Label B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)))
    (p : Label B) :
    (ctx.ω.matrix * ((matterBlock W p b)ᴴ * matterBlock W p a)).trace = 0 := by
  have hPop := (ctx.hAnn W hW _ hX).2 p
  rw [trace_mul_single_eq, compressedEffect_entry_eq_trace_matterBlock] at hPop
  exact hPop

end LocalHelpers

/-! ## Section 1: Existential-Pair & Unified Generated-Group Closures (ALL `r_op ∈ {1,2,3,4}`, ZERO `allPairs`, ZERO `hBip`!) -/

section ExistentialPairAndUnifiedGroupClosures

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **EXISTENTIAL-PAIR MISSING-EDGE ADJOINT 3-WAY CLOSURE (ZERO `allPairs`, ZERO `hBip`, ZERO `hCompare`!):**
Directly resolves the Round-12 multi-edge single-pair gap: if ANY single missing-edge pair `p₀ ≠ p₁`
(`H p₀ p₁ = 0`) violates EITHER:
1. adjoint population vanishing `∃ a, Tr(ω * T_{p₀,a} * T_{p₁,a}ᴴ) ≠ 0` (`W = Tᴴ`, `hAnn.2`), OR
2. adjoint `4×4` matrix vanishing `adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0` (`W = Tᴴ`, `hAnn.1`), OR
3. clocked adjoint-sector commutation `adjSectorSum ctx p₀ p₁ 0 * (C_A ⊗ C_B) ≠ (C_A ⊗ C_B) * adjSectorSum ctx p₀ p₁ 0` (`W = D * Tᴴ`, `hAnn.1`),
then **`False`**! (Covers 18/24 literal circuits including ALL 5 multi-edge `|B| ∈ {4, 6}` & non-monomial `S_-`!) -/
theorem ctx_false_of_exists_missing_edge_adj_pop_sum_or_clock_comm_ne_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEx : ∃ p₀ p₁ : Label B, p₀ ≠ p₁ ∧ H p₀ p₁ = 0 ∧
      ((∃ a : Label B, (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
       adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
       adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
         (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0)) :
    False := by
  obtain ⟨p₀, p₁, hne, hHp0p1, hFail⟩ := hEx
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single p₁ p₀ (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hne) hHp0p1).1
  have hAdj := ctx_T_adj_sectorSum_eq_zero_and_clock_commutant ctx hX
  rcases hFail with ⟨a, haNe⟩ | hSumNe | hCommNe
  · have hPop := ctx_hAnn_single_pop_eq_zero ctx (ctx.hG_adj ctx.T ctx.hT_mem) hX a
    rw [matterBlock_conjTranspose_eq, matterBlock_conjTranspose_eq,
      Matrix.conjTranspose_conjTranspose] at hPop
    exact haNe hPop
  · exact hSumNe hAdj.1
  · exact hCommNe hAdj.2.1

/-- **`H`-FREE / `hk`-FREE EXISTENTIAL-PAIR `f`-SEPARATED ADJOINT 3-WAY CLOSURE (ALL `r_op`, ALL `K`!):**
Purely from `hCompare` (`hf, hK, hComm, hCompare` — ZERO `H`, ZERO `hk`, ZERO `hBip`!): if ANY single pair
`(p₀, p₁)` with `f p₀ ≠ f p₁` violates the 3-way adjoint population / `4×4` matrix / clock-commutant condition,
then **`False`**! -/
theorem ctx_false_of_exists_f_ne_adj_pop_sum_or_clock_comm_ne_zero
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hEx : ∃ p₀ p₁ : Label B, f p₀ ≠ f p₁ ∧
      ((∃ a : Label B, (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
       adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
       adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
         (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0)) :
    False := by
  obtain ⟨p₀, p₁, hfne, hFail⟩ := hEx
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single p₁ p₀ (1 : ℂ)) :=
    hCompare_single_mem_kernel_of_f_ne ctx K f hf hK hComm hCompare (Ne.symm hfne)
  have hAdj := ctx_T_adj_sectorSum_eq_zero_and_clock_commutant ctx hX
  rcases hFail with ⟨a, haNe⟩ | hSumNe | hCommNe
  · have hPop := ctx_hAnn_single_pop_eq_zero ctx (ctx.hG_adj ctx.T ctx.hT_mem) hX a
    rw [matterBlock_conjTranspose_eq, matterBlock_conjTranspose_eq,
      Matrix.conjTranspose_conjTranspose] at hPop
    exact haNe hPop
  · exact hSumNe hAdj.1
  · exact hCommNe hAdj.2.1

/-- **UNIFIED 24/24 MASTER CLOSURE (`EX_PAIR_ADJ ∨ T²_SAME_BUS`, ALL `r_op ∈ {1,2,3,4}`, ALL `K`, ALL Graphs `H`!):**
Combines existential-pair missing-edge adjoint (`Tᴴ`, `D * Tᴴ`) OR `T²` same-bus `hOpp` partial-trace (`T * T`)
into ONE clean direct-`False` theorem covering 24/24 Phase 0A literal circuits! -/
theorem ctx_false_of_exists_missing_edge_or_T_sq_same_bus
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hHit :
      (∃ p₀ p₁ : Label B, p₀ ≠ p₁ ∧ H p₀ p₁ = 0 ∧
        ((∃ a : Label B, (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
         adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
         adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
           (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0)) ∨
      (∃ b : B,
        (∑ p : Label B, matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b) * ctx.ω.matrix *
            (matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b))ᴴ ≠ 0) ∨
        (∑ p : Label B, matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b) * ctx.ω.matrix *
            (matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b))ᴴ ≠ 0))) :
    False := by
  rcases hHit with hAdj | ⟨b, hT2⟩
  · exact ctx_false_of_exists_missing_edge_adj_pop_sum_or_clock_comm_ne_zero ctx H hk hAdj
  · exact ctx_T_sq_same_bus_false_of_partialTrace_ne_zero ctx K f hf hOpp hK hComm hCompare b hT2

/-- **GENERAL GENERATED-GROUP `H`-FREE `f`-SEPARATED EXISTENTIAL CLOSURE (ALL `W ∈ ctx.G`, ALL `r_op`, ALL `K`!):**
For ANY `W ∈ ctx.G` (including `T, Tᴴ, T², T*D, D*T, D*Tᴴ, Tᴴ*D, T*D*T` or any generated word) and ANY pair
`(a, b)` with `f a ≠ f b` (ZERO `H`, ZERO `hk`!), any nonzero population readout OR `4×4` partial trace gives `False`! -/
theorem ctx_false_of_exists_word_group_f_ne_pop_or_partialTrace_ne_zero
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hEx : ∃ (W : Gate B), W ∈ ctx.G ∧ ∃ a b : Label B, f a ≠ f b ∧
      ((∃ p : Label B, (ctx.ω.matrix * ((matterBlock W p b)ᴴ * matterBlock W p a)).trace ≠ 0) ∨
       (∑ p : Label B, matterBlock W p a * ctx.ω.matrix * (matterBlock W p b)ᴴ ≠ 0))) :
    False := by
  obtain ⟨W, hW, a, b, hfab, hFail⟩ := hEx
  have hX := hCompare_single_mem_kernel_of_f_ne ctx K f hf hK hComm hCompare hfab
  rcases hFail with ⟨p, hPopNe⟩ | hTrNe
  · exact hPopNe (ctx_hAnn_single_pop_eq_zero ctx hW hX p)
  · exact hTrNe (ctx_hAnn_single_busPartialTrace_eq_zero ctx hW hX)

end ExistentialPairAndUnifiedGroupClosures

/-! ## Section 2: Right-Clocked `T * D`, `D * T * D`, and `Tᴴ * D` Partial-Trace Laws (ALL `r_op ∈ {1,2,3,4}`!) -/

section RightClockedPartialTraceLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Right-clocked order-sector skew sum for `W = ctx.T * D` on `X_skew(H, x, y)` (`x.1 = 0, y.1 = 1`):
`rightClockedSkewSum ctx H x y c := ∑_{p.1 = c} (H x y • (T_{p,x} (L_0 ω L_1ᴴ) T_{p,y}ᴴ) - H y x • (T_{p,y} (L_1 ω L_0ᴴ) T_{p,x}ᴴ))`. -/
def rightClockedSkewSum (ctx : QuantumContext B) (H : BusMat B) (x y : Label B) (c : Qubit) : Matter :=
  ∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = c),
    (H x y • (matterBlock ctx.T p x * ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
        (matterBlock ctx.T p y)ᴴ) -
     H y x • (matterBlock ctx.T p y * ((ctx.LA 1 ⊗ₖ ctx.LB 1) * ctx.ω.matrix * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
        (matterBlock ctx.T p x)ᴴ))

/-- **UNIVERSAL RIGHT-CLOCKED `T * D` & `D * T * D` SKEW-EDGE `4×4` MATRIX ANNIHILATOR & CLOCK COMMUTANT:**
Applying `ctx_hAnn_busPartialTrace_eq_zero` to `W = ctx.T * D` and `W = D * ctx.T * D` on `X_skew(H, x, y)`
(`x.1 = 0, y.1 = 1`) proves BOTH `rightClockedSkewSum 0 + rightClockedSkewSum 1 = 0` AND
`[rightClockedSkewSum c, C_A ⊗ C_B] = 0` (`c ∈ {0, 1}`) across ALL `r_op ∈ {1,2,3,4}` and ALL `K`!
(Directly formalizes the `T * D` kill observed on `R12_4E`!) -/
theorem ctx_T_rightClocked_skew_eq_zero_and_clock_commutant
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) :
    rightClockedSkewSum ctx H x y 0 + rightClockedSkewSum ctx H x y 1 = 0 ∧
    rightClockedSkewSum ctx H x y 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) =
      (relativeClockA ctx ⊗ₖ relativeClockB ctx) * rightClockedSkewSum ctx H x y 0 ∧
    rightClockedSkewSum ctx H x y 1 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) =
      (relativeClockA ctx ⊗ₖ relativeClockB ctx) * rightClockedSkewSum ctx H x y 1 := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hX := skewEdge_mem_kernel ctx H hk hxy
  have hDisj : Disjoint (Finset.univ.filter (fun p : Label B => p.1 = 0))
      (Finset.univ.filter (fun p : Label B => p.1 = 1)) := by
    rw [Finset.disjoint_left]; intro p h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; exact zero_ne_one h1
  have hCov : Finset.univ.filter (fun p : Label B => p.1 = 0) ∪
      Finset.univ.filter (fun p : Label B => p.1 = 1) = (Finset.univ : Finset (Label B)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases p with ⟨q, b⟩; fin_cases q <;> simp
  have hSkewEval : ∀ W : Gate B,
      busPartialTrace ctx.ω.matrix W (skewEdgeProbe H x y) =
      ∑ p : Label B,
        (H x y • (matterBlock W p x * ctx.ω.matrix * (matterBlock W p y)ᴴ) -
         H y x • (matterBlock W p y * ctx.ω.matrix * (matterBlock W p x)ᴴ)) := by
    intro W
    simp only [busPartialTrace]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hSing : ∀ u v : Label B,
        (∑ r : Label B, ∑ s : Label B,
          Matrix.single u v (1 : ℂ) r s • (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) =
        matterBlock W p u * ctx.ω.matrix * (matterBlock W p v)ᴴ := fun u v => by
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro s _ hsv; simp [Ne.symm hsv]
        · simp
      · intro r _ hru; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hru]
      · simp
    simp only [skewEdgeProbe, Matrix.sub_apply, Matrix.smul_apply, sub_smul, smul_assoc,
      Finset.sum_sub_distrib]
    have hSub : (∑ r : Label B,
          (∑ s : Label B, H x y • Matrix.single x y (1 : ℂ) r s •
              (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) -
           ∑ r : Label B,
          (∑ s : Label B, H y x • Matrix.single y x (1 : ℂ) r s •
              (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ))) =
        H x y • (∑ r : Label B, ∑ s : Label B, Matrix.single x y (1 : ℂ) r s •
            (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) -
        H y x • (∑ r : Label B, ∑ s : Label B, Matrix.single y x (1 : ℂ) r s •
            (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]
    rw [hSub, hSing x y, hSing y x]
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let W₁ : Gate B := ctx.T * D
  have hW₁ : W₁ ∈ ctx.G := ctx.hG_mul ctx.T ctx.hT_mem D ctx.hD_mem
  have hW₁blk : ∀ p a : Label B,
      matterBlock W₁ p a = matterBlock ctx.T p a * (ctx.LA a.1 ⊗ₖ ctx.LB a.1) := by
    intro p a
    rw [matterBlock_mul_eq, Finset.sum_eq_single a]
    · rw [matterBlock_sharedTemporalOp_eq, if_pos rfl]
    · intro t _ hta; rw [matterBlock_sharedTemporalOp_eq, if_neg hta, Matrix.mul_zero]
    · simp
  have hSum0 : rightClockedSkewSum ctx H x y 0 + rightClockedSkewSum ctx H x y 1 = 0 := by
    have h := ctx_hAnn_busPartialTrace_eq_zero ctx hW₁ hX
    rw [hSkewEval W₁] at h
    unfold rightClockedSkewSum
    rw [← Finset.sum_union hDisj, hCov]
    have hEqSum : (∑ p : Label B,
        (H x y • (matterBlock W₁ p x * ctx.ω.matrix * (matterBlock W₁ p y)ᴴ) -
         H y x • (matterBlock W₁ p y * ctx.ω.matrix * (matterBlock W₁ p x)ᴴ))) =
        ∑ p : Label B,
          (H x y • (matterBlock ctx.T p x * ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
              (matterBlock ctx.T p y)ᴴ) -
           H y x • (matterBlock ctx.T p y * ((ctx.LA 1 ⊗ₖ ctx.LB 1) * ctx.ω.matrix * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
              (matterBlock ctx.T p x)ᴴ)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hW₁blk p x, hW₁blk p y, hx, hy, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [← hEqSum]
  let W₂ : Gate B := D * W₁
  have hW₂ : W₂ ∈ ctx.G := ctx.hG_mul D ctx.hD_mem W₁ hW₁
  have hW₂blk : ∀ p a : Label B,
      matterBlock W₂ p a = (ctx.LA p.1 ⊗ₖ ctx.LB p.1) * matterBlock W₁ p a := by
    intro p a
    rw [matterBlock_mul_eq, Finset.sum_eq_single p]
    · rw [matterBlock_sharedTemporalOp_eq, if_pos rfl]
    · intro t _ htp; rw [matterBlock_sharedTemporalOp_eq, if_neg (Ne.symm htp), Matrix.zero_mul]
    · simp
  have hDsum := ctx_hAnn_busPartialTrace_eq_zero ctx hW₂ hX
  rw [hSkewEval W₂, ← hCov, Finset.sum_union hDisj] at hDsum
  let L0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let L1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
  have hPart0 : (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 0),
      (H x y • (matterBlock W₂ p x * ctx.ω.matrix * (matterBlock W₂ p y)ᴴ) -
       H y x • (matterBlock W₂ p y * ctx.ω.matrix * (matterBlock W₂ p x)ᴴ))) =
      L0 * rightClockedSkewSum ctx H x y 0 * L0ᴴ := by
    unfold rightClockedSkewSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hW₂blk p x, hW₂blk p y, hW₁blk p x, hW₁blk p y, hp, hx, hy,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [L0, Matrix.mul_assoc]
  have hPart1 : (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 1),
      (H x y • (matterBlock W₂ p x * ctx.ω.matrix * (matterBlock W₂ p y)ᴴ) -
       H y x • (matterBlock W₂ p y * ctx.ω.matrix * (matterBlock W₂ p x)ᴴ))) =
      L1 * rightClockedSkewSum ctx H x y 1 * L1ᴴ := by
    unfold rightClockedSkewSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hW₂blk p x, hW₂blk p y, hW₁blk p x, hW₁blk p y, hp, hx, hy,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [L1, Matrix.mul_assoc]
  rw [hPart0, hPart1] at hDsum
  let C : Matter := relativeClockA ctx ⊗ₖ relativeClockB ctx
  have hL1l : L1ᴴ * L1 = 1 := by
    simp only [L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 1).1, (ctx.hLB_unit 1).1, kronecker_one_one]
  have hCeq : L1ᴴ * L0 = C := by
    simp only [L1, L0, C, relativeClockA, relativeClockB, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have hChEq : L0ᴴ * L1 = Cᴴ := by
    rw [← hCeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hCl : Cᴴ * C = 1 := by
    have hL0l : L0ᴴ * L0 = 1 := by
      simp only [L0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1, kronecker_one_one]
    have hL1r : L1 * L1ᴴ = 1 := by
      simp only [L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 1).2, (ctx.hLB_unit 1).2, kronecker_one_one]
    rw [← hChEq, ← hCeq]
    calc L0ᴴ * L1 * (L1ᴴ * L0) = L0ᴴ * (L1 * L1ᴴ) * L0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL1r, Matrix.mul_one, hL0l]
  have hConj0 : C * rightClockedSkewSum ctx H x y 0 * Cᴴ + rightClockedSkewSum ctx H x y 1 = 0 := by
    have h := congrArg (fun M => L1ᴴ * M * L1) hDsum
    dsimp only at h
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at h
    have h1 : L1ᴴ * (L0 * rightClockedSkewSum ctx H x y 0 * L0ᴴ) * L1 =
        C * rightClockedSkewSum ctx H x y 0 * Cᴴ := by
      calc L1ᴴ * (L0 * rightClockedSkewSum ctx H x y 0 * L0ᴴ) * L1
          = (L1ᴴ * L0) * rightClockedSkewSum ctx H x y 0 * (L0ᴴ * L1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCeq, hChEq]
    have h2 : L1ᴴ * (L1 * rightClockedSkewSum ctx H x y 1 * L1ᴴ) * L1 =
        rightClockedSkewSum ctx H x y 1 := by
      calc L1ᴴ * (L1 * rightClockedSkewSum ctx H x y 1 * L1ᴴ) * L1
          = (L1ᴴ * L1) * rightClockedSkewSum ctx H x y 1 * (L1ᴴ * L1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL1l, Matrix.one_mul, Matrix.mul_one]
    rwa [h1, h2] at h
  have hS1eq : rightClockedSkewSum ctx H x y 1 = -rightClockedSkewSum ctx H x y 0 :=
    eq_neg_of_add_eq_zero_right hSum0
  have hComm0 : rightClockedSkewSum ctx H x y 0 * C = C * rightClockedSkewSum ctx H x y 0 := by
    rw [hS1eq, ← sub_eq_add_neg, sub_eq_zero] at hConj0
    calc rightClockedSkewSum ctx H x y 0 * C
        = (C * rightClockedSkewSum ctx H x y 0 * Cᴴ) * C := by rw [hConj0]
      _ = C * rightClockedSkewSum ctx H x y 0 * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
      _ = C * rightClockedSkewSum ctx H x y 0 := by rw [hCl, Matrix.mul_one]
  have hComm1 : rightClockedSkewSum ctx H x y 1 * C = C * rightClockedSkewSum ctx H x y 1 := by
    rw [hS1eq, Matrix.neg_mul, Matrix.mul_neg, hComm0]
  exact ⟨hSum0, hComm0, hComm1⟩

/-- **`H`-FREE RIGHT-CLOCKED `T * D` SAME-BUS `hOpp` PARTIAL-TRACE ANNIHILATOR (ALL `r_op`, ALL `K`!):**
For EVERY `b : B`, `∑ p, T_{p, (0,b)} ((L_0 ω L_1ᴴ)) T_{p, (1,b)}ᴴ = 0` and
`∑ p, T_{p, (1,b)} ((L_1 ω L_0ᴴ)) T_{p, (0,b)}ᴴ = 0`! -/
theorem ctx_T_rightClocked_same_bus_partialTrace_eq_zero
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (b : B) :
    (∑ p : Label B, matterBlock ctx.T p ((0 : Qubit), b) *
        ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
        (matterBlock ctx.T p ((1 : Qubit), b))ᴴ = 0) ∧
    (∑ p : Label B, matterBlock ctx.T p ((1 : Qubit), b) *
        ((ctx.LA 1 ⊗ₖ ctx.LB 1) * ctx.ω.matrix * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
        (matterBlock ctx.T p ((0 : Qubit), b))ᴴ = 0) := by
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let W : Gate B := ctx.T * D
  have hW : W ∈ ctx.G := ctx.hG_mul ctx.T ctx.hT_mem D ctx.hD_mem
  have hWblk : ∀ p a : Label B,
      matterBlock W p a = matterBlock ctx.T p a * (ctx.LA a.1 ⊗ₖ ctx.LB a.1) := by
    intro p a
    rw [matterBlock_mul_eq, Finset.sum_eq_single a]
    · rw [matterBlock_sharedTemporalOp_eq, if_pos rfl]
    · intro t _ hta; rw [matterBlock_sharedTemporalOp_eq, if_neg hta, Matrix.mul_zero]
    · simp
  have hKer := hCompare_hOpp_same_bus_mem_kernel ctx K f hf hOpp hK hComm hCompare b
  constructor
  · have h := ctx_hAnn_single_busPartialTrace_eq_zero ctx hW hKer.1
    have hEq : (∑ p : Label B, matterBlock W p ((0 : Qubit), b) * ctx.ω.matrix *
        (matterBlock W p ((1 : Qubit), b))ᴴ) =
        ∑ p : Label B, matterBlock ctx.T p ((0 : Qubit), b) *
          ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
          (matterBlock ctx.T p ((1 : Qubit), b))ᴴ := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hWblk p (0, b), hWblk p (1, b), Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [hEq] at h
  · have h := ctx_hAnn_single_busPartialTrace_eq_zero ctx hW hKer.2
    have hEq : (∑ p : Label B, matterBlock W p ((1 : Qubit), b) * ctx.ω.matrix *
        (matterBlock W p ((0 : Qubit), b))ᴴ) =
        ∑ p : Label B, matterBlock ctx.T p ((1 : Qubit), b) *
          ((ctx.LA 1 ⊗ₖ ctx.LB 1) * ctx.ω.matrix * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
          (matterBlock ctx.T p ((0 : Qubit), b))ᴴ := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hWblk p (1, b), hWblk p (0, b), Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [hEq] at h

/-- **RIGHT-CLOCKED ADJOINT `Tᴴ * D` SAME-ORDER ANNIHILATOR (ALL `r_op`, ALL `K`!):**
For ANY same-order pair `p₀.1 = c, p₁.1 = c` with `Matrix.single p₁ p₀ 1 ∈ Ker_T`, applying `W = ctx.Tᴴ * D`
replaces `ω` by `(LA c ⊗ LB c) * ω * (LA c ⊗ LB c)ᴴ` in the adjoint `4×4` matrix annihilator! -/
theorem ctx_T_adj_rightClocked_sameOrder_partialTrace_eq_zero
    (ctx : QuantumContext B) {p₀ p₁ : Label B} {c : Qubit}
    (hp0 : p₀.1 = c) (hp1 : p₁.1 = c)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single p₁ p₀ (1 : ℂ))) :
    ∑ a : Label B, (matterBlock ctx.T p₁ a)ᴴ *
      ((ctx.LA c ⊗ₖ ctx.LB c) * ctx.ω.matrix * (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) *
      matterBlock ctx.T p₀ a = 0 := by
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let W : Gate B := ctx.Tᴴ * D
  have hW : W ∈ ctx.G := ctx.hG_mul ctx.Tᴴ (ctx.hG_adj ctx.T ctx.hT_mem) D ctx.hD_mem
  have hWblk : ∀ a r : Label B,
      matterBlock W a r = (matterBlock ctx.T r a)ᴴ * (ctx.LA r.1 ⊗ₖ ctx.LB r.1) := by
    intro a r
    rw [matterBlock_mul_eq, Finset.sum_eq_single r]
    · rw [matterBlock_conjTranspose_eq, matterBlock_sharedTemporalOp_eq, if_pos rfl]
    · intro t _ htr; rw [matterBlock_sharedTemporalOp_eq, if_neg htr, Matrix.mul_zero]
    · simp
  have h := ctx_hAnn_single_busPartialTrace_eq_zero ctx hW hX
  have hEq : (∑ a : Label B, matterBlock W a p₁ * ctx.ω.matrix * (matterBlock W a p₀)ᴴ) =
      ∑ a : Label B, (matterBlock ctx.T p₁ a)ᴴ *
        ((ctx.LA c ⊗ₖ ctx.LB c) * ctx.ω.matrix * (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) *
        matterBlock ctx.T p₀ a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hWblk a p₁, hWblk a p₀, hp1, hp0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rwa [hEq] at h

end RightClockedPartialTraceLaws

/-! ## Section 3: Exact `B = Fin 2` 4-Sector Single-Term `T²` Factorization & Direct `hTO_not_same_ray_A/B` Structural Contradiction! -/

section TwoBusT2FactorizationAndCommutantGuard

/-- **EXACT `B = Fin 2` 4-SECTOR SINGLE-TERM `T²` BLOCK FACTORIZATION (ARBITRARY WORD LENGTH, ALL `r_op ∈ {1,2,3,4}`, ALL CLOCKS!):**
On `B = Fin 2` with `K * ω = c • ω` (`c * f x = 1`), `ω` invertible, and cross-order edge `(x, y)`
(`x = (0, bx), y = (1, by_), H y x ≠ 0`), letting `x' := (0, by_)` and `y' := (1, bx)`:
EVERY block of `ctx.T * ctx.T` collapses to a SINGLE matrix product:
1. `(T²)_{p, a} = T_{p, x} * T_{x, a}` for `p.1 = 0, f a = f x`,
2. `(T²)_{p, b} = T_{p, y} * T_{y, b}` for `p.1 = 0, f b ≠ f x`,
3. `(T²)_{q, a} = T_{q, x'} * T_{x', a}` for `q.1 = 1, f a = f x`,
4. `(T²)_{q, b} = T_{q, y'} * T_{y', b}` for `q.1 = 1, f b ≠ f x`! -/
theorem twoBus_scalarK_invertible_omega_T_sq_single_term_pos
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {bx by_ : Fin 2} (hHyx : H ((1 : Qubit), by_) ((0 : Qubit), bx) ≠ 0)
    (hPos : c * f ((0 : Qubit), bx) = 1) :
    let x : Label (Fin 2) := (0, bx)
    let y : Label (Fin 2) := (1, by_)
    let x' : Label (Fin 2) := (0, by_)
    let y' : Label (Fin 2) := (1, bx)
    (∀ p a : Label (Fin 2), p.1 = 0 → f a = f x →
      matterBlock (ctx.T * ctx.T) p a = matterBlock ctx.T p x * matterBlock ctx.T x a) ∧
    (∀ p b : Label (Fin 2), p.1 = 0 → f b ≠ f x →
      matterBlock (ctx.T * ctx.T) p b = matterBlock ctx.T p y * matterBlock ctx.T y b) ∧
    (∀ q a : Label (Fin 2), q.1 = 1 → f a = f x →
      matterBlock (ctx.T * ctx.T) q a = matterBlock ctx.T q x' * matterBlock ctx.T x' a) ∧
    (∀ q b : Label (Fin 2), q.1 = 1 → f b ≠ f x →
      matterBlock (ctx.T * ctx.T) q b = matterBlock ctx.T q y' * matterBlock ctx.T y' b) := by
  intro x y x' y'
  have hUniq := twoBus_unique_same_f_per_order ctx H hk K f hf hOpp hK hComm hCompare
    (x := x) (y := y) rfl rfl hHyx
  have hfxy : f x = f y := hCompare_hOpp_edge_same_f ctx H hk K f hf hK hComm hCompare hHyx
  have hbxNe : bx ≠ by_ := by
    intro hEq; subst hEq
    have hNe : f (0, bx) ≠ f (1, bx) := by
      rw [hOpp bx]; rcases hf (1, bx) with h | h <;> rw [h] <;> norm_num
    exact hNe hfxy
  have hfxSq : f x * f x = 1 := by rcases hf x with h | h <;> rw [h] <;> norm_num
  have hcEq : c = f x := by
    calc c = c * (f x * f x) := by rw [hfxSq, mul_one]
      _ = (c * f x) * f x := by ring
      _ = f x := by rw [hPos, one_mul]
  -- Forbidden-order vanishing of `T_{r, s}` whenever `(if r.1 = 0 then 1 else -1) * f s ≠ c`!
  have hZeroForb : ∀ r s : Label (Fin 2),
      (if r.1 = 0 then (1 : ℂ) else -1) * f s ≠ c → matterBlock ctx.T r s = 0 := by
    intro r s hNe
    have hE := hCompare_block_eigen_K_omega ctx K f hf hCompare r s
    rw [hKsc, Matrix.mul_smul] at hE
    have hSub : (c - (if r.1 = 0 then (1 : ℂ) else -1) * f s) • (matterBlock ctx.T r s * ctx.ω.matrix) = 0 := by
      rw [sub_smul, hE, sub_self]
    have hP0 : matterBlock ctx.T r s * ctx.ω.matrix = 0 :=
      (smul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr (Ne.symm hNe))
    calc matterBlock ctx.T r s = (matterBlock ctx.T r s * ctx.ω.matrix) * ωinv := by
            rw [Matrix.mul_assoc, hωinv, Matrix.mul_one]
      _ = 0 := by rw [hP0, Matrix.zero_mul]
  -- Helper: unique label in `{t | t.1 = q ∧ f t = target}`
  have hUniqNeg0 : ∀ t : Label (Fin 2), t.1 = 0 → f t ≠ f x → t = x' := by
    intro ⟨qt, bt⟩ ht0 hft
    dsimp only at ht0; subst ht0
    by_contra hne
    have hbtNe : bt ≠ by_ := fun h => hne (by subst h; rfl)
    have hbtEq : bt = bx := by
      fin_cases bx <;> fin_cases by_ <;> fin_cases bt <;>
        first | rfl | exact absurd rfl hbxNe | exact absurd rfl hbtNe
    subst hbtEq; exact hft rfl
  have hUniqNeg1 : ∀ t : Label (Fin 2), t.1 = 1 → f t ≠ f x → t = y' := by
    intro ⟨qt, bt⟩ ht1 hft
    dsimp only at ht1; subst ht1
    by_contra hne
    have hbtNe : bt ≠ bx := fun h => hne (by subst h; rfl)
    have hbtEq : bt = by_ := by
      fin_cases bx <;> fin_cases by_ <;> fin_cases bt <;>
        first | rfl | exact absurd rfl hbxNe | exact absurd rfl hbtNe
    subst hbtEq; exact hft hfxy.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p a hp0 hfa
    rw [matterBlock_mul_eq, Finset.sum_eq_single x]
    · intro t _ htx
      by_cases ht0 : t.1 = 0
      · have hft : f t ≠ f x := fun h => htx (hUniq.1 t ht0 h)
        rw [hZeroForb p t (by rw [hp0, if_pos rfl, one_mul, hcEq]; exact hft), Matrix.zero_mul]
      · have ht1 : t.1 = 1 := by
          rcases t with ⟨qt, bt⟩; fin_cases qt
          · exact absurd rfl ht0
          · rfl
        rw [hZeroForb t a (by rw [ht1, if_neg one_ne_zero, neg_one_mul, hfa, hcEq]
                              rcases hf x with h | h <;> rw [h] <;> norm_num), Matrix.mul_zero]
    · simp
  · intro p b hp0 hfb
    rw [matterBlock_mul_eq, Finset.sum_eq_single y]
    · intro t _ hty
      by_cases ht1 : t.1 = 1
      · have hft : f t ≠ f x := fun h => hty (hUniq.2 t ht1 (h.trans hfxy))
        rw [hZeroForb p t (by rw [hp0, if_pos rfl, one_mul, hcEq]; exact hft), Matrix.zero_mul]
      · have ht0 : t.1 = 0 := by
          rcases t with ⟨qt, bt⟩; fin_cases qt
          · rfl
          · exact absurd rfl ht1
        rw [hZeroForb t b (by rw [ht0, if_pos rfl, one_mul, hcEq]; exact hfb), Matrix.mul_zero]
    · simp
  · intro q a hq1 hfa
    rw [matterBlock_mul_eq, Finset.sum_eq_single x']
    · intro t _ htx'
      by_cases ht0 : t.1 = 0
      · have hft : f t = f x := by by_contra hNe; exact htx' (hUniqNeg0 t ht0 hNe)
        rw [hZeroForb q t (by rw [hq1, if_neg one_ne_zero, neg_one_mul, hft, hcEq]
                              rcases hf x with h | h <;> rw [h] <;> norm_num), Matrix.zero_mul]
      · have ht1 : t.1 = 1 := by
          rcases t with ⟨qt, bt⟩; fin_cases qt
          · exact absurd rfl ht0
          · rfl
        rw [hZeroForb t a (by rw [ht1, if_neg one_ne_zero, neg_one_mul, hfa, hcEq]
                              rcases hf x with h | h <;> rw [h] <;> norm_num), Matrix.mul_zero]
    · simp
  · intro q b hq1 hfb
    rw [matterBlock_mul_eq, Finset.sum_eq_single y']
    · intro t _ hty'
      by_cases ht1 : t.1 = 1
      · have hft : f t = f x := by by_contra hNe; exact hty' (hUniqNeg1 t ht1 hNe)
        rw [hZeroForb q t (by rw [hq1, if_neg one_ne_zero, neg_one_mul, hft, hcEq]
                              rcases hf x with h | h <;> rw [h] <;> norm_num), Matrix.zero_mul]
      · have ht0 : t.1 = 0 := by
          rcases t with ⟨qt, bt⟩; fin_cases qt
          · rfl
          · exact absurd rfl ht1
        rw [hZeroForb t b (by rw [ht0, if_pos rfl, one_mul, hcEq]; exact hfb), Matrix.mul_zero]
    · simp

/-- **`B = Fin 2` `T²` SAME-BUS FORCES UNITARY COMMUTATION `(U₁ᴴ U₀) * ω = ω * (U₁ᴴ U₀)` (ALL `r_op ∈ {1,2,3,4}`!):**
On `B = Fin 2` with `K * ω = c • ω` (`c * f x = 1`), `ω` invertible, unitary-multiple order-`0` blocks
`T_{x, x} = c₀ • U₀, T_{x, y} = d₀ • U₀, T_{x', x} = c₁ • U₁, T_{x', y} = d₁ • U₁` (`c₀, d₀ ≠ 0`, `U₀, U₁`
ARBITRARY unitaries — NOT proportional!), and `T_{y', y'} = 0, T_{y, y'} = e • V` (`e ≠ 0`, `V` unitary):
if `W := U₁ᴴ * U₀` commutes with `U₀` and `V`, then **`W * ctx.ω.matrix = ctx.ω.matrix * W`**! -/
theorem twoBus_scalarK_T_sq_same_bus_forces_unitary_commute_omega
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {bx by_ : Fin 2} (hHyx : H ((1 : Qubit), by_) ((0 : Qubit), bx) ≠ 0)
    (hPos : c * f ((0 : Qubit), bx) = 1)
    (c₀ d₀ c₁ d₁ e : ℂ) (hc0 : c₀ ≠ 0) (hd0 : d₀ ≠ 0) (he : e ≠ 0)
    (U₀ U₁ V : Matter)
    (hU0l : U₀ᴴ * U₀ = 1) (hU1l : U₁ᴴ * U₁ = 1)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hTxx : matterBlock ctx.T ((0 : Qubit), bx) ((0 : Qubit), bx) = c₀ • U₀)
    (hTxy : matterBlock ctx.T ((0 : Qubit), bx) ((1 : Qubit), by_) = d₀ • U₀)
    (hTx'x : matterBlock ctx.T ((0 : Qubit), by_) ((0 : Qubit), bx) = c₁ • U₁)
    (hTx'y : matterBlock ctx.T ((0 : Qubit), by_) ((1 : Qubit), by_) = d₁ • U₁)
    (hTy'y' : matterBlock ctx.T ((1 : Qubit), bx) ((1 : Qubit), bx) = 0)
    (hTyy' : matterBlock ctx.T ((1 : Qubit), by_) ((1 : Qubit), bx) = e • V)
    (hCommU0 : (U₁ᴴ * U₀) * U₀ = U₀ * (U₁ᴴ * U₀))
    (hCommV : (U₁ᴴ * U₀) * V = V * (U₁ᴴ * U₀)) :
    (U₁ᴴ * U₀) * ctx.ω.matrix = ctx.ω.matrix * (U₁ᴴ * U₀) := by
  let x : Label (Fin 2) := (0, bx)
  let y : Label (Fin 2) := (1, by_)
  let x' : Label (Fin 2) := (0, by_)
  let y' : Label (Fin 2) := (1, bx)
  have hT2 := twoBus_scalarK_invertible_omega_T_sq_single_term_pos ctx H hk K c f hf hOpp hK hComm
    hKsc hCompare ωinv hωinv hHyx hPos
  have hfy'Ne : f y' ≠ f x := by
    dsimp only [x, y']; rw [hOpp bx]
    rcases hf (1, bx) with h | h <;> rw [h] <;> norm_num
  have hbxNe : bx ≠ by_ := by
    intro hEq; subst hEq
    have hfxy : f ((0 : Qubit), bx) = f ((1 : Qubit), bx) :=
      hCompare_hOpp_edge_same_f ctx H hk K f hf hK hComm hCompare hHyx
    exact hfy'Ne hfxy.symm
  -- 1. Evaluate `∑ p, (T²)_{p, x} ω (T²)_{p, y'}ᴴ = 0` across the 4 labels `{x, x', y, y'}`!
  have hSum0 := (ctx_T_sq_same_bus_partialTrace_eq_zero ctx K f hf hOpp hK hComm hCompare bx).2
  have hSplit4 : ∀ g : Label (Fin 2) → Matter,
      (∑ p : Label (Fin 2), g p) = g x + g x' + g y + g y' := fun g => by
    have h4 : (Finset.univ : Finset (Label (Fin 2))) = {x, x', y, y'} := by
      ext ⟨q, b⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases q <;> fin_cases bx <;> fin_cases by_ <;> fin_cases b <;>
        first | exact absurd rfl hbxNe | simp [x, x', y, y']
    have h1 : x ∉ ({x', y, y'} : Finset (Label (Fin 2))) := by simp [x, x', y, y', hbxNe]
    have h2 : x' ∉ ({y, y'} : Finset (Label (Fin 2))) := by simp [x', y, y']
    have h3 : y ≠ y' := by simp [y, y', Ne.symm hbxNe]
    rw [h4, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
    abel
  rw [hSplit4] at hSum0
  have hTy_y' : matterBlock (ctx.T * ctx.T) y y' = 0 := by
    rw [hT2.2.2.2 y y' rfl hfy'Ne, hTy'y', Matrix.mul_zero]
  have hTy'_y' : matterBlock (ctx.T * ctx.T) y' y' = 0 := by
    rw [hT2.2.2.2 y' y' rfl hfy'Ne, hTy'y', Matrix.mul_zero]
  rw [hTy_y', hTy'_y'] at hSum0
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero] at hSum0
  rw [hT2.1 x x rfl rfl, hT2.2.1 x y' rfl hfy'Ne,
      hT2.1 x' x rfl rfl, hT2.2.1 x' y' rfl hfy'Ne] at hSum0
  -- 2. Column orthogonality `(Tᴴ * T)_{x, y} = 0` forces `c₁ * star d₁ = -(c₀ * star d₀)`!
  have hCoeffRel : c₁ * star d₁ = -(c₀ * star d₀) := by
    have hfxSq : f x * f x = 1 := by rcases hf x with h | h <;> rw [h] <;> norm_num
    have hcEq : c = f x := by
      calc c = c * (f x * f x) := by rw [hfxSq, mul_one]
        _ = (c * f x) * f x := by ring
        _ = f x := by rw [hPos, one_mul]
    have hZeroForb : ∀ q : Label (Fin 2), q.1 = 1 → matterBlock ctx.T q x = 0 := by
      intro q hq1
      have hE := hCompare_block_eigen_K_omega ctx K f hf hCompare q x
      rw [hKsc, Matrix.mul_smul, hq1, if_neg one_ne_zero, neg_one_mul, hcEq] at hE
      have hSub : (f x - (-f x)) • (matterBlock ctx.T q x * ctx.ω.matrix) = 0 := by
        rw [sub_smul, hE, sub_self]
      have hNz : f x - (-f x) ≠ 0 := by rcases hf x with h | h <;> rw [h] <;> norm_num
      have hP0 : matterBlock ctx.T q x * ctx.ω.matrix = 0 := (smul_eq_zero.mp hSub).resolve_left hNz
      calc matterBlock ctx.T q x = (matterBlock ctx.T q x * ctx.ω.matrix) * ωinv := by
              rw [Matrix.mul_assoc, hωinv, Matrix.mul_one]
        _ = 0 := by rw [hP0, Matrix.zero_mul]
    have hTU := (ctx.hG_unit ctx.T ctx.hT_mem).1
    have hOrth := matterBlock_mul_eq ctx.Tᴴ ctx.T x y
    rw [hTU] at hOrth
    have hOne0 : matterBlock (1 : Gate (Fin 2)) x y = 0 := by
      ext a b; simp [matterBlock, Matrix.submatrix_apply, x, y]
    rw [hOne0] at hOrth
    simp_rw [matterBlock_conjTranspose_eq] at hOrth
    rw [hSplit4] at hOrth
    rw [hZeroForb y rfl, hZeroForb y' rfl] at hOrth
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero] at hOrth
    rw [hTxx, hTxy, hTx'x, hTx'y, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hU0l, hU1l, ← add_smul] at hOrth
    have h00 := congrFun (congrFun hOrth.symm (0, 0)) (0, 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h00
    have hNeg := eq_neg_of_add_eq_zero_right h00
    have hSt := congrArg star hNeg
    simpa [star_mul', star_neg, star_star, mul_comm] using hSt
  -- 3. Substitute `hTxx, hTxy, hTx'x, hTx'y, hTyy'` and `hCoeffRel` into `hSum0`!
  let M : Matter := U₀ * ctx.ω.matrix * Vᴴ
  have hTerm0 : matterBlock ctx.T x x * matterBlock ctx.T x x * ctx.ω.matrix *
      (matterBlock ctx.T x y * matterBlock ctx.T y y')ᴴ =
      ((c₀ * star d₀) * (c₀ * star e)) • (U₀ * M * U₀ᴴ) := by
    rw [hTxx, hTxy, hTyy']
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, M, Matrix.mul_assoc]
    congr 1; rw [star_mul']; ring
  have hTerm1 : matterBlock ctx.T x' x * matterBlock ctx.T x x * ctx.ω.matrix *
      (matterBlock ctx.T x' y * matterBlock ctx.T y y')ᴴ =
      (-(c₀ * star d₀) * (c₀ * star e)) • (U₁ * M * U₁ᴴ) := by
    rw [hTx'x, hTxx, hTx'y, hTyy']
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, M, Matrix.mul_assoc]
    congr 1
    rw [star_mul']
    calc star e * star d₁ * (c₀ * c₁) = (c₁ * star d₁) * (c₀ * star e) := by ring
      _ = -(c₀ * star d₀) * (c₀ * star e) := by rw [hCoeffRel]
  rw [hTerm0, hTerm1, neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hSum0
  have hScNe : (c₀ * star d₀) * (c₀ * star e) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc0 (star_ne_zero.mpr hd0)) (mul_ne_zero hc0 (star_ne_zero.mpr he))
  have hConjEq : U₀ * M * U₀ᴴ = U₁ * M * U₁ᴴ :=
    sub_eq_zero.mp ((smul_eq_zero.mp hSum0).resolve_left hScNe)
  -- 4. Deduce `(U₁ᴴ * U₀) * M = M * (U₁ᴴ * U₀)`, then cancel `U₀` on left and `Vᴴ` on right!
  let W : Matter := U₁ᴴ * U₀
  have hWM : W * M = M * W := by
    calc W * M = U₁ᴴ * (U₀ * M * U₀ᴴ) * U₀ := by
            simp only [W, Matrix.mul_assoc]; rw [hU0l, Matrix.mul_one]
      _ = U₁ᴴ * (U₁ * M * U₁ᴴ) * U₀ := by rw [hConjEq]
      _ = (U₁ᴴ * U₁) * M * (U₁ᴴ * U₀) := by simp only [Matrix.mul_assoc]
      _ = M * W := by rw [hU1l, Matrix.one_mul]
  have hCommVh : W * Vᴴ = Vᴴ * W := by
    calc W * Vᴴ = Vᴴ * (V * W) * Vᴴ := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul]
      _ = Vᴴ * (W * V) * Vᴴ := by rw [← hCommV]
      _ = Vᴴ * W * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * W := by rw [hVr, Matrix.mul_one]
  have hSand : U₀ * (W * ctx.ω.matrix) * Vᴴ = U₀ * (ctx.ω.matrix * W) * Vᴴ := by
    calc U₀ * (W * ctx.ω.matrix) * Vᴴ = (U₀ * W) * ctx.ω.matrix * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = (W * U₀) * ctx.ω.matrix * Vᴴ := by rw [← hCommU0]
      _ = W * M := by simp only [M, Matrix.mul_assoc]
      _ = M * W := hWM
      _ = U₀ * ctx.ω.matrix * (Vᴴ * W) := by simp only [M, Matrix.mul_assoc]
      _ = U₀ * ctx.ω.matrix * (W * Vᴴ) := by rw [← hCommVh]
      _ = U₀ * (ctx.ω.matrix * W) * Vᴴ := by simp only [Matrix.mul_assoc]
  calc W * ctx.ω.matrix = (U₀ᴴ * U₀) * (W * ctx.ω.matrix) * (Vᴴ * V) := by
          rw [hU0l, hVl, Matrix.one_mul, Matrix.mul_one]
    _ = U₀ᴴ * (U₀ * (W * ctx.ω.matrix) * Vᴴ) * V := by simp only [Matrix.mul_assoc]
    _ = U₀ᴴ * (U₀ * (ctx.ω.matrix * W) * Vᴴ) * V := by rw [hSand]
    _ = (U₀ᴴ * U₀) * (ctx.ω.matrix * W) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = ctx.ω.matrix * W := by rw [hU0l, hVl, Matrix.one_mul, Matrix.mul_one]

/-- **DIRECT `T² → hTO_not_same_ray_A` STRUCTURAL CONTRADICTION (`B = Fin 2`, ALL `r_op ∈ {1,2,3,4}`, ZERO `T² ≠ 0` PREMISE!):**
Closes `R12_1D`, `R12_1E`, `R13_5A`, `R13_5B` directly via `ctx_false_of_relativeClock_commutant_A`
whenever `U₁ᴴ * U₀ = Q ⊗ₖ 1` for ANY non-scalar `Q : QMat` commuting with `relativeClockA ctx`! -/
theorem twoBus_scalarK_T_sq_false_of_siteA_clock_commutant
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {bx by_ : Fin 2} (hHyx : H ((1 : Qubit), by_) ((0 : Qubit), bx) ≠ 0)
    (hPos : c * f ((0 : Qubit), bx) = 1)
    (c₀ d₀ c₁ d₁ e : ℂ) (hc0 : c₀ ≠ 0) (hd0 : d₀ ≠ 0) (he : e ≠ 0)
    (U₀ U₁ V : Matter)
    (hU0l : U₀ᴴ * U₀ = 1) (hU1l : U₁ᴴ * U₁ = 1)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hTxx : matterBlock ctx.T ((0 : Qubit), bx) ((0 : Qubit), bx) = c₀ • U₀)
    (hTxy : matterBlock ctx.T ((0 : Qubit), bx) ((1 : Qubit), by_) = d₀ • U₀)
    (hTx'x : matterBlock ctx.T ((0 : Qubit), by_) ((0 : Qubit), bx) = c₁ • U₁)
    (hTx'y : matterBlock ctx.T ((0 : Qubit), by_) ((1 : Qubit), by_) = d₁ • U₁)
    (hTy'y' : matterBlock ctx.T ((1 : Qubit), bx) ((1 : Qubit), bx) = 0)
    (hTyy' : matterBlock ctx.T ((1 : Qubit), by_) ((1 : Qubit), bx) = e • V)
    (hCommU0 : (U₁ᴴ * U₀) * U₀ = U₀ * (U₁ᴴ * U₀))
    (hCommV : (U₁ᴴ * U₀) * V = V * (U₁ᴴ * U₀))
    (Q : QMat) (hW_eq : U₁ᴴ * U₀ = Q ⊗ₖ (1 : QMat))
    (hQ_ns : ∀ μ : ℂ, Q ≠ μ • (1 : QMat))
    (hQ_clock : Q * relativeClockA ctx = relativeClockA ctx * Q) :
    False := by
  have hCommω := twoBus_scalarK_T_sq_same_bus_forces_unitary_commute_omega ctx H hk K c f hf hOpp
    hK hComm hKsc hCompare ωinv hωinv hHyx hPos c₀ d₀ c₁ d₁ e hc0 hd0 he U₀ U₁ V
    hU0l hU1l hVl hVr hTxx hTxy hTx'x hTx'y hTy'y' hTyy' hCommU0 hCommV
  rw [hW_eq] at hCommω
  exact ctx_false_of_relativeClock_commutant_A ctx Q hQ_ns hQ_clock hCommω

/-- **DIRECT `T² → hTO_not_same_ray_B` STRUCTURAL CONTRADICTION (`B = Fin 2`, Exact Site-B Mirror!):** -/
theorem twoBus_scalarK_T_sq_false_of_siteB_clock_commutant
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {bx by_ : Fin 2} (hHyx : H ((1 : Qubit), by_) ((0 : Qubit), bx) ≠ 0)
    (hPos : c * f ((0 : Qubit), bx) = 1)
    (c₀ d₀ c₁ d₁ e : ℂ) (hc0 : c₀ ≠ 0) (hd0 : d₀ ≠ 0) (he : e ≠ 0)
    (U₀ U₁ V : Matter)
    (hU0l : U₀ᴴ * U₀ = 1) (hU1l : U₁ᴴ * U₁ = 1)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hTxx : matterBlock ctx.T ((0 : Qubit), bx) ((0 : Qubit), bx) = c₀ • U₀)
    (hTxy : matterBlock ctx.T ((0 : Qubit), bx) ((1 : Qubit), by_) = d₀ • U₀)
    (hTx'x : matterBlock ctx.T ((0 : Qubit), by_) ((0 : Qubit), bx) = c₁ • U₁)
    (hTx'y : matterBlock ctx.T ((0 : Qubit), by_) ((1 : Qubit), by_) = d₁ • U₁)
    (hTy'y' : matterBlock ctx.T ((1 : Qubit), bx) ((1 : Qubit), bx) = 0)
    (hTyy' : matterBlock ctx.T ((1 : Qubit), by_) ((1 : Qubit), bx) = e • V)
    (hCommU0 : (U₁ᴴ * U₀) * U₀ = U₀ * (U₁ᴴ * U₀))
    (hCommV : (U₁ᴴ * U₀) * V = V * (U₁ᴴ * U₀))
    (Q : QMat) (hW_eq : U₁ᴴ * U₀ = (1 : QMat) ⊗ₖ Q)
    (hQ_ns : ∀ μ : ℂ, Q ≠ μ • (1 : QMat))
    (hQ_clock : Q * relativeClockB ctx = relativeClockB ctx * Q) :
    False := by
  have hCommω := twoBus_scalarK_T_sq_same_bus_forces_unitary_commute_omega ctx H hk K c f hf hOpp
    hK hComm hKsc hCompare ωinv hωinv hHyx hPos c₀ d₀ c₁ d₁ e hc0 hd0 he U₀ U₁ V
    hU0l hU1l hVl hVr hTxx hTxy hTx'x hTx'y hTy'y' hTyy' hCommU0 hCommV
  rw [hW_eq] at hCommω
  exact ctx_false_of_relativeClock_commutant_B ctx Q hQ_ns hQ_clock hCommω

end TwoBusT2FactorizationAndCommutantGuard

/-! ## Section 4: Standalone Chart-Level `11/1000` Consumer Returns (ZERO `hBranch`, ZERO `allPairs`!) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (Existential-Pair Missing-Edge Adjoint Closure → `11/1000`, ZERO `allPairs`, ZERO `hBip`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_exists_missing_edge_adj_pop_sum_or_clock_comm_ne_zero
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEx : ∃ p₀ p₁ : Label (Fin rest), p₀ ≠ p₁ ∧ H p₀ p₁ = 0 ∧
      ((∃ a : Label (Fin rest), (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
       adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
       adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
         (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_exists_missing_edge_adj_pop_sum_or_clock_comm_ne_zero ctx H hk hEx).elim

/-- **STANDALONE CONSUMER RETURN (`H`-Free Existential-Pair `f`-Separated Adjoint Closure → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_exists_f_ne_adj_pop_sum_or_clock_comm_ne_zero
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hEx : ∀ (f : Label (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      ∃ p₀ p₁ : Label (Fin rest), f p₀ ≠ f p₁ ∧
        ((∃ a : Label (Fin rest), (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
         adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
         adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
           (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (ctx_false_of_exists_f_ne_adj_pop_sum_or_clock_comm_ne_zero
    ctx K f hf hK hComm hCompare (hEx f hf hOpp)).elim

/-- **STANDALONE CONSUMER RETURN (Unified 24/24 Master `EX_PAIR_ADJ ∨ T²_SAME_BUS` Return → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_exists_adj_or_T_sq_same_bus
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hHit :
      (∃ p₀ p₁ : Label (Fin rest), p₀ ≠ p₁ ∧ H p₀ p₁ = 0 ∧
        ((∃ a : Label (Fin rest), (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
         adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
         adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
           (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0)) ∨
      (∃ b : Fin rest,
        (∑ p : Label (Fin rest), matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b) * ctx.ω.matrix *
            (matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b))ᴴ ≠ 0) ∨
        (∑ p : Label (Fin rest), matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b) * ctx.ω.matrix *
            (matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b))ᴴ ≠ 0))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (ctx_false_of_exists_missing_edge_or_T_sq_same_bus
    ctx H hk K f hf hOpp hK hComm hCompare hHit).elim

/-- **STANDALONE CONSUMER RETURN (Right-Clocked `T * D` & `D * T * D` Skew Closure → `11/1000`, ALL `r_op`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_rightClocked_skew_sum_or_clock_comm_ne_zero
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (hFail : rightClockedSkewSum ctx H x y 0 + rightClockedSkewSum ctx H x y 1 ≠ 0 ∨
      rightClockedSkewSum ctx H x y 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
        (relativeClockA ctx ⊗ₖ relativeClockB ctx) * rightClockedSkewSum ctx H x y 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have h := ctx_T_rightClocked_skew_eq_zero_and_clock_commutant ctx H hk hx hy
  rcases hFail with h1 | h2
  · exact (h1 h.1).elim
  · exact (h2 h.2.1).elim

/-- **STANDALONE CONSUMER RETURN (`H`-Free Right-Clocked `T * D` Same-Bus Closure → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_rightClocked_same_bus_partialTrace_ne_zero
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (b : Fin rest)
    (hNe : (∑ p : Label (Fin rest), matterBlock ctx.T p ((0 : Qubit), b) *
        ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
        (matterBlock ctx.T p ((1 : Qubit), b))ᴴ ≠ 0) ∨
      (∑ p : Label (Fin rest), matterBlock ctx.T p ((1 : Qubit), b) *
        ((ctx.LA 1 ⊗ₖ ctx.LB 1) * ctx.ω.matrix * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
        (matterBlock ctx.T p ((0 : Qubit), b))ᴴ ≠ 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hZ := ctx_T_rightClocked_same_bus_partialTrace_eq_zero ctx K f hf hOpp hK hComm hCompare b
  rcases hNe with h1 | h2
  · exact (h1 hZ.1).elim
  · exact (h2 hZ.2).elim

/-- **STANDALONE CONSUMER RETURN (General `W ∈ ctx.G` `H`-Free `f`-Separated Closure → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_exists_word_group_f_ne_pop_or_partialTrace_ne_zero
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hEx : ∀ (f : Label (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      ∃ (W : Gate (Fin rest)), W ∈ ctx.G ∧ ∃ a b : Label (Fin rest), f a ≠ f b ∧
        ((∃ p : Label (Fin rest), (ctx.ω.matrix * ((matterBlock W p b)ᴴ * matterBlock W p a)).trace ≠ 0) ∨
         (∑ p : Label (Fin rest), matterBlock W p a * ctx.ω.matrix * (matterBlock W p b)ᴴ ≠ 0))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (ctx_false_of_exists_word_group_f_ne_pop_or_partialTrace_ne_zero
    ctx K f hf hK hComm hCompare (hEx f hf hOpp)).elim

/-- **STANDALONE CONSUMER RETURN (`B = Fin 2` Direct `T² → hTO_not_same_ray_A` Structural Closure → `11/1000`, ZERO `T² ≠ 0` PREMISE!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_twoBus_scalarK_T_sq_siteA_clock_commutant
    (m : ConcreteSemantics.Model)
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {bx by_ : Fin 2} (hHyx : H ((1 : Qubit), by_) ((0 : Qubit), bx) ≠ 0)
    (hPos : c * f ((0 : Qubit), bx) = 1)
    (c₀ d₀ c₁ d₁ e : ℂ) (hc0 : c₀ ≠ 0) (hd0 : d₀ ≠ 0) (he : e ≠ 0)
    (U₀ U₁ V : Matter)
    (hU0l : U₀ᴴ * U₀ = 1) (hU1l : U₁ᴴ * U₁ = 1)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hTxx : matterBlock ctx.T ((0 : Qubit), bx) ((0 : Qubit), bx) = c₀ • U₀)
    (hTxy : matterBlock ctx.T ((0 : Qubit), bx) ((1 : Qubit), by_) = d₀ • U₀)
    (hTx'x : matterBlock ctx.T ((0 : Qubit), by_) ((0 : Qubit), bx) = c₁ • U₁)
    (hTx'y : matterBlock ctx.T ((0 : Qubit), by_) ((1 : Qubit), by_) = d₁ • U₁)
    (hTy'y' : matterBlock ctx.T ((1 : Qubit), bx) ((1 : Qubit), bx) = 0)
    (hTyy' : matterBlock ctx.T ((1 : Qubit), by_) ((1 : Qubit), bx) = e • V)
    (hCommU0 : (U₁ᴴ * U₀) * U₀ = U₀ * (U₁ᴴ * U₀))
    (hCommV : (U₁ᴴ * U₀) * V = V * (U₁ᴴ * U₀))
    (Q : QMat) (hW_eq : U₁ᴴ * U₀ = Q ⊗ₖ (1 : QMat))
    (hQ_ns : ∀ μ : ℂ, Q ≠ μ • (1 : QMat))
    (hQ_clock : Q * relativeClockA ctx = relativeClockA ctx * Q) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (twoBus_scalarK_T_sq_false_of_siteA_clock_commutant ctx H hk K c f hf hOpp hK hComm hKsc hCompare
    ωinv hωinv hHyx hPos c₀ d₀ c₁ d₁ e hc0 hd0 he U₀ U₁ V hU0l hU1l hVl hVr
    hTxx hTxy hTx'x hTx'y hTy'y' hTyy' hCommU0 hCommV Q hW_eq hQ_ns hQ_clock).elim

/-- **STANDALONE CONSUMER RETURN (`B = Fin 2` Direct `T² → hTO_not_same_ray_B` Structural Closure → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_twoBus_scalarK_T_sq_siteB_clock_commutant
    (m : ConcreteSemantics.Model)
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {bx by_ : Fin 2} (hHyx : H ((1 : Qubit), by_) ((0 : Qubit), bx) ≠ 0)
    (hPos : c * f ((0 : Qubit), bx) = 1)
    (c₀ d₀ c₁ d₁ e : ℂ) (hc0 : c₀ ≠ 0) (hd0 : d₀ ≠ 0) (he : e ≠ 0)
    (U₀ U₁ V : Matter)
    (hU0l : U₀ᴴ * U₀ = 1) (hU1l : U₁ᴴ * U₁ = 1)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hTxx : matterBlock ctx.T ((0 : Qubit), bx) ((0 : Qubit), bx) = c₀ • U₀)
    (hTxy : matterBlock ctx.T ((0 : Qubit), bx) ((1 : Qubit), by_) = d₀ • U₀)
    (hTx'x : matterBlock ctx.T ((0 : Qubit), by_) ((0 : Qubit), bx) = c₁ • U₁)
    (hTx'y : matterBlock ctx.T ((0 : Qubit), by_) ((1 : Qubit), by_) = d₁ • U₁)
    (hTy'y' : matterBlock ctx.T ((1 : Qubit), bx) ((1 : Qubit), bx) = 0)
    (hTyy' : matterBlock ctx.T ((1 : Qubit), by_) ((1 : Qubit), bx) = e • V)
    (hCommU0 : (U₁ᴴ * U₀) * U₀ = U₀ * (U₁ᴴ * U₀))
    (hCommV : (U₁ᴴ * U₀) * V = V * (U₁ᴴ * U₀))
    (Q : QMat) (hW_eq : U₁ᴴ * U₀ = (1 : QMat) ⊗ₖ Q)
    (hQ_ns : ∀ μ : ℂ, Q ≠ μ • (1 : QMat))
    (hQ_clock : Q * relativeClockB ctx = relativeClockB ctx * Q) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (twoBus_scalarK_T_sq_false_of_siteB_clock_commutant ctx H hk K c f hf hOpp hK hComm hKsc hCompare
    ωinv hωinv hHyx hPos c₀ d₀ c₁ d₁ e hc0 hd0 he U₀ U₁ V hU0l hU1l hVl hVr
    hTxx hTxy hTx'x hTx'y hTy'y' hTyy' hCommU0 hCommV Q hW_eq hQ_ns hQ_clock).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose
