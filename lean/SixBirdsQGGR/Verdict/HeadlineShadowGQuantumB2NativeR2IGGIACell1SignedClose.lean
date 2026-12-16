import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1Finish
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition

/-!
# Native Strict-B2 `r = 2` Cross-Order IG/GI Cell 1 (`IGGI_A_C1_SCALAR_K_FULL_RANK`):
# Same-Chart Full-Alphabet Signed-Group Binding, Unconditional Cross-Sector Local-Letter
# Extraction, `T * l` Active-Row Arrival, `r_op = 4` Singleton-Inactive Tensor Factorization,
# & Unconditional One-Site Arbitrary-Word `11 / 1000` Closure

Strictly additive child module under `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`
(`WAVE-20261203C-IGGI-A-CELL1-SIGNED-GROUP-CLOSE-NEON`, Launch 3 of 3) importing ONLY
`HeadlineShadowGQuantumB2NativeR2IGGIACell1Finish` and
`HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition` with ZERO edits to any frozen file
and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Key Lean-Verified Results (All Uniform Across Arbitrary Finite Nonempty `B`)

1. **Section 1 — Same-Chart Full-Alphabet Signed-Group Binding (`iggi_a_c1_same_chart_signed_group_bind`):**
   Upgrades the exact inputs of `hC1` in frozen `SixBirdsQGGR.Verdict.iggi_a_3cell_partition`
   (`HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition.lean:157`) on the **EXACT SAME `(rest, e)`**
   via injectivity of `m.core.order = .shared rest e` and `quantum_model_to_context_full_alphabet_with_order`
   (`HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral.lean:104`), preserving `ω`, `T`, Strict-B2
   kernel `hk`, Cell-1 reached comparison `hCmp`, `IGGIACell_C1_SCALAR_K_FULL_RANK`, and native terminal
   output, while exposing `wordLetters`, `temporalLetters`, and guaranteed primitive local-letter
   membership in `ctx_full.G` (ZERO unproven standalone `D_A`/`D_B` assumptions).

2. **Section 2 — Unconditional Arbitrary-Word Cross-Sector Local-Letter Extraction & `T * l` Active-Row Arrival:**
   - `iggi_a_c1_word_has_cross_sector_local_letter`: across ALL finite nonempty `B`, ALL `r_op ∈ {1,2,3,4}`,
     ALL Strict-B2 `H ≠ 0`, and ALL arbitrary literal circuits `localCircuit wordLetters = ctx.T`, proves
     `wordLetters` MUST contain a local letter `l ∈ wordLetters` escaping `S_inact`:
     `∃ a j, f a = σ ∧ f j ≠ σ ∧ matterBlock l.toMatrix a j ≠ 0`.
   - `iggi_a_c1_T_mul_cross_sector_active_row_nonzero`: proves unconditionally that `ctx.T * l.toMatrix ∈ ctx.G`
     has a strictly nonzero active-order block `matterBlock (ctx.T * l.toMatrix) r₀ j ≠ 0` (together with
     full `ctx.hAnn (ctx.T * l.toMatrix)` annihilation on every `E_{j, k} ∈ Ker_T`, `k ≠ j`).

3. **Section 3 — Universal `r_op = 4` Singleton-Inactive Subspace Rigidity & Exact Tensor-Product Column Factorization:**
   - `iggi_a_c1_r4_siteA_inact_rank1` & `iggi_a_c1_r4_siteB_inact_rank1`: whenever `HasRawSliceRank4A`
     (resp. `HasRawSliceRank4B`), EVERY `.siteA U` (resp. `.siteB V`) letter in `ctx.G` satisfies
     `finrank ℂ (mediatorColSubspace U {j}) = 1` for EVERY inactive-sign `j` (`f j ≠ σ`), pairwise
     orthogonal to every other label's mediator column subspace.
   - `iggi_a_c1_r4_siteA_inact_col_factor` & `iggi_a_c1_r4_siteB_inact_col_factor`: extracts exact
     tensor-product factorization `∃ v u, v ≠ 0 ∧ ∀ r a₁ a₂, U (a₁, r) (a₂, j) = u a₁ a₂ * v r` on
     every inactive-sign column `j` of every `.siteA U`/`.siteB V` letter in `ctx.G`!

4. **Section 4 — Unconditional All-`|B|`, All-`r_op`, Arbitrary-Length One-Site Word `11 / 1000` Closure (`iggi_a_c1_one_site_word_not_gie`):**
   Proves `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` directly via
   `not_gie_of_ppt` whenever `wordLetters` consists purely of `.siteA` letters OR purely of `.siteB`
   letters (reducing any remaining Cell-1 counterexample strictly to genuinely mixed `.siteA`/`.siteB`
   circuits!).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose
open HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition
open HeadlineShadowGQuantumB2NativeR2IGGIACell1Close
open HeadlineShadowGQuantumB2NativeR2IGGIACell1Finish

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Same-Chart Full-Alphabet Signed-Group Binding onto Frozen `hC1` -/

section SameChartBinding

/-- **SAME-CHART FULL-ALPHABET SIGNED-GROUP BINDING ONTO `hC1` OF `iggi_a_3cell_partition`:**
Upgrades the exact chart inputs of `hC1` in `SixBirdsQGGR.Verdict.iggi_a_3cell_partition` on the
**EXACT SAME `(rest, e)`** (via injectivity of `m.core.order = .shared rest e`) to the full-alphabet
primitive signed-group context `ctx_full`, preserving `ω`, `T`, Strict-B2 kernel `hk`, Cell-1 reached
comparison `hCmp`, `IGGIACell_C1_SCALAR_K_FULL_RANK`, and native terminal output, while exposing
`wordLetters`, `temporalLetters`, and guaranteed primitive local-letter membership in `ctx_full.G`
(ZERO unproven standalone `D_A`/`D_B` assumptions). -/
theorem iggi_a_c1_same_chart_signed_group_bind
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
    (Ktilde : Matter) (f : Label (Fin rest) → ℂ)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hC1 : IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde) :
    ∃ (ctx_full : QuantumContext (Fin rest))
      (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
      ctx_full.ω = ctx.ω ∧
      ctx_full.T = ctx.T ∧
      (∀ c : Fin m.core.primitiveCount,
        (primitiveLetters c).toMatrix = reindexedCircuit m e [c]) ∧
      (∀ c : Fin m.core.primitiveCount,
        (primitiveLetters c).toMatrix ∈ ctx_full.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx_full.G) ∧
      wordLetters = m.core.word.map primitiveLetters ∧
      temporalLetters = m.temporalWord.map primitiveLetters ∧
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) ∧
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) ∧
      localCircuit wordLetters = ctx_full.T ∧
      localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB ∧
      (∀ X, InQuantumShadowKernel ctx_full.ω.matrix ctx_full.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      reachedOrderReflection ctx_full * (ctx_full.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx_full.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      IGGIACell_C1_SCALAR_K_FULL_RANK ctx_full Ktilde ∧
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨rest', hrest', e', hOrder', ctx_full, prim, wordLetters, temporalLetters,
    hω', hPrimEq, hPrimMem, hWordMap, hTempMap, hWordMem, hTempMem, hWordCirc, hTempCirc,
    hT', hOut'⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  have hSharedEq : OrderAttachment.shared rest e = OrderAttachment.shared rest' e' :=
    hOrder.symm.trans hOrder'
  cases hSharedEq
  have hωEq : ctx_full.ω = ctx.ω := hω'.trans hω.symm
  have hTEq : ctx_full.T = ctx.T := hT'.trans hT.symm
  have hReflEq : reachedOrderReflection ctx_full = reachedOrderReflection ctx := by
    unfold reachedOrderReflection
    rw [hTEq]
  refine ⟨ctx_full, prim, wordLetters, temporalLetters, hωEq, hTEq, hPrimEq, hPrimMem,
    hWordMap, hTempMap, ?_, ?_, hWordCirc, hTempCirc, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact ⟨hWordMem l hl, ctx_full.hG_adj _ (hWordMem l hl)⟩
  · intro l hl
    exact ⟨hTempMem l hl, ctx_full.hG_adj _ (hTempMem l hl)⟩
  · intro X; rw [hωEq, hTEq]; exact hk X
  · rw [hReflEq, hωEq]; exact hCmp
  · rcases hC1 with ⟨⟨ε, hε, hKsc⟩, ⟨ωinv, hωinv⟩⟩
    exact ⟨⟨ε, hε, by rw [hωEq]; exact hKsc⟩, ⟨ωinv, by rw [hωEq]; exact hωinv⟩⟩
  · exact hOut'

end SameChartBinding

/-! ## Section 2: Unconditional Arbitrary-Word Cross-Sector Local-Letter Extraction & `T * l` Active-Row Arrival -/

section CrossSectorLocalLetter

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] [Nonempty B] in
private lemma matterBlock_mul_local (W₁ W₂ : Gate B) (r c : Label B) :
    matterBlock (W₁ * W₂) r c = ∑ k : Label B, matterBlock W₁ r k * matterBlock W₂ k c := by
  ext p q
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]

omit [Nonempty B] in
private lemma localCircuit_preserves_inact_of_letters
    (f : Label B → ℂ) (σ : ℂ) :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∀ a j : Label B, f a = σ → f j ≠ σ → matterBlock l.toMatrix a j = 0) →
      ∀ a j : Label B, f a = σ → f j ≠ σ → matterBlock (localCircuit letters) a j = 0
  | [], _, a, j, ha, hj => by
      have hne : a ≠ j := fun h => hj (h ▸ ha)
      ext p q
      simp [localCircuit, matterBlock, hne]
  | l :: rest, hAll, a, j, ha, hj => by
      have hl := hAll l (List.mem_cons_self ..)
      have hrest := localCircuit_preserves_inact_of_letters f σ rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem l hl'))
      change matterBlock (localCircuit rest * l.toMatrix) a j = 0
      rw [matterBlock_mul_local]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : f k = σ
      · rw [hl k j hk hj, Matrix.mul_zero]
      · rw [hrest a k ha hk, Matrix.zero_mul]

/-- **UNCONDITIONAL ALL-`|B|`, ALL-`r_op`, ARBITRARY-WORD CROSS-SECTOR LOCAL-LETTER EXTRACTION:**
On EVERY Cell-1 Strict-B2 instance (`IGGIACell_C1_SCALAR_K_FULL_RANK`) whose circuit is realized as
`localCircuit wordLetters = ctx.T`, letting `σ` be the active `f`-sign of `H` (`c1_H_one_sign_support`),
there MUST exist a letter `l ∈ wordLetters` and labels `a, j : Label B` with `f a = σ`, `f j ≠ σ`,
and `matterBlock l.toMatrix a j ≠ 0`! -/
theorem iggi_a_c1_word_has_cross_sector_local_letter
    (ctx : QuantumContext B) (wordLetters : List (LocalLetter B))
    (hWord : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hKth : Ktilde.IsHermitian) (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hC1 : IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde) :
    ∃ (σ : ℂ), (σ = 1 ∨ σ = -1) ∧
      (∀ i j : Label B, f i ≠ σ → H i j = 0) ∧
      (∀ i j : Label B, f j ≠ σ → H i j = 0) ∧
      ∃ l ∈ wordLetters, ∃ a j : Label B,
        f a = σ ∧ f j ≠ σ ∧ matterBlock l.toMatrix a j ≠ 0 := by
  rcases hC1 with ⟨⟨ε, hε, hKsc⟩, ⟨ωinv, hωinv⟩⟩
  obtain ⟨σ, hσ, hH1, hH2⟩ :=
    c1_H_one_sign_support ctx H hH hd hn hk Ktilde f hf hKth hKtcomm ε hε hKsc ωinv hωinv hCmp
  obtain ⟨r₀, t₀, s₀, _, ht0_ord, hs0_ord, ht0_f, hs0_f, _, _⟩ :=
    c1_sameSign_crossOrder_coarrival ctx H hd hn hk Ktilde f hf hOpp ε hε hKsc ωinv hωinv hCmp
      σ hσ hH1 hH2
  refine ⟨σ, hσ, hH1, hH2, ?_⟩
  have hExAstar : ∃ a_star : Label B, f a_star = σ ∧
      (if a_star.1 = 0 then (1 : ℂ) else -1) = -(ε * σ) := by
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl
    · exact ⟨s₀, hs0_f, by simp [hs0_ord]⟩
    · exact ⟨t₀, ht0_f, by simp [ht0_ord]⟩
    · exact ⟨t₀, ht0_f, by simp [ht0_ord]⟩
    · exact ⟨s₀, hs0_f, by simp [hs0_ord]⟩
  obtain ⟨a_star, ha_f, ha_ord⟩ := hExAstar
  have hRowUnit := c1_block_row_unitarity ctx Ktilde f hf ε hKsc ωinv hωinv hCmp a_star a_star
  simp only [ite_true] at hRowUnit
  have hOneNeZero : (1 : Matter) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp at h00
  have hExJ : ∃ j : Label B, f j ≠ σ ∧ matterBlock ctx.T a_star j ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    have hSum0 : (∑ j ∈ Finset.univ.filter (fun j : Label B =>
        ε * f j = if a_star.1 = 0 then (1 : ℂ) else -1),
        matterBlock ctx.T a_star j * (matterBlock ctx.T a_star j)ᴴ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjEq : ε * f j = -(ε * σ) := by
        rw [← ha_ord]
        exact (Finset.mem_filter.mp hj).2
      have hjNe : f j ≠ σ := by
        intro hEq
        rw [hEq] at hjEq
        rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num at hjEq
      rw [hAll j hjNe, Matrix.zero_mul]
    rw [hSum0] at hRowUnit
    exact hOneNeZero hRowUnit.symm
  obtain ⟨j_star, hj_f, hTne⟩ := hExJ
  by_contra hNoLetter
  push_neg at hNoLetter
  have hTzero : matterBlock ctx.T a_star j_star = 0 := by
    rw [← hWord]
    exact localCircuit_preserves_inact_of_letters f σ wordLetters hNoLetter a_star j_star ha_f hj_f
  exact hTne hTzero

private lemma matterBlock_col_unitarity (ctx : QuantumContext B) (c₁ c₂ : Label B) :
    (∑ r : Label B, (matterBlock ctx.T r c₁)ᴴ * matterBlock ctx.T r c₂) =
      if c₁ = c₂ then (1 : Matter) else 0 := by
  have hUnit := (ctx.hG_unit ctx.T ctx.hT_mem).1
  ext p q
  have hEntry := congrFun (congrFun hUnit (p, c₁)) (q, c₂)
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at hEntry
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
  rw [Matrix.sum_apply]
  have hSwap : (∑ r : Label B, ((matterBlock ctx.T r c₁)ᴴ * matterBlock ctx.T r c₂) p q) =
      ∑ x : Path, ∑ r : Label B, star (ctx.T (x, r) (p, c₁)) * ctx.T (x, r) (q, c₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hSwap, hEntry]
  by_cases hcc : c₁ = c₂
  · subst hcc; simp [Matrix.one_apply]
  · simp [hcc]

private lemma star_mul_self_re_eq (z : ℂ) : (star z * z).re = z.re * z.re + z.im * z.im := by
  simp [Complex.mul_re]

private lemma trace_conjTranspose_mul_self_re_nonneg (A : Matter) :
    0 ≤ (Aᴴ * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, star_mul_self_re_eq]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma trace_conjTranspose_mul_self_re_pos {A : Matter} (hA : A ≠ 0) :
    0 < (Aᴴ * A).trace.re := by
  have hEx : ∃ q p : Path, A q p ≠ 0 := by
    by_contra hAll; push_neg at hAll; exact hA (Matrix.ext fun q p => hAll q p)
  obtain ⟨q₀, p₀, hne⟩ := hEx
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, star_mul_self_re_eq]
  have hTermPos : 0 < (A q₀ p₀).re * (A q₀ p₀).re + (A q₀ p₀).im * (A q₀ p₀).im := by
    by_cases hre : (A q₀ p₀).re = 0
    · have him : (A q₀ p₀).im ≠ 0 := fun him => hne (Complex.ext hre him)
      rw [hre]; nlinarith [sq_pos_of_ne_zero him]
    · nlinarith [sq_pos_of_ne_zero hre, mul_self_nonneg (A q₀ p₀).im]
  have hInnerPos : 0 < ∑ q : Path, ((A q p₀).re * (A q p₀).re + (A q p₀).im * (A q p₀).im) :=
    Finset.sum_pos' (fun q _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      ⟨q₀, Finset.mem_univ q₀, hTermPos⟩
  exact Finset.sum_pos'
    (fun p _ => Finset.sum_nonneg fun q _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨p₀, Finset.mem_univ p₀, hInnerPos⟩

/-- **UNCONDITIONAL ALL-`|B|`, ALL-`r_op` `T * l` ACTIVE-ORDER ARRIVAL FROM ANY CROSS-SECTOR LETTER:**
Whenever a local letter `l` (`l.toMatrix ∈ ctx.G`) has a nonzero cross-sector block
`matterBlock l.toMatrix a j ≠ 0` (`f a = σ`, `f j ≠ σ`), the composite `ctx.T * l.toMatrix ∈ ctx.G`
MUST have a strictly nonzero active-order block `matterBlock (ctx.T * l.toMatrix) r₀ j ≠ 0` at some
row `r₀` with `(if r₀.1 = 0 then (1 : ℂ) else -1) = ε * σ`! -/
theorem iggi_a_c1_T_mul_cross_sector_active_row_nonzero
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G)
    {a j : Label B} (ha : f a = σ) (hNe : matterBlock l.toMatrix a j ≠ 0) :
    ctx.T * l.toMatrix ∈ ctx.G ∧
    ∃ r₀ : Label B, (if r₀.1 = 0 then (1 : ℂ) else -1) = ε * σ ∧
      matterBlock (ctx.T * l.toMatrix) r₀ j ≠ 0 := by
  have _ := hσ
  refine ⟨ctx.hG_mul ctx.T ctx.hT_mem l.toMatrix hl, ?_⟩
  let Ract : Finset (Label B) := Finset.univ.filter fun r =>
    (if r.1 = 0 then (1 : ℂ) else -1) = ε * σ
  let Sact : Finset (Label B) := Finset.univ.filter fun c => f c = σ
  have hColAct : ∀ c₁ ∈ Sact, ∀ c₂ ∈ Sact,
      (∑ r ∈ Ract, (matterBlock ctx.T r c₁)ᴴ * matterBlock ctx.T r c₂) =
        if c₁ = c₂ then (1 : Matter) else 0 := by
    intro c₁ hc₁ c₂ hc₂
    rw [← matterBlock_col_unitarity ctx c₁ c₂]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    have hMis : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f c₂ := by
      rw [(Finset.mem_filter.mp hc₂).2]
      intro hEq
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hEq⟩)
    rw [c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
      Matrix.mul_zero]
  have hBlockAct : ∀ r ∈ Ract,
      matterBlock (ctx.T * l.toMatrix) r j =
        ∑ c ∈ Sact, matterBlock ctx.T r c * matterBlock l.toMatrix c j := by
    intro r hr
    rw [matterBlock_mul_local]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
    have hfcNe : f c ≠ σ := fun hEq => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hEq⟩)
    have hMis : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f c := by
      rw [(Finset.mem_filter.mp hr).2]
      intro hEq
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      exact hfcNe (mul_left_cancel₀ hε0 hEq.symm)
    rw [c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
      Matrix.zero_mul]
  have hSumEq : (∑ r ∈ Ract, (matterBlock (ctx.T * l.toMatrix) r j)ᴴ *
      matterBlock (ctx.T * l.toMatrix) r j) =
      ∑ c ∈ Sact, (matterBlock l.toMatrix c j)ᴴ * matterBlock l.toMatrix c j := by
    calc
      (∑ r ∈ Ract, (matterBlock (ctx.T * l.toMatrix) r j)ᴴ * matterBlock (ctx.T * l.toMatrix) r j)
          = ∑ r ∈ Ract, ∑ c₁ ∈ Sact, ∑ c₂ ∈ Sact,
              (matterBlock l.toMatrix c₁ j)ᴴ * ((matterBlock ctx.T r c₁)ᴴ * matterBlock ctx.T r c₂) *
                matterBlock l.toMatrix c₂ j := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hBlockAct r hr, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₂ _ => ?_
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = ∑ c₁ ∈ Sact, ∑ c₂ ∈ Sact,
            (matterBlock l.toMatrix c₁ j)ᴴ *
              (∑ r ∈ Ract, (matterBlock ctx.T r c₁)ᴴ * matterBlock ctx.T r c₂) *
              matterBlock l.toMatrix c₂ j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₂ _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ c₁ ∈ Sact, (matterBlock l.toMatrix c₁ j)ᴴ * matterBlock l.toMatrix c₁ j := by
            refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
            rw [Finset.sum_eq_single c₁]
            · rw [hColAct c₁ hc₁ c₁ hc₁, if_pos rfl, Matrix.mul_one]
            · intro c₂ hc₂ hne
              rw [hColAct c₁ hc₁ c₂ hc₂, if_neg (Ne.symm hne), Matrix.mul_zero, Matrix.zero_mul]
            · intro h; exact (h hc₁).elim
  by_contra hAllZero
  push_neg at hAllZero
  have hLhs0 : (∑ r ∈ Ract, (matterBlock (ctx.T * l.toMatrix) r j)ᴴ *
      matterBlock (ctx.T * l.toMatrix) r j) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [hAllZero r (Finset.mem_filter.mp hr).2, Matrix.mul_zero]
  rw [hLhs0] at hSumEq
  have hTr0 : ((∑ c ∈ Sact, (matterBlock l.toMatrix c j)ᴴ * matterBlock l.toMatrix c j).trace).re = 0 := by
    rw [← hSumEq]; simp
  have hTrPos : 0 < ((∑ c ∈ Sact, (matterBlock l.toMatrix c j)ᴴ * matterBlock l.toMatrix c j).trace).re := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_pos' (fun c _ => trace_conjTranspose_mul_self_re_nonneg _)
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, trace_conjTranspose_mul_self_re_pos hNe⟩
  linarith

end CrossSectorLocalLetter

/-! ## Section 3: Universal `r_op = 4` Singleton-Inactive Subspace Rigidity & Tensor-Product Column Factorization -/

section Rank4InactiveRigidity

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma localLiftA_unitary_of_mem (ctx : QuantumContext B) (U : SiteGate B)
    (hU : localLiftA U ∈ ctx.G) : Uᴴ * U = 1 := by
  have hUnit := (ctx.hG_unit _ hU).1
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  have hEntry := congrFun (congrFun hUnit ((a1, 0), m1)) ((a2, 0), m2)
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at hEntry
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, localLiftA, agLayout,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.coe_fn_mk] at hEntry
  have hEq : (∑ x : Path, ∑ r : Label B,
      star ((if x.2 = 0 then (1 : ℂ) else 0) * U (x.1, r) (a1, m1)) *
        ((if x.2 = 0 then (1 : ℂ) else 0) * U (x.1, r) (a2, m2))) =
      ∑ a : Qubit, ∑ r : Label B, star (U (a, r) (a1, m1)) * U (a, r) (a2, m2) := by
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (0 : Qubit)]
    · refine Finset.sum_congr rfl fun r _ => by simp
    · intro b _ hb; exact Finset.sum_eq_zero fun r _ => by simp [hb]
    · simp
  rw [hEq] at hEntry
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [hEntry]
  by_cases h1 : a1 = a2 <;> by_cases h2 : m1 = m2 <;> simp [h1, h2]

private lemma localLiftB_unitary_of_mem (ctx : QuantumContext B) (V : SiteGate B)
    (hV : localLiftB V ∈ ctx.G) : Vᴴ * V = 1 := by
  have hUnit := (ctx.hG_unit _ hV).1
  ext ⟨b1, m1⟩ ⟨b2, m2⟩
  have hEntry := congrFun (congrFun hUnit ((0, b1), m1)) ((0, b2), m2)
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at hEntry
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, localLiftB, bgLayout,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.coe_fn_mk] at hEntry
  have hEq : (∑ x : Path, ∑ r : Label B,
      star ((if x.1 = 0 then (1 : ℂ) else 0) * V (x.2, r) (b1, m1)) *
        ((if x.1 = 0 then (1 : ℂ) else 0) * V (x.2, r) (b2, m2))) =
      ∑ b : Qubit, ∑ r : Label B, star (V (b, r) (b1, m1)) * V (b, r) (b2, m2) := by
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single (0 : Qubit)]
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by simp
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by simp [ha]
    · simp
  rw [hEq] at hEntry
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [hEntry]
  by_cases h1 : b1 = b2 <;> by_cases h2 : m1 = m2 <;> simp [h1, h2]

/-- **UNIVERSAL `r_op = 4` SITE-A SINGLETON-INACTIVE MEDIATOR-SUBSPACE RIGIDITY:** -/
theorem iggi_a_c1_r4_siteA_inact_rank1
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hRawA : HasRawSliceRank4A ctx.ω.matrix)
    (f : Label B → ℂ) (σ : ℂ)
    (hH1 : ∀ i j : Label B, f i ≠ σ → H i j = 0)
    (hH2 : ∀ i j : Label B, f j ≠ σ → H i j = 0)
    (U : SiteGate B) (hU : localLiftA U ∈ ctx.G) :
    (∀ j : Label B, f j ≠ σ → Module.finrank ℂ (mediatorColSubspace U {j}) = 1) ∧
    (∀ j : Label B, f j ≠ σ → ∀ i : Label B, i ≠ j →
      ∀ u ∈ mediatorColSubspace U {i}, ∀ v ∈ mediatorColSubspace U {j},
        star v ⬝ᵥ u = 0) := by
  let S_act : Finset (Label B) := Finset.univ.filter fun i => f i = σ
  let C : Option {j : Label B // f j ≠ σ} → Finset (Label B)
    | none => S_act
    | some j => {j.1}
  have hCover : ∀ i : Label B, ∃! α : Option {j : Label B // f j ≠ σ}, i ∈ C α := by
    intro i
    by_cases hi : f i = σ
    · refine ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ?_⟩
      rintro (_ | ⟨j, hj⟩) hMem
      · rfl
      · simp [C] at hMem; subst hMem; exact (hj hi).elim
    · refine ⟨some ⟨i, hi⟩, by simp [C], ?_⟩
      rintro (_ | ⟨j, hj⟩) hMem
      · exact (hi (Finset.mem_filter.mp hMem).2).elim
      · simp only [C, Finset.mem_singleton] at hMem
        exact congrArg some (Subtype.ext hMem.symm)
  have hOrth : ∀ α β : Option {j : Label B // f j ≠ σ}, α ≠ β →
      ∀ i ∈ C α, ∀ j ∈ C β, ∀ q₁ q₂ x y : Qubit,
        star (siteColVec U j q₂ y) ⬝ᵥ siteColVec U i q₁ x = 0 := by
    intro α β hab i hi j hj q₁ q₂ x y
    have hij : i ≠ j := by
      intro hEq; subst hEq
      exact hab ((hCover i).unique hi hj)
    have hHji : H j i = 0 := by
      cases α with
      | none =>
        cases β with
        | none => exact (hab rfl).elim
        | some b =>
          simp [C] at hj; subst hj
          exact hH1 b.1 i b.2
      | some a =>
        simp [C] at hi; subst hi
        exact hH2 j a.1 a.2
    exact rawSlice4_siteA_colVec_orth ctx H hk hRawA U hU hij hHji q₁ q₂ x y
  have hDim := finrank_mediatorColSubspace_eq_card_of_orth_partition U
    (localLiftA_unitary_of_mem ctx U hU) C hCover hOrth
  refine ⟨fun j hj => ?_, fun j hj i hij u hu v hv => ?_⟩
  · simpa [C] using hDim (some ⟨j, hj⟩)
  · refine mediatorColSubspace_orth U (fun i' hi' j' hj' q₁ q₂ x y => ?_) hu hv
    simp only [Finset.mem_singleton] at hi' hj'
    rw [hi', hj']
    exact rawSlice4_siteA_colVec_orth ctx H hk hRawA U hU hij (hH1 j i hj) q₁ q₂ x y

/-- **UNIVERSAL `r_op = 4` SITE-B SINGLETON-INACTIVE MEDIATOR-SUBSPACE RIGIDITY (MIRROR):** -/
theorem iggi_a_c1_r4_siteB_inact_rank1
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hRawB : HasRawSliceRank4B ctx.ω.matrix)
    (f : Label B → ℂ) (σ : ℂ)
    (hH1 : ∀ i j : Label B, f i ≠ σ → H i j = 0)
    (hH2 : ∀ i j : Label B, f j ≠ σ → H i j = 0)
    (V : SiteGate B) (hV : localLiftB V ∈ ctx.G) :
    (∀ j : Label B, f j ≠ σ → Module.finrank ℂ (mediatorColSubspace V {j}) = 1) ∧
    (∀ j : Label B, f j ≠ σ → ∀ i : Label B, i ≠ j →
      ∀ u ∈ mediatorColSubspace V {i}, ∀ v ∈ mediatorColSubspace V {j},
        star v ⬝ᵥ u = 0) := by
  let S_act : Finset (Label B) := Finset.univ.filter fun i => f i = σ
  let C : Option {j : Label B // f j ≠ σ} → Finset (Label B)
    | none => S_act
    | some j => {j.1}
  have hCover : ∀ i : Label B, ∃! α : Option {j : Label B // f j ≠ σ}, i ∈ C α := by
    intro i
    by_cases hi : f i = σ
    · refine ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ?_⟩
      rintro (_ | ⟨j, hj⟩) hMem
      · rfl
      · simp [C] at hMem; subst hMem; exact (hj hi).elim
    · refine ⟨some ⟨i, hi⟩, by simp [C], ?_⟩
      rintro (_ | ⟨j, hj⟩) hMem
      · exact (hi (Finset.mem_filter.mp hMem).2).elim
      · simp only [C, Finset.mem_singleton] at hMem
        exact congrArg some (Subtype.ext hMem.symm)
  have hOrth : ∀ α β : Option {j : Label B // f j ≠ σ}, α ≠ β →
      ∀ i ∈ C α, ∀ j ∈ C β, ∀ q₁ q₂ x y : Qubit,
        star (siteColVec V j q₂ y) ⬝ᵥ siteColVec V i q₁ x = 0 := by
    intro α β hab i hi j hj q₁ q₂ x y
    have hij : i ≠ j := by
      intro hEq; subst hEq
      exact hab ((hCover i).unique hi hj)
    have hHji : H j i = 0 := by
      cases α with
      | none =>
        cases β with
        | none => exact (hab rfl).elim
        | some b =>
          simp [C] at hj; subst hj
          exact hH1 b.1 i b.2
      | some a =>
        simp [C] at hi; subst hi
        exact hH2 j a.1 a.2
    exact rawSlice4_siteB_colVec_orth ctx H hk hRawB V hV hij hHji q₁ q₂ x y
  have hDim := finrank_mediatorColSubspace_eq_card_of_orth_partition V
    (localLiftB_unitary_of_mem ctx V hV) C hCover hOrth
  refine ⟨fun j hj => ?_, fun j hj i hij u hu v hv => ?_⟩
  · simpa [C] using hDim (some ⟨j, hj⟩)
  · refine mediatorColSubspace_orth V (fun i' hi' j' hj' q₁ q₂ x y => ?_) hu hv
    simp only [Finset.mem_singleton] at hi' hj'
    rw [hi', hj']
    exact rawSlice4_siteB_colVec_orth ctx H hk hRawB V hV hij (hH1 j i hj) q₁ q₂ x y

omit [DecidableEq B] [Nonempty B] in
private lemma rank1_col_factorization (G : SiteGate B) (j : Label B)
    (hDim1 : Module.finrank ℂ (mediatorColSubspace G {j}) = 1) :
    ∃ (v : Label B → ℂ) (u : QMat), v ≠ 0 ∧
      ∀ (r : Label B) (q₁ q₂ : Qubit), G (q₁, r) (q₂, j) = u q₁ q₂ * v r := by
  obtain ⟨⟨v, hvMem⟩, hvNe, hvSpan⟩ := finrank_eq_one_iff'.mp hDim1
  have hvNe0 : v ≠ 0 := fun h0 => hvNe (Subtype.ext h0)
  have hCoeff : ∀ q₁ q₂ : Qubit, ∃ c : ℂ, c • v = siteColVec G j q₁ q₂ := by
    intro q₁ q₂
    have hMem : siteColVec G j q₁ q₂ ∈ mediatorColSubspace G {j} :=
      Submodule.subset_span ⟨j, Finset.mem_singleton_self j, q₁, q₂, rfl⟩
    obtain ⟨c, hc⟩ := hvSpan ⟨siteColVec G j q₁ q₂, hMem⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose u hu using hCoeff
  refine ⟨v, u, hvNe0, fun r q₁ q₂ => ?_⟩
  have hEq := congrFun (hu q₁ q₂) r
  simpa [siteColVec, Pi.smul_apply, smul_eq_mul] using hEq.symm

/-- **EXACT TENSOR-PRODUCT COLUMN FACTORIZATION AT `r_op = 4` (SITE A):**
Every `.siteA U` letter in `ctx.G` factors identically as `U (a₁, r) (a₂, j) = u a₁ a₂ * v r`
on every inactive-sign column `j` (`f j ≠ σ`)! -/
theorem iggi_a_c1_r4_siteA_inact_col_factor
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hRawA : HasRawSliceRank4A ctx.ω.matrix)
    (f : Label B → ℂ) (σ : ℂ)
    (hH1 : ∀ i j : Label B, f i ≠ σ → H i j = 0)
    (hH2 : ∀ i j : Label B, f j ≠ σ → H i j = 0)
    (U : SiteGate B) (hU : localLiftA U ∈ ctx.G)
    {j : Label B} (hj : f j ≠ σ) :
    ∃ (v : Label B → ℂ) (u : QMat), v ≠ 0 ∧
      ∀ (r : Label B) (a₁ a₂ : Qubit), U (a₁, r) (a₂, j) = u a₁ a₂ * v r :=
  rank1_col_factorization U j
    ((iggi_a_c1_r4_siteA_inact_rank1 ctx H hk hRawA f σ hH1 hH2 U hU).1 j hj)

/-- **EXACT TENSOR-PRODUCT COLUMN FACTORIZATION AT `r_op = 4` (SITE B MIRROR):** -/
theorem iggi_a_c1_r4_siteB_inact_col_factor
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hRawB : HasRawSliceRank4B ctx.ω.matrix)
    (f : Label B → ℂ) (σ : ℂ)
    (hH1 : ∀ i j : Label B, f i ≠ σ → H i j = 0)
    (hH2 : ∀ i j : Label B, f j ≠ σ → H i j = 0)
    (V : SiteGate B) (hV : localLiftB V ∈ ctx.G)
    {j : Label B} (hj : f j ≠ σ) :
    ∃ (v : Label B → ℂ) (u : QMat), v ≠ 0 ∧
      ∀ (r : Label B) (b₁ b₂ : Qubit), V (b₁, r) (b₂, j) = u b₁ b₂ * v r :=
  rank1_col_factorization V j
    ((iggi_a_c1_r4_siteB_inact_rank1 ctx H hk hRawB f σ hH1 hH2 V hV).1 j hj)

end Rank4InactiveRigidity

/-! ## Section 4: Unconditional All-`|B|`, All-`r_op`, Arbitrary-Length One-Site Word `11 / 1000` Closure -/

section OneSiteWordClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
private lemma localLiftA_one : localLiftA (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
    simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.one_apply, ha, hb, hm]

omit [Fintype B] [Nonempty B] in
private lemma localLiftB_one : localLiftB (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
    simp [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.one_apply, ha, hb, hm]

omit [DecidableEq B] [Nonempty B] in
private lemma localLiftA_mul_eq (U₁ U₂ : SiteGate B) :
    localLiftA U₁ * localLiftA U₂ = localLiftA (U₁ * U₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  simp only [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases hb : b1 = b2
  · subst hb
    simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp only [ite_true, one_mul]
    · intro b _ hbb; exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hbb]
    · simp
  · simp only [hb, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : b1 = b
    · subst h1; simp [hb]
    · simp [h1]

omit [DecidableEq B] [Nonempty B] in
private lemma localLiftB_mul_eq (V₁ V₂ : SiteGate B) :
    localLiftB V₁ * localLiftB V₂ = localLiftB (V₁ * V₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  simp only [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases ha : a1 = a2
  · subst ha
    simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single a1]
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by simp
    · intro a _ haa; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm haa]
    · simp
  · simp only [ha, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : a1 = a
    · subst h1; simp [ha]
    · simp [h1]

omit [Nonempty B] in
private lemma allSiteA_localCircuit_exists :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ U : SiteGate B, l = .siteA U) →
      ∃ U : SiteGate B, localCircuit letters = localLiftA U
  | [], _ => ⟨1, localLiftA_one.symm⟩
  | l :: rest, hAll => by
      obtain ⟨U, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Urest, hrest⟩ := allSiteA_localCircuit_exists rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Urest * U, ?_⟩
      change localCircuit rest * (LocalLetter.siteA U).toMatrix = localLiftA (Urest * U)
      rw [hrest, LocalLetter.toMatrix, localLiftA_mul_eq]

omit [Nonempty B] in
private lemma allSiteB_localCircuit_exists :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ V : SiteGate B, l = .siteB V) →
      ∃ V : SiteGate B, localCircuit letters = localLiftB V
  | [], _ => ⟨1, localLiftB_one.symm⟩
  | l :: rest, hAll => by
      obtain ⟨V, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Vrest, hrest⟩ := allSiteB_localCircuit_exists rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Vrest * V, ?_⟩
      change localCircuit rest * (LocalLetter.siteB V).toMatrix = localLiftB (Vrest * V)
      rw [hrest, LocalLetter.toMatrix, localLiftB_mul_eq]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_siteA_product (U : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
    partialTraceRight (localLiftA U * ((σA ⊗ₖ σB) ⊗ₖ ρ) * (localLiftA U)ᴴ) =
      ((fun a₁ a₂ : Qubit => ∑ r : Label B, (U * (σA ⊗ₖ ρ) * Uᴴ) (a₁, r) (a₂, r)) : QMat) ⊗ₖ σB := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_mul]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b2]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
    simp only [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.coe_fn_mk, ite_true, one_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hInner : (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Label B,
        (if b1 = b'' then (1 : ℂ) else 0) * U (a1, r) (a'', m'') *
          (σA a'' a' * σB b'' b2 * ρ m'' m')) =
        (∑ a'' : Qubit, ∑ m'' : Label B, U (a1, r) (a'', m'') * (σA a'' a' * ρ m'' m')) *
          σB b1 b2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [Finset.sum_eq_single b1, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun m'' _ => by simp only [ite_true, one_mul]; ring
      · intro b'' _ hb''; exact Finset.sum_eq_zero fun m'' _ => by simp [Ne.symm hb'']
      · simp
    rw [hInner]; ring
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun m' _ => ?_
    simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Equiv.coe_fn_mk, Ne.symm hb']
  · simp

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_siteB_product (V : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
    partialTraceRight (localLiftB V * ((σA ⊗ₖ σB) ⊗ₖ ρ) * (localLiftB V)ᴴ) =
      σA ⊗ₖ ((fun b₁ b₂ : Qubit => ∑ r : Label B, (V * (σB ⊗ₖ ρ) * Vᴴ) (b₁, r) (b₂, r)) : QMat) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.mul_sum]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a2]
  · refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
    simp only [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.coe_fn_mk, ite_true, one_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a1]
    · have hInner : (∑ b'' : Qubit, ∑ m'' : Label B,
          (if a1 = a1 then (1 : ℂ) else 0) * V (b1, r) (b'', m'') *
            (σA a1 a2 * σB b'' b' * ρ m'' m')) =
          σA a1 a2 * ∑ b'' : Qubit, ∑ m'' : Label B, V (b1, r) (b'', m'') * (σB b'' b' * ρ m'' m') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b'' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m'' _ => by simp only [ite_true, one_mul]; ring
      rw [hInner]; ring
    · intro a'' _ ha''
      exact Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun m'' _ => by simp [Ne.symm ha'']
    · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => by
      simp [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, Equiv.coe_fn_mk, Ne.symm ha']
  · simp

omit [Nonempty B] in
private lemma partialTraceRight_site_posSemidef (G : SiteGate B) (σ : QMat) (ρ : BusMat B)
    (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef ((fun q₁ q₂ : Qubit => ∑ r : Label B, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r)) : QMat) := by
  have hM : (G * (σ ⊗ₖ ρ) * Gᴴ).PosSemidef := (hσ.kronecker hρ).mul_mul_conjTranspose_same G
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian]
    ext q₁ q₂
    simp only [Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq (q₁, r)) (q₂, r)
  · have hRow (r : Label B) :
        let y : Qubit × Label B → ℂ := fun p => if p.2 = r then x p.1 else 0
        star y ⬝ᵥ (G * (σ ⊗ₖ ρ) * Gᴴ).mulVec y =
          ∑ q₁ : Qubit, star (x q₁) * ∑ q₂ : Qubit, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r) * x q₂ := by
      intro y
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [y, ite_true]
        congr 1
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · simp
      · intro r' _ hr'; simp [y, hr']
      · simp
    have hEq : star x ⬝ᵥ Matrix.mulVec ((fun q₁ q₂ : Qubit =>
          ∑ r : Label B, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r)) : QMat) x =
        ∑ r : Label B,
          let y : Qubit × Label B → ℂ := fun p => if p.2 = r then x p.1 else 0
          star y ⬝ᵥ (G * (σ ⊗ₖ ρ) * Gᴴ).mulVec y := by
      simp_rw [hRow]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_mul]
    rw [hEq]
    exact Finset.sum_nonneg fun r _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2
        (fun p : Qubit × Label B => if p.2 = r then x p.1 else 0)

private lemma partialTranspose_kronecker_posSemidef (A C : QMat)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (Classification.partialTranspose (A ⊗ₖ C)).PosSemidef := by
  have hEq : Classification.partialTranspose (A ⊗ₖ C) = A ⊗ₖ Cᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hEq]
  exact hA.kronecker hC.transpose

private lemma partialTranspose_sum_local {ι : Type*} (s : Finset ι) (f : ι → Matter) :
    Classification.partialTranspose (∑ i ∈ s, f i) =
      ∑ i ∈ s, Classification.partialTranspose (f i) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Matrix.sum_apply]

private lemma partialTranspose_real_smul_local (r : ℝ) (M : Matter) :
    Classification.partialTranspose (r • M) = r • Classification.partialTranspose M := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Matrix.smul_apply]

private lemma posSemidef_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matter)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_add_local (W : Gate B) (M₁ M₂ : Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((M₁ + M₂) ⊗ₖ ρ) * Wᴴ) =
      partialTraceRight (W * (M₁ ⊗ₖ ρ) * Wᴴ) + partialTraceRight (W * (M₂ ⊗ₖ ρ) * Wᴴ) := by
  rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
  ext p q
  simp [partialTraceRight, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_zero_local (W : Gate B) (ρ : BusMat B) :
    partialTraceRight (W * ((0 : Matter) ⊗ₖ ρ) * Wᴴ) = 0 := by
  rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  ext p q
  simp [partialTraceRight]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_sum_linear {ι : Type*} (s : Finset ι) (W : Gate B)
    (f : ι → Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((∑ i ∈ s, f i) ⊗ₖ ρ) * Wᴴ) =
      ∑ i ∈ s, partialTraceRight (W * (f i ⊗ₖ ρ) * Wᴴ) := by
  induction s using Finset.cons_induction with
  | empty => simpa using partialTraceRight_zero_local W ρ
  | cons a s ha ih =>
      rw [Finset.sum_cons, partialTraceRight_add_local, ih, Finset.sum_cons]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_real_smul_linear (W : Gate B) (c : ℝ) (M : Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((c • M) ⊗ₖ ρ) * Wᴴ) =
      c • partialTraceRight (W * (M ⊗ₖ ρ) * Wᴴ) := by
  have h1 : (c • M) ⊗ₖ ρ = (c : ℂ) • (M ⊗ₖ ρ) := by
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul, mul_assoc]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  ext p q
  simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [Finset.mul_sum]

omit [Nonempty B] in
private lemma siteA_terminal_ppt (U : SiteGate B) (ω : Matter)
    (hSep : Classification.SeparableMatrix ω) (ρ : Density (Label B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftA U * (ω ⊗ₖ ρ.matrix) * (localLiftA U)ᴴ))).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  rw [hω, partialTraceRight_sum_linear, partialTranspose_sum_local]
  refine posSemidef_finset_sum Finset.univ _ fun i _ => ?_
  rw [partialTraceRight_real_smul_linear, partialTranspose_real_smul_local,
    partialTraceRight_siteA_product]
  exact (partialTranspose_kronecker_posSemidef _ _
    (partialTraceRight_site_posSemidef U (α i).matrix ρ.matrix (α i).positive ρ.positive)
    (β i).positive).smul (hp i)

omit [Nonempty B] in
private lemma siteB_terminal_ppt (V : SiteGate B) (ω : Matter)
    (hSep : Classification.SeparableMatrix ω) (ρ : Density (Label B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftB V * (ω ⊗ₖ ρ.matrix) * (localLiftB V)ᴴ))).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  rw [hω, partialTraceRight_sum_linear, partialTranspose_sum_local]
  refine posSemidef_finset_sum Finset.univ _ fun i _ => ?_
  rw [partialTraceRight_real_smul_linear, partialTranspose_real_smul_local,
    partialTraceRight_siteB_product]
  exact (partialTranspose_kronecker_posSemidef _ _
    (α i).positive
    (partialTraceRight_site_posSemidef V (β i).matrix ρ.matrix (β i).positive ρ.positive)).smul (hp i)

/-- **UNCONDITIONAL ALL-`|B|`, ALL-`r_op`, ARBITRARY-LENGTH ONE-SITE WORD `11 / 1000` CLOSURE FOR CELL 1:**
Wired directly to the exact inputs of `hC1` in `SixBirdsQGGR.Verdict.iggi_a_3cell_partition` via
`iggi_a_c1_same_chart_signed_group_bind`: whenever the extracted literal word `wordLetters` consists
purely of `.siteA` letters OR purely of `.siteB` letters (arbitrary length, arbitrary `B`, arbitrary
`r_op ∈ {1,2,3,4}`, arbitrary `H ≠ 0`), the terminal state is unconditionally PPT and discharges
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`! -/
theorem iggi_a_c1_one_site_word_not_gie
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
    (Ktilde : Matter) (f : Label (Fin rest) → ℂ)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hC1 : IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde)
    (hOneSite : ∀ (wordLetters : List (LocalLetter (Fin rest))),
      localCircuit wordLetters = ctx.T →
      (∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
      (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨ctx_full, _, wordLetters, _, _, hTEq, _, _, _, _, _, _, hWordCirc, _, _, _, _, hOut⟩ :=
    iggi_a_c1_same_chart_signed_group_bind kappa m hB hG hBg e hOrder ctx hω hT H hk
      Ktilde f hCmp hC1
  apply not_gie_of_ppt m
  rw [← hOut]
  change (Classification.partialTranspose
    (partialTraceRight (ctx_full.T *
      (ctx_full.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx_full.Tᴴ))).PosSemidef
  rcases hOneSite wordLetters (hWordCirc.trans hTEq) with hA | hB'
  · obtain ⟨U, hU⟩ := allSiteA_localCircuit_exists wordLetters hA
    rw [← hWordCirc, hU]
    exact siteA_terminal_ppt U ctx_full.ω.matrix ctx_full.hSep (m.point.mediator.reindex e)
  · obtain ⟨V, hV⟩ := allSiteB_localCircuit_exists wordLetters hB'
    rw [← hWordCirc, hV]
    exact siteB_terminal_ppt V ctx_full.ω.matrix ctx_full.hSep (m.point.mediator.reindex e)

end OneSiteWordClose

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose
