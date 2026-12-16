import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose

/-!
# Frozen 2-Cell Operator-Schmidt-Rank Preparation Partition for `V2.V.ROWS.Q.2.IGGI_A`
(`IGGI_A_OPRANK_2CELL_V2`)

Imports ONLY frozen verified Module `#220`
(`HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose.lean`, which transitively imports
`HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition.lean` and
`HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral.lean`) with ZERO edits to any frozen
Lean file or frozen overlay and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Key Structural Contributions (100% Word-Independent & Preparation-Only)
1. **All-Leaf Same-Chart Full-Alphabet Signed-Group Upgrade (`iggi_a_same_chart_signed_group_bind`):**
   Generalizes `#220`'s `iggi_a_c1_same_chart_signed_group_bind` to 100% of `V2.V.ROWS.Q.2.IGGI_A`
   (without `IsScalarKIGGI` or `HasInvertibleOmega` restrictions), binding the exact same chart
   `(rest, e)` to the full-alphabet primitive signed-group context `ctx_full`, `wordLetters`, and
   `temporalLetters` (`localCircuit wordLetters = ctx_full.T`,
   `localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB`).
2. **Unconditional Absorption of ALL One-Site Circuits (`allSiteA ∨ allSiteB`):**
   Generalizes `#220`'s `iggi_a_c1_one_site_word_not_gie` across 100% of `V2.V.ROWS.Q.2.IGGI_A`
   (arbitrary finite nonempty `B`, arbitrary `Ktilde`, arbitrary `r_op ∈ {1,2,3,4}`), discharging
   every one-site circuit unconditionally via `not_gie_of_ppt` BEFORE either open cell callback is
   invoked!
3. **Strictly 2-Cell, Preparation-Only Exhaustive Partition (`IGGI_A_OPRANK_2CELL_V2`):**
   Replaces V1's 3-cell `Ktilde`-dependent partition (`IGGI_A_SPECTRAL_RANK_3CELL_V1`) with a
   genuinely new, strictly 2-cell, preparation-only partition completely independent of `ctx.T`,
   `wordLetters`, `Ktilde`, `f`, and `H`:
   - **`IGGI_A_C1_OPRANK4_V2` (`IGGIACell_OpRank4_V2 ctx`):**
     `HasRawSliceRank4A ctx.ω.matrix ∧ HasRawSliceRank4B ctx.ω.matrix` (full operator-Schmidt rank
     `r_op = 4`, directly unlocking `#220`'s universal column-orthogonality and exact tensor-product
     column factorization `iggi_a_c1_r4_siteA_inact_col_factor` / `iggi_a_c1_r4_siteB_inact_col_factor`).
   - **`IGGI_A_C2_OPRANK_LE3_V2` (`IGGIACell_OpRankLe3_V2 ctx`):**
     `¬ IGGIACell_OpRank4_V2 ctx` (operator-Schmidt rank `r_op ≤ 3`, including all product
     `r_op = 1`, pure rank-1, and rank-2/3 separable preparations).

Matches the exact model-level consumer signature of `iggi_a_3cell_partition`
(`quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`) with ZERO extra
branch callbacks.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose
open HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition
open HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose

section IGGIAOpRank2CellPartition

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev BusLabel (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (BusLabel B) (BusLabel B)
private abbrev Gate (B : Type) := CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × BusLabel B) (Qubit × BusLabel B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Cell 1 (`IGGI_A_C1_OPRANK4_V2`): full operator-Schmidt rank `r_op = 4` preparation
(`HasRawSliceRank4A ctx.ω.matrix ∧ HasRawSliceRank4B ctx.ω.matrix`). -/
def IGGIACell_OpRank4_V2 (ctx : QuantumContext B) : Prop :=
  HasRawSliceRank4A ctx.ω.matrix ∧ HasRawSliceRank4B ctx.ω.matrix

/-- Cell 2 (`IGGI_A_C2_OPRANK_LE3_V2`): operator-Schmidt rank `r_op ≤ 3` preparation. -/
def IGGIACell_OpRankLe3_V2 (ctx : QuantumContext B) : Prop :=
  ¬ IGGIACell_OpRank4_V2 ctx

/-- Pairwise disjointness of the 2 preparation-only cells of `IGGI_A_OPRANK_2CELL_V2`. -/
theorem iggi_a_oprank_2cells_disjoint (ctx : QuantumContext B) :
    IGGIACell_OpRank4_V2 ctx → ¬ IGGIACell_OpRankLe3_V2 ctx := by
  intro h1 h2
  exact h2 h1

/-- Exhaustiveness of `IGGI_A_OPRANK_2CELL_V2` on every `QuantumContext B`. -/
theorem iggi_a_oprank_2cell_exhaustive (ctx : QuantumContext B) :
    IGGIACell_OpRank4_V2 ctx ∨ IGGIACell_OpRankLe3_V2 ctx := by
  by_cases h : IGGIACell_OpRank4_V2 ctx
  · exact Or.inl h
  · exact Or.inr h

/-- **All-Leaf Same-Chart Full-Alphabet Signed-Group Binding for `V2.V.ROWS.Q.2.IGGI_A`:**
Generalizes `#220`'s `iggi_a_c1_same_chart_signed_group_bind` to ALL of `V2.V.ROWS.Q.2.IGGI_A`
on the exact same chart `(rest, e)`, exposing `ctx_full`, `wordLetters`, and `temporalLetters`
with `localCircuit wordLetters = ctx_full.T` and
`localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB`. -/
theorem iggi_a_same_chart_signed_group_bind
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
    (Ktilde : Matter) (f : BusLabel (Fin rest) → ℂ)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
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
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨rest', _, e', hOrder', ctx_full, prim, wordLetters, temporalLetters,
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
    hWordMap, hTempMap, ?_, ?_, hWordCirc, hTempCirc, ?_, ?_, hOut'⟩
  · intro l hl
    exact ⟨hWordMem l hl, ctx_full.hG_adj _ (hWordMem l hl)⟩
  · intro l hl
    exact ⟨hTempMem l hl, ctx_full.hG_adj _ (hTempMem l hl)⟩
  · intro X; rw [hωEq, hTEq]; exact hk X
  · rw [hReflEq, hωEq]; exact hCmp

omit [Fintype B] [Nonempty B] in
private lemma localLiftA_one_v2 : localLiftA (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
    simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.one_apply, ha, hb, hm]

omit [Fintype B] [Nonempty B] in
private lemma localLiftB_one_v2 : localLiftB (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
    simp [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.one_apply, ha, hb, hm]

omit [DecidableEq B] [Nonempty B] in
private lemma localLiftA_mul_eq_v2 (U₁ U₂ : SiteGate B) :
    localLiftA U₁ * localLiftA U₂ = localLiftA (U₁ * U₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  simp only [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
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
private lemma localLiftB_mul_eq_v2 (V₁ V₂ : SiteGate B) :
    localLiftB V₁ * localLiftB V₂ = localLiftB (V₁ * V₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  simp only [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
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
private lemma allSiteA_localCircuit_exists_v2 :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ U : SiteGate B, l = .siteA U) →
      ∃ U : SiteGate B, localCircuit letters = localLiftA U
  | [], _ => ⟨1, localLiftA_one_v2.symm⟩
  | l :: rest, hAll => by
      obtain ⟨U, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Urest, hrest⟩ := allSiteA_localCircuit_exists_v2 rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Urest * U, ?_⟩
      change localCircuit rest * (LocalLetter.siteA U).toMatrix = localLiftA (Urest * U)
      rw [hrest, LocalLetter.toMatrix, localLiftA_mul_eq_v2]

omit [Nonempty B] in
private lemma allSiteB_localCircuit_exists_v2 :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ V : SiteGate B, l = .siteB V) →
      ∃ V : SiteGate B, localCircuit letters = localLiftB V
  | [], _ => ⟨1, localLiftB_one_v2.symm⟩
  | l :: rest, hAll => by
      obtain ⟨V, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Vrest, hrest⟩ := allSiteB_localCircuit_exists_v2 rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Vrest * V, ?_⟩
      change localCircuit rest * (LocalLetter.siteB V).toMatrix = localLiftB (Vrest * V)
      rw [hrest, LocalLetter.toMatrix, localLiftB_mul_eq_v2]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_siteA_product_v2 (U : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
    partialTraceRight (localLiftA U * ((σA ⊗ₖ σB) ⊗ₖ ρ) * (localLiftA U)ᴴ) =
      ((fun a₁ a₂ : Qubit => ∑ r : BusLabel B, (U * (σA ⊗ₖ ρ) * Uᴴ) (a₁, r) (a₂, r)) : QMat) ⊗ₖ σB := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.sum_mul]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b2]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    simp only [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.coe_fn_mk, ite_true, one_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hInner : (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : BusLabel B,
        (if b1 = b'' then (1 : ℂ) else 0) * U (a1, r) (a'', m'') *
          (σA a'' a' * σB b'' b2 * ρ m'' m')) =
        (∑ a'' : Qubit, ∑ m'' : BusLabel B, U (a1, r) (a'', m'') * (σA a'' a' * ρ m'' m')) *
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
private lemma partialTraceRight_siteB_product_v2 (V : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
    partialTraceRight (localLiftB V * ((σA ⊗ₖ σB) ⊗ₖ ρ) * (localLiftB V)ᴴ) =
      σA ⊗ₖ ((fun b₁ b₂ : Qubit => ∑ r : BusLabel B, (V * (σB ⊗ₖ ρ) * Vᴴ) (b₁, r) (b₂, r)) : QMat) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.mul_sum]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a2]
  · refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    simp only [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.coe_fn_mk, ite_true, one_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a1]
    · have hInner : (∑ b'' : Qubit, ∑ m'' : BusLabel B,
          (if a1 = a1 then (1 : ℂ) else 0) * V (b1, r) (b'', m'') *
            (σA a1 a2 * σB b'' b' * ρ m'' m')) =
          σA a1 a2 * ∑ b'' : Qubit, ∑ m'' : BusLabel B, V (b1, r) (b'', m'') * (σB b'' b' * ρ m'' m') := by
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
private lemma partialTraceRight_site_posSemidef_v2 (G : SiteGate B) (σ : QMat) (ρ : BusMat B)
    (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef ((fun q₁ q₂ : Qubit => ∑ r : BusLabel B, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r)) : QMat) := by
  have hM : (G * (σ ⊗ₖ ρ) * Gᴴ).PosSemidef := (hσ.kronecker hρ).mul_mul_conjTranspose_same G
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian]
    ext q₁ q₂
    simp only [Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq (q₁, r)) (q₂, r)
  · have hRow (r : BusLabel B) :
        let y : Qubit × BusLabel B → ℂ := fun p => if p.2 = r then x p.1 else 0
        star y ⬝ᵥ (G * (σ ⊗ₖ ρ) * Gᴴ).mulVec y =
          ∑ q₁ : Qubit, star (x q₁) * ∑ q₂ : Qubit, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r) * x q₂ := by
      intro y
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [y, ite_true]
        congr 1
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · simp
      · intro r' _ hr'; simp [y, hr']
      · simp
    have hEq : star x ⬝ᵥ Matrix.mulVec ((fun q₁ q₂ : Qubit =>
          ∑ r : BusLabel B, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r)) : QMat) x =
        ∑ r : BusLabel B,
          let y : Qubit × BusLabel B → ℂ := fun p => if p.2 = r then x p.1 else 0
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
        (fun p : Qubit × BusLabel B => if p.2 = r then x p.1 else 0)

private lemma partialTranspose_kronecker_posSemidef_v2 (A C : QMat)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (Classification.partialTranspose (A ⊗ₖ C)).PosSemidef := by
  have hEq : Classification.partialTranspose (A ⊗ₖ C) = A ⊗ₖ Cᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hEq]
  exact hA.kronecker hC.transpose

private lemma partialTranspose_sum_local_v2 {ι : Type*} (s : Finset ι) (f : ι → Matter) :
    Classification.partialTranspose (∑ i ∈ s, f i) =
      ∑ i ∈ s, Classification.partialTranspose (f i) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Matrix.sum_apply]

private lemma partialTranspose_real_smul_local_v2 (r : ℝ) (M : Matter) :
    Classification.partialTranspose (r • M) = r • Classification.partialTranspose M := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Matrix.smul_apply]

private lemma posSemidef_finset_sum_v2 {ι : Type*} (s : Finset ι) (f : ι → Matter)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_add_local_v2 (W : Gate B) (M₁ M₂ : Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((M₁ + M₂) ⊗ₖ ρ) * Wᴴ) =
      partialTraceRight (W * (M₁ ⊗ₖ ρ) * Wᴴ) + partialTraceRight (W * (M₂ ⊗ₖ ρ) * Wᴴ) := by
  rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
  ext p q
  simp [partialTraceRight, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_zero_local_v2 (W : Gate B) (ρ : BusMat B) :
    partialTraceRight (W * ((0 : Matter) ⊗ₖ ρ) * Wᴴ) = 0 := by
  rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  ext p q
  simp [partialTraceRight]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_sum_linear_v2 {ι : Type*} (s : Finset ι) (W : Gate B)
    (f : ι → Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((∑ i ∈ s, f i) ⊗ₖ ρ) * Wᴴ) =
      ∑ i ∈ s, partialTraceRight (W * (f i ⊗ₖ ρ) * Wᴴ) := by
  induction s using Finset.cons_induction with
  | empty => simpa using partialTraceRight_zero_local_v2 W ρ
  | cons a s ha ih =>
      rw [Finset.sum_cons, partialTraceRight_add_local_v2, ih, Finset.sum_cons]

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_real_smul_linear_v2 (W : Gate B) (c : ℝ) (M : Matter) (ρ : BusMat B) :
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
private lemma siteA_terminal_ppt_v2 (U : SiteGate B) (ω : Matter)
    (hSep : Classification.SeparableMatrix ω) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftA U * (ω ⊗ₖ ρ.matrix) * (localLiftA U)ᴴ))).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  rw [hω, partialTraceRight_sum_linear_v2, partialTranspose_sum_local_v2]
  refine posSemidef_finset_sum_v2 Finset.univ _ fun i _ => ?_
  rw [partialTraceRight_real_smul_linear_v2, partialTranspose_real_smul_local_v2,
    partialTraceRight_siteA_product_v2]
  exact (partialTranspose_kronecker_posSemidef_v2 _ _
    (partialTraceRight_site_posSemidef_v2 U (α i).matrix ρ.matrix (α i).positive ρ.positive)
    (β i).positive).smul (hp i)

omit [Nonempty B] in
private lemma siteB_terminal_ppt_v2 (V : SiteGate B) (ω : Matter)
    (hSep : Classification.SeparableMatrix ω) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftB V * (ω ⊗ₖ ρ.matrix) * (localLiftB V)ᴴ))).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  rw [hω, partialTraceRight_sum_linear_v2, partialTranspose_sum_local_v2]
  refine posSemidef_finset_sum_v2 Finset.univ _ fun i _ => ?_
  rw [partialTraceRight_real_smul_linear_v2, partialTranspose_real_smul_local_v2,
    partialTraceRight_siteB_product_v2]
  exact (partialTranspose_kronecker_posSemidef_v2 _ _
    (α i).positive
    (partialTraceRight_site_posSemidef_v2 V (β i).matrix ρ.matrix (β i).positive ρ.positive)).smul (hp i)

/-- **FROZEN 2-CELL OPERATOR-SCHMIDT-RANK PREPARATION PARTITION FOR `V2.V.ROWS.Q.2.IGGI_A`
(`IGGI_A_OPRANK_2CELL_V2`, NATIVE `1/100, 1/1000` NO-GIE RETURN):**
Matches the exact original consumer/model hypotheses of frozen `SixBirdsQGGR.Verdict.iggi_a_3cell_partition`
(`quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`), upgrades every instance
on the exact same chart `(rest, e)` to the full-alphabet signed group `ctx_full` with `wordLetters`
and `temporalLetters`, unconditionally absorbs 100% of one-site circuits (`allSiteA ∨ allSiteB`) via
`not_gie_of_ppt`, and partitions the remaining genuine two-site domain into strictly 2 pairwise-disjoint,
preparation-only, circuit-independent cells:
- `IGGI_A_C1_OPRANK4_V2` (`IGGIACell_OpRank4_V2 ctx_full`), and
- `IGGI_A_C2_OPRANK_LE3_V2` (`IGGIACell_OpRankLe3_V2 ctx_full`). -/
theorem iggi_a_oprank_2cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hC1 : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      ctx_full.ω = ctx.ω →
      ctx_full.T = ctx.T →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      localCircuit wordLetters = ctx_full.T →
      localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB →
      (∀ X, InQuantumShadowKernel ctx_full.ω.matrix ctx_full.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx_full.ω.matrix →
      reachedOrderReflection ctx_full *
          (ctx_full.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx_full.ω.matrix) ⊗ₖ Matrix.diagonal f →
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      ¬ ((∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
         (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)) →
      IGGIACell_OpRank4_V2 ctx_full →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      ctx_full.ω = ctx.ω →
      ctx_full.T = ctx.T →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      localCircuit wordLetters = ctx_full.T →
      localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB →
      (∀ X, InQuantumShadowKernel ctx_full.ω.matrix ctx_full.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx_full.ω.matrix →
      reachedOrderReflection ctx_full *
          (ctx_full.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx_full.ω.matrix) ⊗ₖ Matrix.diagonal f →
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      ¬ ((∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
         (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)) →
      IGGIACell_OpRankLe3_V2 ctx_full →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hCommon : ∀ (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
    intro Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp
    obtain ⟨ctx_full, _, wordLetters, temporalLetters, hωEq, hTEq, _, _, _, _,
      hWordMem, hTempMem, hWordCirc, hTempCirc, hkFull, hCmpFull, hOutFull⟩ :=
      iggi_a_same_chart_signed_group_bind kappa m hB hG hBg e hOrder ctx hω hT H hk Ktilde f hCmp
    have hKtcommFull : Commute Ktilde ctx_full.ω.matrix := by
      rw [hωEq]; exact hKtcomm
    by_cases hOne :
        (∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
        (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)
    · apply not_gie_of_ppt m
      rw [← hOutFull]
      change (Classification.partialTranspose
        (partialTraceRight (ctx_full.T *
          (ctx_full.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx_full.Tᴴ))).PosSemidef
      rcases hOne with hA | hB'
      · obtain ⟨U, hU⟩ := allSiteA_localCircuit_exists_v2 wordLetters hA
        rw [← hWordCirc, hU]
        exact siteA_terminal_ppt_v2 U ctx_full.ω.matrix ctx_full.hSep (m.point.mediator.reindex e)
      · obtain ⟨V, hV⟩ := allSiteB_localCircuit_exists_v2 wordLetters hB'
        rw [← hWordCirc, hV]
        exact siteB_terminal_ppt_v2 V ctx_full.ω.matrix ctx_full.hSep (m.point.mediator.reindex e)
    · rcases iggi_a_oprank_2cell_exhaustive ctx_full with hR4 | hR3
      · exact hC1 ctx_full wordLetters temporalLetters Ktilde f hωEq hTEq hWordMem hTempMem
          hWordCirc hTempCirc hkFull hf hOpp hKth hKtsq hKtcommFull hCmpFull hOutFull hOne hR4
      · exact hC2 ctx_full wordLetters temporalLetters Ktilde f hωEq hTEq hWordMem hTempMem
          hWordCirc hTempCirc hkFull hf hOpp hKth hKtsq hKtcommFull hCmpFull hOutFull hOne hR3
  exact iggi_a_3cell_partition kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut
    (fun Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp _ => hCommon Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp)
    (fun Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp _ => hCommon Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp)
    (fun Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp _ => hCommon Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp)

end IGGIAOpRank2CellPartition

end SixBirdsQGGR.Verdict
