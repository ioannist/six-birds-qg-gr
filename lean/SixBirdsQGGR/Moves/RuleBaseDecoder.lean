import SixBirdsQGGR.Moves.SymbolicBaseCell

/-!
P4418 SOURCE ONLY. Finite enriched RULE inputs and code-only base cell.
The enrichment preserves frozen P4406 Syntax. It adds finite observations that
that syntax omits: rule-local raw/branch rows, full cut dictionaries, literal
matching occurrence positions, and specific capacity-free gate truth values.
No weighted Data, arbitrary affine chart, all-real law, or whole-cell coefficient
matrix is stored. Decoding generates positivity/competitor/native, branch,
group/sign/mask, move, endpoint and gate rows from these local rule inputs.
For ACTUAL EXTRACTED inputs the returns below derive their six-family meaning.
Arbitrary candidate tables/bits are not checked against the frozen shape code;
a separate code-local RuleValid/soundness obligation is explicitly unpaid.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.RuleBaseDecoder
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TerminalIsoCells TemplateSizeCaps FixedInverseTemplates
open FiniteSymbolicWordCensus SymbolicBaseCell

/-- Fixed rule-local arithmetic alphabet, independent of all graph/word bounds. -/
def alphabet : Finset ℚ := {-2,-1,-(1/2),0,1/2,1,2}
abbrev Scalar := alphabet

def liftIndex {n E : ℕ} (h : n ≤ E) (j : Fin n) : Fin E :=
  ⟨j.val,lt_of_lt_of_le j.isLt h⟩
def «prefix» {n E : ℕ} (h : n ≤ E) (x : Fin E → ℝ) : Fin n → ℝ := fun j => x (liftIndex h j)
def pad {n E : ℕ} (a : Fin n → ℚ) : Fin E → ℚ :=
  fun j => if hj : j.val < n then a ⟨j.val,hj⟩ else 0

theorem sum_padding {n E : ℕ} (h : n ≤ E) (f : Fin n → ℝ) :
    (∑ j : Fin E, if hj : j.val < n then f ⟨j.val,hj⟩ else 0) = ∑ j, f j := by
  induction E with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
  | succ E ih =>
    by_cases hn : n = E+1
    · subst n
      apply Finset.sum_congr rfl
      intro j _
      simp only [dif_pos j.isLt,Fin.eta]
    · have hn' : n ≤ E := by omega
      rw [Fin.sum_univ_castSucc]
      have hz : ¬ E < n := by omega
      simpa only [Fin.val_castSucc,Fin.val_last,dif_neg hz,add_zero] using ih hn'

theorem pad_value {n E : ℕ} (h : n ≤ E) (a : Fin n → ℚ) (x : Fin E → ℝ) :
    Motzkin.rowValue (pad (E := E) a) x = Motzkin.rowValue a («prefix» h x) := by
  unfold Motzkin.rowValue
  have hh := sum_padding h (fun j => (a j : ℝ) * x (liftIndex h j))
  convert hh using 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < n
    · simp only [pad,dif_pos hj,liftIndex,Fin.eta]
    · simp only [pad,dif_neg hj,Rat.cast_zero,zero_mul]

theorem zero_mem : (0 : ℚ) ∈ alphabet := by norm_num [alphabet]
theorem unit_mem {n : ℕ} (a k : Fin n) : unitRow a k ∈ alphabet := by
  by_cases h : k = a <;> simp [unitRow,h,alphabet]
theorem add_unit_mem {n : ℕ} (a b k : Fin n) : addRow (unitRow a) (unitRow b) k ∈ alphabet := by
  dsimp only [addRow,unitRow]
  split_ifs <;> norm_num only [alphabet,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,false_or,or_false]
theorem half_unit_mem {n : ℕ} (a b c k : Fin n) : halfRow (unitRow a) (unitRow b) (unitRow c) k ∈ alphabet := by
  dsimp only [halfRow,unitRow]
  split_ifs <;> norm_num only [alphabet,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,false_or,or_false]
theorem sub_binary_mem (a b : ℚ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : a-b ∈ alphabet := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [alphabet]

theorem replace_mem {n r : ℕ} (L : List (Fin n)) (new : Fin r → RowVector n)
    (hn : ∀ j k, new j k ∈ alphabet) (j : Fin (L.length+r)) (k : Fin n) :
    (replaceMap L new).coeff j k ∈ alphabet := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    dsimp only [replaceMap,linear]
    rw [Equiv.symm_apply_apply]
    exact unit_mem (L.get j) k
  | inr j =>
    dsimp only [replaceMap,linear]
    rw [Equiv.symm_apply_apply]
    exact hn j k

theorem raw_coeff_mem {g : Data} (s : Schema g) (j : Fin s.rawSize) (k : Occurrence g) :
    s.rawMap.coeff j k ∈ alphabet := by
  cases s with
  | series z a b c => exact replace_mem _ _ (fun _ k => unit_mem _ k) j k
  | module M u v a =>
    apply replace_mem _ _ _ j k
    intro l k
    dsimp only [moduleRows,moduleRow]
    split_ifs <;> norm_num [alphabet]
  | zeroColumn a z => exact unit_mem _ k
  | inseparable u v z => exact unit_mem _ k
  | delta u v w z a b c =>
    apply replace_mem _ _ _ j k
    intro l k
    fin_cases l <;> exact add_unit_mem _ _ k
  | star z u v w a b c =>
    apply replace_mem _ _ _ j k
    intro l k
    fin_cases l <;> exact half_unit_mem _ _ _ k

theorem raw_bias_zero {g : Data} (s : Schema g) (j : Fin s.rawSize) : s.rawMap.bias j = 0 := by
  cases s <;> rfl

theorem branch_weak_mem {g : Data} (s : Schema g) (j : Fin s.weakCount) (k : Occurrence g) :
    s.branch.weakCoeffs j k ∈ alphabet := by
  cases s with
  | series z a b c =>
    apply sub_binary_mem <;> simp only [unitRow] <;> split_ifs <;> simp
  | module M u v a => exact Fin.elim0 j
  | zeroColumn a z => exact zero_mem
  | inseparable u v z => exact zero_mem
  | delta u v w z a b c => exact zero_mem
  | star z u v w a b c => exact Fin.elim0 j

theorem branch_strict_mem {g : Data} (s : Schema g) (j : Fin s.strictCount) (k : Occurrence g) :
    s.branch.strictCoeffs j k ∈ alphabet := by
  cases s with
  | series z a b c => exact Fin.elim0 j
  | zeroColumn a z => exact Fin.elim0 j
  | inseparable u v z => exact Fin.elim0 j
  | delta u v w z a b c => exact Fin.elim0 j
  | module M u v a =>
    apply sub_binary_mem
    all_goals dsimp only [moduleRows,moduleRow]; split_ifs <;> simp
  | star z u v w a b c =>
    fin_cases j
    · change -(halfRow (unitRow a) (unitRow b) (unitRow c) k) ∈ alphabet
      dsimp only [halfRow,unitRow]
      split_ifs <;> norm_num only [alphabet,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,false_or,or_false]
    · change -(halfRow (unitRow a) (unitRow c) (unitRow b) k) ∈ alphabet
      dsimp only [halfRow,unitRow]
      split_ifs <;> norm_num only [alphabet,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,false_or,or_false]
    · change -(halfRow (unitRow b) (unitRow c) (unitRow a) k) ∈ alphabet
      dsimp only [halfRow,unitRow]
      split_ifs <;> norm_num only [alphabet,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,false_or,or_false]

theorem branch_bounds_zero {g : Data} (s : Schema g) :
    (∀ j, s.branch.weakBounds j = 0) ∧ (∀ j, s.branch.strictBounds j = 0) := by
  cases s <;> constructor <;> intro j
  all_goals first | exact Fin.elim0 j | rfl

theorem branch_counts {g : Data} (s : Schema g) (hs : s.Selectors) {V : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) : s.weakCount ≤ 1 ∧ s.strictCount ≤ max (2^V) 3 := by
  cases s with
  | series z a b c => exact ⟨le_rfl,Nat.zero_le _⟩
  | zeroColumn a z => exact ⟨le_rfl,Nat.zero_le _⟩
  | inseparable u v z => exact ⟨le_rfl,Nat.zero_le _⟩
  | delta u v w z a b c => exact ⟨le_rfl,Nat.zero_le _⟩
  | star z u v w a b c => exact ⟨Nat.zero_le _,le_max_right _ _⟩
  | module M u v a =>
    refine ⟨Nat.zero_le _,?_⟩
    have hM := interior_length_le (Schema.module (g := g) M u v a) hs hv
    have hc : Fintype.card (Others a) ≤ (moduleAssignments M).length := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_subtype_le (fun j : Fin (moduleAssignments M).length => j ≠ a))
    have hlength : (moduleAssignments M).length ≤ 2^V := by
      change (GraphAcceptance.subsets M).length ≤ 2^V
      rw [GraphAcceptance.subsets_count]
      exact Nat.pow_le_pow_right (by decide) hM
    exact hc.trans (hlength.trans (le_max_left _ _))

abbrev RawTable (E : ℕ) := Σ r : Fin (E+4), Fin r.val → Fin E → Scalar
abbrev BranchTable (V E : ℕ) := Σ w : Fin 2, Σ t : Fin (max (2^V) 3+1),
  (Fin w.val → Fin E → Scalar) × (Fin t.val → Fin E → Scalar)

instance rawTableFintype (E : ℕ) : Fintype (RawTable E) := by unfold RawTable; infer_instance
instance branchTableFintype (V E : ℕ) : Fintype (BranchTable V E) := by unfold BranchTable; infer_instance

def rawTable {g : Data} (s : Schema g) {E : ℕ} (he : g.weighted_edges.length ≤ E) : RawTable E :=
  ⟨⟨s.rawSize,Nat.lt_succ_of_le ((rawSize_le s).trans (Nat.add_le_add_right he 3))⟩,
    fun j k => ⟨pad (s.rawMap.coeff j) k,by
      dsimp only [pad]; split_ifs
      · exact raw_coeff_mem s j _
      · exact zero_mem⟩⟩

def branchTable {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) : BranchTable V E :=
  ⟨⟨s.weakCount,Nat.lt_succ_of_le (branch_counts s hs hv).1⟩,
   ⟨s.strictCount,Nat.lt_succ_of_le (branch_counts s hs hv).2⟩,
   (fun j k => ⟨pad (s.branch.weakCoeffs j) k,by
      dsimp only [pad]
      split_ifs
      · exact branch_weak_mem s j _
      · exact zero_mem⟩),
   (fun j k => ⟨pad (s.branch.strictCoeffs j) k,by
      dsimp only [pad]
      split_ifs
      · exact branch_strict_mem s j _
      · exact zero_mem⟩)⟩

def rawMap {E : ℕ} (T : RawTable E) : Affine E T.1.val := linear (fun j k => (T.2 j k).val)
def branchCell {V E : ℕ} (T : BranchTable V E) : Motzkin.Cell E T.1.val T.2.1.val 0 where
  weakCoeffs := fun j k => (T.2.2.1 j k).val
  weakBounds := fun _ => 0
  strictCoeffs := fun j k => (T.2.2.2 j k).val
  strictBounds := fun _ => 0
  eqCoeffs := Fin.elim0
  eqBounds := Fin.elim0

theorem rawMap_return {g : Data} (s : Schema g) {E : ℕ} (he : g.weighted_edges.length ≤ E)
    (x : Fin E → ℝ) (j : Fin s.rawSize) :
    (rawMap (rawTable s he)).evalReal x j = s.rawMap.evalReal («prefix» he x) j := by
  simp only [rawMap,linear_eval,rawTable]
  rw [pad_value he]
  simp only [Affine.evalReal,raw_bias_zero,Rat.cast_zero,add_zero]

theorem branchCell_return {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) (x : Fin E → ℝ) :
    Motzkin.RealSolution (branchCell (branchTable s hs hv he)) x ↔
      Motzkin.RealSolution s.branch («prefix» he x) := by
  dsimp only [Motzkin.RealSolution,branchCell,branchTable]
  simp only [pad_value he,(branch_bounds_zero s).1,(branch_bounds_zero s).2,Fin.forall_fin_zero,and_true]

/-- Complete FULL cut dictionaries. Assignment positions are never identified
when incidence rows coincide; m is bounded by 2^V using actual full assignments. -/
abbrev CutTable (V E : ℕ) := Σ m : Fin (2^V+1),
  (Fin m.val → Fin V → Bool) × (Fin m.val → Fin E → Bool) × Fin m.val
abbrev PatternTable (labels : List String) (V E : ℕ) :=
  Fin (SourceFingerprintCells.regionCount labels) → CutTable V E
instance cutTableFintype (V E : ℕ) : Fintype (CutTable V E) := by unfold CutTable; infer_instance
instance patternTableFintype (labels : List String) (V E : ℕ) : Fintype (PatternTable labels V E) := by
  unfold PatternTable; infer_instance

theorem cuts_card_le {g : Data} {V : ℕ} (hv : (GraphAcceptance.nodes g).length ≤ V) (R : List String) :
    Fintype.card (CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) ≤ 2^V := by
  have hi := Fintype.card_le_of_injective
    (Subtype.val : CutGraph.Cut (boundary g) (GraphAcceptance.region g R) → (Vertex g → Bool)) Subtype.val_injective
  have hcard : Fintype.card (Vertex g → Bool) = 2 ^ Fintype.card (Vertex g) := by simp
  rw [hcard] at hi
  exact hi.trans (Nat.pow_le_pow_right (by decide) (vertexBound g hv))

def cutTable {g : Data} {V E : ℕ} (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) (R : List String)
    (p : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) : CutTable V E :=
  let A := CutGraph.Cut (boundary g) (GraphAcceptance.region g R)
  ⟨⟨Fintype.card A,Nat.lt_succ_of_le (cuts_card_le hv R)⟩,
   (fun j => sideCode (vertexBound g hv) (enum A j).val),
   (fun j k => if hk : k.val < g.weighted_edges.length then
     decide ((enum A j).val ((graph g).source ⟨k.val,hk⟩) ≠
       (enum A j).val ((graph g).target ⟨k.val,hk⟩)) else false),
   (enum A).symm p⟩

theorem cutTable_sides {g : Data} {V E : ℕ} (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) (R : List String)
    (p : CutGraph.Cut (boundary g) (GraphAcceptance.region g R))
    (j : Fin (Fintype.card (CutGraph.Cut (boundary g) (GraphAcceptance.region g R)))) (v : Vertex g) :
    (cutTable hv he R p).2.1 j (index (vertexBound g hv) v) = (enum _ j).val v :=
  sideCode_at _ _ _

theorem cutTable_full_assignment_injective {g : Data} {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E)
    (R : List String) (p : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    Function.Injective (cutTable hv he R p).2.1 := by
  intro i j h
  apply (enum _).injective
  apply Subtype.ext
  exact sideCode_injective (vertexBound g hv) h

def cutRows {V E : ℕ} (T : CutTable V E) : Fin T.1.val → RowVector E :=
  fun j k => if T.2.2.1 j k then 1 else 0

def cutMinimum {V E : ℕ} (T : CutTable V E) := strictMinBranch (cutRows T) T.2.2.2

def patternTable {g : Data} (labels : List String) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E)
    (p : SourceSignatureCells.SourcePattern g labels) : PatternTable labels V E :=
  fun j => cutTable hv he ((SourceFingerprintCells.properLabels labels).get j) (p j)

def positivity (E n : ℕ) (hn : n ≤ E) : Motzkin.Cell E 0 n 0 where
  weakCoeffs := Fin.elim0
  weakBounds := Fin.elim0
  strictCoeffs := fun j k => -(unitRow (liftIndex hn j) k)
  strictBounds := fun _ => 0
  eqCoeffs := Fin.elim0
  eqBounds := Fin.elim0

def patternBlocks {labels : List String} {V E : ℕ} (n : Fin (E+1))
    (T : PatternTable labels V E) : Unit ⊕ Fin (SourceFingerprintCells.regionCount labels) → BoundedWordCells.Word.Rows E
  | .inl _ => BoundedWordCells.Word.pack (positivity E n.val (Nat.le_of_lt_succ n.isLt))
  | .inr j => BoundedWordCells.Word.pack (cutMinimum (T j))
def patternCell {labels : List String} {V E : ℕ} (n : Fin (E+1)) (T : PatternTable labels V E) :=
  stack (fun b => (patternBlocks n T b).cell) (fun _ => Affine.identity E)

theorem cut_cost_return {g : Data} {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E)
    (R : List String) (p t : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) (x : Fin E → ℝ) :
    Motzkin.rowValue (cutRows (cutTable hv he R p) ((enum _).symm t)) x =
      FiniteCuts.cost (CutGraph.incidence (graph g) (boundary g) (GraphAcceptance.region g R) t) («prefix» he x) := by
  have hr : cutRows (cutTable hv he R p) ((enum _).symm t) =
      pad (ActiveCutCells.incidenceQ (graph g) t) := by
    funext k
    simp only [cutRows,cutTable,Equiv.apply_symm_apply,pad]
    dsimp only [ActiveCutCells.incidenceQ]
    by_cases hk : k.val < g.weighted_edges.length
    · simp only [dif_pos hk,decide_eq_true_eq]
    · simp only [dif_neg hk,Bool.false_eq_true,if_false]
  rw [hr,pad_value he]
  simp only [Motzkin.rowValue,ActiveCutCells.incidenceQ_cast,FiniteCuts.cost_apply]

theorem cutMinimum_return {g : Data} {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E)
    (R : List String) (p : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) (x : Fin E → ℝ) :
    Motzkin.RealSolution (cutMinimum (cutTable hv he R p)) x ↔
      ∀ t : CutGraph.Cut (boundary g) (GraphAcceptance.region g R), t ≠ p →
        FiniteCuts.cost (CutGraph.incidence (graph g) (boundary g) (GraphAcceptance.region g R) p) («prefix» he x) <
        FiniteCuts.cost (CutGraph.incidence (graph g) (boundary g) (GraphAcceptance.region g R) t) («prefix» he x) := by
  dsimp only [cutMinimum]
  rw [strictMinBranch_iff]
  change (∀ j, j ≠ (enum _).symm p →
    Motzkin.rowValue (cutRows (cutTable hv he R p) ((enum _).symm p)) x <
      Motzkin.rowValue (cutRows (cutTable hv he R p) j) x) ↔ _
  constructor
  · intro h t ht
    have hne : (enum _).symm t ≠ (enum _).symm p :=
      fun heq => ht ((enum _).symm.injective heq)
    have hh := h ((enum _).symm t) hne
    rw [cut_cost_return,cut_cost_return] at hh
    exact hh
  · intro h j hj
    have hne : enum _ j ≠ p := by
      intro heq
      apply hj
      rw [← heq,Equiv.symm_apply_apply]
    have hh := h (enum _ j) hne
    rw [← cut_cost_return hv he R p p x,← cut_cost_return hv he R p (enum _ j) x] at hh
    simpa only [Equiv.symm_apply_apply] using hh

theorem patternCell_return {g : Data} (labels : List String) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E)
    (p : SourceSignatureCells.SourcePattern g labels) (x : Fin E → ℝ) :
    Motzkin.RealSolution (patternCell ⟨g.weighted_edges.length,Nat.lt_succ_of_le he⟩ (patternTable labels hv he p)) x ↔
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
        (SourceSignatureCells.query g labels) p) («prefix» he x) := by
  rw [ActiveCutCells.realSolution_iff_original]
  simp only [patternCell,stack_realSolution_iff,Affine.evalReal_identity]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro e
      have hp := (h (.inl ())).2.1 e
      dsimp only [patternBlocks,BoundedWordCells.Word.pack,positivity] at hp
      simpa only [neg_rowValue,unitRow_eval,Rat.cast_zero,neg_lt_zero,«prefix»] using hp
    · intro j
      exact (cutMinimum_return hv he _ (p j) x).mp (h (.inr j))
  · rintro ⟨hp,hc⟩ (u | j)
    · dsimp only [patternBlocks,BoundedWordCells.Word.pack,positivity]
      exact ⟨(fun k => Fin.elim0 k),(by intro e; simpa only [neg_rowValue,unitRow_eval,Rat.cast_zero,neg_lt_zero,«prefix»] using hp e),
        (fun k => Fin.elim0 k)⟩
    · exact (cutMinimum_return hv he _ (p j) x).mpr (hc j)

/-- Group and retained-output rules, generated from raw rows and literal group
indices. These are not separately supplied normalized coefficient tables. -/
def groupedRule {E r k : ℕ} (A : Affine E r) (group : Fin r → Fin k) : Affine E k :=
  linear (fun j e => ∑ i, if group i = j then A.coeff i e else 0)

theorem groupedRule_eval {E r k : ℕ} (A : Affine E r) (hA : ∀ i, A.bias i = 0)
    (group : Fin r → Fin k) (x : Fin E → ℝ) (j : Fin k) :
    (groupedRule A group).evalReal x j = ∑ i, if group i = j then A.evalReal x i else 0 := by
  dsimp only [groupedRule,linear,Affine.evalReal,Motzkin.rowValue]
  simp only [hA,Rat.cast_zero,add_zero,Rat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : group i = j <;> simp [hi]

theorem groupIndex_iff {r : ℕ} (f : Frame r) (i : Fin r) (j : Fin (sourceKeys f).length) :
    groupIndex f i = j ↔ f.key i = (sourceKeys f).get j := by
  constructor
  · intro h
    rw [← h,groupIndex_get]
  · intro h
    apply (NormalizedSourceCells.keys_nodup f).injective_get
    rw [groupIndex_get,h]

theorem groupedRule_return {g : Data} (s : Schema g) {E : ℕ}
    (he : g.weighted_edges.length ≤ E) (x : Fin E → ℝ) (j : Fin (sourceKeys s.rawFrame).length) :
    (groupedRule (rawMap (rawTable s he)) (groupIndex s.rawFrame)).evalReal x j =
      (NormalizedSourceCells.groupMap s.rawMap s.rawFrame).evalReal («prefix» he x) j := by
  rw [groupedRule_eval _ (fun _ => rfl)]
  simp only [rawMap_return,groupIndex_iff,NormalizedSourceCells.groupMap,grouped_eval]
  rfl

def normalizedRule {E r k : ℕ} (A : Affine E r) (group : Fin r → Fin k) (mask : Fin k → Bool) :=
  (retainMap mask).comp (groupedRule A group)
def signRule {E r k : ℕ} (A : Affine E r) (group : Fin r → Fin k) (mask : Fin k → Bool) :=
  pullback (groupedRule A group) (positiveBranch mask)

theorem normalizedRule_return {g : Data} (s : Schema g) {E : ℕ}
    (he : g.weighted_edges.length ≤ E) (mask : Fin (sourceKeys s.rawFrame).length → Bool) (x : Fin E → ℝ) :
    (normalizedRule (rawMap (rawTable s he)) (groupIndex s.rawFrame) mask).evalReal x =
      (NormalizedSourceCells.outputMap s.rawMap s.rawFrame mask).evalReal («prefix» he x) := by
  funext j
  dsimp only [normalizedRule,NormalizedSourceCells.outputMap,normalizedMap]
  simp only [Affine.evalReal_comp,retainMap,linear_eval,unitRow_eval]
  exact groupedRule_return s he x _

theorem signRule_return {g : Data} (s : Schema g) {E : ℕ}
    (he : g.weighted_edges.length ≤ E) (mask : Fin (sourceKeys s.rawFrame).length → Bool) (x : Fin E → ℝ) :
    Motzkin.RealSolution (signRule (rawMap (rawTable s he)) (groupIndex s.rawFrame) mask) x ↔
      Motzkin.RealSolution (NormalizedSourceCells.signCell s.rawMap s.rawFrame mask) («prefix» he x) := by
  rw [signRule,pullback_realSolution_iff,NormalizedSourceCells.signCell,pullback_realSolution_iff]
  have hv : (groupedRule (rawMap (rawTable s he)) (groupIndex s.rawFrame)).evalReal x =
      (NormalizedSourceCells.groupMap s.rawMap s.rawFrame).evalReal («prefix» he x) :=
    funext (groupedRule_return s he x)
  rw [hv]

/-- Relabel only the proper-query index list, retaining every original full cut. -/
def relabelPattern {g : Data} (labels : List String) (hl : g.boundaries = labels)
    (p : UniformSchemaEligibility.Cuts g) : SourceSignatureCells.SourcePattern g labels := by
  subst labels
  exact p

/-- Specific constant rule gates, all capacity-free. No feasibility predicate or
all-real semantic return is stored. The four bits retain NoLoops, Structural,
PatternTest and OutputCount separately. The fifth checks literal matching data. -/
abbrev StepGates := Bool × Bool × Bool × Bool × Bool
abbrev StepRule (labels : List String) (V E : ℕ) :=
  Σ A : RawTable E, Σ k : Fin (E+4), Σ mask : Fin k.val → Bool,
    (Fin A.1.val → Fin k.val) × BranchTable V E ×
    (Fin (kept mask).length → Fin E) × PatternTable labels V E × StepGates
instance stepRuleFintype (labels : List String) (V E : ℕ) : Fintype (StepRule labels V E) := by
  unfold StepRule StepGates; infer_instance

/-- Stage shape, V cap and E cap stay separate at EVERY stage. Target shape,
depth, each fixed inverse observation and endpoint compatibility stay separate. -/
abbrev WordGates (d : ℕ) :=
  (Fin (d+1) → Bool × Bool × Bool) × Bool × Bool × (Fin d → Bool) × Bool

abbrev Enriched (labels : List String) (K V E : ℕ) (ID : Type*) :=
  Σ c : Syntax labels K V E ID,
    (Fin (c.1.val+1) → PatternTable labels V E) ×
    (Fin c.1.val → StepRule labels V E) ×
    (Fin ((c.2.1 (Fin.last c.1.val)).2.1.1.val) → Fin E) × WordGates c.1.val
instance enrichedFintype (labels : List String) (K V E : ℕ) (ID : Type*) [Fintype ID] :
    Fintype (Enriched labels K V E ID) := by unfold Enriched WordGates; infer_instance

def enrichedCensus (labels : List String) (K V E : ℕ) (ID : Type*) [Fintype ID] :
    Finset (Enriched labels K V E ID) := Finset.univ

namespace Enriched
variable {labels : List String} {K V E : ℕ} {ID : Type*}
def reverse (C : Enriched labels K V E ID) (j : Fin C.1.1.val) : Bool :=
  ((C.1.2.2.2.2.1 j).2.2.2.2.1)
def src (C : Enriched labels K V E ID) := BoundedWordCells.forwardSource C.reverse
def dst (C : Enriched labels K V E ID) := BoundedWordCells.forwardTarget C.reverse
def stageCount (C : Enriched labels K V E ID) (s : Fin (C.1.1.val+1)) : Fin (E+1) :=
  (C.1.2.1 s).2.1.1
def input (C : Enriched labels K V E ID) (s : Fin (C.1.1.val+1)) : Affine (dimension K E) E :=
  projection (stageSlot (Nat.le_of_lt_succ C.1.1.isLt) s) (le_refl E)
def targetInput (_C : Enriched labels K V E ID) : Affine (dimension K E) E :=
  projection (targetSlot K) (le_refl E)
def stages (C : Enriched labels K V E ID) := C.2.1
def steps (C : Enriched labels K V E ID) := C.2.2.1

def selectedMap (C : Enriched labels K V E ID) (s : Fin (C.1.1.val+1))
    (q : Fin (SourceFingerprintCells.regionCount labels)) : Affine (dimension K E) 1 :=
  (linear (fun _ : Fin 1 => cutRows (C.stages s q) (C.stages s q).2.2.2)).comp (C.input s)

def nativeRows (C : Enriched labels K V E ID) :=
  equationCell (fun b : Fin (C.1.1.val+1) × Fin (C.1.1.val+1) ×
    Fin (SourceFingerprintCells.regionCount labels) => C.selectedMap b.1 b.2.2)
    (fun b => C.selectedMap b.2.1 b.2.2)
def nativeChambers (C : Enriched labels K V E ID) :=
  stack (fun s => patternCell (C.stageCount s) (C.stages s)) C.input

def stepGate (C : Enriched labels K V E ID) (j : Fin C.1.1.val) : Prop :=
  let g := (C.steps j).2.2.2.2.2.2.2
  g.1 = true ∧ g.2.1 = true ∧ g.2.2.1 = true ∧ g.2.2.2.1 = true ∧ g.2.2.2.2 = true

def stepBranch (C : Enriched labels K V E ID) (j : Fin C.1.1.val) :=
  pullback (C.input (C.src j)) (branchCell (C.steps j).2.2.2.2.1)
def stepSigns (C : Enriched labels K V E ID) (j : Fin C.1.1.val) :=
  let t := C.steps j
  pullback (C.input (C.src j)) (signRule (rawMap t.1) t.2.2.2.1 t.2.2.1)
def stepChamber (C : Enriched labels K V E ID) (j : Fin C.1.1.val) :=
  pullback (C.input (C.src j))
    (patternCell (C.stageCount (C.src j)) (C.steps j).2.2.2.2.2.2.1)
def stepMove (C : Enriched labels K V E ID) (j : Fin C.1.1.val) :=
  let t := C.steps j
  equationCell (fun _ : Unit =>
    (normalizedRule (rawMap t.1) t.2.2.2.1 t.2.2.1).comp (C.input (C.src j)))
    (fun _ => (linear (fun i => unitRow (t.2.2.2.2.2.1 i))).comp (C.input (C.dst j)))
def endpoint (C : Enriched labels K V E ID) :=
  equationCell (fun _ : Unit =>
    (linear (fun i : Fin (C.stageCount (Fin.last C.1.1.val)).val =>
      unitRow (liftIndex (Nat.le_of_lt_succ (C.stageCount _).isLt) i))).comp
        (C.input (Fin.last C.1.1.val)))
    (fun _ => (linear (fun i => unitRow (C.2.2.2.1 i))).comp C.targetInput)

def wordGate (C : Enriched labels K V E ID) : Prop :=
  let g := C.2.2.2.2
  (∀ s, (g.1 s).1 = true ∧ (g.1 s).2.1 = true ∧ (g.1 s).2.2 = true) ∧
  g.2.1 = true ∧ g.2.2.1 = true ∧ (∀ j, g.2.2.2.1 j = true) ∧ g.2.2.2.2 = true

/-- Decoder uses the declared local rule inputs. It stores neither a whole-cell
matrix nor a semantic law and receives no Data, Strings, charts or witnesses.
Rule-correctness is proved below for actual extracted inputs; arbitrary candidate
raw/branch tables and stored gate bits are not yet checked by RuleValid. -/
abbrev Tag (d : ℕ) := Fin 4 ⊕ (Fin d × Fin 5)
def blocks (C : Enriched labels K V E ID) : Tag C.1.1.val → BoundedWordCells.Word.Rows (dimension K E)
  | .inl 0 => BoundedWordCells.Word.pack C.nativeChambers
  | .inl 1 => BoundedWordCells.Word.pack C.nativeRows
  | .inl 2 => BoundedWordCells.Word.pack C.endpoint
  | .inl 3 => BoundedWordCells.Word.pack (gateCell (dimension K E) C.wordGate)
  | .inr (j,0) => BoundedWordCells.Word.pack (C.stepBranch j)
  | .inr (j,1) => BoundedWordCells.Word.pack (C.stepSigns j)
  | .inr (j,2) => BoundedWordCells.Word.pack (C.stepChamber j)
  | .inr (j,3) => BoundedWordCells.Word.pack (C.stepMove j)
  | .inr (j,4) => BoundedWordCells.Word.pack (gateCell (dimension K E) (C.stepGate j))

def decode (C : Enriched labels K V E ID) :=
  stack (fun b => (C.blocks b).cell) (fun _ => Affine.identity (dimension K E))

theorem decode_iff (C : Enriched labels K V E ID) (y : Fin (dimension K E) → ℝ) :
    Motzkin.RealSolution C.decode y ↔
      Motzkin.RealSolution C.nativeChambers y ∧ Motzkin.RealSolution C.nativeRows y ∧
      Motzkin.RealSolution C.endpoint y ∧ C.wordGate ∧
      ∀ j, Motzkin.RealSolution (C.stepBranch j) y ∧ Motzkin.RealSolution (C.stepSigns j) y ∧
        Motzkin.RealSolution (C.stepChamber j) y ∧ Motzkin.RealSolution (C.stepMove j) y ∧ C.stepGate j := by
  simp only [decode,stack_realSolution_iff,Affine.evalReal_identity]
  constructor
  · intro h
    exact ⟨h (.inl 0),h (.inl 1),h (.inl 2),(gateCell_iff _ _ _).mp (h (.inl 3)),
      fun j => ⟨h (.inr (j,0)),h (.inr (j,1)),h (.inr (j,2)),h (.inr (j,3)),
        (gateCell_iff _ _ _).mp (h (.inr (j,4)))⟩⟩
  · rintro ⟨hn,hv,he,hg,hs⟩ (k | ⟨j,k⟩)
    · fin_cases k
      · exact hn
      · exact hv
      · exact he
      · exact (gateCell_iff _ _ _).mpr hg
    · fin_cases k
      · exact (hs j).1
      · exact (hs j).2.1
      · exact (hs j).2.2.1
      · exact (hs j).2.2.2.1
      · exact (gateCell_iff _ _ _).mpr (hs j).2.2.2.2
/-- The finite CELL bank is the image of this rule decoder, with heterogeneous
row counts packed explicitly. It is not a bank of arbitrary coefficient arrays. -/
def decodedRows (C : Enriched labels K V E ID) : BoundedWordCells.Word.Rows (dimension K E) :=
  BoundedWordCells.Word.pack C.decode

def decodedBank (labels : List String) (K V E : ℕ) (ID : Type*) [Fintype ID] :
    Finset (BoundedWordCells.Word.Rows (dimension K E)) :=
  Finset.univ.image (fun C : Enriched labels K V E ID => C.decodedRows)

theorem decodedRows_mem [Fintype ID] (C : Enriched labels K V E ID) :
    C.decodedRows ∈ decodedBank labels K V E ID :=
  Finset.mem_image.mpr ⟨C,Finset.mem_univ _,rfl⟩

end Enriched

section Extraction
variable {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
variable (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
variable (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
variable (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
variable (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
variable (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)

def extractStep (j : Fin depth) : StepRule D.labels V E :=
  let g := D.graph (D.src j)
  let a := (D.step j).raw
  let hv := (hb (D.src j)).1
  let he := (hb (D.src j)).2
  ⟨rawTable a.schema he,
   ⟨(sourceKeys a.schema.rawFrame).length,Nat.lt_succ_of_le ((sourceKeys_length_le _).trans
     ((rawSize_le a.schema).trans (Nat.add_le_add_right he 3)))⟩,
   a.retained,groupIndex a.schema.rawFrame,branchTable a.schema (hs j) hv he,
   (fun i => liftIndex (hb (D.dst j)).2 ((D.step j).matching.val.2.1 i)),
   patternTable D.labels hv he (relabelPattern D.labels (hg (D.src j)).1 (p j)),
   decide (NormalizedSourceCells.NoLoops a.schema.rawFrame),
   decide (UniformSchemaEligibility.Structural a.schema),
   decide (UniformSchemaEligibility.PatternTest (p j) a.schema),
   decide (UniformSchemaEligibility.OutputCount a.schema a.retained),
   decide (TerminalIsoCells.Compatible (T := a.template) (U := BoundedWordCells.stageTemplate (D.graph (D.dst j)))
     (D.step j).matching.val)⟩

def extractGates : WordGates depth :=
  ((fun s => (decide ((D.graph s).boundaries = D.labels ∧ BoundedWordCells.NormalShape (D.graph s)),
    decide (totalVertices (BoundedWordCells.stageTemplate (D.graph s)) ≤ D.maxVertices),
    decide ((D.graph s).weighted_edges.length ≤ D.maxEdges))),
   decide (BoundedWordCells.NormalShape D.target),decide (depth ≤ D.maxDepth),
   (fun j => decide (FixedInverseWordCells.AllowedAt P (FixedInverseWordCells.observation D j))),
   decide (TerminalIsoCells.Compatible D.endpoint.val))

def extract : Enriched D.labels K V E ID :=
  ⟨wordSymbol D p hd hg hb hs ht,
   (fun s => patternTable D.labels (hb s).1 (hb s).2 (D.chosen s)),
   extractStep D p hg hb hs,
   (fun i => liftIndex (target_edge_cap D (fun s => (hb s).2)) (D.endpoint.val.2.1 i)),
   extractGates P D⟩

theorem extract_erases : (extract P D p hd hg hb hs ht).1 = wordSymbol D p hd hg hb hs ht := rfl

theorem extract_mem : extract P D p hd hg hb hs ht ∈ enrichedCensus D.labels K V E ID := Finset.mem_univ _

theorem extract_stage_input (y : Fin (dimension K E) → ℝ) (s : Fin (depth+1)) :
    «prefix» (hb s).2 (((extract P D p hd hg hb hs ht).input s).evalReal y) =
      ((baseWord D hd (fun s => (hb s).2)).coordinates s).evalReal y := by
  funext i
  change (projection (stageSlot hd s) (le_refl E)).evalReal y (liftIndex (hb s).2 i) =
    (projection (stageSlot hd s) (hb s).2).evalReal y i
  rw [SymbolicBaseCell.projection_eval,SymbolicBaseCell.projection_eval]
  rfl

theorem extract_target_input (y : Fin (dimension K E) → ℝ) :
    «prefix» (target_edge_cap D (fun s => (hb s).2))
      ((extract P D p hd hg hb hs ht).targetInput.evalReal y) =
      (baseWord D hd (fun s => (hb s).2)).targetCoordinates.evalReal y := by
  funext i
  change (projection (targetSlot K) (le_refl E)).evalReal y
      (liftIndex (target_edge_cap D (fun s => (hb s).2)) i) =
    (projection (targetSlot K) (target_edge_cap D (fun s => (hb s).2))).evalReal y i
  rw [SymbolicBaseCell.projection_eval,SymbolicBaseCell.projection_eval]
  rfl

theorem extract_wordGate : (extract P D p hd hg hb hs ht).wordGate ↔
    D.Caps ∧ FixedInverseWordCells.Structure D ∧ FixedInverseWordCells.GlobalTest P D := by
  change ((∀ s : Fin (depth+1),
      decide ((D.graph s).boundaries = D.labels ∧ BoundedWordCells.NormalShape (D.graph s)) = true ∧
      decide (totalVertices (BoundedWordCells.stageTemplate (D.graph s)) ≤ D.maxVertices) = true ∧
      decide ((D.graph s).weighted_edges.length ≤ D.maxEdges) = true) ∧
    decide (BoundedWordCells.NormalShape D.target) = true ∧ decide (depth ≤ D.maxDepth) = true ∧
    (∀ j : Fin depth, decide (FixedInverseWordCells.AllowedAt P (FixedInverseWordCells.observation D j)) = true) ∧
    decide (TerminalIsoCells.Compatible D.endpoint.val) = true) ↔ _
  dsimp only [FixedInverseWordCells.Structure,FixedInverseWordCells.GlobalTest,BoundedWordCells.Word.Caps]
  simp only [decide_eq_true_eq,D.endpoint.property,true_and,and_true]
  aesop

theorem extract_stepGate (j : Fin depth) : (extract P D p hd hg hb hs ht).stepGate j ↔
    NormalizedSourceCells.NoLoops (D.step j).raw.schema.rawFrame ∧
    UniformSchemaEligibility.Structural (D.step j).raw.schema ∧
    UniformSchemaEligibility.PatternTest (p j) (D.step j).raw.schema ∧
    UniformSchemaEligibility.OutputCount (D.step j).raw.schema (D.step j).raw.retained := by
  change (decide (NormalizedSourceCells.NoLoops (D.step j).raw.schema.rawFrame) = true ∧
    decide (UniformSchemaEligibility.Structural (D.step j).raw.schema) = true ∧
    decide (UniformSchemaEligibility.PatternTest (p j) (D.step j).raw.schema) = true ∧
    decide (UniformSchemaEligibility.OutputCount (D.step j).raw.schema (D.step j).raw.retained) = true ∧
    decide (TerminalIsoCells.Compatible (D.step j).matching.val) = true) ↔ _
  simp only [decide_eq_true_eq,(D.step j).matching.property,and_true]

theorem extract_stage_chamber (y : Fin (dimension K E) → ℝ) (s : Fin (depth+1)) :
    Motzkin.RealSolution
      (patternCell ((extract P D p hd hg hb hs ht).stageCount s)
        ((extract P D p hd hg hb hs ht).stages s))
      (((extract P D p hd hg hb hs ht).input s).evalReal y) ↔
    Motzkin.RealSolution (ActiveCutCells.cell (graph (D.graph s)) (boundary (D.graph s))
      (D.regions s) (D.chosen s))
      (((baseWord D hd (fun s => (hb s).2)).coordinates s).evalReal y) := by
  erw [patternCell_return D.labels (hb s).1 (hb s).2 (D.chosen s),
    extract_stage_input P D p hd hg hb hs ht]
  rfl

theorem extract_selected_cost (y : Fin (dimension K E) → ℝ) (s : Fin (depth+1))
    (q : Fin (SourceFingerprintCells.regionCount D.labels)) :
    ((extract P D p hd hg hb hs ht).selectedMap s q).evalReal y 0 =
      FiniteCuts.cost (CutGraph.incidence (graph (D.graph s)) (boundary (D.graph s))
        (D.regions s q) (D.chosen s q))
        (((baseWord D hd (fun s => (hb s).2)).coordinates s).evalReal y) := by
  dsimp only [Enriched.selectedMap]
  rw [Affine.evalReal_comp,linear_eval]
  erw [cut_cost_return (hb s).1 (hb s).2 _ (D.chosen s q),
    extract_stage_input P D p hd hg hb hs ht]
  rfl

/-- Native rows are generated from selected full-cut costs; the full chamber
block, not a cached source Boolean, earns their original native meaning. -/
theorem extract_native (y : Fin (dimension K E) → ℝ) :
    (Motzkin.RealSolution (extract P D p hd hg hb hs ht).nativeChambers y ∧
      Motzkin.RealSolution (extract P D p hd hg hb hs ht).nativeRows y) ↔
    Motzkin.RealSolution (baseWord D hd (fun s => (hb s).2)).nativeCell y := by
  erw [NativeFingerprintCells.cell_iff_selected]
  rw [Enriched.nativeChambers,stack_realSolution_iff]
  apply and_congr
  · exact forall_congr' (extract_stage_chamber P D p hd hg hb hs ht y)
  · rw [NativeFingerprintCells.rows_iff,Enriched.nativeRows,equationCell_realSolution_iff]
    constructor
    · intro h b
      have hh := congrFun (h b) 0
      rw [extract_selected_cost P D p hd hg hb hs ht,extract_selected_cost P D p hd hg hb hs ht] at hh
      exact hh
    · intro h b
      funext q
      have hq : q = 0 := Fin.ext (by omega)
      subst q
      rw [extract_selected_cost P D p hd hg hb hs ht,extract_selected_cost P D p hd hg hb hs ht]
      exact h b

theorem extract_branch (y : Fin (dimension K E) → ℝ) (j : Fin depth) :
    Motzkin.RealSolution ((extract P D p hd hg hb hs ht).stepBranch j) y ↔
      Motzkin.RealSolution (D.step j).raw.schema.branch
        (((baseWord D hd (fun s => (hb s).2)).coordinates (D.src j)).evalReal y) := by
  erw [Enriched.stepBranch,pullback_realSolution_iff,
    branchCell_return (D.step j).raw.schema (hs j) (hb (D.src j)).1 (hb (D.src j)).2,
    extract_stage_input P D p hd hg hb hs ht]
  rfl

theorem extract_signs (y : Fin (dimension K E) → ℝ) (j : Fin depth) :
    Motzkin.RealSolution ((extract P D p hd hg hb hs ht).stepSigns j) y ↔
      Motzkin.RealSolution (NormalizedSourceCells.signCell (D.step j).raw.schema.rawMap
        (D.step j).raw.schema.rawFrame (D.step j).raw.retained)
        (((baseWord D hd (fun s => (hb s).2)).coordinates (D.src j)).evalReal y) := by
  erw [Enriched.stepSigns,pullback_realSolution_iff,
    signRule_return (D.step j).raw.schema (hb (D.src j)).2 (D.step j).raw.retained,
    extract_stage_input P D p hd hg hb hs ht]
  rfl

theorem extract_local_chamber (y : Fin (dimension K E) → ℝ) (j : Fin depth) :
    Motzkin.RealSolution ((extract P D p hd hg hb hs ht).stepChamber j) y ↔
      Motzkin.RealSolution (ActiveCutCells.cell (graph (D.graph (D.src j))) (boundary (D.graph (D.src j)))
        (SourceSignatureCells.query (D.graph (D.src j)) (D.graph (D.src j)).boundaries) (p j))
        (((baseWord D hd (fun s => (hb s).2)).coordinates (D.src j)).evalReal y) := by
  have relabel_return (g : Data) (labels : List String) (hl : g.boundaries = labels)
      (q : UniformSchemaEligibility.Cuts g) (x : Fin g.weighted_edges.length → ℝ) :
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
        (SourceSignatureCells.query g labels) (relabelPattern labels hl q)) x ↔
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
        (SourceSignatureCells.query g g.boundaries) q) x := by
    subst labels
    rfl
  erw [Enriched.stepChamber,pullback_realSolution_iff,
    patternCell_return D.labels (hb (D.src j)).1 (hb (D.src j)).2,
    relabel_return,extract_stage_input P D p hd hg hb hs ht]
  rfl

theorem extract_move (y : Fin (dimension K E) → ℝ) (j : Fin depth) :
    Motzkin.RealSolution ((extract P D p hd hg hb hs ht).stepMove j) y ↔
      ∀ i, (D.step j).raw.map.evalReal
        (((baseWord D hd (fun s => (hb s).2)).coordinates (D.src j)).evalReal y) i =
        ((baseWord D hd (fun s => (hb s).2)).coordinates (D.dst j)).evalReal y
          ((D.step j).matching.val.2.1 i) := by
  rw [Enriched.stepMove,equationCell_realSolution_iff]
  rw [Affine.evalReal_comp,Affine.evalReal_comp]
  have hv (i : Fin (kept (D.step j).raw.retained).length) :
      (normalizedRule (rawMap (rawTable (D.step j).raw.schema (hb (D.src j)).2))
        (groupIndex (D.step j).raw.schema.rawFrame) (D.step j).raw.retained).evalReal
        (((extract P D p hd hg hb hs ht).input (D.src j)).evalReal y) i =
        (linear (fun i => unitRow (liftIndex (hb (D.dst j)).2 ((D.step j).matching.val.2.1 i)))).evalReal
          (((extract P D p hd hg hb hs ht).input (D.dst j)).evalReal y) i ↔
      (D.step j).raw.map.evalReal
        (((baseWord D hd (fun s => (hb s).2)).coordinates (D.src j)).evalReal y) i =
        ((baseWord D hd (fun s => (hb s).2)).coordinates (D.dst j)).evalReal y
          ((D.step j).matching.val.2.1 i) := by
    conv_lhs =>
      lhs
      rw [normalizedRule_return (D.step j).raw.schema (hb (D.src j)).2 (D.step j).raw.retained]
    conv_lhs =>
      rhs
      rw [linear_eval,unitRow_eval]
    change (D.step j).raw.map.evalReal
        («prefix» (hb (D.src j)).2 (((extract P D p hd hg hb hs ht).input (D.src j)).evalReal y)) i =
        «prefix» (hb (D.dst j)).2 (((extract P D p hd hg hb hs ht).input (D.dst j)).evalReal y)
          ((D.step j).matching.val.2.1 i) ↔ _
    rw [extract_stage_input P D p hd hg hb hs ht,extract_stage_input P D p hd hg hb hs ht]
  constructor
  · intro h i
    exact (hv i).mp (congrFun (h ()) i)
  · intro h _
    exact funext (fun i => (hv i).mpr (h i))

theorem extract_endpoint (y : Fin (dimension K E) → ℝ) :
    Motzkin.RealSolution (extract P D p hd hg hb hs ht).endpoint y ↔
      (baseWord D hd (fun s => (hb s).2)).Endpoint y := by
  rw [Enriched.endpoint,equationCell_realSolution_iff]
  rw [Affine.evalReal_comp,Affine.evalReal_comp]
  have hv (i : Occurrence (D.graph (Fin.last depth))) :
      (linear (fun i : Occurrence (D.graph (Fin.last depth)) => unitRow (liftIndex (hb (Fin.last depth)).2 i))).evalReal
        (((extract P D p hd hg hb hs ht).input (Fin.last depth)).evalReal y) i =
        (linear (fun i => unitRow (liftIndex (target_edge_cap D (fun s => (hb s).2)) (D.endpoint.val.2.1 i)))).evalReal
          ((extract P D p hd hg hb hs ht).targetInput.evalReal y) i ↔
      ((baseWord D hd (fun s => (hb s).2)).coordinates (Fin.last depth)).evalReal y i =
        (baseWord D hd (fun s => (hb s).2)).targetCoordinates.evalReal y (D.endpoint.val.2.1 i) := by
    conv_lhs =>
      lhs
      rw [linear_eval,unitRow_eval]
    conv_lhs =>
      rhs
      rw [linear_eval,unitRow_eval]
    change «prefix» (hb (Fin.last depth)).2
        (((extract P D p hd hg hb hs ht).input (Fin.last depth)).evalReal y) i =
        «prefix» (target_edge_cap D (fun s => (hb s).2))
          ((extract P D p hd hg hb hs ht).targetInput.evalReal y) (D.endpoint.val.2.1 i) ↔ _
    rw [extract_stage_input P D p hd hg hb hs ht,extract_target_input P D p hd hg hb hs ht]
  constructor
  · intro h i
    exact (hv i).mp (congrFun (h ()) i)
  · intro h _
    exact funext (fun i => (hv i).mpr (h i))

end Extraction

/-- This readout follows actual source cell constructors. It is not a field of
the finite code and is not an assumed full-cell/fibre semantic return. -/
def Rules {M depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (B : BoundedWordCells.Word M depth (Option ID))
    (p : UniformWordCells.Patterns B) (y : Fin M → ℝ) : Prop :=
  Motzkin.RealSolution B.nativeCell y ∧ B.Endpoint y ∧
  (B.Caps ∧ FixedInverseWordCells.Structure B ∧ FixedInverseWordCells.GlobalTest P B) ∧
  ∀ j,
    Motzkin.RealSolution (B.step j).raw.schema.branch ((B.coordinates (B.src j)).evalReal y) ∧
    Motzkin.RealSolution (NormalizedSourceCells.signCell (B.step j).raw.schema.rawMap
      (B.step j).raw.schema.rawFrame (B.step j).raw.retained) ((B.coordinates (B.src j)).evalReal y) ∧
    Motzkin.RealSolution (ActiveCutCells.cell (graph (B.graph (B.src j))) (boundary (B.graph (B.src j)))
      (SourceSignatureCells.query (B.graph (B.src j)) (B.graph (B.src j)).boundaries) (p j))
      ((B.coordinates (B.src j)).evalReal y) ∧
    (∀ i, (B.step j).raw.map.evalReal ((B.coordinates (B.src j)).evalReal y) i =
      (B.coordinates (B.dst j)).evalReal y ((B.step j).matching.val.2.1 i)) ∧
    (NormalizedSourceCells.NoLoops (B.step j).raw.schema.rawFrame ∧
      UniformSchemaEligibility.Structural (B.step j).raw.schema ∧
      UniformSchemaEligibility.PatternTest (p j) (B.step j).raw.schema ∧
      UniformSchemaEligibility.OutputCount (B.step j).raw.schema (B.step j).raw.retained)

theorem uniform_stack_iff {M depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (B : BoundedWordCells.Word M depth (Option ID))
    (p : UniformWordCells.Patterns B) (y : Fin M → ℝ) :
    Motzkin.RealSolution (UniformWordCells.cell P B p) y ↔
      Motzkin.RealSolution (FixedInverseWordCells.cell P B) y ∧
      ∀ j, Motzkin.RealSolution (UniformWordCells.leaf B p j) y := by
  simp only [UniformWordCells.cell,stack_realSolution_iff,Affine.evalReal_identity]
  constructor
  · intro h
    exact ⟨h (.inl ()),fun j => h (.inr j)⟩
  · rintro ⟨hb,hs⟩ (u | j)
    · exact hb
    · exact hs j

theorem leaf_rules_iff {g : Data} {M : ℕ} (s : Schema g) (p : UniformSchemaEligibility.Cuts g)
    (F : Affine M g.weighted_edges.length) (mask : Fin (sourceKeys s.rawFrame).length → Bool)
    (y : Fin M → ℝ) :
    Motzkin.RealSolution (UniformSchemaEligibility.cell s p F mask) y ↔
      Motzkin.RealSolution s.branch (F.evalReal y) ∧
      Motzkin.RealSolution (NormalizedSourceCells.signCell s.rawMap s.rawFrame mask) (F.evalReal y) ∧
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
        (SourceSignatureCells.query g g.boundaries) p) (F.evalReal y) ∧
      NormalizedSourceCells.NoLoops s.rawFrame ∧ UniformSchemaEligibility.Structural s ∧
      UniformSchemaEligibility.PatternTest p s ∧ UniformSchemaEligibility.OutputCount s mask := by
  rw [UniformSchemaEligibility.cell,appendGate_iff,stack_realSolution_iff]
  constructor
  · rintro ⟨h,hs,hp,hcount⟩
    have hn := (appendGate_iff _ _ _).mp (h 1)
    exact ⟨h 0,hn.1,h 2,hn.2,hs,hp,hcount⟩
  · rintro ⟨hb,hn,hc,hl,hs,hp,hcount⟩
    refine ⟨?_,hs,hp,hcount⟩
    intro k
    fin_cases k
    · exact hb
    · exact (appendGate_iff _ _ _).mpr ⟨hn,hl⟩
    · exact hc

theorem source_rules_iff {M depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (B : BoundedWordCells.Word M depth (Option ID))
    (p : UniformWordCells.Patterns B) (y : Fin M → ℝ) :
    Motzkin.RealSolution (UniformWordCells.cell P B p) y ↔ Rules P B p y := by
  rw [uniform_stack_iff,FixedInverseWordCells.cell_iff]
  constructor
  · rintro ⟨⟨hc,hglobal⟩,hleaf⟩
    obtain ⟨hch,hnative,hbranch,hsigns,hmoves,hend,hcaps,hstruct⟩ := hc
    refine ⟨(BoundedWordCells.Word.nativeCell_iff B y).mpr ⟨hch,hnative⟩,
      hend,⟨hcaps,hstruct,hglobal⟩,?_⟩
    intro j
    have hl := (leaf_rules_iff _ _ _ _ y).mp (hleaf j)
    exact ⟨hl.1,hl.2.1,hl.2.2.1,hmoves j,
      hl.2.2.2.1,hl.2.2.2.2.1,hl.2.2.2.2.2.1,hl.2.2.2.2.2.2⟩
  · rintro ⟨hnative,hend,⟨hcaps,hstruct,hglobal⟩,hs⟩
    have hn := (BoundedWordCells.Word.nativeCell_iff B y).mp hnative
    refine ⟨⟨⟨hn.1,hn.2,?_,?_,fun j => (hs j).2.2.2.1,hend,hcaps,hstruct⟩,hglobal⟩,?_⟩
    · intro j
      exact ((B.step j).raw.schema.branch_iff _).mp (hs j).1
    · intro j
      have hsign := (hs j).2.1
      rw [NormalizedSourceCells.signCell,pullback_realSolution_iff,positiveBranch_iff] at hsign
      refine ⟨?_,(hs j).2.2.2.2.1⟩
      intro k
      simpa only [NormalizedSourceCells.groupMap,grouped_eval,Affine.evalReal_comp] using hsign k
    · intro j
      apply (leaf_rules_iff _ _ _ _ y).mpr
      exact ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1,
        (hs j).2.2.2.2.1,(hs j).2.2.2.2.2.1,(hs j).2.2.2.2.2.2.1,(hs j).2.2.2.2.2.2.2⟩

/-- RULE-CORRECT return for the actual enriched extraction. Each component law
above was earned from its actual source constructor; no fibre-descent law or
whole-cell matrix field is assumed. This quantifies EVERY independent base y. -/
theorem decode_extract_return {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
    (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)
    (y : Fin (dimension K E) → ℝ) :
    Motzkin.RealSolution (extract P D p hd hg hb hs ht).decode y ↔
      Motzkin.RealSolution (baseCell P D p hd (fun s => (hb s).2)) y := by
  erw [Enriched.decode_iff,source_rules_iff]
  rw [← and_assoc,extract_native P D p hd hg hb hs ht y,
    extract_endpoint P D p hd hg hb hs ht y,extract_wordGate P D p hd hg hb hs ht]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' (fun j => by
    rw [extract_branch P D p hd hg hb hs ht y j,extract_signs P D p hd hg hb hs ht y j,
      extract_local_chamber P D p hd hg hb hs ht y j,extract_move P D p hd hg hb hs ht y j,
      extract_stepGate P D p hd hg hb hs ht j]
    rfl)

/-- SAME arbitrary original global x, with the explicit ACTUAL affine packing
from P4416. It is the BASE family that is finite, not all affine pullbacks. -/
theorem decode_extract_pullback {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
    (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target) (x : Fin N → ℝ) :
    Motzkin.RealSolution (pullback (packCoordinates D K E) (extract P D p hd hg hb hs ht).decode) x ↔
      Motzkin.RealSolution (UniformWordCells.cell P D p) x := by
  rw [pullback_realSolution_iff,decode_extract_return]
  exact baseCell_return P D p hd (fun s => (hb s).2) x

/-- EVERY concrete original IsTrace gains a finite enriched symbol, preserving
its frozen symbol literally. Full base and same-original-x returns are derived,
not supplied as fields of that finite symbol. -/
theorem every_IsTrace_decoded {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (c : Syntax D.labels K V E ID) (hc : IsTrace D p c) :
    ∃ C ∈ enrichedCensus D.labels K V E ID,
      C.1 = c ∧ C.decodedRows ∈ Enriched.decodedBank D.labels K V E ID ∧
      ∃ (hd : depth ≤ K) (he : ∀ s, (D.graph s).weighted_edges.length ≤ E),
        (∀ y : Fin (dimension K E) → ℝ,
          Motzkin.RealSolution C.decode y ↔ Motzkin.RealSolution (baseCell P D p hd he) y) ∧
        ∀ x : Fin N → ℝ,
          Motzkin.RealSolution (pullback (packCoordinates D K E) C.decode) x ↔
            Motzkin.RealSolution (UniformWordCells.cell P D p) x := by
  obtain ⟨hd,hg,hb,hs,ht,hcode⟩ := hc
  refine ⟨extract P D p hd hg hb hs ht,extract_mem P D p hd hg hb hs ht,
    hcode.symm,Enriched.decodedRows_mem _,hd,(fun s => (hb s).2),?_,?_⟩
  · exact decode_extract_return P D p hd hg hb hs ht
  · exact decode_extract_pullback P D p hd hg hb hs ht

/-- Original-source membership/feasibility return on the actual capacity point.
The existing Word presentation remains explicit; no raw-path realization law
is manufactured from a finite code or assumed in a record. -/
theorem actual_source_decoded {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htcoord : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D p) (SourceFingerprintCells.realPoint q)) :
    ∃ C ∈ enrichedCensus D.labels D.maxDepth D.maxVertices D.maxEdges ID,
      C.decodedRows ∈ Enriched.decodedBank D.labels D.maxDepth D.maxVertices D.maxEdges ID ∧
      Motzkin.RealSolution C.decode
        ((packCoordinates D D.maxDepth D.maxEdges).evalReal (SourceFingerprintCells.realPoint q)) ∧
      ∀ x : Fin N → ℝ,
        Motzkin.RealSolution (pullback (packCoordinates D D.maxDepth D.maxEdges) C.decode) x ↔
          Motzkin.RealSolution (UniformWordCells.cell P D p) x := by
  obtain ⟨c,_,htrace,_,_,_,_,_⟩ := actual_source_word_trace P D p q hcoord htcoord hne hc
  obtain ⟨C,hC,_,hbank,hd,he,hbase,hpull⟩ := every_IsTrace_decoded P D p c htrace
  refine ⟨C,hC,hbank,?_,hpull⟩
  have hh := (hpull (SourceFingerprintCells.realPoint q)).mpr hc
  exact (pullback_realSolution_iff _ _ _).mp hh

/-! EXACT REMAINING BOUNDARIES. The finite enriched code-only BASE-cell return
is proved for every existing ACTUAL IsTrace. Raw/branch coefficient tables are
not constrained by the frozen six-family shape code for arbitrary candidates,
and stored gate bits are not recomputed by an independent code-local checker.
Before arbitrary candidate feasibility can imply a legal path, earn RuleValid
and its code-soundness return; the candidate bank can contain unrealized codes.
Original T7.COVERAGE also requires admitted-primitive-path -> existing bounded
Word/full-cut/coordinate presentation. No full COVERAGE, decision, normalizer
runtime or campaign completion is claimed. No manuscript work is included. -/
end SixBirdsQGGR.Moves.RuleBaseDecoder
