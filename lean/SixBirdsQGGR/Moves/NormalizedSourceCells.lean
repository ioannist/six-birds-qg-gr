import SixBirdsQGGR.Moves.TemplateSizeCaps

/-!
P4238 SOURCE ONLY. Arbitrary finite raw occurrence Frame and rational affine
map, on the SAME arbitrary real global vector. Full source unordered-pair key
enumeration, raw-loop gate, positive/nonpositive group branches and explicit
output index/capacity dictionary. No output law or feasibility iff is a field.

P4222 source-normalizer rows/metadata and support/count returns are reused.
Actual Data has rational weights; the arbitrary-real readout below is separate,
and rational source returns follow by exact casts at the original source point.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.NormalizedSourceCells
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves.ConcreteAffineMoves
open SixBirdsQGGR.Moves.TemplateSizeCaps
open SixBirdsQGGR.Moves SourceGraphDecoding

def NoLoops {r : ℕ} (f : ConcreteAffineMoves.Frame r) : Prop := ∀ i, f.left i ≠ f.right i

theorem raw_loop_test_iff {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ) :
    (f.rows w).any (fun row => row.left == row.right) = false ↔ NoLoops f := by
  rw [Bool.eq_false_iff]
  constructor
  · intro h i hi
    apply h
    apply List.any_eq_true.mpr
    exact ⟨⟨f.left i,f.right i,w i⟩,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [hi]⟩
  · intro h ha
    obtain ⟨row,hr,he⟩ := List.any_eq_true.mp ha
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hr
    have hl : f.left i = f.right i := by simpa only [← hi,beq_iff_eq] using he
    exact h i hl

theorem key_complete {r : ℕ} (f : ConcreteAffineMoves.Frame r) (p : String × String) :
    p ∈ sourceKeys f ↔ ∃ i, f.key i = p := by
  dsimp only [sourceKeys]
  simp only [List.mem_mergeSort,List.mem_dedup,List.mem_ofFn]

theorem keys_nodup {r : ℕ} (f : ConcreteAffineMoves.Frame r) : (sourceKeys f).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact List.nodup_dedup _

def groupMap {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r) :=
  grouped A f (sourceKeys f).get
def outputMap {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) :=
  normalizedMap A f (sourceKeys f).get retained
def outputFrame {r : ℕ} (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) : ConcreteAffineMoves.Frame (kept retained).length where
  left := fun i => ((sourceKeys f).get ((kept retained).get i)).1
  right := fun i => ((sourceKeys f).get ((kept retained).get i)).2

def signCell {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) :=
  pullback (groupMap A f) (positiveBranch retained)

def cell {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) :=
  appendGate (signCell A f retained) (NoLoops f)

theorem cell_iff {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell A f retained) x ↔
      (∀ j, if retained j then
        0 < ∑ i, if f.key i = (sourceKeys f).get j then A.evalReal x i else 0
      else (∑ i, if f.key i = (sourceKeys f).get j then A.evalReal x i else 0) ≤ 0) ∧ NoLoops f := by
  rw [cell,appendGate_iff,signCell,groupMap,grouped_sign_cell_iff]

theorem signCell_iff_pattern {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ) :
    Motzkin.RealSolution (signCell A f retained) x ↔
      retained = fun j => decide (0 < (groupMap A f).evalReal x j) := by
  rw [signCell,pullback_realSolution_iff,positiveBranch_iff]
  constructor
  · intro h
    funext j
    have hj := h j
    cases he : retained j
    · have hn : ¬ 0 < (groupMap A f).evalReal x j := not_lt_of_ge (by simpa only [he,if_false] using hj)
      simp only [he,decide_eq_false hn]
    · have hp : 0 < (groupMap A f).evalReal x j := by simpa only [he,if_true] using hj
      simp only [he,decide_eq_true hp]
  · intro he
    rw [he]
    intro j
    by_cases hp : 0 < (groupMap A f).evalReal x j
    · simpa only [decide_eq_true hp,if_true] using hp
    · simpa only [decide_eq_false hp,if_false] using le_of_not_gt hp

theorem real_branch_coverage {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (x : Fin N → ℝ) : (∃ retained, Motzkin.RealSolution (cell A f retained) x) ↔ NoLoops f := by
  constructor
  · rintro ⟨retained,h⟩
    exact ((appendGate_iff _ _ x).mp h).2
  · intro hn
    let retained := fun j => decide (0 < (groupMap A f).evalReal x j)
    refine ⟨retained,(appendGate_iff _ _ x).mpr ⟨?_,hn⟩⟩
    exact (signCell_iff_pattern A f retained x).mpr rfl

theorem unique_real_branch {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained other : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution (signCell A f retained) x)
    (ho : Motzkin.RealSolution (signCell A f other) x) : retained = other :=
  ((signCell_iff_pattern A f retained x).mp h).trans ((signCell_iff_pattern A f other x).mp ho).symm

theorem output_capacity {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ) (i : Fin (kept retained).length) :
    (outputMap A f retained).evalReal x i =
      ∑ e, if f.key e = (sourceKeys f).get ((kept retained).get i) then A.evalReal x e else 0 :=
  normalizedMap_eval A f (sourceKeys f).get retained x i

theorem output_positive {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution (cell A f retained) x) (i : Fin (kept retained).length) :
    0 < (outputMap A f retained).evalReal x i := by
  exact retained_capacity_positive A f (sourceKeys f).get retained x
    ((appendGate_iff _ _ x).mp h).1 i

/-- Real-valued readout of the source algorithm's EXACT key order. This is not
SourceGraphDecoding.Data and makes no source-runtime claim for irrational x. -/
def realNormalize {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r) (x : Fin N → ℝ) :=
  (List.finRange (sourceKeys f).length).filterMap (fun j =>
    if 0 < (groupMap A f).evalReal x j then
      some ((sourceKeys f).get j,(groupMap A f).evalReal x j) else none)
def realOutputRows {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ) :=
  (kept retained).map (fun j => ((sourceKeys f).get j,(groupMap A f).evalReal x j))

theorem bool_filterMap {α β : Type*} (xs : List α) (p : α → Bool) (v : α → β) :
    xs.filterMap (fun j => if p j then some (v j) else none) = (xs.filter p).map v := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases hp : p a <;> simp only [List.filterMap_cons,List.filter_cons,hp,
      Bool.false_eq_true,if_false,if_true,List.map_cons,ih]

theorem real_normalize_return {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution (signCell A f retained) x) :
    realNormalize A f x = realOutputRows A f retained x := by
  have hp := (signCell_iff_pattern A f retained x).mp h
  unfold realNormalize realOutputRows kept
  rw [hp]
  simpa only [decide_eq_true_eq] using bool_filterMap
    (List.finRange (sourceKeys f).length) (fun j => decide (0 < (groupMap A f).evalReal x j))
    (fun j => ((sourceKeys f).get j,(groupMap A f).evalReal x j))

theorem real_output_get {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ) :
    realOutputRows A f retained x = List.ofFn (fun i : Fin (kept retained).length =>
      (((outputFrame f retained).left i,(outputFrame f retained).right i),
        (outputMap A f retained).evalReal x i)) := by
  unfold realOutputRows
  calc
    _ = (List.ofFn (kept retained).get).map
        (fun j => ((sourceKeys f).get j,(groupMap A f).evalReal x j)) := by
      rw [List.ofFn_get]
    _ = List.ofFn (fun i : Fin (kept retained).length =>
        (((sourceKeys f).get ((kept retained).get i)),
          (groupMap A f).evalReal x ((kept retained).get i))) := by
      rw [List.map_ofFn]
      rfl
    _ = _ := ?_
  apply congrArg List.ofFn
  funext i
  rw [output_capacity]
  simp only [outputFrame,groupMap,grouped_eval]

def realPoint {N : ℕ} (q : Fin N → ℚ) : Fin N → ℝ := fun l => (q l : ℝ)
def rawWeights {N r : ℕ} (A : Affine N r) (q : Fin N → ℚ) := rationalEval A q

theorem group_point_cast {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (q : Fin N → ℚ) (j : Fin (sourceKeys f).length) :
    (groupMap A f).evalReal (realPoint q) j =
      (sourceGroupSum f (rawWeights A q) ((sourceKeys f).get j) : ℝ) := by
  simp only [groupMap,grouped_eval,rawWeights,sourceGroupSum,
    Rat.cast_sum,apply_ite,Rat.cast_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : f.key i = (sourceKeys f).get j
  · simp only [he,if_true]
    exact (rationalEval_cast A q i).symm
  · simp only [he,if_false]

theorem rational_pattern_iff {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ) :
    Motzkin.RealSolution (signCell A f retained) (realPoint q) ↔
      retained = sourceRetained f (rawWeights A q) := by
  rw [signCell_iff_pattern]
  simp only [group_point_cast,Rat.cast_pos]
  rfl

theorem source_cell_iff {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ) :
    Motzkin.RealSolution (cell A f retained) (realPoint q) ↔
      retained = sourceRetained f (rawWeights A q) ∧ NoLoops f := by
  rw [cell,appendGate_iff,rational_pattern_iff]

theorem output_point_cast {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ) (i : Fin (kept retained).length) :
    (outputMap A f retained).evalReal (realPoint q) i =
      (sourceGroupSum f (rawWeights A q) ((sourceKeys f).get ((kept retained).get i)) : ℝ) := by
  simp only [output_capacity,rawWeights,sourceGroupSum,
    Rat.cast_sum,apply_ite,Rat.cast_zero]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : f.key e = (sourceKeys f).get ((kept retained).get i)
  · simp only [he,if_true]
    exact (rationalEval_cast A q e).symm
  · simp only [he,if_false]

theorem rational_output_weights {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (q : Fin N → ℚ) : rationalEval (outputMap A f (sourceRetained f (rawWeights A q))) q =
      sourceNormWeights f (rawWeights A q) := by
  funext i
  apply Rat.cast_injective (α := ℝ)
  exact (rationalEval_cast _ q i).trans
    (output_point_cast A f (sourceRetained f (rawWeights A q)) q i)

def outputData {N r : ℕ} (g : Data) (suffix : String) (mapping : List (String × String))
    (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ) : Data :=
  ⟨g.name ++ suffix,g.family,g.boundaries,sourceOutputMapping g mapping,
    (outputFrame f retained).rows (rationalEval (outputMap A f retained) q)⟩

/-- Full ordinary source row/order return, derived from P4222 rather than
re-proving its list normalizer, terminal fallback, or count theorems. -/
theorem normalized_rows_return {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ)
    (hs : Motzkin.RealSolution (signCell A f retained) (realPoint q)) :
    GraphAcceptance.normalizeRows (f.rows (rawWeights A q)) =
      (outputFrame f retained).rows (rationalEval (outputMap A f retained) q) := by
  have he := (rational_pattern_iff A f retained q).mp hs
  subst retained
  rw [rational_output_weights]
  symm
  exact source_normalized_rows f (rawWeights A q) []
    (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i)

/-- Actual constructor success has exactly the raw loop guard, independent of
weights. Zero-weight loops reject before positive-group filtering. -/
theorem makeGraph_exists_iff {N r : ℕ} (g : Data) (suffix : String)
    (mapping : List (String × String)) (A : Affine N r) (f : ConcreteAffineMoves.Frame r) (q : Fin N → ℚ) :
    (∃ h, GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping = some h) ↔ NoLoops f := by
  dsimp only [GraphAcceptance.makeGraph?]
  cases hl : (f.rows (rawWeights A q)).any (fun row => row.left == row.right)
  · simp only [Bool.false_eq_true,if_false,Option.some.injEq,exists_eq',true_iff]
    exact (raw_loop_test_iff f (rawWeights A q)).mp hl
  · simp only [if_true,reduceCtorEq,exists_false,false_iff]
    intro hn
    have hf := (raw_loop_test_iff f (rawWeights A q)).mpr hn
    rw [hl] at hf
    cases hf

theorem makeGraph_return {N r : ℕ} (g : Data) (suffix : String) (mapping : List (String × String))
    (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ)
    (hc : Motzkin.RealSolution (cell A f retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping =
      some (outputData g suffix mapping A f retained q) := by
  obtain ⟨hs,hn⟩ := (appendGate_iff _ _ _).mp hc
  have hloop := (raw_loop_test_iff f (rawWeights A q)).mpr hn
  change (if (f.rows (rawWeights A q)).any (fun row => row.left == row.right) then none else some
    (⟨g.name ++ suffix,g.family,g.boundaries,sourceOutputMapping g mapping,
      GraphAcceptance.normalizeRows (f.rows (rawWeights A q))⟩ : Data)) = _
  rw [hloop]
  simp only [Bool.false_eq_true,if_false]
  rw [normalized_rows_return A f retained q hs]
  rfl

theorem actual_output_eq {N r : ℕ} (g h : Data) (suffix : String) (mapping : List (String × String))
    (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ)
    (hc : Motzkin.RealSolution (cell A f retained) (realPoint q))
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping = some h) :
    h = outputData g suffix mapping A f retained q := by
  exact Option.some.inj (hb.symm.trans (makeGraph_return g suffix mapping A f retained q hc))

theorem actual_output_length {N r : ℕ} (g h : Data) (suffix : String) (mapping : List (String × String))
    (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ)
    (hc : Motzkin.RealSolution (cell A f retained) (realPoint q))
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping = some h) :
    h.weighted_edges.length = (kept retained).length := by
  rw [actual_output_eq g h suffix mapping A f retained q hc hb]
  simp only [outputData,ConcreteAffineMoves.Frame.rows,List.length_ofFn]

def outputIndex {N r : ℕ} (g h : Data) (suffix : String) (mapping : List (String × String))
    (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ)
    (hc : Motzkin.RealSolution (cell A f retained) (realPoint q))
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping = some h) :
    Fin (kept retained).length ≃ Occurrence h :=
  finCongr (actual_output_length g h suffix mapping A f retained q hc hb).symm

/-- Actual occurrence ORDER, endpoints and weight coordinates, with no quotient
by equal values. The index bijection is the literal Fin length cast. -/
theorem actual_output_get {N r : ℕ} (g h : Data) (suffix : String) (mapping : List (String × String))
    (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ)
    (hc : Motzkin.RealSolution (cell A f retained) (realPoint q))
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping = some h)
    (i : Fin (kept retained).length) :
    h.weighted_edges.get (outputIndex g h suffix mapping A f retained q hc hb i) =
      ⟨(outputFrame f retained).left i,(outputFrame f retained).right i,
        rationalEval (outputMap A f retained) q i⟩ := by
  have he := actual_output_eq g h suffix mapping A f retained q hc hb
  subst h
  simp only [outputIndex,outputData,ConcreteAffineMoves.Frame.rows,List.get_ofFn,
    finCongr_apply,Fin.cast_cast]
  rfl

theorem actual_capacity_return {N r : ℕ} (g h : Data) (suffix : String) (mapping : List (String × String))
    (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ)
    (hc : Motzkin.RealSolution (cell A f retained) (realPoint q))
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping = some h)
    (i : Fin (kept retained).length) :
    capacity h (outputIndex g h suffix mapping A f retained q hc hb i) =
      (outputMap A f retained).evalReal (realPoint q) i := by
  change (((h.weighted_edges.get _).weight : ℚ) : ℝ) = _
  rw [actual_output_get g h suffix mapping A f retained q hc hb i]
  exact rationalEval_cast _ _ _

theorem rationalEval_comp {N n r : ℕ} (B : Affine n r) (A : Affine N n) (q : Fin N → ℚ) :
    rationalEval (B.comp A) q = rationalEval B (rationalEval A q) := by
  funext i
  apply Rat.cast_injective (α := ℝ)
  have ha : (fun j => (rationalEval A q j : ℝ)) = A.evalReal (realPoint q) := by
    funext j
    exact rationalEval_cast A q j
  calc
    (rationalEval (B.comp A) q i : ℝ) = (B.comp A).evalReal (realPoint q) i :=
      rationalEval_cast _ q i
    _ = B.evalReal (A.evalReal (realPoint q)) i := congrFun (Affine.evalReal_comp B A _) i
    _ = B.evalReal (fun j => (rationalEval A q j : ℝ)) i := by rw [ha]
    _ = (rationalEval B (rationalEval A q) i : ℝ) := (rationalEval_cast _ _ i).symm

/-- Lift any proved raw row dictionary through its actual affine input-stage
coordinates, before applying the common normalization theorem. -/
theorem raw_dictionary_comp {N n r : ℕ} (B : Affine n r) (A : Affine N n) (f : ConcreteAffineMoves.Frame r)
    (q : Fin N → ℚ) (w : Fin n → ℚ) (raw : List Row)
    (hinput : rationalEval A q = w) (hraw : f.rows (rationalEval B w) = raw) :
    f.rows (rawWeights (B.comp A) q) = raw := by
  rw [rawWeights,rationalEval_comp,hinput]
  exact hraw

/-- The hypothesis here describes ONLY the unnormalized occurrence list. The
normalization, terminal-map fallback and sorted output are conclusions. -/
theorem normalize_raw_dictionary {N r : ℕ} (g : Data) (suffix : String)
    (mapping : List (String × String)) (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (q : Fin N → ℚ) (raw : List Row)
    (hraw : f.rows (rawWeights A q) = raw)
    (hc : Motzkin.RealSolution (cell A f retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g suffix raw mapping =
      some (outputData g suffix mapping A f retained q) := by
  rw [← hraw]
  exact makeGraph_return g suffix mapping A f retained q hc

/-- Completeness for each ACTUAL successful constructor call at its original
rational point: its computed sign branch is earned, then its exact output. -/
theorem every_actual_call {N r : ℕ} (g h : Data) (suffix : String)
    (mapping : List (String × String)) (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (q : Fin N → ℚ)
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows (rawWeights A q)) mapping = some h) :
    let retained := sourceRetained f (rawWeights A q)
    Motzkin.RealSolution (cell A f retained) (realPoint q) ∧
      h = outputData g suffix mapping A f retained q := by
  dsimp only
  have hn := (makeGraph_exists_iff g suffix mapping A f q).mp ⟨h,hb⟩
  have hc := (source_cell_iff A f (sourceRetained f (rawWeights A q)) q).mpr ⟨rfl,hn⟩
  exact ⟨hc,actual_output_eq g h suffix mapping A f _ q hc hb⟩

/-- A zero-weight loop is rejected as well: the loop gate uses endpoints only. -/
theorem loop_no_cell {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (i : Fin r) (hi : f.left i = f.right i) (x : Fin N → ℝ)
    (retained : Fin (sourceKeys f).length → Bool) :
    ¬ Motzkin.RealSolution (cell A f retained) x := by
  intro hc
  exact ((appendGate_iff _ _ x).mp hc).2 i hi

/-- Exact tie control at group zero: ties choose discard; they never yield a
second branch with the occurrence retained. Negative sums behave the same way. -/
theorem nonpositive_group_discarded {N r : ℕ} (A : Affine N r) (f : ConcreteAffineMoves.Frame r)
    (retained : Fin (sourceKeys f).length → Bool) (x : Fin N → ℝ)
    (hs : Motzkin.RealSolution (signCell A f retained) x)
    (j : Fin (sourceKeys f).length) (hj : (groupMap A f).evalReal x j ≤ 0) :
    retained j = false := by
  rw [(signCell_iff_pattern A f retained x).mp hs]
  exact decide_eq_false (not_lt_of_ge hj)

/-- Raw dimension zero is permitted, independently of the GLOBAL dimension.
All key/retention/output families then have zero positions. -/
theorem empty_keys (f : ConcreteAffineMoves.Frame 0) : sourceKeys f = [] := by
  dsimp only [sourceKeys]
  simp

theorem empty_output_length {N : ℕ} (A : Affine N 0) (f : ConcreteAffineMoves.Frame 0)
    (retained : Fin (sourceKeys f).length → Bool) : (kept retained).length = 0 := by
  have hz : (sourceKeys f).length = 0 := by rw [empty_keys]; rfl
  have hf : List.finRange (sourceKeys f).length = [] := by rw [hz]; rfl
  simp only [kept,hf,List.filter_nil,List.length_nil]

theorem empty_raw_coverage {N : ℕ} (A : Affine N 0) (f : ConcreteAffineMoves.Frame 0)
    (x : Fin N → ℝ) : ∃ retained, Motzkin.RealSolution (cell A f retained) x := by
  apply (real_branch_coverage A f x).mpr
  intro i
  exact Fin.elim0 i

end SixBirdsQGGR.Moves.NormalizedSourceCells
