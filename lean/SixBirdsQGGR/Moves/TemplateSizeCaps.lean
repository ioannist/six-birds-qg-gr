import SixBirdsQGGR.Moves.TerminalIsoCells

/-!
P4222 SOURCE ONLY. Original T7 bounds are maximum WORD DEPTH, TOTAL normalized
support vertices and normalized edges at EVERY presentation, plus a separately
declared finite inverse-template repertoire. Python saturation state_cap and
wall_seconds are resource budgets, not any of these graph-size caps.

This owner gives exact finite/constant-row cap semantics, complete word-stage
retention, explicit positive-group retention and rational normalizer return.
No cap restricts any affine theorem domain. No bounded template census follows.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.TemplateSizeCaps
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves.ConcreteAffineMoves
open SixBirdsQGGR.Moves.TerminalIsoCells
open SixBirdsQGGR.Moves SourceGraphDecoding

def totalVertices {n t : ℕ} (T : Template n t) : ℕ := T.nodes.card
def edgeCount {n t : ℕ} (_T : Template n t) : ℕ := n
/-- Diagnostic readout; the original N_max is TOTAL vertices, not this number. -/
def interiorVertices {n t : ℕ} (T : Template n t) : ℕ :=
  (T.nodes \ T.terminalNodes).card

def Within {n t : ℕ} (T : Template n t) (Nmax Emax : ℕ) : Prop :=
  totalVertices T ≤ Nmax ∧ edgeCount T ≤ Emax
def withinB {n t : ℕ} (T : Template n t) (Nmax Emax : ℕ) : Bool := decide (Within T Nmax Emax)

theorem withinB_iff {n t : ℕ} (T : Template n t) (Nmax Emax : ℕ) :
    withinB T Nmax Emax = true ↔ totalVertices T ≤ Nmax ∧ n ≤ Emax := by
  simp only [withinB,decide_eq_true_eq,Within,edgeCount]

/-- A failed finite combinatorial test becomes the impossible constant weak
row 0 <= -1. A successful test becomes 0 <= 0. No real coordinate is inspected. -/
def gateCell (N : ℕ) (P : Prop) [Decidable P] : Motzkin.Cell N 1 0 0 where
  weakCoeffs := fun _ _ => 0
  weakBounds := fun _ => if P then 0 else -1
  strictCoeffs := fun j => Fin.elim0 j
  strictBounds := fun j => Fin.elim0 j
  eqCoeffs := fun j => Fin.elim0 j
  eqBounds := fun j => Fin.elim0 j

theorem gateCell_iff (N : ℕ) (P : Prop) [Decidable P] (x : Fin N → ℝ) :
    Motzkin.RealSolution (gateCell N P) x ↔ P := by
  dsimp only [Motzkin.RealSolution]
  by_cases h : P <;> simp [gateCell,Motzkin.rowValue,h,Fin.forall_fin_succ]

def capCell {n t : ℕ} (T : Template n t) (Nmax Emax : ℕ) := gateCell n (Within T Nmax Emax)

theorem capCell_iff {n t : ℕ} (T : Template n t) (Nmax Emax : ℕ) (x : Fin n → ℝ) :
    Motzkin.RealSolution (capCell T Nmax Emax) x ↔ totalVertices T ≤ Nmax ∧ n ≤ Emax := by
  exact gateCell_iff n (Within T Nmax Emax) x

/-- Add one finite structural gate while retaining every original row. -/
def appendGate {N m k e : ℕ} (C : Motzkin.Cell N m k e) (P : Prop) [Decidable P] :
    Motzkin.Cell N (m+1) k e where
  weakCoeffs := fun j => (finSumFinEquiv.symm j).elim C.weakCoeffs (gateCell N P).weakCoeffs
  weakBounds := fun j => (finSumFinEquiv.symm j).elim C.weakBounds (gateCell N P).weakBounds
  strictCoeffs := C.strictCoeffs
  strictBounds := C.strictBounds
  eqCoeffs := C.eqCoeffs
  eqBounds := C.eqBounds

theorem appendGate_iff {N m k e : ℕ} (C : Motzkin.Cell N m k e)
    (P : Prop) [Decidable P] (x : Fin N → ℝ) :
    Motzkin.RealSolution (appendGate C P) x ↔ Motzkin.RealSolution C x ∧ P := by
  constructor
  · rintro ⟨hw,hs,he⟩
    have hg : Motzkin.RealSolution (gateCell N P) x := by
      refine ⟨?_,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
      intro j
      have h := hw (finSumFinEquiv (Sum.inr j))
      simpa only [appendGate,Equiv.symm_apply_apply,Sum.elim_inr] using h
    refine ⟨⟨?_,hs,he⟩,(gateCell_iff N P x).mp hg⟩
    intro j
    have h := hw (finSumFinEquiv (Sum.inl j))
    simpa only [appendGate,Equiv.symm_apply_apply,Sum.elim_inl] using h
  · rintro ⟨⟨hw,hs,he⟩,hP⟩
    have hg := (gateCell_iff N P x).mpr hP
    refine ⟨?_,hs,he⟩
    intro j
    rcases hj : finSumFinEquiv.symm j with a | b
    · simpa only [appendGate,hj,Sum.elim_inl] using hw a
    · simpa only [appendGate,hj,Sum.elim_inr] using hg.1 b

section WordCaps
variable {S Q : Type*} [Fintype S] [Fintype Q] {N : ℕ}
variable {n t m k e : S → ℕ}

/-- One actual cap row for every stage, including empty and terminal stages. -/
def wordCapCell (T : ∀ s, Template (n s) (t s)) (Nmax Emax : ℕ)
    (F : ∀ s, Affine N (n s)) := stack (fun s => capCell (T s) Nmax Emax) F

theorem wordCapCell_iff (T : ∀ s, Template (n s) (t s)) (Nmax Emax : ℕ)
    (F : ∀ s, Affine N (n s)) (x : Fin N → ℝ) :
    Motzkin.RealSolution (wordCapCell T Nmax Emax F) x ↔
      ∀ s, totalVertices (T s) ≤ Nmax ∧ n s ≤ Emax := by
  simp only [wordCapCell,stack_realSolution_iff,capCell_iff]

theorem wordCapCell_rejects_stage (T : ∀ s, Template (n s) (t s)) (Nmax Emax : ℕ)
    (F : ∀ s, Affine N (n s)) (x : Fin N → ℝ) (s : S)
    (hbad : ¬ Within (T s) Nmax Emax) :
    ¬ Motzkin.RealSolution (wordCapCell T Nmax Emax F) x := by
  intro h
  exact hbad (((wordCapCell_iff T Nmax Emax F x).mp h) s)

def cappedGlue (T : ∀ s, Template (n s) (t s)) (Nmax Emax : ℕ)
    (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) :=
  glue (fun s => appendGate (C s) (Within (T s) Nmax Emax)) F input output move

theorem cappedGlue_iff (T : ∀ s, Template (n s) (t s)) (Nmax Emax : ℕ)
    (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cappedGlue T Nmax Emax C F input output move) x ↔
      (∀ s, Motzkin.RealSolution (C s) ((F s).evalReal x) ∧
        totalVertices (T s) ≤ Nmax ∧ n s ≤ Emax) ∧
      ∀ q, (F (output q)).evalReal x = (move q).evalReal ((F (input q)).evalReal x) := by
  simp only [cappedGlue,glue_realSolution_iff,appendGate_iff,Within,edgeCount]
end WordCaps

/-- Actual depth cap is a separate constant test. It does not imply any graph
size cap, and the stage family retains ALL depth+1 presentations. -/
def boundedPathCell {depth : ℕ} {n t m k e : Fin (depth+1) → ℕ}
    (T : ∀ s, Template (n s) (t s)) (maxDepth Nmax Emax : ℕ)
    (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (move : ∀ j : Fin depth, Affine (n j.castSucc) (n j.succ)) :=
  appendGate (pathCell (fun s => appendGate (C s) (Within (T s) Nmax Emax)) move)
    (depth ≤ maxDepth)

theorem boundedPathCell_iff {depth : ℕ} {n t m k e : Fin (depth+1) → ℕ}
    (T : ∀ s, Template (n s) (t s)) (maxDepth Nmax Emax : ℕ)
    (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (move : ∀ j : Fin depth, Affine (n j.castSucc) (n j.succ))
    (x : Fin (globalDimension n) → ℝ) :
    Motzkin.RealSolution (boundedPathCell T maxDepth Nmax Emax C move) x ↔
      ((∀ s, Motzkin.RealSolution (C s) (unpackReal n x s) ∧
          totalVertices (T s) ≤ Nmax ∧ n s ≤ Emax) ∧
        ∀ j, unpackReal n x j.succ = (move j).evalReal (unpackReal n x j.castSucc)) ∧
      depth ≤ maxDepth := by
  simp only [boundedPathCell,appendGate_iff,pathCell_realSolution_iff,Within,edgeCount]

/-- The terminal-isomorphism equations can be appended to the SAME global
bounded cell, preserving every old equality and every individual stage cap. -/
theorem append_terminal_iso_iff {N m k e n t p u : ℕ}
    {T : Template n t} {U : Template p u} (C : Motzkin.Cell N m k e)
    (c : Matching T U) (L : Affine N n) (R : Affine N p) (x : Fin N → ℝ) :
    Motzkin.RealSolution (appendEqualities C (TerminalIsoCells.cell c L R)) x ↔
      Motzkin.RealSolution C x ∧ ∀ i, L.evalReal x i = R.evalReal x (c.val.2.1 i) := by
  rw [appendEqualities_realSolution_iff,TerminalIsoCells.cell_realSolution_iff]

theorem source_counts {n t : ℕ} (T : Template n t) (g : Data) (w : Fin n → ℚ)
    (hg : T.Presents g w) :
    (GraphAcceptance.nodes g).length = totalVertices T ∧ g.weighted_edges.length = n := by
  have hn : (GraphAcceptance.nodes g).toFinset = T.nodes := by
    ext x
    simp only [List.mem_toFinset,GraphAcceptance.mem_nodes,T.support_of_presents g w hg]
  constructor
  · rw [← List.toFinset_card_of_nodup (GraphAcceptance.nodes_nodup g),hn]
    rfl
  · simp only [hg.2.2,ConcreteAffineMoves.Frame.rows,List.length_ofFn]

theorem source_caps_iff {n t : ℕ} (T : Template n t) (g : Data) (w : Fin n → ℚ)
    (hg : T.Presents g w) (Nmax Emax : ℕ) :
    Within T Nmax Emax ↔
      (GraphAcceptance.nodes g).length ≤ Nmax ∧ g.weighted_edges.length ≤ Emax := by
  rw [(source_counts T g w hg).1,(source_counts T g w hg).2]
  rfl

/-! The retained/discarded group pattern fixes the normalized endpoint template.
Coordinates discarded at sum <= 0 contribute NO edge or endpoint to its support;
terminal tuples contribute their vertices even when no retained edge touches them.
-/
def kept {p : ℕ} (retained : Fin p → Bool) : List (Fin p) :=
  (List.finRange p).filter retained

def normalizedTemplate {p t : ℕ} (keys : Fin p → String × String)
    (retained : Fin p → Bool) (labels : List String)
    (termLabel termNode : Fin t → String) : Template (kept retained).length t where
  frame :=
    { left := fun i => (keys ((kept retained).get i)).1
      right := fun i => (keys ((kept retained).get i)).2 }
  orderedLabels := labels
  terminalLabel := termLabel
  terminalNode := termNode

theorem kept_mem_iff {p : ℕ} (retained : Fin p → Bool) (j : Fin p) :
    j ∈ kept retained ↔ retained j = true := by
  simp [kept]

theorem normalized_nodes_iff {p t : ℕ} (keys : Fin p → String × String)
    (retained : Fin p → Bool) (labels : List String) (termLabel termNode : Fin t → String)
    (x : String) : x ∈ (normalizedTemplate keys retained labels termLabel termNode).nodes ↔
      (∃ j, retained j = true ∧ ((keys j).1 = x ∨ (keys j).2 = x)) ∨
        ∃ a, termNode a = x := by
  rw [Template.mem_nodes]
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩ | ⟨a,ha⟩)
    · exact Or.inl ⟨(kept retained).get i,(kept_mem_iff _ _).mp (List.get_mem _ _),Or.inl hi⟩
    · exact Or.inl ⟨(kept retained).get i,(kept_mem_iff _ _).mp (List.get_mem _ _),Or.inr hi⟩
    · exact Or.inr ⟨a,ha⟩
  · rintro (⟨j,hj,he⟩ | ⟨a,ha⟩)
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((kept_mem_iff retained j).mpr hj)
      rcases he with hl | hr
      · exact Or.inl ⟨i,by simpa only [normalizedTemplate,hi] using hl⟩
      · exact Or.inr (Or.inl ⟨i,by simpa only [normalizedTemplate,hi] using hr⟩)
    · exact Or.inr (Or.inr ⟨a,ha⟩)

theorem retained_capacity_positive {N r p : ℕ} (raw : Affine N r)
    (f : ConcreteAffineMoves.Frame r) (keys : Fin p → String × String)
    (retained : Fin p → Bool) (x : Fin N → ℝ)
    (hs : Motzkin.RealSolution (pullback (grouped raw f keys) (positiveBranch retained)) x)
    (i : Fin (kept retained).length) :
    0 < (normalizedMap raw f keys retained).evalReal x i := by
  have hj := (kept_mem_iff retained _).mp (List.get_mem (kept retained) i)
  have h := (grouped_sign_cell_iff raw f keys retained x).mp hs ((kept retained).get i)
  rw [hj] at h
  simpa only [if_true,normalizedMap_eval,kept] using h

theorem retained_rows {p t : ℕ} (keys : Fin p → String × String)
    (retained : Fin p → Bool) (labels : List String) (termLabel termNode : Fin t → String)
    (w : Fin p → ℚ) :
    (normalizedTemplate keys retained labels termLabel termNode).frame.rows
      (fun i => w ((kept retained).get i)) =
      (kept retained).map (fun j => (⟨(keys j).1,(keys j).2,w j⟩ : Row)) := by
  change ((⟨fun j => (keys j).1,fun j => (keys j).2⟩ : ConcreteAffineMoves.Frame p).restrict
    (kept retained)).rows _ = _
  exact ConcreteAffineMoves.Frame.rows_restrict _ _ _

theorem positive_filterMap {α : Type*} (xs : List α) (q : α → ℚ) (make : α → Row) :
    xs.filterMap (fun j => if 0 < q j then some (make j) else none) =
      (xs.filter (fun j => decide (0 < q j))).map make := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : 0 < q a <;> simp [h,ih]

/-- Exact source-normalizer row return, before adding terminal metadata. -/
theorem source_normalized_rows {r t : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ)
    (labels : List String) (termLabel termNode : Fin t → String) :
    let K := sourceKeys f
    let q := fun p : String × String => ∑ i, if f.key i = p then w i else 0
    let retained := fun j : Fin K.length => decide (0 < q (K.get j))
    (normalizedTemplate K.get retained labels termLabel termNode).frame.rows
      (fun i => q (K.get ((kept retained).get i))) = GraphAcceptance.normalizeRows (f.rows w) := by
  let K := sourceKeys f
  let q := fun p : String × String => ∑ i, if f.key i = p then w i else 0
  let retained : Fin K.length → Bool := fun j => decide (0 < q (K.get j))
  change (normalizedTemplate K.get retained labels termLabel termNode).frame.rows
    (fun i => q (K.get ((kept retained).get i))) = GraphAcceptance.normalizeRows (f.rows w)
  rw [normalizeRows_explicit,
    retained_rows K.get retained labels termLabel termNode (fun j => q (K.get j))]
  symm
  let make := fun p : String × String => (⟨p.1,p.2,q p⟩ : Row)
  change K.filterMap (fun p => if 0 < q p then some (make p) else none) = _
  calc
    _ = (List.ofFn K.get).filterMap (fun p => if 0 < q p then some (make p) else none) := by
      rw [List.ofFn_get]
    _ = ((List.finRange K.length).map K.get).filterMap
        (fun p => if 0 < q p then some (make p) else none) := by rw [List.ofFn_eq_map]
    _ = _ := by
      rw [List.filterMap_map]
      exact positive_filterMap (List.finRange K.length) (fun j => q (K.get j)) (fun j => make (K.get j))

def sourceGroupSum {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ)
    (p : String × String) : ℚ := ∑ i, if f.key i = p then w i else 0
def sourceRetained {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ) :
    Fin (sourceKeys f).length → Bool := fun j => decide (0 < sourceGroupSum f w ((sourceKeys f).get j))
def sourceOutputMapping (g : Data) (mapping : List (String × String)) : List (String × String) :=
  (if mapping.isEmpty then g.boundaries.map (fun s => (s,s)) else mapping).mergeSort
    (fun p q => decide (p.1 ≤ q.1))
def sourceNormTemplate {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ)
    (g : Data) (mapping : List (String × String)) :
    Template (kept (sourceRetained f w)).length (sourceOutputMapping g mapping).length :=
  normalizedTemplate (sourceKeys f).get (sourceRetained f w) g.boundaries
    (fun j => ((sourceOutputMapping g mapping).get j).1)
    (fun j => ((sourceOutputMapping g mapping).get j).2)
def sourceNormWeights {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ) :
    Fin (kept (sourceRetained f w)).length → ℚ :=
  fun i => sourceGroupSum f w ((sourceKeys f).get ((kept (sourceRetained f w)).get i))

theorem sourceGroup_cast {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ)
    (j : Fin (sourceKeys f).length) :
    (grouped (Affine.identity r) f (sourceKeys f).get).evalReal (fun i => (w i : ℝ)) j =
      (sourceGroupSum f w ((sourceKeys f).get j) : ℝ) := by
  rw [grouped_eval,Affine.evalReal_identity]
  simp only [sourceGroupSum,Rat.cast_sum,apply_ite,Rat.cast_zero]

theorem source_sign_realSolution {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ) :
    Motzkin.RealSolution (pullback (grouped (Affine.identity r) f (sourceKeys f).get)
      (positiveBranch (sourceRetained f w))) (fun i => (w i : ℝ)) := by
  rw [pullback_realSolution_iff,positiveBranch_iff]
  intro j
  rw [sourceGroup_cast]
  by_cases h : 0 < sourceGroupSum f w ((sourceKeys f).get j)
  · have hr : 0 < (sourceGroupSum f w ((sourceKeys f).get j) : ℝ) := by exact_mod_cast h
    simpa only [sourceRetained,decide_eq_true h,if_true] using hr
  · have hr : (sourceGroupSum f w ((sourceKeys f).get j) : ℝ) ≤ 0 := by
      exact_mod_cast (le_of_not_gt h)
    simpa only [sourceRetained,decide_eq_false h,if_false] using hr

theorem sourceNormWeights_cast {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ)
    (i : Fin (kept (sourceRetained f w)).length) :
    (normalizedMap (Affine.identity r) f (sourceKeys f).get (sourceRetained f w)).evalReal
      (fun j => (w j : ℝ)) i = (sourceNormWeights f w i : ℝ) := by
  rw [normalizedMap_eval,Affine.evalReal_identity]
  simp only [sourceNormWeights,sourceGroupSum,Rat.cast_sum,apply_ite,Rat.cast_zero,kept]

/-- Actual normalized constructor return, including terminal-map fallback and
sorting. Desired output rows are not an assumed presentation field here. -/
theorem makeGraph_source_presents {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ)
    (g h : Data) (suffix : String) (mapping : List (String × String))
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows w) mapping = some h) :
    (sourceNormTemplate f w g mapping).Presents h (sourceNormWeights f w) := by
  have ht : (sourceNormTemplate f w g mapping).terminalRows = sourceOutputMapping g mapping := by
    change List.ofFn (fun j => (sourceOutputMapping g mapping).get j) = sourceOutputMapping g mapping
    exact List.ofFn_get _
  have hr : (sourceNormTemplate f w g mapping).frame.rows (sourceNormWeights f w) =
      GraphAcceptance.normalizeRows (f.rows w) :=
    source_normalized_rows f w g.boundaries
      (fun j => ((sourceOutputMapping g mapping).get j).1)
      (fun j => ((sourceOutputMapping g mapping).get j).2)
  change (if (f.rows w).any (fun r => r.left == r.right) then none else some
    (⟨g.name ++ suffix,g.family,g.boundaries,sourceOutputMapping g mapping,
      GraphAcceptance.normalizeRows (f.rows w)⟩ : Data)) = some h at hb
  cases hl : (f.rows w).any (fun r => r.left == r.right) with
  | true => simp only [hl,if_true,reduceCtorEq] at hb
  | false =>
    simp only [hl,Bool.false_eq_true,if_false,Option.some.injEq] at hb
    subst h
    exact ⟨rfl,ht.symm,hr.symm⟩

theorem makeGraph_caps_iff {r : ℕ} (f : ConcreteAffineMoves.Frame r) (w : Fin r → ℚ)
    (g h : Data) (suffix : String) (mapping : List (String × String))
    (hb : GraphAcceptance.makeGraph? g suffix (f.rows w) mapping = some h) (Nmax Emax : ℕ) :
    Within (sourceNormTemplate f w g mapping) Nmax Emax ↔
      (GraphAcceptance.nodes h).length ≤ Nmax ∧ h.weighted_edges.length ≤ Emax := by
  exact source_caps_iff _ h (sourceNormWeights f w) (makeGraph_source_presents f w g h suffix mapping hb) _ _

/-- Finite inverse-template IDs can be gated for EVERY word position. The
original source has no implemented inverse-template/arity census to instantiate
alpha with, so that dictionary remains an explicit separate bridge. -/
def declaredTemplates {α : Type*} [DecidableEq α] {depth : ℕ}
    (allowed : List α) (selectedInverse : Fin depth → Option α) : Prop :=
  ∀ j a, selectedInverse j = some a → a ∈ allowed

def declaredTemplatesB {α : Type*} [DecidableEq α] {depth : ℕ}
    (allowed : List α) (selectedInverse : Fin depth → Option α) : Bool :=
  (List.finRange depth).all (fun j => match selectedInverse j with
    | none => true | some a => decide (a ∈ allowed))

theorem declaredTemplatesB_iff {α : Type*} [DecidableEq α] {depth : ℕ}
    (allowed : List α) (selectedInverse : Fin depth → Option α) :
    declaredTemplatesB allowed selectedInverse = true ↔ declaredTemplates allowed selectedInverse := by
  rw [declaredTemplatesB,List.all_eq_true]
  constructor
  · intro h j a ha
    have ht := h j (by simp)
    simpa only [ha,decide_eq_true_eq] using ht
  · intro h j _
    cases hj : selectedInverse j with
    | none => rfl
    | some a => exact decide_eq_true (h j a hj)

theorem declaredTemplates_cell_iff {α : Type*} [DecidableEq α] {depth N : ℕ}
    (allowed : List α) (selectedInverse : Fin depth → Option α) (x : Fin N → ℝ) :
    Motzkin.RealSolution (gateCell N (declaredTemplatesB allowed selectedInverse = true)) x ↔
      ∀ j a, selectedInverse j = some a → a ∈ allowed := by
  rw [gateCell_iff,declaredTemplatesB_iff]
  rfl

/-! Small zero-dimensional/control statements. Terminal occurrences retain
their vertices even with no edges; a shared endpoint is counted once. -/
def emptyTemplate : Template 0 0 :=
  ⟨⟨Fin.elim0,Fin.elim0⟩,[],Fin.elim0,Fin.elim0⟩
def isolatedTerminalTemplate : Template 0 1 :=
  ⟨⟨Fin.elim0,Fin.elim0⟩,["B"],fun _ => "B",fun _ => "v"⟩

theorem empty_counts : totalVertices emptyTemplate = 0 ∧ edgeCount emptyTemplate = 0 := by
  simp [totalVertices,edgeCount,emptyTemplate,Template.nodes]
theorem isolated_terminal_counts : totalVertices isolatedTerminalTemplate = 1 ∧
    edgeCount isolatedTerminalTemplate = 0 ∧ interiorVertices isolatedTerminalTemplate = 0 := by
  dsimp only [interiorVertices,Template.terminalNodes]
  simp [totalVertices,edgeCount,isolatedTerminalTemplate,Template.nodes]

theorem isolated_terminal_zero_vertex_cap_rejects (Emax : ℕ) :
    ¬ Within isolatedTerminalTemplate 0 Emax := by
  simp [Within,isolated_terminal_counts.1]

end SixBirdsQGGR.Moves.TemplateSizeCaps
