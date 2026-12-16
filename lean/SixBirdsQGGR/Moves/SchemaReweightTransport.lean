import SixBirdsQGGR.Moves.FixedInverseTemplates

/-!
P4354 SOURCE ONLY. Original T7.COVERAGE: the first cross-snapshot row-semantic
transport, for arbitrary capacity reweighting of the SAME ordered topology.

The six-constructor Code is data only, with exactly the source schema's names,
occurrence indices, Boolean series branch and chosen module-assignment index.
Its raw package uses the ACTUAL ConcreteAffineMoves constructors. The source
adapters are proved by cases, not assumed in a record field.

For every rational nominal reweighting w and, INDEPENDENTLY, every real vector
x, the actual transported source schema's raw affine map evaluates identically
under explicit input/output occurrence casts. Full endpoint order/multiplicity
and all selected branch data are retained. No selector/admission invariance,
normalization, native/cut dictionary transport or whole-word coverage is claimed.
No compiler/lake/object/axiom-check/review/delegation was run for this packet.
-/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.SchemaReweightTransport
open SourceGraphDecoding FixedInverseTemplates FreshAffineSchema
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches

/-- These casts retain the literal Nat occurrence position. -/
def frameCast {n m : ℕ} (e : n = m) (f : Frame n) : Frame m where
  left := fun j => f.left (Fin.cast e.symm j)
  right := fun j => f.right (Fin.cast e.symm j)

def inputCast {n m o : ℕ} (e : n = m) (A : Affine n o) : Affine m o where
  coeff := fun j k => A.coeff j (Fin.cast e.symm k)
  bias := A.bias

def vectorCast {n m : ℕ} (e : n = m) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j => x (Fin.cast e.symm j)

def vectorEquiv {n m : ℕ} (e : n = m) : (Fin n → ℝ) ≃ (Fin m → ℝ) where
  toFun := vectorCast e
  invFun := vectorCast e.symm
  left_inv := by cases e; intro x; rfl
  right_inv := by cases e; intro x; rfl

theorem inputCast_eval {n m o : ℕ} (e : n = m) (A : Affine n o)
    (x : Fin n → ℝ) (j : Fin o) :
    (inputCast e A).evalReal (vectorCast e x) j = A.evalReal x j := by
  cases e
  rfl

theorem inputCast_coeff {n m o : ℕ} (e : n = m) (A : Affine n o)
    (j : Fin o) (k : Fin n) : (inputCast e A).coeff j (Fin.cast e k) = A.coeff j k := by
  rfl

/-- Actual raw data, not proof fields or a semantic compatibility assumption. -/
structure Raw (n : ℕ) where
  outputs : ℕ
  frame : Frame outputs
  map : Affine n outputs

namespace Raw
def castInput {n m : ℕ} (e : n = m) (P : Raw n) : Raw m :=
  ⟨P.outputs, P.frame, inputCast e P.map⟩

theorem eq_left {n : ℕ} {P Q : Raw n} (h : Q = P) (j : Fin P.outputs) :
    Q.frame.left (Fin.cast (congrArg Raw.outputs h).symm j) = P.frame.left j := by
  cases h
  rfl

theorem eq_right {n : ℕ} {P Q : Raw n} (h : Q = P) (j : Fin P.outputs) :
    Q.frame.right (Fin.cast (congrArg Raw.outputs h).symm j) = P.frame.right j := by
  cases h
  rfl

theorem eq_coeff {n : ℕ} {P Q : Raw n} (h : Q = P) (j : Fin P.outputs) (k : Fin n) :
    Q.map.coeff (Fin.cast (congrArg Raw.outputs h).symm j) k = P.map.coeff j k := by
  cases h
  rfl

theorem eq_bias {n : ℕ} {P Q : Raw n} (h : Q = P) (j : Fin P.outputs) :
    Q.map.bias (Fin.cast (congrArg Raw.outputs h).symm j) = P.map.bias j := by
  cases h
  rfl

theorem eq_eval {n : ℕ} {P Q : Raw n} (h : Q = P) (x : Fin n → ℝ) (j : Fin P.outputs) :
    Q.map.evalReal x (Fin.cast (congrArg Raw.outputs h).symm j) = P.map.evalReal x j := by
  cases h
  rfl
end Raw

/-- Precisely the original schema choices on an explicit input occurrence
carrier. Module-assignment order depends on M alone; no new min search occurs. -/
inductive Code (n : ℕ) where
  | series (center : String) (first second : Fin n) (chooseSecond : Bool)
  | module (interior : List String) (left right : String)
      (chosen : Fin (moduleAssignments interior).length)
  | zeroColumn (occurrence : Fin n) (merged : String)
  | inseparable (left right merged : String)
  | delta (first second third center : String) (a b c : Fin n)
  | star (center first second third : String) (a b c : Fin n)

namespace Code
def ofSchema {g : Data} : Schema g → Code g.weighted_edges.length
  | .series z i j b => .series z i j b
  | .module M u v j => .module M u v j
  | .zeroColumn i z => .zeroColumn i z
  | .inseparable u v z => .inseparable u v z
  | .delta u v w z a b c => .delta u v w z a b c
  | .star z u v w a b c => .star z u v w a b c

def toSchema (g : Data) : Code g.weighted_edges.length → Schema g
  | .series z i j b => .series z i j b
  | .module M u v j => .module M u v j
  | .zeroColumn i z => .zeroColumn i z
  | .inseparable u v z => .inseparable u v z
  | .delta u v w z a b c => .delta u v w z a b c
  | .star z u v w a b c => .star z u v w a b c

theorem toSchema_ofSchema {g : Data} (s : Schema g) : toSchema g (ofSchema s) = s := by
  cases s <;> rfl

def cast {n m : ℕ} (e : n = m) : Code n → Code m
  | .series z i j b => .series z (Fin.cast e i) (Fin.cast e j) b
  | .module M u v j => .module M u v j
  | .zeroColumn i z => .zeroColumn (Fin.cast e i) z
  | .inseparable u v z => .inseparable u v z
  | .delta u v w z a b c => .delta u v w z (Fin.cast e a) (Fin.cast e b) (Fin.cast e c)
  | .star z u v w a b c => .star z u v w (Fin.cast e a) (Fin.cast e b) (Fin.cast e c)

/-- Every family calls the same existing raw frame and affine map as Schema.
All raw positions, including retained ambient and parallel occurrences, remain
in the constructor's exact order. No normalized or capacity-based filter enters. -/
def raw {n : ℕ} (f : Frame n) : Code n → Raw n
  | .series z i j b =>
    ⟨(f.outside z).length + 1, seriesFrame f z i j, seriesMap f z i j b⟩
  | .module M u v j =>
    ⟨(f.moduleOutside M).length + 1, moduleFrame f M u v, moduleMap f M v j⟩
  | .zeroColumn i z =>
    ⟨(contractionKeep f (f.left i) (f.right i) z).length,
      contractionFrame f (f.left i) (f.right i) z, zeroColumnMap f i z⟩
  | .inseparable u v z =>
    ⟨(contractionKeep f u v z).length, contractionFrame f u v z, inseparableMap f u v z⟩
  | .delta u v w z a b c =>
    ⟨(f.deltaOutside u v w).length + 3, deltaFrame f u v w z, deltaMap f u v w a b c⟩
  | .star z u v w a b c =>
    ⟨(f.outside z).length + 3, starFrame f z u v w, starMap f z a b c⟩

theorem raw_cast {n m : ℕ} (e : n = m) (f : Frame n) (c : Code n) :
    (cast e c).raw (frameCast e f) = Raw.castInput e (c.raw f) := by
  cases e
  cases c <;> rfl

def branchMeaning {n : ℕ} (f : Frame n) (c : Code n) (x : Fin n → ℝ) : Prop :=
  match c with
  | .series _ i j b => x (seriesChosen i j b) ≤ x (seriesOther i j b)
  | .module M _ v chosen => ∀ j, j ≠ chosen →
    Motzkin.rowValue (moduleRows f M v chosen) x < Motzkin.rowValue (moduleRows f M v j) x
  | .star _ _ _ _ a b c =>
    0 < (x a+x b-x c)/2 ∧ 0 < (x a+x c-x b)/2 ∧ 0 < (x b+x c-x a)/2
  | _ => True

theorem branchMeaning_cast {n m : ℕ} (e : n = m) (f : Frame n) (c : Code n)
    (x : Fin n → ℝ) :
    (cast e c).branchMeaning (frameCast e f) (vectorCast e x) = c.branchMeaning f x := by
  cases e
  cases c <;> rfl

theorem toSchema_branchMeaning (g : Data) (c : Code g.weighted_edges.length)
    (x : Occurrence g → ℝ) : (toSchema g c).branchMeaning x = c.branchMeaning (actualFrame g) x := by
  cases c <;> rfl

theorem ofSchema_branchMeaning {g : Data} (s : Schema g) (x : Occurrence g → ℝ) :
    (ofSchema s).branchMeaning (actualFrame g) x = s.branchMeaning x := by
  cases s <;> rfl
end Code

def sourceRaw {g : Data} (s : Schema g) : Raw g.weighted_edges.length :=
  ⟨s.rawSize, s.rawFrame, s.rawMap⟩

theorem sourceRaw_toSchema (g : Data) (c : Code g.weighted_edges.length) :
    sourceRaw (Code.toSchema g c) = c.raw (actualFrame g) := by
  cases c <;> rfl

theorem sourceRaw_ofSchema {g : Data} (s : Schema g) :
    sourceRaw s = (Code.ofSchema s).raw (actualFrame g) := by
  cases s <;> rfl

/-- Rational w only defines a new nominal Data snapshot. It does not restrict
the independently quantified real input vector in the semantic theorems. -/
theorem edgeCount_eq (g : Data) (w : Occurrence g → ℚ) :
    g.weighted_edges.length = (reweight g w).weighted_edges.length := by
  change g.weighted_edges.length = ((actualFrame g).rows w).length
  simp only [Frame.rows, List.length_ofFn]

def occurrenceEquiv (g : Data) (w : Occurrence g → ℚ) : Occurrence g ≃ Occurrence (reweight g w) :=
  finCongr (edgeCount_eq g w)

theorem occurrenceEquiv_val (g : Data) (w : Occurrence g → ℚ) (i : Occurrence g) :
    (occurrenceEquiv g w i).val = i.val := rfl

theorem reweight_get (g : Data) (w : Occurrence g → ℚ) (j : Occurrence (reweight g w)) :
    (reweight g w).weighted_edges.get j =
      ⟨(actualFrame g).left (Fin.cast (edgeCount_eq g w).symm j),
       (actualFrame g).right (Fin.cast (edgeCount_eq g w).symm j),
       w (Fin.cast (edgeCount_eq g w).symm j)⟩ := by
  change (List.ofFn (fun i : Occurrence g =>
    (⟨(actualFrame g).left i, (actualFrame g).right i, w i⟩ : Row))).get j = _
  rw [List.get_ofFn]

theorem source_occurrence_return (g : Data) (w : Occurrence g → ℚ) (i : Occurrence g) :
    (reweight g w).weighted_edges.get (occurrenceEquiv g w i) =
      ⟨(g.weighted_edges.get i).left, (g.weighted_edges.get i).right, w i⟩ := by
  rw [reweight_get]
  rfl

theorem metadata_preserved (g : Data) (w : Occurrence g → ℚ) :
    (reweight g w).name = g.name ∧ (reweight g w).family = g.family ∧
    (reweight g w).boundaries = g.boundaries ∧ (reweight g w).boundary_nodes = g.boundary_nodes := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem erased_topology_preserved (g : Data) (w : Occurrence g → ℚ) :
    erase (reweight g w) = erase g := erase_reweight g w

theorem frame_ext {n : ℕ} (f k : Frame n)
    (hl : f.left = k.left) (hr : f.right = k.right) : f = k := by
  cases f
  cases k
  cases hl
  cases hr
  rfl

theorem actualFrame_reweight (g : Data) (w : Occurrence g → ℚ) :
    actualFrame (reweight g w) = frameCast (edgeCount_eq g w) (actualFrame g) := by
  apply frame_ext
  · funext j
    have h := congrArg Row.left (reweight_get g w j)
    exact h
  · funext j
    have h := congrArg Row.right (reweight_get g w j)
    exact h

/-- Explicit schema transport. Chosen series Boolean and module assignment
index remain literal data; all source occurrence indices pass through Fin.cast. -/
def transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) : Schema (reweight g w) :=
  Code.toSchema (reweight g w) (Code.cast (edgeCount_eq g w) (Code.ofSchema s))

theorem transport_series (g : Data) (w : Occurrence g → ℚ)
    (z : String) (i j : Occurrence g) (b : Bool) :
    transport g w (.series z i j b) =
      .series z (occurrenceEquiv g w i) (occurrenceEquiv g w j) b := rfl

theorem transport_module (g : Data) (w : Occurrence g → ℚ)
    (M : List String) (u v : String) (j : Fin (moduleAssignments M).length) :
    transport g w (.module M u v j) = .module M u v j := rfl

theorem transport_zeroColumn (g : Data) (w : Occurrence g → ℚ) (i : Occurrence g) (z : String) :
    transport g w (.zeroColumn i z) = .zeroColumn (occurrenceEquiv g w i) z := rfl

theorem transport_inseparable (g : Data) (w : Occurrence g → ℚ) (u v z : String) :
    transport g w (.inseparable u v z) = .inseparable u v z := rfl

theorem transport_delta (g : Data) (w : Occurrence g → ℚ)
    (u v q z : String) (a b c : Occurrence g) :
    transport g w (.delta u v q z a b c) =
      .delta u v q z (occurrenceEquiv g w a) (occurrenceEquiv g w b) (occurrenceEquiv g w c) := rfl

theorem transport_star (g : Data) (w : Occurrence g → ℚ)
    (z u v q : String) (a b c : Occurrence g) :
    transport g w (.star z u v q a b c) =
      .star z u v q (occurrenceEquiv g w a) (occurrenceEquiv g w b) (occurrenceEquiv g w c) := rfl

theorem move_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    (transport g w s).move = s.move := by
  cases s <;> rfl

theorem erased_schema_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    eraseSchema (transport g w s) = eraseSchema s := by
  cases s <;> rfl

/-- Earn equality of the entire actual raw data package across snapshots.
This uses all six actual constructors through sourceRaw_toSchema/ofSchema. -/
theorem sourceRaw_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    sourceRaw (transport g w s) = Raw.castInput (edgeCount_eq g w) (sourceRaw s) := by
  unfold transport
  rw [sourceRaw_toSchema, actualFrame_reweight, Code.raw_cast, ← sourceRaw_ofSchema]

theorem rawSize_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    (transport g w s).rawSize = s.rawSize :=
  congrArg Raw.outputs (sourceRaw_transport g w s)

/-- The output equivalence also preserves the literal Nat position. -/
def outputEquiv (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    Fin s.rawSize ≃ Fin (transport g w s).rawSize :=
  finCongr (rawSize_transport g w s).symm

theorem outputEquiv_val (g : Data) (w : Occurrence g → ℚ) (s : Schema g) (i : Fin s.rawSize) :
    (outputEquiv g w s i).val = i.val := rfl

/-- Exact endpoints at each raw output occurrence, before any grouping/sign
retention. This includes all old ambient rows and repeated endpoint pairs. -/
theorem rawFrame_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) (i : Fin s.rawSize) :
    (transport g w s).rawFrame.left (outputEquiv g w s i) = s.rawFrame.left i ∧
    (transport g w s).rawFrame.right (outputEquiv g w s i) = s.rawFrame.right i := by
  exact ⟨Raw.eq_left (sourceRaw_transport g w s) i,
    Raw.eq_right (sourceRaw_transport g w s) i⟩

theorem rawCoeff_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (i : Fin s.rawSize) (k : Occurrence g) :
    (transport g w s).rawMap.coeff (outputEquiv g w s i) (occurrenceEquiv g w k) =
      s.rawMap.coeff i k := by
  exact (Raw.eq_coeff (sourceRaw_transport g w s) i (occurrenceEquiv g w k)).trans
    (inputCast_coeff (edgeCount_eq g w) s.rawMap i k)

theorem rawBias_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) (i : Fin s.rawSize) :
    (transport g w s).rawMap.bias (outputEquiv g w s i) = s.rawMap.bias i :=
  Raw.eq_bias (sourceRaw_transport g w s) i

def realTransport (g : Data) (w : Occurrence g → ℚ) :
    (Occurrence g → ℝ) ≃ (Occurrence (reweight g w) → ℝ) :=
  vectorEquiv (edgeCount_eq g w)

theorem realTransport_at_occurrence (g : Data) (w : Occurrence g → ℚ)
    (x : Occurrence g → ℝ) (i : Occurrence g) :
    realTransport g w x (occurrenceEquiv g w i) = x i := rfl

/-- ALL real vectors, independently of nominal rational w; no positivity,
minimum, selector or admission premise is used for this affine identity. -/
theorem rawMap_evalReal_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (x : Occurrence g → ℝ) (i : Fin s.rawSize) :
    (transport g w s).rawMap.evalReal (realTransport g w x) (outputEquiv g w s i) =
      s.rawMap.evalReal x i := by
  exact (Raw.eq_eval (sourceRaw_transport g w s) (realTransport g w x) i).trans
    (inputCast_eval (edgeCount_eq g w) s.rawMap x i)

theorem weakCount_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    (transport g w s).weakCount = s.weakCount := by
  cases s <;> rfl

theorem strictCount_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    (transport g w s).strictCount = s.strictCount := by
  cases s <;> rfl

theorem branchMeaning_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (x : Occurrence g → ℝ) :
    (transport g w s).branchMeaning (realTransport g w x) ↔ s.branchMeaning x := by
  change (Code.toSchema (reweight g w) (Code.cast (edgeCount_eq g w) (Code.ofSchema s))).branchMeaning
    (vectorCast (edgeCount_eq g w) x) ↔ s.branchMeaning x
  rw [Code.toSchema_branchMeaning, actualFrame_reweight, Code.branchMeaning_cast,
    Code.ofSchema_branchMeaning]

/-- Preservation of the selected weak/strict branch at the corresponding
arbitrary real vector, rather than at the possibly changed nominal source point. -/
theorem branch_realSolution_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (transport g w s).branch (realTransport g w x) ↔
      Motzkin.RealSolution s.branch x := by
  rw [Schema.branch_iff, Schema.branch_iff]
  exact branchMeaning_transport g w s x

end SixBirdsQGGR.Moves.SchemaReweightTransport
