/- P4153 bounded source-only acceptance construction.
Root's Generic002 proof bodies are unchanged. The new runtime lookup uses two
imported getD calls, on at most16 chunks of at most16 rows. All254 actual literal
ASTs and all native fields remain. No compiler or scientific generator was run
by this construction agent. Root owns focused checking and routine repairs. -/
import SixBirdsQGGR.Certificates.Q5CurveRecords
import SixBirdsQGGR.Tensors.Q5MetadataFields
import SixBirdsQGGR.Tensors.Q5GapTable
import SixBirdsQGGR.Tensors.Q5FlatCapacity
import SixBirdsQGGR.Tensors.Q5FlatControl
import SixBirdsQGGR.Tensors.Q5FilterControl
import SixBirdsQGGR.Tensors.Q5ScalarControl
import Mathlib.Data.List.Enum

/- P4140 SINGLE NEW SCIENTIFIC OWNER, SOURCE-ONLY CANDIDATE.
All bodies below are NEW packet sources, with internal imports removed.
No accepted mathematical source body or object is copied or rebuilt.
Merge avoids lazy equations crossing between new intermediate owners.
Intended canonical owner: SixBirdsQGGR.Certificates.Q5RegionalReport. -/

section P4140_Part00

namespace SixBirdsQGGR.Q5Report
open Lean

inductive Kind where
  | nat | boolean | text | rational | interval | nats | texts | nullable | intervals
  deriving DecidableEq, Repr

inductive Atom where
  | nat (value : ℕ)
  | boolean (value : Bool)
  | text (value : String)
  | rational (value : ℚ)
  | interval (value : ℚ × ℚ)
  | nats (value : List ℕ)
  | texts (value : List String)
  | nullable (value : Option String)
  | intervals (value : List (ℚ × ℚ))
  deriving DecidableEq, Repr

abbrev FieldSpec := List String × Kind

structure Row where
  mask : ℕ
  region : List String
  incidence : List ℕ
  minimizers : List ℕ
  unique : Bool
  gap : ℚ × ℚ
  capacity : String
  leftDefect : ℚ
  rightDefect : ℚ
  evidence : String
  entropy : ℚ × ℚ
  slope : ℚ × ℚ
  support : ℕ
  readout : ℕ
  ambient : ℕ
  zeros : ℕ
  cutSlope : ℚ × ℚ
  residual : Option String
  deriving DecidableEq, Repr

theorem row_ext {a b : Row}
    (h_mask : a.mask = b.mask)
    (h_region : a.region = b.region)
    (h_incidence : a.incidence = b.incidence)
    (h_minimizers : a.minimizers = b.minimizers)
    (h_unique : a.unique = b.unique)
    (h_gap : a.gap = b.gap)
    (h_capacity : a.capacity = b.capacity)
    (h_leftDefect : a.leftDefect = b.leftDefect)
    (h_rightDefect : a.rightDefect = b.rightDefect)
    (h_evidence : a.evidence = b.evidence)
    (h_entropy : a.entropy = b.entropy)
    (h_slope : a.slope = b.slope)
    (h_support : a.support = b.support)
    (h_readout : a.readout = b.readout)
    (h_ambient : a.ambient = b.ambient)
    (h_zeros : a.zeros = b.zeros)
    (h_cutSlope : a.cutSlope = b.cutSlope)
    (h_residual : a.residual = b.residual)
    : a = b := by
  cases a
  cases b
  simp_all

def rowSchema : List FieldSpec :=
  [(["mask"], .nat), (["region"], .texts), (["cut_incidence"], .nats), (["minimizing_assignments"], .nats), (["unique_cut"], .boolean), (["gap_to_different_cost_interval"], .interval), (["capacity_type"], .text), (["left_isometry_defect_squared"], .rational), (["right_isometry_defect_squared"], .rational), (["entropy", "evidence"], .text), (["entropy", "entropy_interval"], .interval), (["entropy", "derivative_interval"], .interval), (["entropy", "fixed_support_size"], .nat), (["entropy", "readout_mask"], .nat), (["entropy", "ambient_dimension"], .nat), (["entropy", "zero_eigenvalues"], .nat), (["cut_derivative_interval"], .interval), (["zero_residual_certificate"], .nullable)]

def rowAtoms (r : Row) : List Atom :=
  [.nat r.mask, .texts r.region, .nats r.incidence, .nats r.minimizers, .boolean r.unique, .interval r.gap, .text r.capacity, .rational r.leftDefect, .rational r.rightDefect, .text r.evidence, .interval r.entropy, .interval r.slope, .nat r.support, .nat r.readout, .nat r.ambient, .nat r.zeros, .interval r.cutSlope, .nullable r.residual]

def assembleRow? : List Atom → Option Row
  | [.nat mask, .texts region, .nats incidence, .nats minimizers, .boolean unique, .interval gap, .text capacity, .rational leftDefect, .rational rightDefect, .text evidence, .interval entropy, .interval slope, .nat support, .nat readout, .nat ambient, .nat zeros, .interval cutSlope, .nullable residual] =>
      some ⟨mask, region, incidence, minimizers, unique, gap, capacity, leftDefect, rightDefect, evidence, entropy, slope, support, readout, ambient, zeros, cutSlope, residual⟩
  | _ => none

theorem assembleRow_sound {atoms : List Atom} {r : Row}
    (h : assembleRow? atoms = some r) : atoms = rowAtoms r := by
  unfold assembleRow? at h
  split at h
  · cases h; rfl
  · contradiction

theorem assembleRow_complete (r : Row) : assembleRow? (rowAtoms r) = some r := rfl

structure Summary where
  status : String
  evidence : String
  regions : ℕ
  cuts : ℕ
  diagonal : ℕ
  coherent : ℕ
  uncertified : ℕ
  bothIsometry : ℕ
  failed : ℕ
  ties : ℕ
  uniform : ℚ × ℚ
  supportPositive : Bool
  capacities : List (ℚ × ℚ)
  failureMasks : List ℕ
  offBridgeNonzero : ℕ
  controlFlat : Bool
  controlFilter : String
  controlScalar : ℕ
  controlNormalized : Bool
  allMatch : Bool
  deriving DecidableEq, Repr

theorem summary_ext {a b : Summary}
    (h_status : a.status = b.status)
    (h_evidence : a.evidence = b.evidence)
    (h_regions : a.regions = b.regions)
    (h_cuts : a.cuts = b.cuts)
    (h_diagonal : a.diagonal = b.diagonal)
    (h_coherent : a.coherent = b.coherent)
    (h_uncertified : a.uncertified = b.uncertified)
    (h_bothIsometry : a.bothIsometry = b.bothIsometry)
    (h_failed : a.failed = b.failed)
    (h_ties : a.ties = b.ties)
    (h_uniform : a.uniform = b.uniform)
    (h_supportPositive : a.supportPositive = b.supportPositive)
    (h_capacities : a.capacities = b.capacities)
    (h_failureMasks : a.failureMasks = b.failureMasks)
    (h_offBridgeNonzero : a.offBridgeNonzero = b.offBridgeNonzero)
    (h_controlFlat : a.controlFlat = b.controlFlat)
    (h_controlFilter : a.controlFilter = b.controlFilter)
    (h_controlScalar : a.controlScalar = b.controlScalar)
    (h_controlNormalized : a.controlNormalized = b.controlNormalized)
    (h_allMatch : a.allMatch = b.allMatch)
    : a = b := by
  cases a
  cases b
  simp_all

def summarySchema : List FieldSpec :=
  [(["status"], .text), (["evidence"], .text), (["regions"], .nat), (["enumerated_cuts"], .nat), (["exact_diagonal_derivative_rows"], .nat), (["exact_coherent_block_derivative_rows"], .nat), (["uncertified_derivative_rows"], .nat), (["exact_both_isometry_regions"], .nat), (["exact_failed_wedge_regions"], .nat), (["tied_cut_regions"], .nat), (["uniform_interval"], .interval), (["support_positive"], .boolean), (["nonflat_bridge_capacity_intervals"], .intervals), (["named_off_bridge_failure_masks"], .nats), (["exact_off_bridge_nonzero_derivative_rows"], .nat), (["controls", "flat_nonzero_probability_tangent_stationary"], .boolean), (["controls", "interior_filter_slope"], .text), (["controls", "scalar_defect_derivative"], .nat), (["controls", "normalized_scalar_state_constant"], .boolean), (["all_region_match"], .boolean)]

def summaryAtoms (r : Summary) : List Atom :=
  [.text r.status, .text r.evidence, .nat r.regions, .nat r.cuts, .nat r.diagonal, .nat r.coherent, .nat r.uncertified, .nat r.bothIsometry, .nat r.failed, .nat r.ties, .interval r.uniform, .boolean r.supportPositive, .intervals r.capacities, .nats r.failureMasks, .nat r.offBridgeNonzero, .boolean r.controlFlat, .text r.controlFilter, .nat r.controlScalar, .boolean r.controlNormalized, .boolean r.allMatch]

def assembleSummary? : List Atom → Option Summary
  | [.text status, .text evidence, .nat regions, .nat cuts, .nat diagonal, .nat coherent, .nat uncertified, .nat bothIsometry, .nat failed, .nat ties, .interval uniform, .boolean supportPositive, .intervals capacities, .nats failureMasks, .nat offBridgeNonzero, .boolean controlFlat, .text controlFilter, .nat controlScalar, .boolean controlNormalized, .boolean allMatch] =>
      some ⟨status, evidence, regions, cuts, diagonal, coherent, uncertified, bothIsometry, failed, ties, uniform, supportPositive, capacities, failureMasks, offBridgeNonzero, controlFlat, controlFilter, controlScalar, controlNormalized, allMatch⟩
  | _ => none

theorem assembleSummary_sound {atoms : List Atom} {r : Summary}
    (h : assembleSummary? atoms = some r) : atoms = summaryAtoms r := by
  unfold assembleSummary? at h
  split at h
  · cases h; rfl
  · contradiction

theorem assembleSummary_complete (r : Summary) : assembleSummary? (summaryAtoms r) = some r := rfl

structure Report where
  summary : Summary
  rows : List Row
  deriving DecidableEq, Repr

def rowKeys : List String := ["mask", "region", "cut_incidence", "minimizing_assignments", "unique_cut", "gap_to_different_cost_interval", "capacity_type", "left_isometry_defect_squared", "right_isometry_defect_squared", "entropy", "cut_derivative_interval", "zero_residual_certificate"]
def entropyKeys : List String := ["evidence", "entropy_interval", "derivative_interval", "fixed_support_size", "readout_mask", "ambient_dimension", "zero_eigenvalues"]
def summaryKeys : List String := ["status", "evidence", "regions", "enumerated_cuts", "exact_diagonal_derivative_rows", "exact_coherent_block_derivative_rows", "uncertified_derivative_rows", "exact_both_isometry_regions", "exact_failed_wedge_regions", "tied_cut_regions", "uniform_interval", "support_positive", "nonflat_bridge_capacity_intervals", "named_off_bridge_failure_masks", "exact_off_bridge_nonzero_derivative_rows", "controls", "all_region_match"]
def controlKeys : List String := ["flat_nonzero_probability_tangent_stationary", "interior_filter_slope", "scalar_defect_derivative", "normalized_scalar_state_constant"]

end SixBirdsQGGR.Q5Report
end P4140_Part00

section P4140_Part01

/-! Complete exact-field AST projection for the original regional report.
No new runtime recursion: traversal and field paths use imported List folds.
Floating payload numbers are opaque diagnostics and never exact readouts. -/
namespace SixBirdsQGGR.Q5Report
open Lean

def traverse? {α β : Type} (f : α → Option β) (xs : List α) : Option (List β) :=
  xs.foldr (fun x rest => do let y ← f x; let ys ← rest; pure (y :: ys)) (some [])

@[simp] theorem traverse_nil {α β : Type} (f : α → Option β) : traverse? f [] = some [] := rfl
theorem traverse_cons {α β : Type} (f : α → Option β) (x : α) (xs : List α) :
    traverse? f (x :: xs) = (do let y ← f x; let ys ← traverse? f xs; pure (y :: ys)) := rfl

theorem traverse_iff {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    traverse? f xs = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.forall₂_nil_left_iff]
  | cons x xs ih =>
      cases hx : f x with
      | none => cases ys <;> simp [traverse_cons, hx]
      | some y =>
          cases ht : traverse? f xs with
          | none => cases ys <;> simp [traverse_cons, hx, ht, ← ih]
          | some zs => cases ys <;> simp [traverse_cons, hx, ht, ← ih]

def field? : Json → String → Option Json
  | .obj fields, key => Certificate.field? fields key
  | _, _ => none

def path? (raw : Json) (keys : List String) : Option Json :=
  keys.foldl (fun current key => current.bind (fun parent => field? parent key)) (some raw)

def text? : Json → Option String
  | .str s => some s
  | _ => none

def boolean? : Json → Option Bool
  | .bool b => some b
  | _ => none

def nullable? : Json → Option (Option String)
  | .null => some none
  | .str s => some (some s)
  | _ => none

def list? {α : Type} (f : Json → Option α) : Json → Option (List α)
  | .arr xs => traverse? f xs.toList
  | _ => none

def pair? {α : Type} (f : Json → Option α) : Json → Option (α × α)
  | .arr xs => match xs.toList with
      | [a,b] => do let x ← f a; let y ← f b; pure (x,y)
      | _ => none
  | _ => none

def interval? (raw : Json) : Option (ℚ × ℚ) := do
  let bounds ← pair? Certificate.CurveJson.rational? raw
  if bounds.1 ≤ bounds.2 then some bounds else none

def atom? (kind : Kind) (raw : Json) : Option Atom :=
  match kind with
  | .nat => Atom.nat <$> Certificate.natural? raw
  | .boolean => Atom.boolean <$> boolean? raw
  | .text => Atom.text <$> text? raw
  | .rational => Atom.rational <$> Certificate.CurveJson.rational? raw
  | .interval => Atom.interval <$> interval? raw
  | .nats => Atom.nats <$> list? Certificate.natural? raw
  | .texts => Atom.texts <$> list? text? raw
  | .nullable => Atom.nullable <$> nullable? raw
  | .intervals => Atom.intervals <$> list? interval? raw

theorem natural_atom_sound {raw : Json} {n : ℕ}
    (h : atom? .nat raw = some (.nat n)) : raw = .num ⟨.ofNat n,0⟩ := by
  cases hp : Certificate.natural? raw with
  | none => simp [atom?,hp] at h
  | some k =>
      simp [atom?,hp] at h
      cases h
      exact (Certificate.natural_iff raw n).mp hp

theorem rational_atom_sound {raw : Json} {q : ℚ}
    (h : atom? .rational raw = some (.rational q)) :
    Certificate.CurveJson.RationalDenotes raw q := by
  cases hp : Certificate.CurveJson.rational? raw with
  | none => simp [atom?,hp] at h
  | some p =>
      simp [atom?,hp] at h
      cases h
      exact (Certificate.CurveJson.rational_iff raw q).mp hp

def readField? (raw : Json) (spec : FieldSpec) : Option Atom := do
  let value ← path? raw spec.1
  atom? spec.2 value

/-- A field's original AST path and its primitive decoded value. This contains
no expected metadata or desired mathematical assertion. Rational strings use
the accepted broad RationalText grammar through CurveJson.rational?. -/
def FieldParsed (raw : Json) (spec : FieldSpec) (a : Atom) : Prop :=
  ∃ value, path? raw spec.1 = some value ∧ atom? spec.2 value = some a

theorem readField_iff (raw : Json) (spec : FieldSpec) (a : Atom) :
    readField? raw spec = some a ↔ FieldParsed raw spec a := by
  unfold readField? FieldParsed
  cases hp : path? raw spec.1 <;> simp [hp]

def readFields? (raw : Json) (schema : List FieldSpec) : Option (List Atom) :=
  traverse? (readField? raw) schema

theorem readFields_iff (raw : Json) (schema : List FieldSpec) (atoms : List Atom) :
    readFields? raw schema = some atoms ↔ List.Forall₂ (FieldParsed raw) schema atoms := by
  rw [readFields?, traverse_iff]
  constructor
  · intro h; exact h.imp (fun s a hs => (readField_iff raw s a).mp hs)
  · intro h; exact h.imp (fun s a hs => (readField_iff raw s a).mpr hs)

def hasKeys : Json → List String → Bool
  | .obj fields, keys => decide (fields.keys.Perm keys)
  | _, _ => false

def numberLabel? : Json → Bool
  | .num _ => true
  | _ => false

def numberListLabel? : Json → Bool
  | .arr xs => xs.toList.all numberLabel?
  | _ => false

def diagonalLabel := "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"
def coherentLabel := "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL"
def floatingLabel := "FLOATING_MODULAR_PAIR_ONLY"
def floatingWarning := "Rounded floating display only; exact block/log certificates are separate"
def capacityLabel := "actual normalized qutrit bond von Neumann entropy; natural log"
def residualLabel := "exact bridge factorization and both isometries"

def exactTextAt (raw : Json) (key value : String) : Bool :=
  match field? raw key with
  | some (.str actual) => decide (actual = value)
  | _ => false

/-- The only ignored fields are the three explicitly labelled floating values.
Their JSON numeric shapes are checked; none contributes to an exact equation. -/
def floatingGuard (raw : Json) : Bool :=
  hasKeys raw ["evidence","entropy","modular_pair","positive_eigenvalues","warning"] &&
  exactTextAt raw "evidence" floatingLabel && exactTextAt raw "warning" floatingWarning &&
  ((field? raw "entropy").map numberLabel?).getD false &&
  ((field? raw "modular_pair").map numberLabel?).getD false &&
  ((field? raw "positive_eigenvalues").map numberListLabel?).getD false

def rowShapeGuard (raw : Json) : Bool :=
  hasKeys raw rowKeys &&
  match field? raw "entropy" with
  | none => false
  | some entropy =>
      match field? entropy "floating_diagnostic" with
      | none => hasKeys entropy entropyKeys && exactTextAt entropy "evidence" diagonalLabel
      | some diagnostic => hasKeys entropy (entropyKeys ++ ["floating_diagnostic"]) &&
          exactTextAt entropy "evidence" coherentLabel && floatingGuard diagnostic

def summaryShapeGuard (raw : Json) : Bool :=
  hasKeys raw summaryKeys &&
    ((field? raw "controls").map (fun controls => hasKeys controls controlKeys)).getD false

def RowDenotes (raw : Json) (r : Row) : Prop :=
  rowShapeGuard raw = true ∧ List.Forall₂ (FieldParsed raw) rowSchema (rowAtoms r)

def SummaryDenotes (raw : Json) (r : Summary) : Prop :=
  summaryShapeGuard raw = true ∧ List.Forall₂ (FieldParsed raw) summarySchema (summaryAtoms r)

def row? (raw : Json) : Option Row :=
  if rowShapeGuard raw = true then do
    let atoms ← readFields? raw rowSchema
    assembleRow? atoms
  else none

def summary? (raw : Json) : Option Summary :=
  if summaryShapeGuard raw = true then do
    let atoms ← readFields? raw summarySchema
    assembleSummary? atoms
  else none

theorem row_sound {raw : Json} {r : Row} (h : row? raw = some r) : RowDenotes raw r := by
  unfold row? at h
  split_ifs at h with hg
  cases hp : readFields? raw rowSchema with
  | none => simp [hp] at h
  | some atoms =>
      have ha : assembleRow? atoms = some r := by simpa [hp] using h
      have he := assembleRow_sound ha
      subst atoms
      exact ⟨hg, (readFields_iff _ _ _).mp hp⟩

theorem row_complete {raw : Json} {r : Row} (h : RowDenotes raw r) : row? raw = some r := by
  have hp := (readFields_iff _ _ _).mpr h.2
  simp only [row?, if_pos h.1, hp]
  change assembleRow? (rowAtoms r) = some r
  exact assembleRow_complete r

theorem summary_sound {raw : Json} {r : Summary} (h : summary? raw = some r) : SummaryDenotes raw r := by
  unfold summary? at h
  split_ifs at h with hg
  cases hp : readFields? raw summarySchema with
  | none => simp [hp] at h
  | some atoms =>
      have ha : assembleSummary? atoms = some r := by simpa [hp] using h
      have he := assembleSummary_sound ha
      subst atoms
      exact ⟨hg, (readFields_iff _ _ _).mp hp⟩

theorem summary_complete {raw : Json} {r : Summary} (h : SummaryDenotes raw r) : summary? raw = some r := by
  have hp := (readFields_iff _ _ _).mpr h.2
  simp only [summary?, if_pos h.1, hp]
  change assembleSummary? (summaryAtoms r) = some r
  exact assembleSummary_complete r

end SixBirdsQGGR.Q5Report
end P4140_Part01

section P4140_Part02

namespace SixBirdsQGGR.Q5Report

-- Actual typed report values, transcribed from regions.json; not synthetic expected JSON.
def reference001 : Row := ⟨1, ["L0"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (475242/823543), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((504283442323/500000000000), (1008566884647/1000000000000)), ((8754398669/500000000000), (17508797339/1000000000000)), 3, 1, 3, 0, (0, 0), none⟩
def reference002 : Row := ⟨2, ["L1"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (21486534/13845841), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((193889901533/250000000000), (775559606133/1000000000000)), ((-10687763961/1000000000000), (-267194099/25000000000)), 3, 2, 3, 0, (0, 0), none⟩
def reference003 : Row := ⟨3, ["L0", "L1"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (83036932906680/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 3, 9, 0, (0, 0), none⟩
def reference004 : Row := ⟨4, ["L2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (2129262/32166277), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((543796794819/500000000000), (1087593589639/1000000000000)), ((3009121493/500000000000), (6018242987/1000000000000)), 3, 4, 3, 0, (0, 0), none⟩
def reference005 : Row := ⟨5, ["L0", "L2"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (52132828619304/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 5, 9, 0, (0, 0), none⟩
def reference006 : Row := ⟨6, ["L1", "L2"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (2207620142897688/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 6, 9, 0, (0, 0), none⟩
def reference007 : Row := ⟨7, ["L0", "L1", "L2"], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 7, 27, 0, (0, 0), none⟩
def reference008 : Row := ⟨8, ["L3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (603959452261469826/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((274584786739/250000000000), (1098339146957/1000000000000)), ((3741893/20000000000), (187094651/1000000000000)), 3, 8, 3, 0, (0, 0), none⟩
def reference009 : Row := ⟨9, ["L0", "L3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (657436878996886130760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 9, 9, 0, (0, 0), none⟩
def reference010 : Row := ⟨10, ["L1", "L3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1718184147049211378760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 10, 9, 0, (0, 0), none⟩
def reference011 : Row := ⟨11, ["L0", "L1", "L3"], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 11, 27, 0, (0, 0), none⟩
def reference012 : Row := ⟨12, ["L2", "L3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (240691222290712654152/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 12, 9, 0, (0, 0), none⟩
def reference013 : Row := ⟨13, ["L0", "L2", "L3"], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 13, 27, 0, (0, 0), none⟩
def reference014 : Row := ⟨14, ["L1", "L2", "L3"], [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 14, 27, 0, (0, 0), none⟩
def reference015 : Row := ⟨15, ["L0", "L1", "L2", "L3"], [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [1], true, ((5161228281/500000000000), (11714430439/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 15, 81, 54, ((3209819091/250000000000), (2567855273/200000000000)), some "exact bridge factorization and both isometries"⟩
def reference016 : Row := ⟨16, ["R0"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (475242/823543), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((504283442323/500000000000), (1008566884647/1000000000000)), ((8754398669/500000000000), (17508797339/1000000000000)), 3, 16, 3, 0, (0, 0), none⟩
def reference017 : Row := ⟨17, ["L0", "R0"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (19100952/823543), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((504283442323/500000000000), (1008566884647/1000000000000)), ((8754398669/500000000000), (17508797339/1000000000000)), 3, 17, 9, 6, (0, 0), none⟩
def reference018 : Row := ⟨18, ["L1", "R0"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (83036932906680/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 18, 9, 0, (0, 0), none⟩
def reference019 : Row := ⟨19, ["L0", "L1", "R0"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1363075249631922/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 19, 27, 18, (0, 0), none⟩
def reference020 : Row := ⟨20, ["L2", "R0"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (52132828619304/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 20, 9, 0, (0, 0), none⟩
def reference021 : Row := ⟨21, ["L0", "L2", "R0"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1899672319581930/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 21, 27, 18, (0, 0), none⟩
def reference022 : Row := ⟨22, ["L1", "L2", "R0"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 22, 27, 0, (0, 0), none⟩
def reference023 : Row := ⟨23, ["L0", "L1", "L2", "R0"], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 23, 81, 54, (0, 0), none⟩
def reference024 : Row := ⟨24, ["L3", "R0"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (657436878996886130760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 24, 9, 0, (0, 0), none⟩
def reference025 : Row := ⟨25, ["L0", "L3", "R0"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (25723087096516369997994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 25, 27, 18, (0, 0), none⟩
def reference026 : Row := ⟨26, ["L1", "L3", "R0"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 26, 27, 0, (0, 0), none⟩
def reference027 : Row := ⟨27, ["L0", "L1", "L3", "R0"], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 27, 81, 54, (0, 0), none⟩
def reference028 : Row := ⟨28, ["L2", "L3", "R0"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 28, 27, 0, (0, 0), none⟩
def reference029 : Row := ⟨29, ["L0", "L2", "L3", "R0"], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 29, 81, 54, (0, 0), none⟩
def reference030 : Row := ⟨30, ["L1", "L2", "L3", "R0"], [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 30, 81, 54, (0, 0), none⟩
def reference031 : Row := ⟨31, ["L0", "L1", "L2", "L3", "R0"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 31, 243, 216, (0, 0), none⟩
def reference032 : Row := ⟨32, ["R1"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (21486534/13845841), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((193889901533/250000000000), (775559606133/1000000000000)), ((-10687763961/1000000000000), (-267194099/25000000000)), 3, 32, 3, 0, (0, 0), none⟩
def reference033 : Row := ⟨33, ["L0", "R1"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (83036932906680/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 33, 9, 0, (0, 0), none⟩
def reference034 : Row := ⟨34, ["L1", "R1"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (442603944/13845841), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((193889901533/250000000000), (775559606133/1000000000000)), ((-10687763961/1000000000000), (-267194099/25000000000)), 3, 34, 9, 6, (0, 0), none⟩
def reference035 : Row := ⟨35, ["L0", "L1", "R1"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1363075249631922/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 35, 27, 18, (0, 0), none⟩
def reference036 : Row := ⟨36, ["L2", "R1"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (2207620142897688/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 36, 9, 0, (0, 0), none⟩
def reference037 : Row := ⟨37, ["L0", "L2", "R1"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 37, 27, 0, (0, 0), none⟩
def reference038 : Row := ⟨38, ["L1", "L2", "R1"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (43918515758892870/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 38, 27, 18, (0, 0), none⟩
def reference039 : Row := ⟨39, ["L0", "L1", "L2", "R1"], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 39, 81, 54, (0, 0), none⟩
def reference040 : Row := ⟨40, ["L3", "R1"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1718184147049211378760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 40, 9, 0, (0, 0), none⟩
def reference041 : Row := ⟨41, ["L0", "L3", "R1"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 41, 27, 0, (0, 0), none⟩
def reference042 : Row := ⟨42, ["L1", "L3", "R1"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (35269812508987297229994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 42, 27, 18, (0, 0), none⟩
def reference043 : Row := ⟨43, ["L0", "L1", "L3", "R1"], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 43, 81, 54, (0, 0), none⟩
def reference044 : Row := ⟨44, ["L2", "L3", "R1"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 44, 27, 0, (0, 0), none⟩
def reference045 : Row := ⟨45, ["L0", "L2", "L3", "R1"], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 45, 81, 54, (0, 0), none⟩
def reference046 : Row := ⟨46, ["L1", "L2", "L3", "R1"], [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 46, 81, 54, (0, 0), none⟩
def reference047 : Row := ⟨47, ["L0", "L1", "L2", "L3", "R1"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 47, 243, 216, (0, 0), none⟩
def reference048 : Row := ⟨48, ["R0", "R1"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (83036932906680/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 48, 9, 0, (0, 0), none⟩
def reference049 : Row := ⟨49, ["L0", "R0", "R1"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1363075249631922/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 49, 27, 18, (0, 0), none⟩
def reference050 : Row := ⟨50, ["L1", "R0", "R1"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1363075249631922/11402645434663), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 50, 27, 18, (0, 0), none⟩
def reference051 : Row := ⟨51, ["L0", "L1", "R0", "R1"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (25254644647434480/11402645434663), "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL", ((536510202001/500000000000), (1073020404003/1000000000000)), ((371461609/100000000000), (3714616091/1000000000000)), 3, 51, 81, 78, (0, 0), none⟩
def reference052 : Row := ⟨52, ["L2", "R0", "R1"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 52, 27, 0, (0, 0), none⟩
def reference053 : Row := ⟨53, ["L0", "L2", "R0", "R1"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 53, 81, 54, (0, 0), none⟩
def reference054 : Row := ⟨54, ["L1", "L2", "R0", "R1"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 54, 81, 54, (0, 0), none⟩
def reference055 : Row := ⟨55, ["L0", "L1", "L2", "R0", "R1"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (21972376186160808708522/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 200, 243, 234, (0, 0), none⟩
def reference056 : Row := ⟨56, ["L3", "R0", "R1"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 56, 27, 0, (0, 0), none⟩
def reference057 : Row := ⟨57, ["L0", "L3", "R0", "R1"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 57, 81, 54, (0, 0), none⟩
def reference058 : Row := ⟨58, ["L1", "L3", "R0", "R1"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 58, 81, 54, (0, 0), none⟩
def reference059 : Row := ⟨59, ["L0", "L1", "L3", "R0", "R1"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (21972376186160808708522/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 196, 243, 234, (0, 0), none⟩
def reference060 : Row := ⟨60, ["L2", "L3", "R0", "R1"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 60, 81, 54, (0, 0), none⟩
def reference061 : Row := ⟨61, ["L0", "L2", "L3", "R0", "R1"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 61, 243, 216, (0, 0), none⟩
def reference062 : Row := ⟨62, ["L1", "L2", "L3", "R0", "R1"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 62, 243, 216, (0, 0), none⟩
def reference063 : Row := ⟨63, ["L0", "L1", "L2", "L3", "R0", "R1"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (240691222290712654152/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 192, 729, 720, (0, 0), none⟩
def reference064 : Row := ⟨64, ["R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (2129262/32166277), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((543796794819/500000000000), (1087593589639/1000000000000)), ((3009121493/500000000000), (6018242987/1000000000000)), 3, 64, 3, 0, (0, 0), none⟩
def reference065 : Row := ⟨65, ["L0", "R2"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (52132828619304/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 65, 9, 0, (0, 0), none⟩
def reference066 : Row := ⟨66, ["L1", "R2"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (2207620142897688/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 66, 9, 0, (0, 0), none⟩
def reference067 : Row := ⟨67, ["L0", "L1", "R2"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 67, 27, 0, (0, 0), none⟩
def reference068 : Row := ⟨68, ["L2", "R2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (598156344/32166277), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((543796794819/500000000000), (1087593589639/1000000000000)), ((3009121493/500000000000), (6018242987/1000000000000)), 3, 68, 9, 6, (0, 0), none⟩
def reference069 : Row := ⟨69, ["L0", "L2", "R2"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1899672319581930/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 69, 27, 18, (0, 0), none⟩
def reference070 : Row := ⟨70, ["L1", "L2", "R2"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (43918515758892870/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 70, 27, 18, (0, 0), none⟩
def reference071 : Row := ⟨71, ["L0", "L1", "L2", "R2"], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 71, 81, 54, (0, 0), none⟩
def reference072 : Row := ⟨72, ["L3", "R2"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (240691222290712654152/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 72, 9, 0, (0, 0), none⟩
def reference073 : Row := ⟨73, ["L0", "L3", "R2"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 73, 27, 0, (0, 0), none⟩
def reference074 : Row := ⟨74, ["L1", "L3", "R2"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 74, 27, 0, (0, 0), none⟩
def reference075 : Row := ⟨75, ["L0", "L1", "L3", "R2"], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 75, 81, 54, (0, 0), none⟩
def reference076 : Row := ⟨76, ["L2", "L3", "R2"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (21972376186160808708522/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 76, 27, 18, (0, 0), none⟩
def reference077 : Row := ⟨77, ["L0", "L2", "L3", "R2"], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 77, 81, 54, (0, 0), none⟩
def reference078 : Row := ⟨78, ["L1", "L2", "L3", "R2"], [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 78, 81, 54, (0, 0), none⟩
def reference079 : Row := ⟨79, ["L0", "L1", "L2", "L3", "R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 79, 243, 216, (0, 0), none⟩
def reference080 : Row := ⟨80, ["R0", "R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (52132828619304/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 80, 9, 0, (0, 0), none⟩
def reference081 : Row := ⟨81, ["L0", "R0", "R2"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1899672319581930/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 81, 27, 18, (0, 0), none⟩
def reference082 : Row := ⟨82, ["L1", "R0", "R2"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 82, 27, 0, (0, 0), none⟩
def reference083 : Row := ⟨83, ["L0", "L1", "R0", "R2"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 83, 81, 54, (0, 0), none⟩
def reference084 : Row := ⟨84, ["L2", "R0", "R2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1899672319581930/26490312259411), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 84, 27, 18, (0, 0), none⟩
def reference085 : Row := ⟨85, ["L0", "L2", "R0", "R2"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (55911545258185152/26490312259411), "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL", ((548777334823/500000000000), (1097554669647/1000000000000)), ((197423579/250000000000), (789694317/1000000000000)), 3, 85, 81, 78, (0, 0), none⟩
def reference086 : Row := ⟨86, ["L1", "L2", "R0", "R2"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 86, 81, 54, (0, 0), none⟩
def reference087 : Row := ⟨87, ["L0", "L1", "L2", "R0", "R2"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (35269812508987297229994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 168, 243, 234, (0, 0), none⟩
def reference088 : Row := ⟨88, ["L3", "R0", "R2"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 88, 27, 0, (0, 0), none⟩
def reference089 : Row := ⟨89, ["L0", "L3", "R0", "R2"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 89, 81, 54, (0, 0), none⟩
def reference090 : Row := ⟨90, ["L1", "L3", "R0", "R2"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 90, 81, 54, (0, 0), none⟩
def reference091 : Row := ⟨91, ["L0", "L1", "L3", "R0", "R2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 91, 243, 216, (0, 0), none⟩
def reference092 : Row := ⟨92, ["L2", "L3", "R0", "R2"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 92, 81, 54, (0, 0), none⟩
def reference093 : Row := ⟨93, ["L0", "L2", "L3", "R0", "R2"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (35269812508987297229994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 162, 243, 234, (0, 0), none⟩
def reference094 : Row := ⟨94, ["L1", "L2", "L3", "R0", "R2"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 94, 243, 216, (0, 0), none⟩
def reference095 : Row := ⟨95, ["L0", "L1", "L2", "L3", "R0", "R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1718184147049211378760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 160, 729, 720, (0, 0), none⟩
def reference096 : Row := ⟨96, ["R1", "R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (2207620142897688/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 96, 9, 0, (0, 0), none⟩
def reference097 : Row := ⟨97, ["L0", "R1", "R2"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 97, 27, 0, (0, 0), none⟩
def reference098 : Row := ⟨98, ["L1", "R1", "R2"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (43918515758892870/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 98, 27, 18, (0, 0), none⟩
def reference099 : Row := ⟨99, ["L0", "L1", "R1", "R2"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 99, 81, 54, (0, 0), none⟩
def reference100 : Row := ⟨100, ["L2", "R1", "R2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (43918515758892870/445369156903957), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 100, 27, 18, (0, 0), none⟩
def reference101 : Row := ⟨101, ["L0", "L2", "R1", "R2"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 101, 81, 54, (0, 0), none⟩
def reference102 : Row := ⟨102, ["L1", "L2", "R1", "R2"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (943506125373219264/445369156903957), "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL", ((136975384221/125000000000), (1095803073769/1000000000000)), ((1354023497/1000000000000), (677011749/500000000000)), 3, 102, 81, 78, (0, 0), none⟩
def reference103 : Row := ⟨103, ["L0", "L1", "L2", "R1", "R2"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (25723087096516369997994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 152, 243, 234, (0, 0), none⟩
def reference104 : Row := ⟨104, ["L3", "R1", "R2"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 104, 27, 0, (0, 0), none⟩
def reference105 : Row := ⟨105, ["L0", "L3", "R1", "R2"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 105, 81, 54, (0, 0), none⟩
def reference106 : Row := ⟨106, ["L1", "L3", "R1", "R2"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 106, 81, 54, (0, 0), none⟩
def reference107 : Row := ⟨107, ["L0", "L1", "L3", "R1", "R2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 107, 243, 216, (0, 0), none⟩
def reference108 : Row := ⟨108, ["L2", "L3", "R1", "R2"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 108, 81, 54, (0, 0), none⟩
def reference109 : Row := ⟨109, ["L0", "L2", "L3", "R1", "R2"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 109, 243, 216, (0, 0), none⟩
def reference110 : Row := ⟨110, ["L1", "L2", "L3", "R1", "R2"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (25723087096516369997994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 145, 243, 234, (0, 0), none⟩
def reference111 : Row := ⟨111, ["L0", "L1", "L2", "L3", "R1", "R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (657436878996886130760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 144, 729, 720, (0, 0), none⟩
def reference112 : Row := ⟨112, ["R0", "R1", "R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 112, 27, 0, (0, 0), none⟩
def reference113 : Row := ⟨113, ["L0", "R0", "R1", "R2"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 113, 81, 54, (0, 0), none⟩
def reference114 : Row := ⟨114, ["L1", "R0", "R1", "R2"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 114, 81, 54, (0, 0), none⟩
def reference115 : Row := ⟨115, ["L0", "L1", "R0", "R1", "R2"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (21972376186160808708522/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 140, 243, 234, (0, 0), none⟩
def reference116 : Row := ⟨116, ["L2", "R0", "R1", "R2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 116, 81, 54, (0, 0), none⟩
def reference117 : Row := ⟨117, ["L0", "L2", "R0", "R1", "R2"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (35269812508987297229994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 138, 243, 234, (0, 0), none⟩
def reference118 : Row := ⟨118, ["L1", "L2", "R0", "R1", "R2"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (25723087096516369997994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 137, 243, 234, (0, 0), none⟩
def reference119 : Row := ⟨119, ["L0", "L1", "L2", "R0", "R1", "R2"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (6607487363585151502152/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((274584786739/250000000000), (1098339146957/1000000000000)), ((3741893/20000000000), (187094651/1000000000000)), 3, 136, 729, 726, (0, 0), none⟩
def reference120 : Row := ⟨120, ["L3", "R0", "R1", "R2"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 120, 81, 54, (0, 0), none⟩
def reference121 : Row := ⟨121, ["L0", "L3", "R0", "R1", "R2"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 121, 243, 216, (0, 0), none⟩
def reference122 : Row := ⟨122, ["L1", "L3", "R0", "R1", "R2"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 122, 243, 216, (0, 0), none⟩
def reference123 : Row := ⟨123, ["L0", "L1", "L3", "R0", "R1", "R2"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (240691222290712654152/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 132, 729, 720, (0, 0), none⟩
def reference124 : Row := ⟨124, ["L2", "L3", "R0", "R1", "R2"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 124, 243, 216, (0, 0), none⟩
def reference125 : Row := ⟨125, ["L0", "L2", "L3", "R0", "R1", "R2"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1718184147049211378760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 130, 729, 720, (0, 0), none⟩
def reference126 : Row := ⟨126, ["L1", "L2", "L3", "R0", "R1", "R2"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (657436878996886130760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 129, 729, 720, (0, 0), none⟩
def reference127 : Row := ⟨127, ["L0", "L1", "L2", "L3", "R0", "R1", "R2"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (603959452261469826/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((274584786739/250000000000), (1098339146957/1000000000000)), ((3741893/20000000000), (187094651/1000000000000)), 3, 128, 2187, 2184, (0, 0), none⟩
def reference128 : Row := ⟨128, ["R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (603959452261469826/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((274584786739/250000000000), (1098339146957/1000000000000)), ((3741893/20000000000), (187094651/1000000000000)), 3, 128, 3, 0, (0, 0), none⟩
def reference129 : Row := ⟨129, ["L0", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (657436878996886130760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 129, 9, 0, (0, 0), none⟩
def reference130 : Row := ⟨130, ["L1", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1718184147049211378760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 130, 9, 0, (0, 0), none⟩
def reference131 : Row := ⟨131, ["L0", "L1", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 131, 27, 0, (0, 0), none⟩
def reference132 : Row := ⟨132, ["L2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (240691222290712654152/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 132, 9, 0, (0, 0), none⟩
def reference133 : Row := ⟨133, ["L0", "L2", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 133, 27, 0, (0, 0), none⟩
def reference134 : Row := ⟨134, ["L1", "L2", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 134, 27, 0, (0, 0), none⟩
def reference135 : Row := ⟨135, ["L0", "L1", "L2", "R3"], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 135, 81, 54, (0, 0), none⟩
def reference136 : Row := ⟨136, ["L3", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (6607487363585151502152/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((274584786739/250000000000), (1098339146957/1000000000000)), ((3741893/20000000000), (187094651/1000000000000)), 3, 136, 9, 6, (0, 0), none⟩
def reference137 : Row := ⟨137, ["L0", "L3", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (25723087096516369997994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 137, 27, 18, (0, 0), none⟩
def reference138 : Row := ⟨138, ["L1", "L3", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (35269812508987297229994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 138, 27, 18, (0, 0), none⟩
def reference139 : Row := ⟨139, ["L0", "L1", "L3", "R3"], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 139, 81, 54, (0, 0), none⟩
def reference140 : Row := ⟨140, ["L2", "L3", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (21972376186160808708522/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 140, 27, 18, (0, 0), none⟩
def reference141 : Row := ⟨141, ["L0", "L2", "L3", "R3"], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 141, 81, 54, (0, 0), none⟩
def reference142 : Row := ⟨142, ["L1", "L2", "L3", "R3"], [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 142, 81, 54, (0, 0), none⟩
def reference143 : Row := ⟨143, ["L0", "L1", "L2", "L3", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 143, 243, 216, (0, 0), none⟩
def reference144 : Row := ⟨144, ["R0", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (657436878996886130760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 144, 9, 0, (0, 0), none⟩
def reference145 : Row := ⟨145, ["L0", "R0", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (25723087096516369997994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 145, 27, 18, (0, 0), none⟩
def reference146 : Row := ⟨146, ["L1", "R0", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 146, 27, 0, (0, 0), none⟩
def reference147 : Row := ⟨147, ["L0", "L1", "R0", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 147, 81, 54, (0, 0), none⟩
def reference148 : Row := ⟨148, ["L2", "R0", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 148, 27, 0, (0, 0), none⟩
def reference149 : Row := ⟨149, ["L0", "L2", "R0", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 149, 81, 54, (0, 0), none⟩
def reference150 : Row := ⟨150, ["L1", "L2", "R0", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 150, 81, 54, (0, 0), none⟩
def reference151 : Row := ⟨151, ["L0", "L1", "L2", "R0", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 151, 243, 216, (0, 0), none⟩
def reference152 : Row := ⟨152, ["L3", "R0", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (25723087096516369997994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 152, 27, 18, (0, 0), none⟩
def reference153 : Row := ⟨153, ["L0", "L3", "R0", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (943506125373219264/445369156903957), "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL", ((136975384221/125000000000), (1095803073769/1000000000000)), ((1354023497/1000000000000), (677011749/500000000000)), 3, 102, 81, 78, (0, 0), none⟩
def reference154 : Row := ⟨154, ["L1", "L3", "R0", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 154, 81, 54, (0, 0), none⟩
def reference155 : Row := ⟨155, ["L0", "L1", "L3", "R0", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (43918515758892870/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 100, 243, 234, (0, 0), none⟩
def reference156 : Row := ⟨156, ["L2", "L3", "R0", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 156, 81, 54, (0, 0), none⟩
def reference157 : Row := ⟨157, ["L0", "L2", "L3", "R0", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (43918515758892870/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 98, 243, 234, (0, 0), none⟩
def reference158 : Row := ⟨158, ["L1", "L2", "L3", "R0", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 158, 243, 216, (0, 0), none⟩
def reference159 : Row := ⟨159, ["L0", "L1", "L2", "L3", "R0", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (2207620142897688/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 96, 729, 720, (0, 0), none⟩
def reference160 : Row := ⟨160, ["R1", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (1718184147049211378760/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 160, 9, 0, (0, 0), none⟩
def reference161 : Row := ⟨161, ["L0", "R1", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 161, 27, 0, (0, 0), none⟩
def reference162 : Row := ⟨162, ["L1", "R1", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (35269812508987297229994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 162, 27, 18, (0, 0), none⟩
def reference163 : Row := ⟨163, ["L0", "L1", "R1", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 163, 81, 54, (0, 0), none⟩
def reference164 : Row := ⟨164, ["L2", "R1", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 164, 27, 0, (0, 0), none⟩
def reference165 : Row := ⟨165, ["L0", "L2", "R1", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 165, 81, 54, (0, 0), none⟩
def reference166 : Row := ⟨166, ["L1", "L2", "R1", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 166, 81, 54, (0, 0), none⟩
def reference167 : Row := ⟨167, ["L0", "L1", "L2", "R1", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 167, 243, 216, (0, 0), none⟩
def reference168 : Row := ⟨168, ["L3", "R1", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (35269812508987297229994/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 168, 27, 18, (0, 0), none⟩
def reference169 : Row := ⟨169, ["L0", "L3", "R1", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 169, 81, 54, (0, 0), none⟩
def reference170 : Row := ⟨170, ["L1", "L3", "R1", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (55911545258185152/26490312259411), "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL", ((548777334823/500000000000), (1097554669647/1000000000000)), ((197423579/250000000000), (789694317/1000000000000)), 3, 85, 81, 78, (0, 0), none⟩
def reference171 : Row := ⟨171, ["L0", "L1", "L3", "R1", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1899672319581930/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 84, 243, 234, (0, 0), none⟩
def reference172 : Row := ⟨172, ["L2", "L3", "R1", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 172, 81, 54, (0, 0), none⟩
def reference173 : Row := ⟨173, ["L0", "L2", "L3", "R1", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 173, 243, 216, (0, 0), none⟩
def reference174 : Row := ⟨174, ["L1", "L2", "L3", "R1", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1899672319581930/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 81, 243, 234, (0, 0), none⟩
def reference175 : Row := ⟨175, ["L0", "L1", "L2", "L3", "R1", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (52132828619304/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 80, 729, 720, (0, 0), none⟩
def reference176 : Row := ⟨176, ["R0", "R1", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 176, 27, 0, (0, 0), none⟩
def reference177 : Row := ⟨177, ["L0", "R0", "R1", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 177, 81, 54, (0, 0), none⟩
def reference178 : Row := ⟨178, ["L1", "R0", "R1", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 178, 81, 54, (0, 0), none⟩
def reference179 : Row := ⟨179, ["L0", "L1", "R0", "R1", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (21972376186160808708522/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 76, 243, 234, (0, 0), none⟩
def reference180 : Row := ⟨180, ["L2", "R0", "R1", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 180, 81, 54, (0, 0), none⟩
def reference181 : Row := ⟨181, ["L0", "L2", "R0", "R1", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 181, 243, 216, (0, 0), none⟩
def reference182 : Row := ⟨182, ["L1", "L2", "R0", "R1", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 182, 243, 216, (0, 0), none⟩
def reference183 : Row := ⟨183, ["L0", "L1", "L2", "R0", "R1", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (240691222290712654152/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 72, 729, 720, (0, 0), none⟩
def reference184 : Row := ⟨184, ["L3", "R0", "R1", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 184, 81, 54, (0, 0), none⟩
def reference185 : Row := ⟨185, ["L0", "L3", "R0", "R1", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (43918515758892870/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 70, 243, 234, (0, 0), none⟩
def reference186 : Row := ⟨186, ["L1", "L3", "R0", "R1", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1899672319581930/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 69, 243, 234, (0, 0), none⟩
def reference187 : Row := ⟨187, ["L0", "L1", "L3", "R0", "R1", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (598156344/32166277), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((543796794819/500000000000), (1087593589639/1000000000000)), ((3009121493/500000000000), (6018242987/1000000000000)), 3, 68, 729, 726, (0, 0), none⟩
def reference188 : Row := ⟨188, ["L2", "L3", "R0", "R1", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 188, 243, 216, (0, 0), none⟩
def reference189 : Row := ⟨189, ["L0", "L2", "L3", "R0", "R1", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (2207620142897688/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 66, 729, 720, (0, 0), none⟩
def reference190 : Row := ⟨190, ["L1", "L2", "L3", "R0", "R1", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (52132828619304/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 65, 729, 720, (0, 0), none⟩
def reference191 : Row := ⟨191, ["L0", "L1", "L2", "L3", "R0", "R1", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (2129262/32166277), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((543796794819/500000000000), (1087593589639/1000000000000)), ((3009121493/500000000000), (6018242987/1000000000000)), 3, 64, 2187, 2184, (0, 0), none⟩
def reference192 : Row := ⟨192, ["R2", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (240691222290712654152/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 192, 9, 0, (0, 0), none⟩
def reference193 : Row := ⟨193, ["L0", "R2", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 193, 27, 0, (0, 0), none⟩
def reference194 : Row := ⟨194, ["L1", "R2", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 194, 27, 0, (0, 0), none⟩
def reference195 : Row := ⟨195, ["L0", "L1", "R2", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 195, 81, 54, (0, 0), none⟩
def reference196 : Row := ⟨196, ["L2", "R2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (21972376186160808708522/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 196, 27, 18, (0, 0), none⟩
def reference197 : Row := ⟨197, ["L0", "L2", "R2", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 197, 81, 54, (0, 0), none⟩
def reference198 : Row := ⟨198, ["L1", "L2", "R2", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 198, 81, 54, (0, 0), none⟩
def reference199 : Row := ⟨199, ["L0", "L1", "L2", "R2", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 199, 243, 216, (0, 0), none⟩
def reference200 : Row := ⟨200, ["L3", "R2", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (21972376186160808708522/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 200, 27, 18, (0, 0), none⟩
def reference201 : Row := ⟨201, ["L0", "L3", "R2", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 201, 81, 54, (0, 0), none⟩
def reference202 : Row := ⟨202, ["L1", "L3", "R2", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 202, 81, 54, (0, 0), none⟩
def reference203 : Row := ⟨203, ["L0", "L1", "L3", "R2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 203, 243, 216, (0, 0), none⟩
def reference204 : Row := ⟨204, ["L2", "L3", "R2", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 31], false, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (25254644647434480/11402645434663), "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL", ((536510202001/500000000000), (1073020404003/1000000000000)), ((371461609/100000000000), (3714616091/1000000000000)), 3, 51, 81, 78, (0, 0), none⟩
def reference205 : Row := ⟨205, ["L0", "L2", "L3", "R2", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1363075249631922/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 50, 243, 234, (0, 0), none⟩
def reference206 : Row := ⟨206, ["L1", "L2", "L3", "R2", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1363075249631922/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 49, 243, 234, (0, 0), none⟩
def reference207 : Row := ⟨207, ["L0", "L1", "L2", "L3", "R2", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (83036932906680/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 48, 729, 720, (0, 0), none⟩
def reference208 : Row := ⟨208, ["R0", "R2", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 208, 27, 0, (0, 0), none⟩
def reference209 : Row := ⟨209, ["L0", "R0", "R2", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 209, 81, 54, (0, 0), none⟩
def reference210 : Row := ⟨210, ["L1", "R0", "R2", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 210, 81, 54, (0, 0), none⟩
def reference211 : Row := ⟨211, ["L0", "L1", "R0", "R2", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 211, 243, 216, (0, 0), none⟩
def reference212 : Row := ⟨212, ["L2", "R0", "R2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 212, 81, 54, (0, 0), none⟩
def reference213 : Row := ⟨213, ["L0", "L2", "R0", "R2", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (35269812508987297229994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 42, 243, 234, (0, 0), none⟩
def reference214 : Row := ⟨214, ["L1", "L2", "R0", "R2", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 214, 243, 216, (0, 0), none⟩
def reference215 : Row := ⟨215, ["L0", "L1", "L2", "R0", "R2", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1718184147049211378760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 40, 729, 720, (0, 0), none⟩
def reference216 : Row := ⟨216, ["L3", "R0", "R2", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 216, 81, 54, (0, 0), none⟩
def reference217 : Row := ⟨217, ["L0", "L3", "R0", "R2", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (43918515758892870/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 38, 243, 234, (0, 0), none⟩
def reference218 : Row := ⟨218, ["L1", "L3", "R0", "R2", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 218, 243, 216, (0, 0), none⟩
def reference219 : Row := ⟨219, ["L0", "L1", "L3", "R0", "R2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (2207620142897688/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 36, 729, 720, (0, 0), none⟩
def reference220 : Row := ⟨220, ["L2", "L3", "R0", "R2", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1363075249631922/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 35, 243, 234, (0, 0), none⟩
def reference221 : Row := ⟨221, ["L0", "L2", "L3", "R0", "R2", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (442603944/13845841), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((193889901533/250000000000), (775559606133/1000000000000)), ((-10687763961/1000000000000), (-267194099/25000000000)), 3, 34, 729, 726, (0, 0), none⟩
def reference222 : Row := ⟨222, ["L1", "L2", "L3", "R0", "R2", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (83036932906680/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 33, 729, 720, (0, 0), none⟩
def reference223 : Row := ⟨223, ["L0", "L1", "L2", "L3", "R0", "R2", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (21486534/13845841), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((193889901533/250000000000), (775559606133/1000000000000)), ((-10687763961/1000000000000), (-267194099/25000000000)), 3, 32, 2187, 2184, (0, 0), none⟩
def reference224 : Row := ⟨224, ["R1", "R2", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (8408287317766308039594/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 224, 27, 0, (0, 0), none⟩
def reference225 : Row := ⟨225, ["L0", "R1", "R2", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 225, 81, 54, (0, 0), none⟩
def reference226 : Row := ⟨226, ["L1", "R1", "R2", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 226, 81, 54, (0, 0), none⟩
def reference227 : Row := ⟨227, ["L0", "L1", "R1", "R2", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 227, 243, 216, (0, 0), none⟩
def reference228 : Row := ⟨228, ["L2", "R1", "R2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 228, 81, 54, (0, 0), none⟩
def reference229 : Row := ⟨229, ["L0", "L2", "R1", "R2", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 229, 243, 216, (0, 0), none⟩
def reference230 : Row := ⟨230, ["L1", "L2", "R1", "R2", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (25723087096516369997994/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 25, 243, 234, (0, 0), none⟩
def reference231 : Row := ⟨231, ["L0", "L1", "L2", "R1", "R2", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (657436878996886130760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 24, 729, 720, (0, 0), none⟩
def reference232 : Row := ⟨232, ["L3", "R1", "R2", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 31], false, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, (135093051416529956819808/366780651584155459651), "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 232, 81, 54, (0, 0), none⟩
def reference233 : Row := ⟨233, ["L0", "L3", "R1", "R2", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 233, 243, 216, (0, 0), none⟩
def reference234 : Row := ⟨234, ["L1", "L3", "R1", "R2", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1899672319581930/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 21, 243, 234, (0, 0), none⟩
def reference235 : Row := ⟨235, ["L0", "L1", "L3", "R1", "R2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (52132828619304/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 20, 729, 720, (0, 0), none⟩
def reference236 : Row := ⟨236, ["L2", "L3", "R1", "R2", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1363075249631922/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 19, 243, 234, (0, 0), none⟩
def reference237 : Row := ⟨237, ["L0", "L2", "L3", "R1", "R2", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (83036932906680/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 18, 729, 720, (0, 0), none⟩
def reference238 : Row := ⟨238, ["L1", "L2", "L3", "R1", "R2", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (19100952/823543), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((504283442323/500000000000), (1008566884647/1000000000000)), ((8754398669/500000000000), (17508797339/1000000000000)), 3, 17, 729, 726, (0, 0), none⟩
def reference239 : Row := ⟨239, ["L0", "L1", "L2", "L3", "R1", "R2", "R3"], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (475242/823543), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((504283442323/500000000000), (1008566884647/1000000000000)), ((8754398669/500000000000), (17508797339/1000000000000)), 3, 16, 2187, 2184, (0, 0), none⟩
def reference240 : Row := ⟨240, ["R0", "R1", "R2", "R3"], [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [30], true, ((5161228281/500000000000), (11714430439/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", 0, 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 240, 81, 54, ((3209819091/250000000000), (2567855273/200000000000)), some "exact bridge factorization and both isometries"⟩
def reference241 : Row := ⟨241, ["L0", "R0", "R1", "R2", "R3"], [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 241, 243, 216, (0, 0), none⟩
def reference242 : Row := ⟨242, ["L1", "R0", "R1", "R2", "R3"], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 242, 243, 216, (0, 0), none⟩
def reference243 : Row := ⟨243, ["L0", "L1", "R0", "R1", "R2", "R3"], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (240691222290712654152/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2160613993641/1000000000000), (1080306996821/500000000000)), ((9732859077/1000000000000), (4866429539/500000000000)), 9, 12, 729, 720, (0, 0), none⟩
def reference244 : Row := ⟨244, ["L2", "R0", "R1", "R2", "R3"], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 244, 243, 216, (0, 0), none⟩
def reference245 : Row := ⟨245, ["L0", "L2", "R0", "R1", "R2", "R3"], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (1718184147049211378760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1873114275779/1000000000000), (93655713789/50000000000)), ((-1979613929/200000000000), (-2474517411/250000000000)), 9, 10, 729, 720, (0, 0), none⟩
def reference246 : Row := ⟨246, ["L1", "L2", "R0", "R1", "R2", "R3"], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (657436878996886130760/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1052184979207/500000000000), (420873991683/200000000000)), ((3772564167/200000000000), (4715705209/250000000000)), 9, 9, 729, 720, (0, 0), none⟩
def reference247 : Row := ⟨247, ["L0", "L1", "L2", "R0", "R1", "R2", "R3"], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (603959452261469826/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((274584786739/250000000000), (1098339146957/1000000000000)), ((3741893/20000000000), (187094651/1000000000000)), 3, 8, 2187, 2184, (0, 0), none⟩
def reference248 : Row := ⟨248, ["L3", "R0", "R1", "R2", "R3"], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((336135368499/500000000000), (338361064329/500000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (8408287317766308039594/366780651584155459651), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((2871720080417/1000000000000), (1435860040209/500000000000)), ((3209819091/250000000000), (2567855273/200000000000)), 27, 248, 243, 216, (0, 0), none⟩
def reference249 : Row := ⟨249, ["L0", "L3", "R0", "R1", "R2", "R3"], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (2207620142897688/445369156903957), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((1863153195771/1000000000000), (465788298943/250000000000)), ((-2334760487/500000000000), (-4669520973/1000000000000)), 9, 6, 729, 720, (0, 0), none⟩
def reference250 : Row := ⟨250, ["L1", "L3", "R0", "R1", "R2", "R3"], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (52132828619304/26490312259411), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((524040118571/250000000000), (419232094857/200000000000)), ((5881760081/250000000000), (941081613/40000000000)), 9, 5, 729, 720, (0, 0), none⟩
def reference251 : Row := ⟨251, ["L0", "L1", "L3", "R0", "R1", "R2", "R3"], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (2129262/32166277), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((543796794819/500000000000), (1087593589639/1000000000000)), ((3009121493/500000000000), (6018242987/1000000000000)), 3, 4, 2187, 2184, (0, 0), none⟩
def reference252 : Row := ⟨252, ["L2", "L3", "R0", "R1", "R2", "R3"], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (83036932906680/11402645434663), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((892063245389/500000000000), (1784126490779/1000000000000)), ((6821033377/1000000000000), (3410516689/500000000000)), 9, 3, 729, 720, (0, 0), none⟩
def reference253 : Row := ⟨253, ["L0", "L2", "L3", "R0", "R1", "R2", "R3"], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (21486534/13845841), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((193889901533/250000000000), (775559606133/1000000000000)), ((-10687763961/1000000000000), (-267194099/25000000000)), 3, 2, 2187, 2184, (0, 0), none⟩
def reference254 : Row := ⟨254, ["L1", "L2", "L3", "R0", "R1", "R2", "R3"], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [31], true, ((1873515633553/1000000000000), (1874828624847/1000000000000)), "actual normalized qutrit bond von Neumann entropy; natural log", (475242/823543), 0, "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL", ((504283442323/500000000000), (1008566884647/1000000000000)), ((8754398669/500000000000), (17508797339/1000000000000)), 3, 1, 2187, 2184, (0, 0), none⟩
def referenceChunk00 : List Row := [reference001, reference002, reference003, reference004, reference005, reference006, reference007, reference008, reference009, reference010, reference011, reference012, reference013, reference014, reference015, reference016]
theorem referenceChunk00_length : referenceChunk00.length = 16 := rfl
def referenceChunk01 : List Row := [reference017, reference018, reference019, reference020, reference021, reference022, reference023, reference024, reference025, reference026, reference027, reference028, reference029, reference030, reference031, reference032]
theorem referenceChunk01_length : referenceChunk01.length = 16 := rfl
def referenceChunk02 : List Row := [reference033, reference034, reference035, reference036, reference037, reference038, reference039, reference040, reference041, reference042, reference043, reference044, reference045, reference046, reference047, reference048]
theorem referenceChunk02_length : referenceChunk02.length = 16 := rfl
def referenceChunk03 : List Row := [reference049, reference050, reference051, reference052, reference053, reference054, reference055, reference056, reference057, reference058, reference059, reference060, reference061, reference062, reference063, reference064]
theorem referenceChunk03_length : referenceChunk03.length = 16 := rfl
def referenceChunk04 : List Row := [reference065, reference066, reference067, reference068, reference069, reference070, reference071, reference072, reference073, reference074, reference075, reference076, reference077, reference078, reference079, reference080]
theorem referenceChunk04_length : referenceChunk04.length = 16 := rfl
def referenceChunk05 : List Row := [reference081, reference082, reference083, reference084, reference085, reference086, reference087, reference088, reference089, reference090, reference091, reference092, reference093, reference094, reference095, reference096]
theorem referenceChunk05_length : referenceChunk05.length = 16 := rfl
def referenceChunk06 : List Row := [reference097, reference098, reference099, reference100, reference101, reference102, reference103, reference104, reference105, reference106, reference107, reference108, reference109, reference110, reference111, reference112]
theorem referenceChunk06_length : referenceChunk06.length = 16 := rfl
def referenceChunk07 : List Row := [reference113, reference114, reference115, reference116, reference117, reference118, reference119, reference120, reference121, reference122, reference123, reference124, reference125, reference126, reference127, reference128]
theorem referenceChunk07_length : referenceChunk07.length = 16 := rfl
def referenceChunk08 : List Row := [reference129, reference130, reference131, reference132, reference133, reference134, reference135, reference136, reference137, reference138, reference139, reference140, reference141, reference142, reference143, reference144]
theorem referenceChunk08_length : referenceChunk08.length = 16 := rfl
def referenceChunk09 : List Row := [reference145, reference146, reference147, reference148, reference149, reference150, reference151, reference152, reference153, reference154, reference155, reference156, reference157, reference158, reference159, reference160]
theorem referenceChunk09_length : referenceChunk09.length = 16 := rfl
def referenceChunk10 : List Row := [reference161, reference162, reference163, reference164, reference165, reference166, reference167, reference168, reference169, reference170, reference171, reference172, reference173, reference174, reference175, reference176]
theorem referenceChunk10_length : referenceChunk10.length = 16 := rfl
def referenceChunk11 : List Row := [reference177, reference178, reference179, reference180, reference181, reference182, reference183, reference184, reference185, reference186, reference187, reference188, reference189, reference190, reference191, reference192]
theorem referenceChunk11_length : referenceChunk11.length = 16 := rfl
def referenceChunk12 : List Row := [reference193, reference194, reference195, reference196, reference197, reference198, reference199, reference200, reference201, reference202, reference203, reference204, reference205, reference206, reference207, reference208]
theorem referenceChunk12_length : referenceChunk12.length = 16 := rfl
def referenceChunk13 : List Row := [reference209, reference210, reference211, reference212, reference213, reference214, reference215, reference216, reference217, reference218, reference219, reference220, reference221, reference222, reference223, reference224]
theorem referenceChunk13_length : referenceChunk13.length = 16 := rfl
def referenceChunk14 : List Row := [reference225, reference226, reference227, reference228, reference229, reference230, reference231, reference232, reference233, reference234, reference235, reference236, reference237, reference238, reference239, reference240]
theorem referenceChunk14_length : referenceChunk14.length = 16 := rfl
def referenceChunk15 : List Row := [reference241, reference242, reference243, reference244, reference245, reference246, reference247, reference248, reference249, reference250, reference251, reference252, reference253, reference254]
theorem referenceChunk15_length : referenceChunk15.length = 14 := rfl

def referenceRows : List Row := referenceChunk00 ++ referenceChunk01 ++ referenceChunk02 ++ referenceChunk03 ++ referenceChunk04 ++ referenceChunk05 ++ referenceChunk06 ++ referenceChunk07 ++ referenceChunk08 ++ referenceChunk09 ++ referenceChunk10 ++ referenceChunk11 ++ referenceChunk12 ++ referenceChunk13 ++ referenceChunk14 ++ referenceChunk15
def referenceChunks : List (List Row) := [referenceChunk00, referenceChunk01, referenceChunk02, referenceChunk03, referenceChunk04, referenceChunk05, referenceChunk06, referenceChunk07, referenceChunk08, referenceChunk09, referenceChunk10, referenceChunk11, referenceChunk12, referenceChunk13, referenceChunk14, referenceChunk15]

def referenceRow (i : Fin 254) : Row :=
  (referenceChunks.getD (i.val / 16) []).getD (i.val % 16) reference001

def referenceCapacities : List (ℚ × ℚ) := [((1007694111219/1000000000000), (100944053771/100000000000)), ((154980668977/200000000000), (776216336179/1000000000000)), ((1086897858229/1000000000000), (544144916053/500000000000))]
def referenceSummary : Summary := ⟨"PASS", "EXACT_PYTHON_CERTIFICATES_WITH_LABELLED_FLOATING_DIAGNOSTICS", 254, 8128, 248, 6, 0, 2, 252, 68, ((-1/100), (1/100)), true, [((1007694111219/1000000000000), (100944053771/100000000000)), ((154980668977/200000000000), (776216336179/1000000000000)), ((1086897858229/1000000000000), (544144916053/500000000000))], [1, 3, 17], 252, true, "3*log(3)/8", 2, true, false⟩

end SixBirdsQGGR.Q5Report
end P4140_Part02

section P4140_Part03

namespace SixBirdsQGGR.Q5Report
open Lean SixBirdsQGGR.Certificates
open scoped BigOperators Matrix ComplexOrder

def label : Fin 8 → String := !["L0","L1","L2","L3","R0","R1","R2","R3"]

theorem label_injective : Function.Injective label := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [label]

theorem label_mem_map (xs : List (Fin 8)) (j : Fin 8) :
    label j ∈ xs.map label ↔ j ∈ xs := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := List.mem_map.mp h
    exact label_injective he ▸ hk
  · intro h; exact List.mem_map.mpr ⟨j,h,rfl⟩

theorem val_mem_map {n : ℕ} (xs : List (Fin n)) (j : Fin n) :
    j.val ∈ xs.map Fin.val ↔ j ∈ xs := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := List.mem_map.mp h
    exact Fin.ext he ▸ hk
  · intro h; exact List.mem_map.mpr ⟨j,h,rfl⟩

theorem getD_ofFn (f : Fin 14 → ℕ) (i : Fin 14) : (List.ofFn f).getD i.val 0 = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

/-- Independently proved mathematical table outputs, compared with every parsed
field. This is data, not a record whose fields assume native correctness. -/
noncomputable def expectedRow (i : Fin 254) : Row where
  mask := (Q5.properMaskNumber i).val
  region := (q5MetadataRegion i).map label
  incidence := List.ofFn (q5MetadataIncidence i)
  minimizers := (q5MetadataMinimizers i).map Fin.val
  unique := q5MetadataUnique i
  gap := (q5GapLowerData (Q5.properMaskNumber i),q5GapUpperData (Q5.properMaskNumber i))
  capacity := capacityLabel
  leftDefect := q5LeftDefectData (Q5.properMaskNumber i)
  rightDefect := q5RightDefectData (Q5.properMaskNumber i)
  evidence := if q5MetadataCoherent i then coherentLabel else diagonalLabel
  entropy := (q5RegionEntropyLower (Q5.properMaskNumber i),q5RegionEntropyUpper (Q5.properMaskNumber i))
  slope := (q5RegionSlopeLower (Q5.properMaskNumber i),q5RegionSlopeUpper (Q5.properMaskNumber i))
  support := q5MetadataSupport i
  readout := (q5MetadataReadout i).val
  ambient := q5MetadataAmbient i
  zeros := q5MetadataZeros i
  cutSlope := (q5MetadataCutSlopeLower i,q5MetadataCutSlopeUpper i)
  residual := if q5MetadataResidual i then some residualLabel else none

noncomputable def physicalMask (i : Fin 254) := Q5.serialMask (Q5.properMaskNumber i)
noncomputable def physicalEntropy (i : Fin 254) (t : ℝ) : ℝ :=
  vonNeumannEntropy (Q5.regionalState (Q5.maskRegion (physicalMask i)) t).marginalRight.matrix
noncomputable def graphMinimum (i : Fin 254) (t : ℝ) : ℝ :=
  CutGraph.minCut Q5.Graph.graph Q5.Graph.terminals (Q5.Graph.region (physicalMask i)) (Q5.quantumCapacity t)

/-- A conclusion proved below, never an assumed checker-input record. Every
field refers to the SAME parsed Row and the original physical carriers. -/
structure RowNative (i : Fin 254) (r : Row) : Prop where
  mask_return : r.mask = (Q5.properMaskNumber i).val
  labels_return : ∀ j : Fin 8, label j ∈ r.region ↔ j ∈ physicalMask i
  labels_list_return : r.region = (q5MetadataRegion i).map label
  incidence_size : r.incidence.length = 14
  incidence_return : ∀ e : Fin 14, (r.incidence.getD e.val 0 : ℝ) =
    CutGraph.incidence Q5.Graph.graph Q5.Graph.terminals (Q5.Graph.region (physicalMask i))
      (Q5.Graph.cutOfBits (physicalMask i) (Q5.tableCutBits (physicalMask i))) e
  incidence_minimum : ∀ t : ℝ, |t| < 1 →
    (∑ e : Fin 14, (r.incidence.getD e.val 0 : ℝ) * Q5.quantumCapacity t e) = graphMinimum i t
  minimizers_return : ∀ b : Fin 5 → Bool, ∀ t : ℝ, |t| < 1 →
    ((Q5.encodedBits b).val ∈ r.minimizers ↔
      Q5.Graph.actualCost (physicalMask i) b
        (fun e => vonNeumannEntropy (Q5.Curve.state t e).matrix) (Real.log 3) = graphMinimum i t)
  minimizers_ordered : r.minimizers.Pairwise (· < ·)
  selected_assignment : r.minimizers.head? =
    some (Q5.encodedBits (Q5.tableCutBits (physicalMask i))).val
  unique_return : ∀ t : ℝ, |t| < 1 → (r.unique = true ↔
    ∃! b : Fin 5 → Bool, Q5.Graph.actualCost (physicalMask i) b
      (fun e => vonNeumannEntropy (Q5.Curve.state t e).matrix) (Real.log 3) = graphMinimum i t)
  gap_return : ∀ t : ℝ, -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100 →
    (r.gap.1 : ℝ) ≤ Q5.Gap.nearestGap (Q5.properMaskNumber i) t ∧
      Q5.Gap.nearestGap (Q5.properMaskNumber i) t ≤ (r.gap.2 : ℝ)
  capacity_label : r.capacity = capacityLabel
  capacity_physical : ∀ t : ℝ, ∀ e : Fin 14, Q5.quantumCapacity t e =
    vonNeumannEntropy (Q5.edgeBond t e * (Q5.edgeBond t e)ᴴ)
  defect_return : Q5.actualLeftDefect (physicalMask i) = (r.leftDefect : ℝ) ∧
    Q5.actualRightDefect (physicalMask i) = (r.rightDefect : ℝ)
  entropy_return : (r.entropy.1 : ℝ) ≤ physicalEntropy i 0 ∧ physicalEntropy i 0 ≤ (r.entropy.2 : ℝ)
  derivative_return : (r.slope.1 : ℝ) ≤ deriv (physicalEntropy i) 0 ∧
    deriv (physicalEntropy i) 0 ≤ (r.slope.2 : ℝ)
  derivative_nonzero : deriv (physicalEntropy i) 0 ≠ 0
  dimension_return : Fintype.card (Q5.MaskCoordinates (physicalMask i)) = r.ambient
  rank_return : ∀ t : ℝ, |t| < 1 →
    (Q5.regionalState (Q5.maskRegion (physicalMask i)) t).marginalRight.matrix.rank = r.support
  positive_eigenvalues_return : ∀ t : ℝ, |t| < 1 →
    Fintype.card {a // 0 < (Q5.regionalState (Q5.maskRegion (physicalMask i)) t).marginalRight.positive.isHermitian.eigenvalues a} = r.support
  nullity_return : ∀ t : ℝ, |t| < 1 →
    matrixNullity (Q5.regionalState (Q5.maskRegion (physicalMask i)) t).marginalRight.matrix = r.zeros
  zero_eigenvalues_return : ∀ t : ℝ, |t| < 1 →
    Fintype.card {a // (Q5.regionalState (Q5.maskRegion (physicalMask i)) t).marginalRight.positive.isHermitian.eigenvalues a = 0} = r.zeros
  readout_return : ∃ m : Fin 256, m.val = r.readout ∧ ∀ t : ℝ,
    physicalEntropy i t = vonNeumannEntropy (Q5.regionalState (Q5.maskRegion (Q5.serialMask m)) t).marginalRight.matrix
  evidence_return : r.evidence = coherentLabel ↔ physicalMask i ∈ Q5.exceptionalMasks
  evidence_scope : r.evidence = diagonalLabel ∨ r.evidence = coherentLabel
  cut_derivative_return : (r.cutSlope.1 : ℝ) ≤ deriv (graphMinimum i) 0 ∧
    deriv (graphMinimum i) 0 ≤ (r.cutSlope.2 : ℝ)
  residual_defects : r.residual = some residualLabel ↔ r.leftDefect = 0 ∧ r.rightDefect = 0
  residual_response : r.residual = some residualLabel ↔ deriv (physicalEntropy i) 0 = deriv (graphMinimum i) 0
  residual_encoding : r.residual = none ∨ r.residual = some residualLabel
  failure_defect_positive : r.residual = none → 0 < (r.leftDefect : ℝ) + (r.rightDefect : ℝ)
  purity_return : matrixPurity (Q5.regionalState (Q5.maskRegion (physicalMask i)) 0).marginalRight.matrix =
    (q5PurityNumeratorData (Q5.properMaskNumber i) : ℝ) / (Q5.sourceDenominator : ℝ)^2

theorem expected_native (i : Fin 254) : RowNative i (expectedRow i) := by
  have hres : (if q5MetadataResidual i then some residualLabel else none) = some residualLabel ↔
      q5MetadataResidual i = true := by cases h : q5MetadataResidual i <;> simp [h]
  refine {
    mask_return := rfl
    labels_return := ?_
    labels_list_return := rfl
    incidence_size := List.length_ofFn
    incidence_return := ?_
    incidence_minimum := ?_
    minimizers_return := ?_
    minimizers_ordered := ?_
    selected_assignment := ?_
    unique_return := Q5.original_serialized_unique_cut_iff i
    gap_return := Q5.Gap.original_all_254_gap_fields i
    capacity_label := rfl
    capacity_physical := Q5.quantumCapacity_actual_edge_entropy
    defect_return := Q5.original_all_254_defect_fields i
    entropy_return := Q5.original_serialized_entropy_interval (Q5.properMaskNumber i)
    derivative_return := Q5.original_serialized_entropy_derivative_interval (Q5.properMaskNumber i)
    derivative_nonzero := Q5.all_region_original_entropy_deriv_ne_zero _
      (Q5.properMaskNumber_proper i).1 (Q5.properMaskNumber_proper i).2
    dimension_return := Q5.original_serialized_physical_dimension i
    rank_return := Q5.original_serialized_support_rank i
    positive_eigenvalues_return := Q5.original_serialized_positive_eigenvalues i
    nullity_return := Q5.original_serialized_physical_nullity i
    zero_eigenvalues_return := Q5.original_serialized_zero_eigenvalues i
    readout_return := ⟨q5MetadataReadout i,rfl,Q5.original_serialized_readout_entropy i⟩
    evidence_return := ?_
    evidence_scope := ?_
    cut_derivative_return := Q5.original_serialized_cut_derivative_interval i
    residual_defects := ?_
    residual_response := ?_
    residual_encoding := ?_
    failure_defect_positive := ?_
    purity_return := Q5.original_purity_all_254 i }
  · intro j
    change label j ∈ (q5MetadataRegion i).map label ↔ j ∈ physicalMask i
    rw [label_mem_map]
    exact Q5.original_serialized_region_labels i j
  · intro e
    change ((List.ofFn (q5MetadataIncidence i)).getD e.val 0 : ℝ) = _
    rw [getD_ofFn]
    exact Q5.original_serialized_cut_incidence i e
  · intro t ht
    change (∑ e : Fin 14, ((List.ofFn (q5MetadataIncidence i)).getD e.val 0 : ℝ) * Q5.quantumCapacity t e) = _
    simp only [getD_ofFn]
    exact Q5.original_serialized_incidence_cost i t ht
  · intro b t ht
    change (Q5.encodedBits b).val ∈ (q5MetadataMinimizers i).map Fin.val ↔ _
    rw [val_mem_map]
    exact Q5.original_serialized_minimizers_iff i b t ht
  · change ((q5MetadataMinimizers i).map Fin.val).Pairwise (· < ·)
    simpa only [List.pairwise_map] using Q5.original_serialized_minimizers_ordered i
  · change ((q5MetadataMinimizers i).map Fin.val).head? = _
    simpa only [List.head?_map, Option.map_some] using
      congrArg (Option.map Fin.val) (Q5.original_serialized_selected_assignment i)
  · change (if q5MetadataCoherent i then coherentLabel else diagonalLabel) = coherentLabel ↔ _
    rw [(q5Metadata_flags_return i).1]
    change (if decide (physicalMask i ∈ Q5.exceptionalMasks) then coherentLabel else diagonalLabel) = coherentLabel ↔ _
    by_cases he : physicalMask i ∈ Q5.exceptionalMasks <;> simp [he, coherentLabel, diagonalLabel]
  · change (if q5MetadataCoherent i then coherentLabel else diagonalLabel) = diagonalLabel ∨
      (if q5MetadataCoherent i then coherentLabel else diagonalLabel) = coherentLabel
    cases h : q5MetadataCoherent i <;> simp [h]
  · change (if q5MetadataResidual i then some residualLabel else none) = some residualLabel ↔ _
    rw [hres]
    exact Q5.original_serialized_residual_defects_iff i
  · change (if q5MetadataResidual i then some residualLabel else none) = some residualLabel ↔ _
    rw [hres]
    exact Q5.original_serialized_residual_response_iff i
  · change (if q5MetadataResidual i then some residualLabel else none) = none ∨
      (if q5MetadataResidual i then some residualLabel else none) = some residualLabel
    cases h : q5MetadataResidual i <;> simp [h]
  · intro h
    change (if q5MetadataResidual i then some residualLabel else none) = none at h
    have hn : ¬ (Q5.properMaskNumber i = 15 ∨ Q5.properMaskNumber i = 240) := by
      intro hb
      have he : q5MetadataResidual i = true := by
        rw [(q5Metadata_flags_return i).2]
        exact (decide_eq_true_eq).mpr hb
      simpa [he] using h
    exact Q5.table_nonbridge_defect_sum_strict i (fun he => hn (Or.inl he)) (fun he => hn (Or.inr he))


end SixBirdsQGGR.Q5Report
end P4140_Part03

section P4140_Part04

namespace SixBirdsQGGR.Q5Report

theorem reference_index_001 :
    referenceRow ⟨0, by decide⟩ = reference001 := rfl

theorem reference_literal_001 :
    reference001 = expectedRow ⟨0, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_001 :
    referenceRow ⟨0, by decide⟩ = expectedRow ⟨0, by decide⟩ := by
  rw [reference_index_001]
  exact reference_literal_001

theorem reference_index_002 :
    referenceRow ⟨1, by decide⟩ = reference002 := rfl

theorem reference_literal_002 :
    reference002 = expectedRow ⟨1, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_002 :
    referenceRow ⟨1, by decide⟩ = expectedRow ⟨1, by decide⟩ := by
  rw [reference_index_002]
  exact reference_literal_002

theorem reference_index_003 :
    referenceRow ⟨2, by decide⟩ = reference003 := rfl

theorem reference_literal_003 :
    reference003 = expectedRow ⟨2, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_003 :
    referenceRow ⟨2, by decide⟩ = expectedRow ⟨2, by decide⟩ := by
  rw [reference_index_003]
  exact reference_literal_003

theorem reference_index_004 :
    referenceRow ⟨3, by decide⟩ = reference004 := rfl

theorem reference_literal_004 :
    reference004 = expectedRow ⟨3, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_004 :
    referenceRow ⟨3, by decide⟩ = expectedRow ⟨3, by decide⟩ := by
  rw [reference_index_004]
  exact reference_literal_004

theorem reference_index_005 :
    referenceRow ⟨4, by decide⟩ = reference005 := rfl

theorem reference_literal_005 :
    reference005 = expectedRow ⟨4, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_005 :
    referenceRow ⟨4, by decide⟩ = expectedRow ⟨4, by decide⟩ := by
  rw [reference_index_005]
  exact reference_literal_005

theorem reference_index_006 :
    referenceRow ⟨5, by decide⟩ = reference006 := rfl

theorem reference_literal_006 :
    reference006 = expectedRow ⟨5, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_006 :
    referenceRow ⟨5, by decide⟩ = expectedRow ⟨5, by decide⟩ := by
  rw [reference_index_006]
  exact reference_literal_006

theorem reference_index_007 :
    referenceRow ⟨6, by decide⟩ = reference007 := rfl

theorem reference_literal_007 :
    reference007 = expectedRow ⟨6, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_007 :
    referenceRow ⟨6, by decide⟩ = expectedRow ⟨6, by decide⟩ := by
  rw [reference_index_007]
  exact reference_literal_007

theorem reference_index_008 :
    referenceRow ⟨7, by decide⟩ = reference008 := rfl

theorem reference_literal_008 :
    reference008 = expectedRow ⟨7, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_008 :
    referenceRow ⟨7, by decide⟩ = expectedRow ⟨7, by decide⟩ := by
  rw [reference_index_008]
  exact reference_literal_008

theorem reference_index_009 :
    referenceRow ⟨8, by decide⟩ = reference009 := rfl

theorem reference_literal_009 :
    reference009 = expectedRow ⟨8, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_009 :
    referenceRow ⟨8, by decide⟩ = expectedRow ⟨8, by decide⟩ := by
  rw [reference_index_009]
  exact reference_literal_009

theorem reference_index_010 :
    referenceRow ⟨9, by decide⟩ = reference010 := rfl

theorem reference_literal_010 :
    reference010 = expectedRow ⟨9, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_010 :
    referenceRow ⟨9, by decide⟩ = expectedRow ⟨9, by decide⟩ := by
  rw [reference_index_010]
  exact reference_literal_010

theorem reference_index_011 :
    referenceRow ⟨10, by decide⟩ = reference011 := rfl

theorem reference_literal_011 :
    reference011 = expectedRow ⟨10, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_011 :
    referenceRow ⟨10, by decide⟩ = expectedRow ⟨10, by decide⟩ := by
  rw [reference_index_011]
  exact reference_literal_011

theorem reference_index_012 :
    referenceRow ⟨11, by decide⟩ = reference012 := rfl

theorem reference_literal_012 :
    reference012 = expectedRow ⟨11, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_012 :
    referenceRow ⟨11, by decide⟩ = expectedRow ⟨11, by decide⟩ := by
  rw [reference_index_012]
  exact reference_literal_012

theorem reference_index_013 :
    referenceRow ⟨12, by decide⟩ = reference013 := rfl

theorem reference_literal_013 :
    reference013 = expectedRow ⟨12, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_013 :
    referenceRow ⟨12, by decide⟩ = expectedRow ⟨12, by decide⟩ := by
  rw [reference_index_013]
  exact reference_literal_013

theorem reference_index_014 :
    referenceRow ⟨13, by decide⟩ = reference014 := rfl

theorem reference_literal_014 :
    reference014 = expectedRow ⟨13, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_014 :
    referenceRow ⟨13, by decide⟩ = expectedRow ⟨13, by decide⟩ := by
  rw [reference_index_014]
  exact reference_literal_014

theorem reference_index_015 :
    referenceRow ⟨14, by decide⟩ = reference015 := rfl

theorem reference_literal_015 :
    reference015 = expectedRow ⟨14, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_015 :
    referenceRow ⟨14, by decide⟩ = expectedRow ⟨14, by decide⟩ := by
  rw [reference_index_015]
  exact reference_literal_015

theorem reference_index_016 :
    referenceRow ⟨15, by decide⟩ = reference016 := rfl

theorem reference_literal_016 :
    reference016 = expectedRow ⟨15, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_016 :
    referenceRow ⟨15, by decide⟩ = expectedRow ⟨15, by decide⟩ := by
  rw [reference_index_016]
  exact reference_literal_016

theorem reference_index_017 :
    referenceRow ⟨16, by decide⟩ = reference017 := rfl

theorem reference_literal_017 :
    reference017 = expectedRow ⟨16, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_017 :
    referenceRow ⟨16, by decide⟩ = expectedRow ⟨16, by decide⟩ := by
  rw [reference_index_017]
  exact reference_literal_017

theorem reference_index_018 :
    referenceRow ⟨17, by decide⟩ = reference018 := rfl

theorem reference_literal_018 :
    reference018 = expectedRow ⟨17, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_018 :
    referenceRow ⟨17, by decide⟩ = expectedRow ⟨17, by decide⟩ := by
  rw [reference_index_018]
  exact reference_literal_018

theorem reference_index_019 :
    referenceRow ⟨18, by decide⟩ = reference019 := rfl

theorem reference_literal_019 :
    reference019 = expectedRow ⟨18, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_019 :
    referenceRow ⟨18, by decide⟩ = expectedRow ⟨18, by decide⟩ := by
  rw [reference_index_019]
  exact reference_literal_019

theorem reference_index_020 :
    referenceRow ⟨19, by decide⟩ = reference020 := rfl

theorem reference_literal_020 :
    reference020 = expectedRow ⟨19, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_020 :
    referenceRow ⟨19, by decide⟩ = expectedRow ⟨19, by decide⟩ := by
  rw [reference_index_020]
  exact reference_literal_020

theorem reference_index_021 :
    referenceRow ⟨20, by decide⟩ = reference021 := rfl

theorem reference_literal_021 :
    reference021 = expectedRow ⟨20, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_021 :
    referenceRow ⟨20, by decide⟩ = expectedRow ⟨20, by decide⟩ := by
  rw [reference_index_021]
  exact reference_literal_021

theorem reference_index_022 :
    referenceRow ⟨21, by decide⟩ = reference022 := rfl

theorem reference_literal_022 :
    reference022 = expectedRow ⟨21, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_022 :
    referenceRow ⟨21, by decide⟩ = expectedRow ⟨21, by decide⟩ := by
  rw [reference_index_022]
  exact reference_literal_022

theorem reference_index_023 :
    referenceRow ⟨22, by decide⟩ = reference023 := rfl

theorem reference_literal_023 :
    reference023 = expectedRow ⟨22, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_023 :
    referenceRow ⟨22, by decide⟩ = expectedRow ⟨22, by decide⟩ := by
  rw [reference_index_023]
  exact reference_literal_023

theorem reference_index_024 :
    referenceRow ⟨23, by decide⟩ = reference024 := rfl

theorem reference_literal_024 :
    reference024 = expectedRow ⟨23, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_024 :
    referenceRow ⟨23, by decide⟩ = expectedRow ⟨23, by decide⟩ := by
  rw [reference_index_024]
  exact reference_literal_024

theorem reference_index_025 :
    referenceRow ⟨24, by decide⟩ = reference025 := rfl

theorem reference_literal_025 :
    reference025 = expectedRow ⟨24, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_025 :
    referenceRow ⟨24, by decide⟩ = expectedRow ⟨24, by decide⟩ := by
  rw [reference_index_025]
  exact reference_literal_025

theorem reference_index_026 :
    referenceRow ⟨25, by decide⟩ = reference026 := rfl

theorem reference_literal_026 :
    reference026 = expectedRow ⟨25, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_026 :
    referenceRow ⟨25, by decide⟩ = expectedRow ⟨25, by decide⟩ := by
  rw [reference_index_026]
  exact reference_literal_026

theorem reference_index_027 :
    referenceRow ⟨26, by decide⟩ = reference027 := rfl

theorem reference_literal_027 :
    reference027 = expectedRow ⟨26, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_027 :
    referenceRow ⟨26, by decide⟩ = expectedRow ⟨26, by decide⟩ := by
  rw [reference_index_027]
  exact reference_literal_027

theorem reference_index_028 :
    referenceRow ⟨27, by decide⟩ = reference028 := rfl

theorem reference_literal_028 :
    reference028 = expectedRow ⟨27, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_028 :
    referenceRow ⟨27, by decide⟩ = expectedRow ⟨27, by decide⟩ := by
  rw [reference_index_028]
  exact reference_literal_028

theorem reference_index_029 :
    referenceRow ⟨28, by decide⟩ = reference029 := rfl

theorem reference_literal_029 :
    reference029 = expectedRow ⟨28, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_029 :
    referenceRow ⟨28, by decide⟩ = expectedRow ⟨28, by decide⟩ := by
  rw [reference_index_029]
  exact reference_literal_029

theorem reference_index_030 :
    referenceRow ⟨29, by decide⟩ = reference030 := rfl

theorem reference_literal_030 :
    reference030 = expectedRow ⟨29, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_030 :
    referenceRow ⟨29, by decide⟩ = expectedRow ⟨29, by decide⟩ := by
  rw [reference_index_030]
  exact reference_literal_030

theorem reference_index_031 :
    referenceRow ⟨30, by decide⟩ = reference031 := rfl

theorem reference_literal_031 :
    reference031 = expectedRow ⟨30, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_031 :
    referenceRow ⟨30, by decide⟩ = expectedRow ⟨30, by decide⟩ := by
  rw [reference_index_031]
  exact reference_literal_031

theorem reference_index_032 :
    referenceRow ⟨31, by decide⟩ = reference032 := rfl

theorem reference_literal_032 :
    reference032 = expectedRow ⟨31, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_032 :
    referenceRow ⟨31, by decide⟩ = expectedRow ⟨31, by decide⟩ := by
  rw [reference_index_032]
  exact reference_literal_032

theorem reference_index_033 :
    referenceRow ⟨32, by decide⟩ = reference033 := rfl

theorem reference_literal_033 :
    reference033 = expectedRow ⟨32, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_033 :
    referenceRow ⟨32, by decide⟩ = expectedRow ⟨32, by decide⟩ := by
  rw [reference_index_033]
  exact reference_literal_033

theorem reference_index_034 :
    referenceRow ⟨33, by decide⟩ = reference034 := rfl

theorem reference_literal_034 :
    reference034 = expectedRow ⟨33, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_034 :
    referenceRow ⟨33, by decide⟩ = expectedRow ⟨33, by decide⟩ := by
  rw [reference_index_034]
  exact reference_literal_034

theorem reference_index_035 :
    referenceRow ⟨34, by decide⟩ = reference035 := rfl

theorem reference_literal_035 :
    reference035 = expectedRow ⟨34, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_035 :
    referenceRow ⟨34, by decide⟩ = expectedRow ⟨34, by decide⟩ := by
  rw [reference_index_035]
  exact reference_literal_035

theorem reference_index_036 :
    referenceRow ⟨35, by decide⟩ = reference036 := rfl

theorem reference_literal_036 :
    reference036 = expectedRow ⟨35, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_036 :
    referenceRow ⟨35, by decide⟩ = expectedRow ⟨35, by decide⟩ := by
  rw [reference_index_036]
  exact reference_literal_036

theorem reference_index_037 :
    referenceRow ⟨36, by decide⟩ = reference037 := rfl

theorem reference_literal_037 :
    reference037 = expectedRow ⟨36, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_037 :
    referenceRow ⟨36, by decide⟩ = expectedRow ⟨36, by decide⟩ := by
  rw [reference_index_037]
  exact reference_literal_037

theorem reference_index_038 :
    referenceRow ⟨37, by decide⟩ = reference038 := rfl

theorem reference_literal_038 :
    reference038 = expectedRow ⟨37, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_038 :
    referenceRow ⟨37, by decide⟩ = expectedRow ⟨37, by decide⟩ := by
  rw [reference_index_038]
  exact reference_literal_038

theorem reference_index_039 :
    referenceRow ⟨38, by decide⟩ = reference039 := rfl

theorem reference_literal_039 :
    reference039 = expectedRow ⟨38, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_039 :
    referenceRow ⟨38, by decide⟩ = expectedRow ⟨38, by decide⟩ := by
  rw [reference_index_039]
  exact reference_literal_039

theorem reference_index_040 :
    referenceRow ⟨39, by decide⟩ = reference040 := rfl

theorem reference_literal_040 :
    reference040 = expectedRow ⟨39, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_040 :
    referenceRow ⟨39, by decide⟩ = expectedRow ⟨39, by decide⟩ := by
  rw [reference_index_040]
  exact reference_literal_040

theorem reference_index_041 :
    referenceRow ⟨40, by decide⟩ = reference041 := rfl

theorem reference_literal_041 :
    reference041 = expectedRow ⟨40, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_041 :
    referenceRow ⟨40, by decide⟩ = expectedRow ⟨40, by decide⟩ := by
  rw [reference_index_041]
  exact reference_literal_041

theorem reference_index_042 :
    referenceRow ⟨41, by decide⟩ = reference042 := rfl

theorem reference_literal_042 :
    reference042 = expectedRow ⟨41, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_042 :
    referenceRow ⟨41, by decide⟩ = expectedRow ⟨41, by decide⟩ := by
  rw [reference_index_042]
  exact reference_literal_042

theorem reference_index_043 :
    referenceRow ⟨42, by decide⟩ = reference043 := rfl

theorem reference_literal_043 :
    reference043 = expectedRow ⟨42, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_043 :
    referenceRow ⟨42, by decide⟩ = expectedRow ⟨42, by decide⟩ := by
  rw [reference_index_043]
  exact reference_literal_043

theorem reference_index_044 :
    referenceRow ⟨43, by decide⟩ = reference044 := rfl

theorem reference_literal_044 :
    reference044 = expectedRow ⟨43, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_044 :
    referenceRow ⟨43, by decide⟩ = expectedRow ⟨43, by decide⟩ := by
  rw [reference_index_044]
  exact reference_literal_044

theorem reference_index_045 :
    referenceRow ⟨44, by decide⟩ = reference045 := rfl

theorem reference_literal_045 :
    reference045 = expectedRow ⟨44, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_045 :
    referenceRow ⟨44, by decide⟩ = expectedRow ⟨44, by decide⟩ := by
  rw [reference_index_045]
  exact reference_literal_045

theorem reference_index_046 :
    referenceRow ⟨45, by decide⟩ = reference046 := rfl

theorem reference_literal_046 :
    reference046 = expectedRow ⟨45, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_046 :
    referenceRow ⟨45, by decide⟩ = expectedRow ⟨45, by decide⟩ := by
  rw [reference_index_046]
  exact reference_literal_046

theorem reference_index_047 :
    referenceRow ⟨46, by decide⟩ = reference047 := rfl

theorem reference_literal_047 :
    reference047 = expectedRow ⟨46, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_047 :
    referenceRow ⟨46, by decide⟩ = expectedRow ⟨46, by decide⟩ := by
  rw [reference_index_047]
  exact reference_literal_047

theorem reference_index_048 :
    referenceRow ⟨47, by decide⟩ = reference048 := rfl

theorem reference_literal_048 :
    reference048 = expectedRow ⟨47, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_048 :
    referenceRow ⟨47, by decide⟩ = expectedRow ⟨47, by decide⟩ := by
  rw [reference_index_048]
  exact reference_literal_048

theorem reference_index_049 :
    referenceRow ⟨48, by decide⟩ = reference049 := rfl

theorem reference_literal_049 :
    reference049 = expectedRow ⟨48, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_049 :
    referenceRow ⟨48, by decide⟩ = expectedRow ⟨48, by decide⟩ := by
  rw [reference_index_049]
  exact reference_literal_049

theorem reference_index_050 :
    referenceRow ⟨49, by decide⟩ = reference050 := rfl

theorem reference_literal_050 :
    reference050 = expectedRow ⟨49, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_050 :
    referenceRow ⟨49, by decide⟩ = expectedRow ⟨49, by decide⟩ := by
  rw [reference_index_050]
  exact reference_literal_050

theorem reference_index_051 :
    referenceRow ⟨50, by decide⟩ = reference051 := rfl

theorem reference_literal_051 :
    reference051 = expectedRow ⟨50, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_051 :
    referenceRow ⟨50, by decide⟩ = expectedRow ⟨50, by decide⟩ := by
  rw [reference_index_051]
  exact reference_literal_051

theorem reference_index_052 :
    referenceRow ⟨51, by decide⟩ = reference052 := rfl

theorem reference_literal_052 :
    reference052 = expectedRow ⟨51, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_052 :
    referenceRow ⟨51, by decide⟩ = expectedRow ⟨51, by decide⟩ := by
  rw [reference_index_052]
  exact reference_literal_052

theorem reference_index_053 :
    referenceRow ⟨52, by decide⟩ = reference053 := rfl

theorem reference_literal_053 :
    reference053 = expectedRow ⟨52, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_053 :
    referenceRow ⟨52, by decide⟩ = expectedRow ⟨52, by decide⟩ := by
  rw [reference_index_053]
  exact reference_literal_053

theorem reference_index_054 :
    referenceRow ⟨53, by decide⟩ = reference054 := rfl

theorem reference_literal_054 :
    reference054 = expectedRow ⟨53, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_054 :
    referenceRow ⟨53, by decide⟩ = expectedRow ⟨53, by decide⟩ := by
  rw [reference_index_054]
  exact reference_literal_054

theorem reference_index_055 :
    referenceRow ⟨54, by decide⟩ = reference055 := rfl

theorem reference_literal_055 :
    reference055 = expectedRow ⟨54, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_055 :
    referenceRow ⟨54, by decide⟩ = expectedRow ⟨54, by decide⟩ := by
  rw [reference_index_055]
  exact reference_literal_055

theorem reference_index_056 :
    referenceRow ⟨55, by decide⟩ = reference056 := rfl

theorem reference_literal_056 :
    reference056 = expectedRow ⟨55, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_056 :
    referenceRow ⟨55, by decide⟩ = expectedRow ⟨55, by decide⟩ := by
  rw [reference_index_056]
  exact reference_literal_056

theorem reference_index_057 :
    referenceRow ⟨56, by decide⟩ = reference057 := rfl

theorem reference_literal_057 :
    reference057 = expectedRow ⟨56, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_057 :
    referenceRow ⟨56, by decide⟩ = expectedRow ⟨56, by decide⟩ := by
  rw [reference_index_057]
  exact reference_literal_057

theorem reference_index_058 :
    referenceRow ⟨57, by decide⟩ = reference058 := rfl

theorem reference_literal_058 :
    reference058 = expectedRow ⟨57, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_058 :
    referenceRow ⟨57, by decide⟩ = expectedRow ⟨57, by decide⟩ := by
  rw [reference_index_058]
  exact reference_literal_058

theorem reference_index_059 :
    referenceRow ⟨58, by decide⟩ = reference059 := rfl

theorem reference_literal_059 :
    reference059 = expectedRow ⟨58, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_059 :
    referenceRow ⟨58, by decide⟩ = expectedRow ⟨58, by decide⟩ := by
  rw [reference_index_059]
  exact reference_literal_059

theorem reference_index_060 :
    referenceRow ⟨59, by decide⟩ = reference060 := rfl

theorem reference_literal_060 :
    reference060 = expectedRow ⟨59, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_060 :
    referenceRow ⟨59, by decide⟩ = expectedRow ⟨59, by decide⟩ := by
  rw [reference_index_060]
  exact reference_literal_060

theorem reference_index_061 :
    referenceRow ⟨60, by decide⟩ = reference061 := rfl

theorem reference_literal_061 :
    reference061 = expectedRow ⟨60, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_061 :
    referenceRow ⟨60, by decide⟩ = expectedRow ⟨60, by decide⟩ := by
  rw [reference_index_061]
  exact reference_literal_061

theorem reference_index_062 :
    referenceRow ⟨61, by decide⟩ = reference062 := rfl

theorem reference_literal_062 :
    reference062 = expectedRow ⟨61, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_062 :
    referenceRow ⟨61, by decide⟩ = expectedRow ⟨61, by decide⟩ := by
  rw [reference_index_062]
  exact reference_literal_062

theorem reference_index_063 :
    referenceRow ⟨62, by decide⟩ = reference063 := rfl

theorem reference_literal_063 :
    reference063 = expectedRow ⟨62, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_063 :
    referenceRow ⟨62, by decide⟩ = expectedRow ⟨62, by decide⟩ := by
  rw [reference_index_063]
  exact reference_literal_063

theorem reference_index_064 :
    referenceRow ⟨63, by decide⟩ = reference064 := rfl

theorem reference_literal_064 :
    reference064 = expectedRow ⟨63, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_064 :
    referenceRow ⟨63, by decide⟩ = expectedRow ⟨63, by decide⟩ := by
  rw [reference_index_064]
  exact reference_literal_064

theorem reference_index_065 :
    referenceRow ⟨64, by decide⟩ = reference065 := rfl

theorem reference_literal_065 :
    reference065 = expectedRow ⟨64, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_065 :
    referenceRow ⟨64, by decide⟩ = expectedRow ⟨64, by decide⟩ := by
  rw [reference_index_065]
  exact reference_literal_065

theorem reference_index_066 :
    referenceRow ⟨65, by decide⟩ = reference066 := rfl

theorem reference_literal_066 :
    reference066 = expectedRow ⟨65, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_066 :
    referenceRow ⟨65, by decide⟩ = expectedRow ⟨65, by decide⟩ := by
  rw [reference_index_066]
  exact reference_literal_066

theorem reference_index_067 :
    referenceRow ⟨66, by decide⟩ = reference067 := rfl

theorem reference_literal_067 :
    reference067 = expectedRow ⟨66, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_067 :
    referenceRow ⟨66, by decide⟩ = expectedRow ⟨66, by decide⟩ := by
  rw [reference_index_067]
  exact reference_literal_067

theorem reference_index_068 :
    referenceRow ⟨67, by decide⟩ = reference068 := rfl

theorem reference_literal_068 :
    reference068 = expectedRow ⟨67, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_068 :
    referenceRow ⟨67, by decide⟩ = expectedRow ⟨67, by decide⟩ := by
  rw [reference_index_068]
  exact reference_literal_068

theorem reference_index_069 :
    referenceRow ⟨68, by decide⟩ = reference069 := rfl

theorem reference_literal_069 :
    reference069 = expectedRow ⟨68, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_069 :
    referenceRow ⟨68, by decide⟩ = expectedRow ⟨68, by decide⟩ := by
  rw [reference_index_069]
  exact reference_literal_069

theorem reference_index_070 :
    referenceRow ⟨69, by decide⟩ = reference070 := rfl

theorem reference_literal_070 :
    reference070 = expectedRow ⟨69, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_070 :
    referenceRow ⟨69, by decide⟩ = expectedRow ⟨69, by decide⟩ := by
  rw [reference_index_070]
  exact reference_literal_070

theorem reference_index_071 :
    referenceRow ⟨70, by decide⟩ = reference071 := rfl

theorem reference_literal_071 :
    reference071 = expectedRow ⟨70, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_071 :
    referenceRow ⟨70, by decide⟩ = expectedRow ⟨70, by decide⟩ := by
  rw [reference_index_071]
  exact reference_literal_071

theorem reference_index_072 :
    referenceRow ⟨71, by decide⟩ = reference072 := rfl

theorem reference_literal_072 :
    reference072 = expectedRow ⟨71, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_072 :
    referenceRow ⟨71, by decide⟩ = expectedRow ⟨71, by decide⟩ := by
  rw [reference_index_072]
  exact reference_literal_072

theorem reference_index_073 :
    referenceRow ⟨72, by decide⟩ = reference073 := rfl

theorem reference_literal_073 :
    reference073 = expectedRow ⟨72, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_073 :
    referenceRow ⟨72, by decide⟩ = expectedRow ⟨72, by decide⟩ := by
  rw [reference_index_073]
  exact reference_literal_073

theorem reference_index_074 :
    referenceRow ⟨73, by decide⟩ = reference074 := rfl

theorem reference_literal_074 :
    reference074 = expectedRow ⟨73, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_074 :
    referenceRow ⟨73, by decide⟩ = expectedRow ⟨73, by decide⟩ := by
  rw [reference_index_074]
  exact reference_literal_074

theorem reference_index_075 :
    referenceRow ⟨74, by decide⟩ = reference075 := rfl

theorem reference_literal_075 :
    reference075 = expectedRow ⟨74, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_075 :
    referenceRow ⟨74, by decide⟩ = expectedRow ⟨74, by decide⟩ := by
  rw [reference_index_075]
  exact reference_literal_075

theorem reference_index_076 :
    referenceRow ⟨75, by decide⟩ = reference076 := rfl

theorem reference_literal_076 :
    reference076 = expectedRow ⟨75, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_076 :
    referenceRow ⟨75, by decide⟩ = expectedRow ⟨75, by decide⟩ := by
  rw [reference_index_076]
  exact reference_literal_076

theorem reference_index_077 :
    referenceRow ⟨76, by decide⟩ = reference077 := rfl

theorem reference_literal_077 :
    reference077 = expectedRow ⟨76, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_077 :
    referenceRow ⟨76, by decide⟩ = expectedRow ⟨76, by decide⟩ := by
  rw [reference_index_077]
  exact reference_literal_077

theorem reference_index_078 :
    referenceRow ⟨77, by decide⟩ = reference078 := rfl

theorem reference_literal_078 :
    reference078 = expectedRow ⟨77, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_078 :
    referenceRow ⟨77, by decide⟩ = expectedRow ⟨77, by decide⟩ := by
  rw [reference_index_078]
  exact reference_literal_078

theorem reference_index_079 :
    referenceRow ⟨78, by decide⟩ = reference079 := rfl

theorem reference_literal_079 :
    reference079 = expectedRow ⟨78, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_079 :
    referenceRow ⟨78, by decide⟩ = expectedRow ⟨78, by decide⟩ := by
  rw [reference_index_079]
  exact reference_literal_079

theorem reference_index_080 :
    referenceRow ⟨79, by decide⟩ = reference080 := rfl

theorem reference_literal_080 :
    reference080 = expectedRow ⟨79, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_080 :
    referenceRow ⟨79, by decide⟩ = expectedRow ⟨79, by decide⟩ := by
  rw [reference_index_080]
  exact reference_literal_080

theorem reference_index_081 :
    referenceRow ⟨80, by decide⟩ = reference081 := rfl

theorem reference_literal_081 :
    reference081 = expectedRow ⟨80, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_081 :
    referenceRow ⟨80, by decide⟩ = expectedRow ⟨80, by decide⟩ := by
  rw [reference_index_081]
  exact reference_literal_081

theorem reference_index_082 :
    referenceRow ⟨81, by decide⟩ = reference082 := rfl

theorem reference_literal_082 :
    reference082 = expectedRow ⟨81, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_082 :
    referenceRow ⟨81, by decide⟩ = expectedRow ⟨81, by decide⟩ := by
  rw [reference_index_082]
  exact reference_literal_082

theorem reference_index_083 :
    referenceRow ⟨82, by decide⟩ = reference083 := rfl

theorem reference_literal_083 :
    reference083 = expectedRow ⟨82, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_083 :
    referenceRow ⟨82, by decide⟩ = expectedRow ⟨82, by decide⟩ := by
  rw [reference_index_083]
  exact reference_literal_083

theorem reference_index_084 :
    referenceRow ⟨83, by decide⟩ = reference084 := rfl

theorem reference_literal_084 :
    reference084 = expectedRow ⟨83, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_084 :
    referenceRow ⟨83, by decide⟩ = expectedRow ⟨83, by decide⟩ := by
  rw [reference_index_084]
  exact reference_literal_084

theorem reference_index_085 :
    referenceRow ⟨84, by decide⟩ = reference085 := rfl

theorem reference_literal_085 :
    reference085 = expectedRow ⟨84, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_085 :
    referenceRow ⟨84, by decide⟩ = expectedRow ⟨84, by decide⟩ := by
  rw [reference_index_085]
  exact reference_literal_085

theorem reference_index_086 :
    referenceRow ⟨85, by decide⟩ = reference086 := rfl

theorem reference_literal_086 :
    reference086 = expectedRow ⟨85, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_086 :
    referenceRow ⟨85, by decide⟩ = expectedRow ⟨85, by decide⟩ := by
  rw [reference_index_086]
  exact reference_literal_086

theorem reference_index_087 :
    referenceRow ⟨86, by decide⟩ = reference087 := rfl

theorem reference_literal_087 :
    reference087 = expectedRow ⟨86, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_087 :
    referenceRow ⟨86, by decide⟩ = expectedRow ⟨86, by decide⟩ := by
  rw [reference_index_087]
  exact reference_literal_087

theorem reference_index_088 :
    referenceRow ⟨87, by decide⟩ = reference088 := rfl

theorem reference_literal_088 :
    reference088 = expectedRow ⟨87, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_088 :
    referenceRow ⟨87, by decide⟩ = expectedRow ⟨87, by decide⟩ := by
  rw [reference_index_088]
  exact reference_literal_088

theorem reference_index_089 :
    referenceRow ⟨88, by decide⟩ = reference089 := rfl

theorem reference_literal_089 :
    reference089 = expectedRow ⟨88, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_089 :
    referenceRow ⟨88, by decide⟩ = expectedRow ⟨88, by decide⟩ := by
  rw [reference_index_089]
  exact reference_literal_089

theorem reference_index_090 :
    referenceRow ⟨89, by decide⟩ = reference090 := rfl

theorem reference_literal_090 :
    reference090 = expectedRow ⟨89, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_090 :
    referenceRow ⟨89, by decide⟩ = expectedRow ⟨89, by decide⟩ := by
  rw [reference_index_090]
  exact reference_literal_090

theorem reference_index_091 :
    referenceRow ⟨90, by decide⟩ = reference091 := rfl

theorem reference_literal_091 :
    reference091 = expectedRow ⟨90, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_091 :
    referenceRow ⟨90, by decide⟩ = expectedRow ⟨90, by decide⟩ := by
  rw [reference_index_091]
  exact reference_literal_091

theorem reference_index_092 :
    referenceRow ⟨91, by decide⟩ = reference092 := rfl

theorem reference_literal_092 :
    reference092 = expectedRow ⟨91, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_092 :
    referenceRow ⟨91, by decide⟩ = expectedRow ⟨91, by decide⟩ := by
  rw [reference_index_092]
  exact reference_literal_092

theorem reference_index_093 :
    referenceRow ⟨92, by decide⟩ = reference093 := rfl

theorem reference_literal_093 :
    reference093 = expectedRow ⟨92, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_093 :
    referenceRow ⟨92, by decide⟩ = expectedRow ⟨92, by decide⟩ := by
  rw [reference_index_093]
  exact reference_literal_093

theorem reference_index_094 :
    referenceRow ⟨93, by decide⟩ = reference094 := rfl

theorem reference_literal_094 :
    reference094 = expectedRow ⟨93, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_094 :
    referenceRow ⟨93, by decide⟩ = expectedRow ⟨93, by decide⟩ := by
  rw [reference_index_094]
  exact reference_literal_094

theorem reference_index_095 :
    referenceRow ⟨94, by decide⟩ = reference095 := rfl

theorem reference_literal_095 :
    reference095 = expectedRow ⟨94, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_095 :
    referenceRow ⟨94, by decide⟩ = expectedRow ⟨94, by decide⟩ := by
  rw [reference_index_095]
  exact reference_literal_095

theorem reference_index_096 :
    referenceRow ⟨95, by decide⟩ = reference096 := rfl

theorem reference_literal_096 :
    reference096 = expectedRow ⟨95, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_096 :
    referenceRow ⟨95, by decide⟩ = expectedRow ⟨95, by decide⟩ := by
  rw [reference_index_096]
  exact reference_literal_096

theorem reference_index_097 :
    referenceRow ⟨96, by decide⟩ = reference097 := rfl

theorem reference_literal_097 :
    reference097 = expectedRow ⟨96, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_097 :
    referenceRow ⟨96, by decide⟩ = expectedRow ⟨96, by decide⟩ := by
  rw [reference_index_097]
  exact reference_literal_097

theorem reference_index_098 :
    referenceRow ⟨97, by decide⟩ = reference098 := rfl

theorem reference_literal_098 :
    reference098 = expectedRow ⟨97, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_098 :
    referenceRow ⟨97, by decide⟩ = expectedRow ⟨97, by decide⟩ := by
  rw [reference_index_098]
  exact reference_literal_098

theorem reference_index_099 :
    referenceRow ⟨98, by decide⟩ = reference099 := rfl

theorem reference_literal_099 :
    reference099 = expectedRow ⟨98, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_099 :
    referenceRow ⟨98, by decide⟩ = expectedRow ⟨98, by decide⟩ := by
  rw [reference_index_099]
  exact reference_literal_099

theorem reference_index_100 :
    referenceRow ⟨99, by decide⟩ = reference100 := rfl

theorem reference_literal_100 :
    reference100 = expectedRow ⟨99, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_100 :
    referenceRow ⟨99, by decide⟩ = expectedRow ⟨99, by decide⟩ := by
  rw [reference_index_100]
  exact reference_literal_100

theorem reference_index_101 :
    referenceRow ⟨100, by decide⟩ = reference101 := rfl

theorem reference_literal_101 :
    reference101 = expectedRow ⟨100, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_101 :
    referenceRow ⟨100, by decide⟩ = expectedRow ⟨100, by decide⟩ := by
  rw [reference_index_101]
  exact reference_literal_101

theorem reference_index_102 :
    referenceRow ⟨101, by decide⟩ = reference102 := rfl

theorem reference_literal_102 :
    reference102 = expectedRow ⟨101, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_102 :
    referenceRow ⟨101, by decide⟩ = expectedRow ⟨101, by decide⟩ := by
  rw [reference_index_102]
  exact reference_literal_102

theorem reference_index_103 :
    referenceRow ⟨102, by decide⟩ = reference103 := rfl

theorem reference_literal_103 :
    reference103 = expectedRow ⟨102, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_103 :
    referenceRow ⟨102, by decide⟩ = expectedRow ⟨102, by decide⟩ := by
  rw [reference_index_103]
  exact reference_literal_103

theorem reference_index_104 :
    referenceRow ⟨103, by decide⟩ = reference104 := rfl

theorem reference_literal_104 :
    reference104 = expectedRow ⟨103, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_104 :
    referenceRow ⟨103, by decide⟩ = expectedRow ⟨103, by decide⟩ := by
  rw [reference_index_104]
  exact reference_literal_104

theorem reference_index_105 :
    referenceRow ⟨104, by decide⟩ = reference105 := rfl

theorem reference_literal_105 :
    reference105 = expectedRow ⟨104, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_105 :
    referenceRow ⟨104, by decide⟩ = expectedRow ⟨104, by decide⟩ := by
  rw [reference_index_105]
  exact reference_literal_105

theorem reference_index_106 :
    referenceRow ⟨105, by decide⟩ = reference106 := rfl

theorem reference_literal_106 :
    reference106 = expectedRow ⟨105, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_106 :
    referenceRow ⟨105, by decide⟩ = expectedRow ⟨105, by decide⟩ := by
  rw [reference_index_106]
  exact reference_literal_106

theorem reference_index_107 :
    referenceRow ⟨106, by decide⟩ = reference107 := rfl

theorem reference_literal_107 :
    reference107 = expectedRow ⟨106, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_107 :
    referenceRow ⟨106, by decide⟩ = expectedRow ⟨106, by decide⟩ := by
  rw [reference_index_107]
  exact reference_literal_107

theorem reference_index_108 :
    referenceRow ⟨107, by decide⟩ = reference108 := rfl

theorem reference_literal_108 :
    reference108 = expectedRow ⟨107, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_108 :
    referenceRow ⟨107, by decide⟩ = expectedRow ⟨107, by decide⟩ := by
  rw [reference_index_108]
  exact reference_literal_108

theorem reference_index_109 :
    referenceRow ⟨108, by decide⟩ = reference109 := rfl

theorem reference_literal_109 :
    reference109 = expectedRow ⟨108, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_109 :
    referenceRow ⟨108, by decide⟩ = expectedRow ⟨108, by decide⟩ := by
  rw [reference_index_109]
  exact reference_literal_109

theorem reference_index_110 :
    referenceRow ⟨109, by decide⟩ = reference110 := rfl

theorem reference_literal_110 :
    reference110 = expectedRow ⟨109, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_110 :
    referenceRow ⟨109, by decide⟩ = expectedRow ⟨109, by decide⟩ := by
  rw [reference_index_110]
  exact reference_literal_110

theorem reference_index_111 :
    referenceRow ⟨110, by decide⟩ = reference111 := rfl

theorem reference_literal_111 :
    reference111 = expectedRow ⟨110, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_111 :
    referenceRow ⟨110, by decide⟩ = expectedRow ⟨110, by decide⟩ := by
  rw [reference_index_111]
  exact reference_literal_111

theorem reference_index_112 :
    referenceRow ⟨111, by decide⟩ = reference112 := rfl

theorem reference_literal_112 :
    reference112 = expectedRow ⟨111, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_112 :
    referenceRow ⟨111, by decide⟩ = expectedRow ⟨111, by decide⟩ := by
  rw [reference_index_112]
  exact reference_literal_112

theorem reference_index_113 :
    referenceRow ⟨112, by decide⟩ = reference113 := rfl

theorem reference_literal_113 :
    reference113 = expectedRow ⟨112, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_113 :
    referenceRow ⟨112, by decide⟩ = expectedRow ⟨112, by decide⟩ := by
  rw [reference_index_113]
  exact reference_literal_113

theorem reference_index_114 :
    referenceRow ⟨113, by decide⟩ = reference114 := rfl

theorem reference_literal_114 :
    reference114 = expectedRow ⟨113, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_114 :
    referenceRow ⟨113, by decide⟩ = expectedRow ⟨113, by decide⟩ := by
  rw [reference_index_114]
  exact reference_literal_114

theorem reference_index_115 :
    referenceRow ⟨114, by decide⟩ = reference115 := rfl

theorem reference_literal_115 :
    reference115 = expectedRow ⟨114, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_115 :
    referenceRow ⟨114, by decide⟩ = expectedRow ⟨114, by decide⟩ := by
  rw [reference_index_115]
  exact reference_literal_115

theorem reference_index_116 :
    referenceRow ⟨115, by decide⟩ = reference116 := rfl

theorem reference_literal_116 :
    reference116 = expectedRow ⟨115, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_116 :
    referenceRow ⟨115, by decide⟩ = expectedRow ⟨115, by decide⟩ := by
  rw [reference_index_116]
  exact reference_literal_116

theorem reference_index_117 :
    referenceRow ⟨116, by decide⟩ = reference117 := rfl

theorem reference_literal_117 :
    reference117 = expectedRow ⟨116, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_117 :
    referenceRow ⟨116, by decide⟩ = expectedRow ⟨116, by decide⟩ := by
  rw [reference_index_117]
  exact reference_literal_117

theorem reference_index_118 :
    referenceRow ⟨117, by decide⟩ = reference118 := rfl

theorem reference_literal_118 :
    reference118 = expectedRow ⟨117, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_118 :
    referenceRow ⟨117, by decide⟩ = expectedRow ⟨117, by decide⟩ := by
  rw [reference_index_118]
  exact reference_literal_118

theorem reference_index_119 :
    referenceRow ⟨118, by decide⟩ = reference119 := rfl

theorem reference_literal_119 :
    reference119 = expectedRow ⟨118, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_119 :
    referenceRow ⟨118, by decide⟩ = expectedRow ⟨118, by decide⟩ := by
  rw [reference_index_119]
  exact reference_literal_119

theorem reference_index_120 :
    referenceRow ⟨119, by decide⟩ = reference120 := rfl

theorem reference_literal_120 :
    reference120 = expectedRow ⟨119, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_120 :
    referenceRow ⟨119, by decide⟩ = expectedRow ⟨119, by decide⟩ := by
  rw [reference_index_120]
  exact reference_literal_120

theorem reference_index_121 :
    referenceRow ⟨120, by decide⟩ = reference121 := rfl

theorem reference_literal_121 :
    reference121 = expectedRow ⟨120, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_121 :
    referenceRow ⟨120, by decide⟩ = expectedRow ⟨120, by decide⟩ := by
  rw [reference_index_121]
  exact reference_literal_121

theorem reference_index_122 :
    referenceRow ⟨121, by decide⟩ = reference122 := rfl

theorem reference_literal_122 :
    reference122 = expectedRow ⟨121, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_122 :
    referenceRow ⟨121, by decide⟩ = expectedRow ⟨121, by decide⟩ := by
  rw [reference_index_122]
  exact reference_literal_122

theorem reference_index_123 :
    referenceRow ⟨122, by decide⟩ = reference123 := rfl

theorem reference_literal_123 :
    reference123 = expectedRow ⟨122, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_123 :
    referenceRow ⟨122, by decide⟩ = expectedRow ⟨122, by decide⟩ := by
  rw [reference_index_123]
  exact reference_literal_123

theorem reference_index_124 :
    referenceRow ⟨123, by decide⟩ = reference124 := rfl

theorem reference_literal_124 :
    reference124 = expectedRow ⟨123, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_124 :
    referenceRow ⟨123, by decide⟩ = expectedRow ⟨123, by decide⟩ := by
  rw [reference_index_124]
  exact reference_literal_124

theorem reference_index_125 :
    referenceRow ⟨124, by decide⟩ = reference125 := rfl

theorem reference_literal_125 :
    reference125 = expectedRow ⟨124, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_125 :
    referenceRow ⟨124, by decide⟩ = expectedRow ⟨124, by decide⟩ := by
  rw [reference_index_125]
  exact reference_literal_125

theorem reference_index_126 :
    referenceRow ⟨125, by decide⟩ = reference126 := rfl

theorem reference_literal_126 :
    reference126 = expectedRow ⟨125, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_126 :
    referenceRow ⟨125, by decide⟩ = expectedRow ⟨125, by decide⟩ := by
  rw [reference_index_126]
  exact reference_literal_126

theorem reference_index_127 :
    referenceRow ⟨126, by decide⟩ = reference127 := rfl

theorem reference_literal_127 :
    reference127 = expectedRow ⟨126, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_127 :
    referenceRow ⟨126, by decide⟩ = expectedRow ⟨126, by decide⟩ := by
  rw [reference_index_127]
  exact reference_literal_127

theorem reference_index_128 :
    referenceRow ⟨127, by decide⟩ = reference128 := rfl

theorem reference_literal_128 :
    reference128 = expectedRow ⟨127, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_128 :
    referenceRow ⟨127, by decide⟩ = expectedRow ⟨127, by decide⟩ := by
  rw [reference_index_128]
  exact reference_literal_128

theorem reference_index_129 :
    referenceRow ⟨128, by decide⟩ = reference129 := rfl

theorem reference_literal_129 :
    reference129 = expectedRow ⟨128, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_129 :
    referenceRow ⟨128, by decide⟩ = expectedRow ⟨128, by decide⟩ := by
  rw [reference_index_129]
  exact reference_literal_129

theorem reference_index_130 :
    referenceRow ⟨129, by decide⟩ = reference130 := rfl

theorem reference_literal_130 :
    reference130 = expectedRow ⟨129, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_130 :
    referenceRow ⟨129, by decide⟩ = expectedRow ⟨129, by decide⟩ := by
  rw [reference_index_130]
  exact reference_literal_130

theorem reference_index_131 :
    referenceRow ⟨130, by decide⟩ = reference131 := rfl

theorem reference_literal_131 :
    reference131 = expectedRow ⟨130, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_131 :
    referenceRow ⟨130, by decide⟩ = expectedRow ⟨130, by decide⟩ := by
  rw [reference_index_131]
  exact reference_literal_131

theorem reference_index_132 :
    referenceRow ⟨131, by decide⟩ = reference132 := rfl

theorem reference_literal_132 :
    reference132 = expectedRow ⟨131, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_132 :
    referenceRow ⟨131, by decide⟩ = expectedRow ⟨131, by decide⟩ := by
  rw [reference_index_132]
  exact reference_literal_132

theorem reference_index_133 :
    referenceRow ⟨132, by decide⟩ = reference133 := rfl

theorem reference_literal_133 :
    reference133 = expectedRow ⟨132, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_133 :
    referenceRow ⟨132, by decide⟩ = expectedRow ⟨132, by decide⟩ := by
  rw [reference_index_133]
  exact reference_literal_133

theorem reference_index_134 :
    referenceRow ⟨133, by decide⟩ = reference134 := rfl

theorem reference_literal_134 :
    reference134 = expectedRow ⟨133, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_134 :
    referenceRow ⟨133, by decide⟩ = expectedRow ⟨133, by decide⟩ := by
  rw [reference_index_134]
  exact reference_literal_134

theorem reference_index_135 :
    referenceRow ⟨134, by decide⟩ = reference135 := rfl

theorem reference_literal_135 :
    reference135 = expectedRow ⟨134, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_135 :
    referenceRow ⟨134, by decide⟩ = expectedRow ⟨134, by decide⟩ := by
  rw [reference_index_135]
  exact reference_literal_135

theorem reference_index_136 :
    referenceRow ⟨135, by decide⟩ = reference136 := rfl

theorem reference_literal_136 :
    reference136 = expectedRow ⟨135, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_136 :
    referenceRow ⟨135, by decide⟩ = expectedRow ⟨135, by decide⟩ := by
  rw [reference_index_136]
  exact reference_literal_136

theorem reference_index_137 :
    referenceRow ⟨136, by decide⟩ = reference137 := rfl

theorem reference_literal_137 :
    reference137 = expectedRow ⟨136, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_137 :
    referenceRow ⟨136, by decide⟩ = expectedRow ⟨136, by decide⟩ := by
  rw [reference_index_137]
  exact reference_literal_137

theorem reference_index_138 :
    referenceRow ⟨137, by decide⟩ = reference138 := rfl

theorem reference_literal_138 :
    reference138 = expectedRow ⟨137, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_138 :
    referenceRow ⟨137, by decide⟩ = expectedRow ⟨137, by decide⟩ := by
  rw [reference_index_138]
  exact reference_literal_138

theorem reference_index_139 :
    referenceRow ⟨138, by decide⟩ = reference139 := rfl

theorem reference_literal_139 :
    reference139 = expectedRow ⟨138, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_139 :
    referenceRow ⟨138, by decide⟩ = expectedRow ⟨138, by decide⟩ := by
  rw [reference_index_139]
  exact reference_literal_139

theorem reference_index_140 :
    referenceRow ⟨139, by decide⟩ = reference140 := rfl

theorem reference_literal_140 :
    reference140 = expectedRow ⟨139, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_140 :
    referenceRow ⟨139, by decide⟩ = expectedRow ⟨139, by decide⟩ := by
  rw [reference_index_140]
  exact reference_literal_140

theorem reference_index_141 :
    referenceRow ⟨140, by decide⟩ = reference141 := rfl

theorem reference_literal_141 :
    reference141 = expectedRow ⟨140, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_141 :
    referenceRow ⟨140, by decide⟩ = expectedRow ⟨140, by decide⟩ := by
  rw [reference_index_141]
  exact reference_literal_141

theorem reference_index_142 :
    referenceRow ⟨141, by decide⟩ = reference142 := rfl

theorem reference_literal_142 :
    reference142 = expectedRow ⟨141, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_142 :
    referenceRow ⟨141, by decide⟩ = expectedRow ⟨141, by decide⟩ := by
  rw [reference_index_142]
  exact reference_literal_142

theorem reference_index_143 :
    referenceRow ⟨142, by decide⟩ = reference143 := rfl

theorem reference_literal_143 :
    reference143 = expectedRow ⟨142, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_143 :
    referenceRow ⟨142, by decide⟩ = expectedRow ⟨142, by decide⟩ := by
  rw [reference_index_143]
  exact reference_literal_143

theorem reference_index_144 :
    referenceRow ⟨143, by decide⟩ = reference144 := rfl

theorem reference_literal_144 :
    reference144 = expectedRow ⟨143, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_144 :
    referenceRow ⟨143, by decide⟩ = expectedRow ⟨143, by decide⟩ := by
  rw [reference_index_144]
  exact reference_literal_144

theorem reference_index_145 :
    referenceRow ⟨144, by decide⟩ = reference145 := rfl

theorem reference_literal_145 :
    reference145 = expectedRow ⟨144, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_145 :
    referenceRow ⟨144, by decide⟩ = expectedRow ⟨144, by decide⟩ := by
  rw [reference_index_145]
  exact reference_literal_145

theorem reference_index_146 :
    referenceRow ⟨145, by decide⟩ = reference146 := rfl

theorem reference_literal_146 :
    reference146 = expectedRow ⟨145, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_146 :
    referenceRow ⟨145, by decide⟩ = expectedRow ⟨145, by decide⟩ := by
  rw [reference_index_146]
  exact reference_literal_146

theorem reference_index_147 :
    referenceRow ⟨146, by decide⟩ = reference147 := rfl

theorem reference_literal_147 :
    reference147 = expectedRow ⟨146, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_147 :
    referenceRow ⟨146, by decide⟩ = expectedRow ⟨146, by decide⟩ := by
  rw [reference_index_147]
  exact reference_literal_147

theorem reference_index_148 :
    referenceRow ⟨147, by decide⟩ = reference148 := rfl

theorem reference_literal_148 :
    reference148 = expectedRow ⟨147, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_148 :
    referenceRow ⟨147, by decide⟩ = expectedRow ⟨147, by decide⟩ := by
  rw [reference_index_148]
  exact reference_literal_148

theorem reference_index_149 :
    referenceRow ⟨148, by decide⟩ = reference149 := rfl

theorem reference_literal_149 :
    reference149 = expectedRow ⟨148, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_149 :
    referenceRow ⟨148, by decide⟩ = expectedRow ⟨148, by decide⟩ := by
  rw [reference_index_149]
  exact reference_literal_149

theorem reference_index_150 :
    referenceRow ⟨149, by decide⟩ = reference150 := rfl

theorem reference_literal_150 :
    reference150 = expectedRow ⟨149, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_150 :
    referenceRow ⟨149, by decide⟩ = expectedRow ⟨149, by decide⟩ := by
  rw [reference_index_150]
  exact reference_literal_150

theorem reference_index_151 :
    referenceRow ⟨150, by decide⟩ = reference151 := rfl

theorem reference_literal_151 :
    reference151 = expectedRow ⟨150, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_151 :
    referenceRow ⟨150, by decide⟩ = expectedRow ⟨150, by decide⟩ := by
  rw [reference_index_151]
  exact reference_literal_151

theorem reference_index_152 :
    referenceRow ⟨151, by decide⟩ = reference152 := rfl

theorem reference_literal_152 :
    reference152 = expectedRow ⟨151, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_152 :
    referenceRow ⟨151, by decide⟩ = expectedRow ⟨151, by decide⟩ := by
  rw [reference_index_152]
  exact reference_literal_152

theorem reference_index_153 :
    referenceRow ⟨152, by decide⟩ = reference153 := rfl

theorem reference_literal_153 :
    reference153 = expectedRow ⟨152, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_153 :
    referenceRow ⟨152, by decide⟩ = expectedRow ⟨152, by decide⟩ := by
  rw [reference_index_153]
  exact reference_literal_153

theorem reference_index_154 :
    referenceRow ⟨153, by decide⟩ = reference154 := rfl

theorem reference_literal_154 :
    reference154 = expectedRow ⟨153, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_154 :
    referenceRow ⟨153, by decide⟩ = expectedRow ⟨153, by decide⟩ := by
  rw [reference_index_154]
  exact reference_literal_154

theorem reference_index_155 :
    referenceRow ⟨154, by decide⟩ = reference155 := rfl

theorem reference_literal_155 :
    reference155 = expectedRow ⟨154, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_155 :
    referenceRow ⟨154, by decide⟩ = expectedRow ⟨154, by decide⟩ := by
  rw [reference_index_155]
  exact reference_literal_155

theorem reference_index_156 :
    referenceRow ⟨155, by decide⟩ = reference156 := rfl

theorem reference_literal_156 :
    reference156 = expectedRow ⟨155, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_156 :
    referenceRow ⟨155, by decide⟩ = expectedRow ⟨155, by decide⟩ := by
  rw [reference_index_156]
  exact reference_literal_156

theorem reference_index_157 :
    referenceRow ⟨156, by decide⟩ = reference157 := rfl

theorem reference_literal_157 :
    reference157 = expectedRow ⟨156, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_157 :
    referenceRow ⟨156, by decide⟩ = expectedRow ⟨156, by decide⟩ := by
  rw [reference_index_157]
  exact reference_literal_157

theorem reference_index_158 :
    referenceRow ⟨157, by decide⟩ = reference158 := rfl

theorem reference_literal_158 :
    reference158 = expectedRow ⟨157, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_158 :
    referenceRow ⟨157, by decide⟩ = expectedRow ⟨157, by decide⟩ := by
  rw [reference_index_158]
  exact reference_literal_158

theorem reference_index_159 :
    referenceRow ⟨158, by decide⟩ = reference159 := rfl

theorem reference_literal_159 :
    reference159 = expectedRow ⟨158, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_159 :
    referenceRow ⟨158, by decide⟩ = expectedRow ⟨158, by decide⟩ := by
  rw [reference_index_159]
  exact reference_literal_159

theorem reference_index_160 :
    referenceRow ⟨159, by decide⟩ = reference160 := rfl

theorem reference_literal_160 :
    reference160 = expectedRow ⟨159, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_160 :
    referenceRow ⟨159, by decide⟩ = expectedRow ⟨159, by decide⟩ := by
  rw [reference_index_160]
  exact reference_literal_160

theorem reference_index_161 :
    referenceRow ⟨160, by decide⟩ = reference161 := rfl

theorem reference_literal_161 :
    reference161 = expectedRow ⟨160, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_161 :
    referenceRow ⟨160, by decide⟩ = expectedRow ⟨160, by decide⟩ := by
  rw [reference_index_161]
  exact reference_literal_161

theorem reference_index_162 :
    referenceRow ⟨161, by decide⟩ = reference162 := rfl

theorem reference_literal_162 :
    reference162 = expectedRow ⟨161, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_162 :
    referenceRow ⟨161, by decide⟩ = expectedRow ⟨161, by decide⟩ := by
  rw [reference_index_162]
  exact reference_literal_162

theorem reference_index_163 :
    referenceRow ⟨162, by decide⟩ = reference163 := rfl

theorem reference_literal_163 :
    reference163 = expectedRow ⟨162, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_163 :
    referenceRow ⟨162, by decide⟩ = expectedRow ⟨162, by decide⟩ := by
  rw [reference_index_163]
  exact reference_literal_163

theorem reference_index_164 :
    referenceRow ⟨163, by decide⟩ = reference164 := rfl

theorem reference_literal_164 :
    reference164 = expectedRow ⟨163, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_164 :
    referenceRow ⟨163, by decide⟩ = expectedRow ⟨163, by decide⟩ := by
  rw [reference_index_164]
  exact reference_literal_164

theorem reference_index_165 :
    referenceRow ⟨164, by decide⟩ = reference165 := rfl

theorem reference_literal_165 :
    reference165 = expectedRow ⟨164, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_165 :
    referenceRow ⟨164, by decide⟩ = expectedRow ⟨164, by decide⟩ := by
  rw [reference_index_165]
  exact reference_literal_165

theorem reference_index_166 :
    referenceRow ⟨165, by decide⟩ = reference166 := rfl

theorem reference_literal_166 :
    reference166 = expectedRow ⟨165, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_166 :
    referenceRow ⟨165, by decide⟩ = expectedRow ⟨165, by decide⟩ := by
  rw [reference_index_166]
  exact reference_literal_166

theorem reference_index_167 :
    referenceRow ⟨166, by decide⟩ = reference167 := rfl

theorem reference_literal_167 :
    reference167 = expectedRow ⟨166, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_167 :
    referenceRow ⟨166, by decide⟩ = expectedRow ⟨166, by decide⟩ := by
  rw [reference_index_167]
  exact reference_literal_167

theorem reference_index_168 :
    referenceRow ⟨167, by decide⟩ = reference168 := rfl

theorem reference_literal_168 :
    reference168 = expectedRow ⟨167, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_168 :
    referenceRow ⟨167, by decide⟩ = expectedRow ⟨167, by decide⟩ := by
  rw [reference_index_168]
  exact reference_literal_168

theorem reference_index_169 :
    referenceRow ⟨168, by decide⟩ = reference169 := rfl

theorem reference_literal_169 :
    reference169 = expectedRow ⟨168, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_169 :
    referenceRow ⟨168, by decide⟩ = expectedRow ⟨168, by decide⟩ := by
  rw [reference_index_169]
  exact reference_literal_169

theorem reference_index_170 :
    referenceRow ⟨169, by decide⟩ = reference170 := rfl

theorem reference_literal_170 :
    reference170 = expectedRow ⟨169, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_170 :
    referenceRow ⟨169, by decide⟩ = expectedRow ⟨169, by decide⟩ := by
  rw [reference_index_170]
  exact reference_literal_170

theorem reference_index_171 :
    referenceRow ⟨170, by decide⟩ = reference171 := rfl

theorem reference_literal_171 :
    reference171 = expectedRow ⟨170, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_171 :
    referenceRow ⟨170, by decide⟩ = expectedRow ⟨170, by decide⟩ := by
  rw [reference_index_171]
  exact reference_literal_171

theorem reference_index_172 :
    referenceRow ⟨171, by decide⟩ = reference172 := rfl

theorem reference_literal_172 :
    reference172 = expectedRow ⟨171, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_172 :
    referenceRow ⟨171, by decide⟩ = expectedRow ⟨171, by decide⟩ := by
  rw [reference_index_172]
  exact reference_literal_172

theorem reference_index_173 :
    referenceRow ⟨172, by decide⟩ = reference173 := rfl

theorem reference_literal_173 :
    reference173 = expectedRow ⟨172, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_173 :
    referenceRow ⟨172, by decide⟩ = expectedRow ⟨172, by decide⟩ := by
  rw [reference_index_173]
  exact reference_literal_173

theorem reference_index_174 :
    referenceRow ⟨173, by decide⟩ = reference174 := rfl

theorem reference_literal_174 :
    reference174 = expectedRow ⟨173, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_174 :
    referenceRow ⟨173, by decide⟩ = expectedRow ⟨173, by decide⟩ := by
  rw [reference_index_174]
  exact reference_literal_174

theorem reference_index_175 :
    referenceRow ⟨174, by decide⟩ = reference175 := rfl

theorem reference_literal_175 :
    reference175 = expectedRow ⟨174, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_175 :
    referenceRow ⟨174, by decide⟩ = expectedRow ⟨174, by decide⟩ := by
  rw [reference_index_175]
  exact reference_literal_175

theorem reference_index_176 :
    referenceRow ⟨175, by decide⟩ = reference176 := rfl

theorem reference_literal_176 :
    reference176 = expectedRow ⟨175, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_176 :
    referenceRow ⟨175, by decide⟩ = expectedRow ⟨175, by decide⟩ := by
  rw [reference_index_176]
  exact reference_literal_176

theorem reference_index_177 :
    referenceRow ⟨176, by decide⟩ = reference177 := rfl

theorem reference_literal_177 :
    reference177 = expectedRow ⟨176, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_177 :
    referenceRow ⟨176, by decide⟩ = expectedRow ⟨176, by decide⟩ := by
  rw [reference_index_177]
  exact reference_literal_177

theorem reference_index_178 :
    referenceRow ⟨177, by decide⟩ = reference178 := rfl

theorem reference_literal_178 :
    reference178 = expectedRow ⟨177, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_178 :
    referenceRow ⟨177, by decide⟩ = expectedRow ⟨177, by decide⟩ := by
  rw [reference_index_178]
  exact reference_literal_178

theorem reference_index_179 :
    referenceRow ⟨178, by decide⟩ = reference179 := rfl

theorem reference_literal_179 :
    reference179 = expectedRow ⟨178, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_179 :
    referenceRow ⟨178, by decide⟩ = expectedRow ⟨178, by decide⟩ := by
  rw [reference_index_179]
  exact reference_literal_179

theorem reference_index_180 :
    referenceRow ⟨179, by decide⟩ = reference180 := rfl

theorem reference_literal_180 :
    reference180 = expectedRow ⟨179, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_180 :
    referenceRow ⟨179, by decide⟩ = expectedRow ⟨179, by decide⟩ := by
  rw [reference_index_180]
  exact reference_literal_180

theorem reference_index_181 :
    referenceRow ⟨180, by decide⟩ = reference181 := rfl

theorem reference_literal_181 :
    reference181 = expectedRow ⟨180, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_181 :
    referenceRow ⟨180, by decide⟩ = expectedRow ⟨180, by decide⟩ := by
  rw [reference_index_181]
  exact reference_literal_181

theorem reference_index_182 :
    referenceRow ⟨181, by decide⟩ = reference182 := rfl

theorem reference_literal_182 :
    reference182 = expectedRow ⟨181, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_182 :
    referenceRow ⟨181, by decide⟩ = expectedRow ⟨181, by decide⟩ := by
  rw [reference_index_182]
  exact reference_literal_182

theorem reference_index_183 :
    referenceRow ⟨182, by decide⟩ = reference183 := rfl

theorem reference_literal_183 :
    reference183 = expectedRow ⟨182, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_183 :
    referenceRow ⟨182, by decide⟩ = expectedRow ⟨182, by decide⟩ := by
  rw [reference_index_183]
  exact reference_literal_183

theorem reference_index_184 :
    referenceRow ⟨183, by decide⟩ = reference184 := rfl

theorem reference_literal_184 :
    reference184 = expectedRow ⟨183, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_184 :
    referenceRow ⟨183, by decide⟩ = expectedRow ⟨183, by decide⟩ := by
  rw [reference_index_184]
  exact reference_literal_184

theorem reference_index_185 :
    referenceRow ⟨184, by decide⟩ = reference185 := rfl

theorem reference_literal_185 :
    reference185 = expectedRow ⟨184, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_185 :
    referenceRow ⟨184, by decide⟩ = expectedRow ⟨184, by decide⟩ := by
  rw [reference_index_185]
  exact reference_literal_185

theorem reference_index_186 :
    referenceRow ⟨185, by decide⟩ = reference186 := rfl

theorem reference_literal_186 :
    reference186 = expectedRow ⟨185, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_186 :
    referenceRow ⟨185, by decide⟩ = expectedRow ⟨185, by decide⟩ := by
  rw [reference_index_186]
  exact reference_literal_186

theorem reference_index_187 :
    referenceRow ⟨186, by decide⟩ = reference187 := rfl

theorem reference_literal_187 :
    reference187 = expectedRow ⟨186, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_187 :
    referenceRow ⟨186, by decide⟩ = expectedRow ⟨186, by decide⟩ := by
  rw [reference_index_187]
  exact reference_literal_187

theorem reference_index_188 :
    referenceRow ⟨187, by decide⟩ = reference188 := rfl

theorem reference_literal_188 :
    reference188 = expectedRow ⟨187, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_188 :
    referenceRow ⟨187, by decide⟩ = expectedRow ⟨187, by decide⟩ := by
  rw [reference_index_188]
  exact reference_literal_188

theorem reference_index_189 :
    referenceRow ⟨188, by decide⟩ = reference189 := rfl

theorem reference_literal_189 :
    reference189 = expectedRow ⟨188, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_189 :
    referenceRow ⟨188, by decide⟩ = expectedRow ⟨188, by decide⟩ := by
  rw [reference_index_189]
  exact reference_literal_189

theorem reference_index_190 :
    referenceRow ⟨189, by decide⟩ = reference190 := rfl

theorem reference_literal_190 :
    reference190 = expectedRow ⟨189, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_190 :
    referenceRow ⟨189, by decide⟩ = expectedRow ⟨189, by decide⟩ := by
  rw [reference_index_190]
  exact reference_literal_190

theorem reference_index_191 :
    referenceRow ⟨190, by decide⟩ = reference191 := rfl

theorem reference_literal_191 :
    reference191 = expectedRow ⟨190, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_191 :
    referenceRow ⟨190, by decide⟩ = expectedRow ⟨190, by decide⟩ := by
  rw [reference_index_191]
  exact reference_literal_191

theorem reference_index_192 :
    referenceRow ⟨191, by decide⟩ = reference192 := rfl

theorem reference_literal_192 :
    reference192 = expectedRow ⟨191, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_192 :
    referenceRow ⟨191, by decide⟩ = expectedRow ⟨191, by decide⟩ := by
  rw [reference_index_192]
  exact reference_literal_192

theorem reference_index_193 :
    referenceRow ⟨192, by decide⟩ = reference193 := rfl

theorem reference_literal_193 :
    reference193 = expectedRow ⟨192, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_193 :
    referenceRow ⟨192, by decide⟩ = expectedRow ⟨192, by decide⟩ := by
  rw [reference_index_193]
  exact reference_literal_193

theorem reference_index_194 :
    referenceRow ⟨193, by decide⟩ = reference194 := rfl

theorem reference_literal_194 :
    reference194 = expectedRow ⟨193, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_194 :
    referenceRow ⟨193, by decide⟩ = expectedRow ⟨193, by decide⟩ := by
  rw [reference_index_194]
  exact reference_literal_194

theorem reference_index_195 :
    referenceRow ⟨194, by decide⟩ = reference195 := rfl

theorem reference_literal_195 :
    reference195 = expectedRow ⟨194, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_195 :
    referenceRow ⟨194, by decide⟩ = expectedRow ⟨194, by decide⟩ := by
  rw [reference_index_195]
  exact reference_literal_195

theorem reference_index_196 :
    referenceRow ⟨195, by decide⟩ = reference196 := rfl

theorem reference_literal_196 :
    reference196 = expectedRow ⟨195, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_196 :
    referenceRow ⟨195, by decide⟩ = expectedRow ⟨195, by decide⟩ := by
  rw [reference_index_196]
  exact reference_literal_196

theorem reference_index_197 :
    referenceRow ⟨196, by decide⟩ = reference197 := rfl

theorem reference_literal_197 :
    reference197 = expectedRow ⟨196, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_197 :
    referenceRow ⟨196, by decide⟩ = expectedRow ⟨196, by decide⟩ := by
  rw [reference_index_197]
  exact reference_literal_197

theorem reference_index_198 :
    referenceRow ⟨197, by decide⟩ = reference198 := rfl

theorem reference_literal_198 :
    reference198 = expectedRow ⟨197, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_198 :
    referenceRow ⟨197, by decide⟩ = expectedRow ⟨197, by decide⟩ := by
  rw [reference_index_198]
  exact reference_literal_198

theorem reference_index_199 :
    referenceRow ⟨198, by decide⟩ = reference199 := rfl

theorem reference_literal_199 :
    reference199 = expectedRow ⟨198, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_199 :
    referenceRow ⟨198, by decide⟩ = expectedRow ⟨198, by decide⟩ := by
  rw [reference_index_199]
  exact reference_literal_199

theorem reference_index_200 :
    referenceRow ⟨199, by decide⟩ = reference200 := rfl

theorem reference_literal_200 :
    reference200 = expectedRow ⟨199, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_200 :
    referenceRow ⟨199, by decide⟩ = expectedRow ⟨199, by decide⟩ := by
  rw [reference_index_200]
  exact reference_literal_200

theorem reference_index_201 :
    referenceRow ⟨200, by decide⟩ = reference201 := rfl

theorem reference_literal_201 :
    reference201 = expectedRow ⟨200, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_201 :
    referenceRow ⟨200, by decide⟩ = expectedRow ⟨200, by decide⟩ := by
  rw [reference_index_201]
  exact reference_literal_201

theorem reference_index_202 :
    referenceRow ⟨201, by decide⟩ = reference202 := rfl

theorem reference_literal_202 :
    reference202 = expectedRow ⟨201, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_202 :
    referenceRow ⟨201, by decide⟩ = expectedRow ⟨201, by decide⟩ := by
  rw [reference_index_202]
  exact reference_literal_202

theorem reference_index_203 :
    referenceRow ⟨202, by decide⟩ = reference203 := rfl

theorem reference_literal_203 :
    reference203 = expectedRow ⟨202, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_203 :
    referenceRow ⟨202, by decide⟩ = expectedRow ⟨202, by decide⟩ := by
  rw [reference_index_203]
  exact reference_literal_203

theorem reference_index_204 :
    referenceRow ⟨203, by decide⟩ = reference204 := rfl

theorem reference_literal_204 :
    reference204 = expectedRow ⟨203, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_204 :
    referenceRow ⟨203, by decide⟩ = expectedRow ⟨203, by decide⟩ := by
  rw [reference_index_204]
  exact reference_literal_204

theorem reference_index_205 :
    referenceRow ⟨204, by decide⟩ = reference205 := rfl

theorem reference_literal_205 :
    reference205 = expectedRow ⟨204, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_205 :
    referenceRow ⟨204, by decide⟩ = expectedRow ⟨204, by decide⟩ := by
  rw [reference_index_205]
  exact reference_literal_205

theorem reference_index_206 :
    referenceRow ⟨205, by decide⟩ = reference206 := rfl

theorem reference_literal_206 :
    reference206 = expectedRow ⟨205, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_206 :
    referenceRow ⟨205, by decide⟩ = expectedRow ⟨205, by decide⟩ := by
  rw [reference_index_206]
  exact reference_literal_206

theorem reference_index_207 :
    referenceRow ⟨206, by decide⟩ = reference207 := rfl

theorem reference_literal_207 :
    reference207 = expectedRow ⟨206, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_207 :
    referenceRow ⟨206, by decide⟩ = expectedRow ⟨206, by decide⟩ := by
  rw [reference_index_207]
  exact reference_literal_207

theorem reference_index_208 :
    referenceRow ⟨207, by decide⟩ = reference208 := rfl

theorem reference_literal_208 :
    reference208 = expectedRow ⟨207, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_208 :
    referenceRow ⟨207, by decide⟩ = expectedRow ⟨207, by decide⟩ := by
  rw [reference_index_208]
  exact reference_literal_208

theorem reference_index_209 :
    referenceRow ⟨208, by decide⟩ = reference209 := rfl

theorem reference_literal_209 :
    reference209 = expectedRow ⟨208, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_209 :
    referenceRow ⟨208, by decide⟩ = expectedRow ⟨208, by decide⟩ := by
  rw [reference_index_209]
  exact reference_literal_209

theorem reference_index_210 :
    referenceRow ⟨209, by decide⟩ = reference210 := rfl

theorem reference_literal_210 :
    reference210 = expectedRow ⟨209, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_210 :
    referenceRow ⟨209, by decide⟩ = expectedRow ⟨209, by decide⟩ := by
  rw [reference_index_210]
  exact reference_literal_210

theorem reference_index_211 :
    referenceRow ⟨210, by decide⟩ = reference211 := rfl

theorem reference_literal_211 :
    reference211 = expectedRow ⟨210, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_211 :
    referenceRow ⟨210, by decide⟩ = expectedRow ⟨210, by decide⟩ := by
  rw [reference_index_211]
  exact reference_literal_211

theorem reference_index_212 :
    referenceRow ⟨211, by decide⟩ = reference212 := rfl

theorem reference_literal_212 :
    reference212 = expectedRow ⟨211, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_212 :
    referenceRow ⟨211, by decide⟩ = expectedRow ⟨211, by decide⟩ := by
  rw [reference_index_212]
  exact reference_literal_212

theorem reference_index_213 :
    referenceRow ⟨212, by decide⟩ = reference213 := rfl

theorem reference_literal_213 :
    reference213 = expectedRow ⟨212, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_213 :
    referenceRow ⟨212, by decide⟩ = expectedRow ⟨212, by decide⟩ := by
  rw [reference_index_213]
  exact reference_literal_213

theorem reference_index_214 :
    referenceRow ⟨213, by decide⟩ = reference214 := rfl

theorem reference_literal_214 :
    reference214 = expectedRow ⟨213, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_214 :
    referenceRow ⟨213, by decide⟩ = expectedRow ⟨213, by decide⟩ := by
  rw [reference_index_214]
  exact reference_literal_214

theorem reference_index_215 :
    referenceRow ⟨214, by decide⟩ = reference215 := rfl

theorem reference_literal_215 :
    reference215 = expectedRow ⟨214, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_215 :
    referenceRow ⟨214, by decide⟩ = expectedRow ⟨214, by decide⟩ := by
  rw [reference_index_215]
  exact reference_literal_215

theorem reference_index_216 :
    referenceRow ⟨215, by decide⟩ = reference216 := rfl

theorem reference_literal_216 :
    reference216 = expectedRow ⟨215, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_216 :
    referenceRow ⟨215, by decide⟩ = expectedRow ⟨215, by decide⟩ := by
  rw [reference_index_216]
  exact reference_literal_216

theorem reference_index_217 :
    referenceRow ⟨216, by decide⟩ = reference217 := rfl

theorem reference_literal_217 :
    reference217 = expectedRow ⟨216, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_217 :
    referenceRow ⟨216, by decide⟩ = expectedRow ⟨216, by decide⟩ := by
  rw [reference_index_217]
  exact reference_literal_217

theorem reference_index_218 :
    referenceRow ⟨217, by decide⟩ = reference218 := rfl

theorem reference_literal_218 :
    reference218 = expectedRow ⟨217, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_218 :
    referenceRow ⟨217, by decide⟩ = expectedRow ⟨217, by decide⟩ := by
  rw [reference_index_218]
  exact reference_literal_218

theorem reference_index_219 :
    referenceRow ⟨218, by decide⟩ = reference219 := rfl

theorem reference_literal_219 :
    reference219 = expectedRow ⟨218, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_219 :
    referenceRow ⟨218, by decide⟩ = expectedRow ⟨218, by decide⟩ := by
  rw [reference_index_219]
  exact reference_literal_219

theorem reference_index_220 :
    referenceRow ⟨219, by decide⟩ = reference220 := rfl

theorem reference_literal_220 :
    reference220 = expectedRow ⟨219, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_220 :
    referenceRow ⟨219, by decide⟩ = expectedRow ⟨219, by decide⟩ := by
  rw [reference_index_220]
  exact reference_literal_220

theorem reference_index_221 :
    referenceRow ⟨220, by decide⟩ = reference221 := rfl

theorem reference_literal_221 :
    reference221 = expectedRow ⟨220, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_221 :
    referenceRow ⟨220, by decide⟩ = expectedRow ⟨220, by decide⟩ := by
  rw [reference_index_221]
  exact reference_literal_221

theorem reference_index_222 :
    referenceRow ⟨221, by decide⟩ = reference222 := rfl

theorem reference_literal_222 :
    reference222 = expectedRow ⟨221, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_222 :
    referenceRow ⟨221, by decide⟩ = expectedRow ⟨221, by decide⟩ := by
  rw [reference_index_222]
  exact reference_literal_222

theorem reference_index_223 :
    referenceRow ⟨222, by decide⟩ = reference223 := rfl

theorem reference_literal_223 :
    reference223 = expectedRow ⟨222, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_223 :
    referenceRow ⟨222, by decide⟩ = expectedRow ⟨222, by decide⟩ := by
  rw [reference_index_223]
  exact reference_literal_223

theorem reference_index_224 :
    referenceRow ⟨223, by decide⟩ = reference224 := rfl

theorem reference_literal_224 :
    reference224 = expectedRow ⟨223, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_224 :
    referenceRow ⟨223, by decide⟩ = expectedRow ⟨223, by decide⟩ := by
  rw [reference_index_224]
  exact reference_literal_224

theorem reference_index_225 :
    referenceRow ⟨224, by decide⟩ = reference225 := rfl

theorem reference_literal_225 :
    reference225 = expectedRow ⟨224, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_225 :
    referenceRow ⟨224, by decide⟩ = expectedRow ⟨224, by decide⟩ := by
  rw [reference_index_225]
  exact reference_literal_225

theorem reference_index_226 :
    referenceRow ⟨225, by decide⟩ = reference226 := rfl

theorem reference_literal_226 :
    reference226 = expectedRow ⟨225, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_226 :
    referenceRow ⟨225, by decide⟩ = expectedRow ⟨225, by decide⟩ := by
  rw [reference_index_226]
  exact reference_literal_226

theorem reference_index_227 :
    referenceRow ⟨226, by decide⟩ = reference227 := rfl

theorem reference_literal_227 :
    reference227 = expectedRow ⟨226, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_227 :
    referenceRow ⟨226, by decide⟩ = expectedRow ⟨226, by decide⟩ := by
  rw [reference_index_227]
  exact reference_literal_227

theorem reference_index_228 :
    referenceRow ⟨227, by decide⟩ = reference228 := rfl

theorem reference_literal_228 :
    reference228 = expectedRow ⟨227, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_228 :
    referenceRow ⟨227, by decide⟩ = expectedRow ⟨227, by decide⟩ := by
  rw [reference_index_228]
  exact reference_literal_228

theorem reference_index_229 :
    referenceRow ⟨228, by decide⟩ = reference229 := rfl

theorem reference_literal_229 :
    reference229 = expectedRow ⟨228, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_229 :
    referenceRow ⟨228, by decide⟩ = expectedRow ⟨228, by decide⟩ := by
  rw [reference_index_229]
  exact reference_literal_229

theorem reference_index_230 :
    referenceRow ⟨229, by decide⟩ = reference230 := rfl

theorem reference_literal_230 :
    reference230 = expectedRow ⟨229, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_230 :
    referenceRow ⟨229, by decide⟩ = expectedRow ⟨229, by decide⟩ := by
  rw [reference_index_230]
  exact reference_literal_230

theorem reference_index_231 :
    referenceRow ⟨230, by decide⟩ = reference231 := rfl

theorem reference_literal_231 :
    reference231 = expectedRow ⟨230, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_231 :
    referenceRow ⟨230, by decide⟩ = expectedRow ⟨230, by decide⟩ := by
  rw [reference_index_231]
  exact reference_literal_231

theorem reference_index_232 :
    referenceRow ⟨231, by decide⟩ = reference232 := rfl

theorem reference_literal_232 :
    reference232 = expectedRow ⟨231, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_232 :
    referenceRow ⟨231, by decide⟩ = expectedRow ⟨231, by decide⟩ := by
  rw [reference_index_232]
  exact reference_literal_232

theorem reference_index_233 :
    referenceRow ⟨232, by decide⟩ = reference233 := rfl

theorem reference_literal_233 :
    reference233 = expectedRow ⟨232, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_233 :
    referenceRow ⟨232, by decide⟩ = expectedRow ⟨232, by decide⟩ := by
  rw [reference_index_233]
  exact reference_literal_233

theorem reference_index_234 :
    referenceRow ⟨233, by decide⟩ = reference234 := rfl

theorem reference_literal_234 :
    reference234 = expectedRow ⟨233, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_234 :
    referenceRow ⟨233, by decide⟩ = expectedRow ⟨233, by decide⟩ := by
  rw [reference_index_234]
  exact reference_literal_234

theorem reference_index_235 :
    referenceRow ⟨234, by decide⟩ = reference235 := rfl

theorem reference_literal_235 :
    reference235 = expectedRow ⟨234, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_235 :
    referenceRow ⟨234, by decide⟩ = expectedRow ⟨234, by decide⟩ := by
  rw [reference_index_235]
  exact reference_literal_235

theorem reference_index_236 :
    referenceRow ⟨235, by decide⟩ = reference236 := rfl

theorem reference_literal_236 :
    reference236 = expectedRow ⟨235, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_236 :
    referenceRow ⟨235, by decide⟩ = expectedRow ⟨235, by decide⟩ := by
  rw [reference_index_236]
  exact reference_literal_236

theorem reference_index_237 :
    referenceRow ⟨236, by decide⟩ = reference237 := rfl

theorem reference_literal_237 :
    reference237 = expectedRow ⟨236, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_237 :
    referenceRow ⟨236, by decide⟩ = expectedRow ⟨236, by decide⟩ := by
  rw [reference_index_237]
  exact reference_literal_237

theorem reference_index_238 :
    referenceRow ⟨237, by decide⟩ = reference238 := rfl

theorem reference_literal_238 :
    reference238 = expectedRow ⟨237, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_238 :
    referenceRow ⟨237, by decide⟩ = expectedRow ⟨237, by decide⟩ := by
  rw [reference_index_238]
  exact reference_literal_238

theorem reference_index_239 :
    referenceRow ⟨238, by decide⟩ = reference239 := rfl

theorem reference_literal_239 :
    reference239 = expectedRow ⟨238, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_239 :
    referenceRow ⟨238, by decide⟩ = expectedRow ⟨238, by decide⟩ := by
  rw [reference_index_239]
  exact reference_literal_239

theorem reference_index_240 :
    referenceRow ⟨239, by decide⟩ = reference240 := rfl

theorem reference_literal_240 :
    reference240 = expectedRow ⟨239, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_240 :
    referenceRow ⟨239, by decide⟩ = expectedRow ⟨239, by decide⟩ := by
  rw [reference_index_240]
  exact reference_literal_240

theorem reference_index_241 :
    referenceRow ⟨240, by decide⟩ = reference241 := rfl

theorem reference_literal_241 :
    reference241 = expectedRow ⟨240, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_241 :
    referenceRow ⟨240, by decide⟩ = expectedRow ⟨240, by decide⟩ := by
  rw [reference_index_241]
  exact reference_literal_241

theorem reference_index_242 :
    referenceRow ⟨241, by decide⟩ = reference242 := rfl

theorem reference_literal_242 :
    reference242 = expectedRow ⟨241, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_242 :
    referenceRow ⟨241, by decide⟩ = expectedRow ⟨241, by decide⟩ := by
  rw [reference_index_242]
  exact reference_literal_242

theorem reference_index_243 :
    referenceRow ⟨242, by decide⟩ = reference243 := rfl

theorem reference_literal_243 :
    reference243 = expectedRow ⟨242, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_243 :
    referenceRow ⟨242, by decide⟩ = expectedRow ⟨242, by decide⟩ := by
  rw [reference_index_243]
  exact reference_literal_243

theorem reference_index_244 :
    referenceRow ⟨243, by decide⟩ = reference244 := rfl

theorem reference_literal_244 :
    reference244 = expectedRow ⟨243, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_244 :
    referenceRow ⟨243, by decide⟩ = expectedRow ⟨243, by decide⟩ := by
  rw [reference_index_244]
  exact reference_literal_244

theorem reference_index_245 :
    referenceRow ⟨244, by decide⟩ = reference245 := rfl

theorem reference_literal_245 :
    reference245 = expectedRow ⟨244, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_245 :
    referenceRow ⟨244, by decide⟩ = expectedRow ⟨244, by decide⟩ := by
  rw [reference_index_245]
  exact reference_literal_245

theorem reference_index_246 :
    referenceRow ⟨245, by decide⟩ = reference246 := rfl

theorem reference_literal_246 :
    reference246 = expectedRow ⟨245, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_246 :
    referenceRow ⟨245, by decide⟩ = expectedRow ⟨245, by decide⟩ := by
  rw [reference_index_246]
  exact reference_literal_246

theorem reference_index_247 :
    referenceRow ⟨246, by decide⟩ = reference247 := rfl

theorem reference_literal_247 :
    reference247 = expectedRow ⟨246, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_247 :
    referenceRow ⟨246, by decide⟩ = expectedRow ⟨246, by decide⟩ := by
  rw [reference_index_247]
  exact reference_literal_247

theorem reference_index_248 :
    referenceRow ⟨247, by decide⟩ = reference248 := rfl

theorem reference_literal_248 :
    reference248 = expectedRow ⟨247, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_248 :
    referenceRow ⟨247, by decide⟩ = expectedRow ⟨247, by decide⟩ := by
  rw [reference_index_248]
  exact reference_literal_248

theorem reference_index_249 :
    referenceRow ⟨248, by decide⟩ = reference249 := rfl

theorem reference_literal_249 :
    reference249 = expectedRow ⟨248, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_249 :
    referenceRow ⟨248, by decide⟩ = expectedRow ⟨248, by decide⟩ := by
  rw [reference_index_249]
  exact reference_literal_249

theorem reference_index_250 :
    referenceRow ⟨249, by decide⟩ = reference250 := rfl

theorem reference_literal_250 :
    reference250 = expectedRow ⟨249, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_250 :
    referenceRow ⟨249, by decide⟩ = expectedRow ⟨249, by decide⟩ := by
  rw [reference_index_250]
  exact reference_literal_250

theorem reference_index_251 :
    referenceRow ⟨250, by decide⟩ = reference251 := rfl

theorem reference_literal_251 :
    reference251 = expectedRow ⟨250, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_251 :
    referenceRow ⟨250, by decide⟩ = expectedRow ⟨250, by decide⟩ := by
  rw [reference_index_251]
  exact reference_literal_251

theorem reference_index_252 :
    referenceRow ⟨251, by decide⟩ = reference252 := rfl

theorem reference_literal_252 :
    reference252 = expectedRow ⟨251, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_252 :
    referenceRow ⟨251, by decide⟩ = expectedRow ⟨251, by decide⟩ := by
  rw [reference_index_252]
  exact reference_literal_252

theorem reference_index_253 :
    referenceRow ⟨252, by decide⟩ = reference253 := rfl

theorem reference_literal_253 :
    reference253 = expectedRow ⟨252, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_253 :
    referenceRow ⟨252, by decide⟩ = expectedRow ⟨252, by decide⟩ := by
  rw [reference_index_253]
  exact reference_literal_253

theorem reference_index_254 :
    referenceRow ⟨253, by decide⟩ = reference254 := rfl

theorem reference_literal_254 :
    reference254 = expectedRow ⟨253, by decide⟩ := by
  apply row_ext <;> decide +kernel

theorem reference_return_254 :
    referenceRow ⟨253, by decide⟩ = expectedRow ⟨253, by decide⟩ := by
  rw [reference_index_254]
  exact reference_literal_254

theorem reference_return_chunk00 (j : Fin 16) :
    referenceRow ⟨j.val + 0, by omega⟩ = expectedRow ⟨j.val + 0, by omega⟩ := by
  fin_cases j
  · exact reference_return_001
  · exact reference_return_002
  · exact reference_return_003
  · exact reference_return_004
  · exact reference_return_005
  · exact reference_return_006
  · exact reference_return_007
  · exact reference_return_008
  · exact reference_return_009
  · exact reference_return_010
  · exact reference_return_011
  · exact reference_return_012
  · exact reference_return_013
  · exact reference_return_014
  · exact reference_return_015
  · exact reference_return_016

theorem reference_return_chunk01 (j : Fin 16) :
    referenceRow ⟨j.val + 16, by omega⟩ = expectedRow ⟨j.val + 16, by omega⟩ := by
  fin_cases j
  · exact reference_return_017
  · exact reference_return_018
  · exact reference_return_019
  · exact reference_return_020
  · exact reference_return_021
  · exact reference_return_022
  · exact reference_return_023
  · exact reference_return_024
  · exact reference_return_025
  · exact reference_return_026
  · exact reference_return_027
  · exact reference_return_028
  · exact reference_return_029
  · exact reference_return_030
  · exact reference_return_031
  · exact reference_return_032

theorem reference_return_chunk02 (j : Fin 16) :
    referenceRow ⟨j.val + 32, by omega⟩ = expectedRow ⟨j.val + 32, by omega⟩ := by
  fin_cases j
  · exact reference_return_033
  · exact reference_return_034
  · exact reference_return_035
  · exact reference_return_036
  · exact reference_return_037
  · exact reference_return_038
  · exact reference_return_039
  · exact reference_return_040
  · exact reference_return_041
  · exact reference_return_042
  · exact reference_return_043
  · exact reference_return_044
  · exact reference_return_045
  · exact reference_return_046
  · exact reference_return_047
  · exact reference_return_048

theorem reference_return_chunk03 (j : Fin 16) :
    referenceRow ⟨j.val + 48, by omega⟩ = expectedRow ⟨j.val + 48, by omega⟩ := by
  fin_cases j
  · exact reference_return_049
  · exact reference_return_050
  · exact reference_return_051
  · exact reference_return_052
  · exact reference_return_053
  · exact reference_return_054
  · exact reference_return_055
  · exact reference_return_056
  · exact reference_return_057
  · exact reference_return_058
  · exact reference_return_059
  · exact reference_return_060
  · exact reference_return_061
  · exact reference_return_062
  · exact reference_return_063
  · exact reference_return_064

theorem reference_return_chunk04 (j : Fin 16) :
    referenceRow ⟨j.val + 64, by omega⟩ = expectedRow ⟨j.val + 64, by omega⟩ := by
  fin_cases j
  · exact reference_return_065
  · exact reference_return_066
  · exact reference_return_067
  · exact reference_return_068
  · exact reference_return_069
  · exact reference_return_070
  · exact reference_return_071
  · exact reference_return_072
  · exact reference_return_073
  · exact reference_return_074
  · exact reference_return_075
  · exact reference_return_076
  · exact reference_return_077
  · exact reference_return_078
  · exact reference_return_079
  · exact reference_return_080

theorem reference_return_chunk05 (j : Fin 16) :
    referenceRow ⟨j.val + 80, by omega⟩ = expectedRow ⟨j.val + 80, by omega⟩ := by
  fin_cases j
  · exact reference_return_081
  · exact reference_return_082
  · exact reference_return_083
  · exact reference_return_084
  · exact reference_return_085
  · exact reference_return_086
  · exact reference_return_087
  · exact reference_return_088
  · exact reference_return_089
  · exact reference_return_090
  · exact reference_return_091
  · exact reference_return_092
  · exact reference_return_093
  · exact reference_return_094
  · exact reference_return_095
  · exact reference_return_096

theorem reference_return_chunk06 (j : Fin 16) :
    referenceRow ⟨j.val + 96, by omega⟩ = expectedRow ⟨j.val + 96, by omega⟩ := by
  fin_cases j
  · exact reference_return_097
  · exact reference_return_098
  · exact reference_return_099
  · exact reference_return_100
  · exact reference_return_101
  · exact reference_return_102
  · exact reference_return_103
  · exact reference_return_104
  · exact reference_return_105
  · exact reference_return_106
  · exact reference_return_107
  · exact reference_return_108
  · exact reference_return_109
  · exact reference_return_110
  · exact reference_return_111
  · exact reference_return_112

theorem reference_return_chunk07 (j : Fin 16) :
    referenceRow ⟨j.val + 112, by omega⟩ = expectedRow ⟨j.val + 112, by omega⟩ := by
  fin_cases j
  · exact reference_return_113
  · exact reference_return_114
  · exact reference_return_115
  · exact reference_return_116
  · exact reference_return_117
  · exact reference_return_118
  · exact reference_return_119
  · exact reference_return_120
  · exact reference_return_121
  · exact reference_return_122
  · exact reference_return_123
  · exact reference_return_124
  · exact reference_return_125
  · exact reference_return_126
  · exact reference_return_127
  · exact reference_return_128

theorem reference_return_chunk08 (j : Fin 16) :
    referenceRow ⟨j.val + 128, by omega⟩ = expectedRow ⟨j.val + 128, by omega⟩ := by
  fin_cases j
  · exact reference_return_129
  · exact reference_return_130
  · exact reference_return_131
  · exact reference_return_132
  · exact reference_return_133
  · exact reference_return_134
  · exact reference_return_135
  · exact reference_return_136
  · exact reference_return_137
  · exact reference_return_138
  · exact reference_return_139
  · exact reference_return_140
  · exact reference_return_141
  · exact reference_return_142
  · exact reference_return_143
  · exact reference_return_144

theorem reference_return_chunk09 (j : Fin 16) :
    referenceRow ⟨j.val + 144, by omega⟩ = expectedRow ⟨j.val + 144, by omega⟩ := by
  fin_cases j
  · exact reference_return_145
  · exact reference_return_146
  · exact reference_return_147
  · exact reference_return_148
  · exact reference_return_149
  · exact reference_return_150
  · exact reference_return_151
  · exact reference_return_152
  · exact reference_return_153
  · exact reference_return_154
  · exact reference_return_155
  · exact reference_return_156
  · exact reference_return_157
  · exact reference_return_158
  · exact reference_return_159
  · exact reference_return_160

theorem reference_return_chunk10 (j : Fin 16) :
    referenceRow ⟨j.val + 160, by omega⟩ = expectedRow ⟨j.val + 160, by omega⟩ := by
  fin_cases j
  · exact reference_return_161
  · exact reference_return_162
  · exact reference_return_163
  · exact reference_return_164
  · exact reference_return_165
  · exact reference_return_166
  · exact reference_return_167
  · exact reference_return_168
  · exact reference_return_169
  · exact reference_return_170
  · exact reference_return_171
  · exact reference_return_172
  · exact reference_return_173
  · exact reference_return_174
  · exact reference_return_175
  · exact reference_return_176

theorem reference_return_chunk11 (j : Fin 16) :
    referenceRow ⟨j.val + 176, by omega⟩ = expectedRow ⟨j.val + 176, by omega⟩ := by
  fin_cases j
  · exact reference_return_177
  · exact reference_return_178
  · exact reference_return_179
  · exact reference_return_180
  · exact reference_return_181
  · exact reference_return_182
  · exact reference_return_183
  · exact reference_return_184
  · exact reference_return_185
  · exact reference_return_186
  · exact reference_return_187
  · exact reference_return_188
  · exact reference_return_189
  · exact reference_return_190
  · exact reference_return_191
  · exact reference_return_192

theorem reference_return_chunk12 (j : Fin 16) :
    referenceRow ⟨j.val + 192, by omega⟩ = expectedRow ⟨j.val + 192, by omega⟩ := by
  fin_cases j
  · exact reference_return_193
  · exact reference_return_194
  · exact reference_return_195
  · exact reference_return_196
  · exact reference_return_197
  · exact reference_return_198
  · exact reference_return_199
  · exact reference_return_200
  · exact reference_return_201
  · exact reference_return_202
  · exact reference_return_203
  · exact reference_return_204
  · exact reference_return_205
  · exact reference_return_206
  · exact reference_return_207
  · exact reference_return_208

theorem reference_return_chunk13 (j : Fin 16) :
    referenceRow ⟨j.val + 208, by omega⟩ = expectedRow ⟨j.val + 208, by omega⟩ := by
  fin_cases j
  · exact reference_return_209
  · exact reference_return_210
  · exact reference_return_211
  · exact reference_return_212
  · exact reference_return_213
  · exact reference_return_214
  · exact reference_return_215
  · exact reference_return_216
  · exact reference_return_217
  · exact reference_return_218
  · exact reference_return_219
  · exact reference_return_220
  · exact reference_return_221
  · exact reference_return_222
  · exact reference_return_223
  · exact reference_return_224

theorem reference_return_chunk14 (j : Fin 16) :
    referenceRow ⟨j.val + 224, by omega⟩ = expectedRow ⟨j.val + 224, by omega⟩ := by
  fin_cases j
  · exact reference_return_225
  · exact reference_return_226
  · exact reference_return_227
  · exact reference_return_228
  · exact reference_return_229
  · exact reference_return_230
  · exact reference_return_231
  · exact reference_return_232
  · exact reference_return_233
  · exact reference_return_234
  · exact reference_return_235
  · exact reference_return_236
  · exact reference_return_237
  · exact reference_return_238
  · exact reference_return_239
  · exact reference_return_240

theorem reference_return_chunk15 (j : Fin 14) :
    referenceRow ⟨j.val + 240, by omega⟩ = expectedRow ⟨j.val + 240, by omega⟩ := by
  fin_cases j
  · exact reference_return_241
  · exact reference_return_242
  · exact reference_return_243
  · exact reference_return_244
  · exact reference_return_245
  · exact reference_return_246
  · exact reference_return_247
  · exact reference_return_248
  · exact reference_return_249
  · exact reference_return_250
  · exact reference_return_251
  · exact reference_return_252
  · exact reference_return_253
  · exact reference_return_254

theorem reference_from_chunk (start count : ℕ) (hb : start + count ≤ 254)
    (hc : ∀ j : Fin count, referenceRow ⟨j.val + start, by omega⟩ =
      expectedRow ⟨j.val + start, by omega⟩) (i : Fin 254)
    (hl : start ≤ i.val) (hu : i.val < start + count) : referenceRow i = expectedRow i := by
  let j : Fin count := ⟨i.val - start, by omega⟩
  have h := hc j
  have he : (⟨j.val + start, by omega⟩ : Fin 254) = i := by
    apply Fin.ext
    dsimp [j]
    omega
  rwa [he] at h

theorem reference_return (i : Fin 254) : referenceRow i = expectedRow i := by
  by_cases h0 : i.val < 16
  · exact reference_from_chunk 0 16 (by decide) reference_return_chunk00 i (by omega) h0
  by_cases h1 : i.val < 32
  · exact reference_from_chunk 16 16 (by decide) reference_return_chunk01 i (by omega) h1
  by_cases h2 : i.val < 48
  · exact reference_from_chunk 32 16 (by decide) reference_return_chunk02 i (by omega) h2
  by_cases h3 : i.val < 64
  · exact reference_from_chunk 48 16 (by decide) reference_return_chunk03 i (by omega) h3
  by_cases h4 : i.val < 80
  · exact reference_from_chunk 64 16 (by decide) reference_return_chunk04 i (by omega) h4
  by_cases h5 : i.val < 96
  · exact reference_from_chunk 80 16 (by decide) reference_return_chunk05 i (by omega) h5
  by_cases h6 : i.val < 112
  · exact reference_from_chunk 96 16 (by decide) reference_return_chunk06 i (by omega) h6
  by_cases h7 : i.val < 128
  · exact reference_from_chunk 112 16 (by decide) reference_return_chunk07 i (by omega) h7
  by_cases h8 : i.val < 144
  · exact reference_from_chunk 128 16 (by decide) reference_return_chunk08 i (by omega) h8
  by_cases h9 : i.val < 160
  · exact reference_from_chunk 144 16 (by decide) reference_return_chunk09 i (by omega) h9
  by_cases h10 : i.val < 176
  · exact reference_from_chunk 160 16 (by decide) reference_return_chunk10 i (by omega) h10
  by_cases h11 : i.val < 192
  · exact reference_from_chunk 176 16 (by decide) reference_return_chunk11 i (by omega) h11
  by_cases h12 : i.val < 208
  · exact reference_from_chunk 192 16 (by decide) reference_return_chunk12 i (by omega) h12
  by_cases h13 : i.val < 224
  · exact reference_from_chunk 208 16 (by decide) reference_return_chunk13 i (by omega) h13
  by_cases h14 : i.val < 240
  · exact reference_from_chunk 224 16 (by decide) reference_return_chunk14 i (by omega) h14
  exact reference_from_chunk 240 14 (by decide) reference_return_chunk15 i (by omega) i.isLt

theorem reference_native (i : Fin 254) : RowNative i (referenceRow i) := by
  rw [reference_return]
  exact expected_native i

theorem reference_capacities_return : referenceCapacities =
    List.ofFn (fun e : Fin 3 => (Certificates.q5CapacityDecimalLo e,Certificates.q5CapacityDecimalHi e)) := rfl

end SixBirdsQGGR.Q5Report
end P4140_Part04

section P4140_Part05

namespace SixBirdsQGGR.Q5Report
open Lean SixBirdsQGGR.Certificates
open scoped BigOperators Matrix ComplexOrder

def matchesAt (n : ℕ) (r : Row) : Bool :=
  if h : n < 254 then decide (r = referenceRow ⟨n,h⟩) else false

theorem matchesAt_sound {n : ℕ} {r : Row} (h : matchesAt n r = true) :
    ∃ hn : n < 254, r = referenceRow ⟨n,hn⟩ := by
  unfold matchesAt at h
  split_ifs at h with hn
  exact ⟨hn,of_decide_eq_true h⟩

theorem matchesAt_reference (i : Fin 254) : matchesAt i.val (referenceRow i) = true := by
  change (if h : i.val < 254 then decide (referenceRow i = referenceRow ⟨i.val,h⟩) else false) = true
  rw [dif_pos i.isLt]
  exact (decide_eq_true_eq).mpr rfl

def matchesFrom (start : ℕ) (rows : List Row) : Bool :=
  (rows.zipIdx start).all (fun p => matchesAt p.2 p.1)

theorem matchesFrom_append (start : ℕ) (xs ys : List Row) :
    matchesFrom start (xs ++ ys) = (matchesFrom start xs && matchesFrom (start + xs.length) ys) := by
  simp only [matchesFrom, List.zipIdx_append, List.all_append]

def coherentCount (rows : List Row) : ℕ := (rows.filter (fun r => decide (r.evidence = coherentLabel))).length
def residualCount (rows : List Row) : ℕ := (rows.filter (fun r => r.residual.isSome)).length
def tiedCount (rows : List Row) : ℕ := (rows.filter (fun r => !r.unique)).length

theorem coherentCount_append (xs ys : List Row) :
    coherentCount (xs ++ ys) = coherentCount xs + coherentCount ys := by
  simp only [coherentCount, List.filter_append, List.length_append]

theorem residualCount_append (xs ys : List Row) :
    residualCount (xs ++ ys) = residualCount xs + residualCount ys := by
  simp only [residualCount, List.filter_append, List.length_append]

theorem tiedCount_append (xs ys : List Row) :
    tiedCount (xs ++ ys) = tiedCount xs + tiedCount ys := by
  simp only [tiedCount, List.filter_append, List.length_append]

def censusGuard (rows : List Row) : Bool :=
  decide (coherentCount rows = 6 ∧ residualCount rows = 2 ∧ tiedCount rows = 68)

def tableCheck (rows : List Row) : Bool :=
  decide (rows.length = 254) && matchesFrom 0 rows && censusGuard rows

def expectedSummary (rows : List Row) : Summary where
  status := "PASS"
  evidence := "EXACT_PYTHON_CERTIFICATES_WITH_LABELLED_FLOATING_DIAGNOSTICS"
  regions := rows.length
  cuts := 32 * rows.length
  diagonal := rows.length - coherentCount rows
  coherent := coherentCount rows
  uncertified := 0
  bothIsometry := residualCount rows
  failed := rows.length - residualCount rows
  ties := tiedCount rows
  uniform := (-1/100,1/100)
  supportPositive := true
  capacities := referenceCapacities
  failureMasks := [1,3,17]
  offBridgeNonzero := rows.length - residualCount rows
  controlFlat := true
  controlFilter := "3*log(3)/8"
  controlScalar := 2
  controlNormalized := true
  allMatch := false

def table? (raw : Json) : Option (List Row) := do
  let rows ← list? row? raw
  if tableCheck rows = true then some rows else none

def report? (summaryRaw tableRaw : Json) : Option Report := do
  let rows ← table? tableRaw
  let summary ← summary? summaryRaw
  if summary = expectedSummary rows then some ⟨summary,rows⟩ else none

theorem table_sound {raw : Json} {rows : List Row} (h : table? raw = some rows) :
    (∃ xs : Array Json, raw = .arr xs ∧ List.Forall₂ RowDenotes xs.toList rows) ∧
      tableCheck rows = true := by
  change Option.bind (list? row? raw)
    (fun parsed => if tableCheck parsed = true then some parsed else none) = some rows at h
  cases hp : list? row? raw with
  | none => simp [hp] at h
  | some parsed =>
      simp only [hp,Option.bind_some] at h
      split_ifs at h with hg
      cases h
      refine ⟨?_,hg⟩
      cases raw with
      | arr xs =>
          exact ⟨xs,rfl,((traverse_iff _ _ _).mp hp).imp (fun _ _ hh => row_sound hh)⟩
      | _ => simp [list?] at hp

theorem table_native {rows : List Row} (h : tableCheck rows = true) :
    rows.length = 254 ∧ ∀ p ∈ rows.zipIdx 0,
      ∃ i : Fin 254, i.val = p.2 ∧ RowNative i p.1 := by
  have hh : rows.length = 254 ∧ matchesFrom 0 rows = true ∧ censusGuard rows = true := by
    simpa only [tableCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  refine ⟨hh.1, ?_⟩
  intro p hp
  have hm := (List.all_eq_true.mp hh.2.1) p hp
  obtain ⟨hn,he⟩ := matchesAt_sound hm
  exact ⟨⟨p.2,hn⟩,rfl,he.symm ▸ reference_native ⟨p.2,hn⟩⟩

theorem report_sound {summaryRaw tableRaw : Json} {r : Report}
    (h : report? summaryRaw tableRaw = some r) :
    SummaryDenotes summaryRaw r.summary ∧
      (∃ xs : Array Json, tableRaw = .arr xs ∧ List.Forall₂ RowDenotes xs.toList r.rows) ∧
      r.rows.length = 254 ∧
      (∀ p ∈ r.rows.zipIdx 0, ∃ i : Fin 254, i.val = p.2 ∧ RowNative i p.1) ∧
      r.summary = expectedSummary r.rows ∧ censusGuard r.rows = true := by
  change Option.bind (table? tableRaw) (fun rows =>
    Option.bind (summary? summaryRaw) (fun summary =>
      if summary = expectedSummary rows then some ⟨summary,rows⟩ else none)) = some r at h
  cases ht : table? tableRaw with
  | none => simp [ht] at h
  | some rows =>
    cases hs : summary? summaryRaw with
    | none => simp [ht,hs] at h
    | some summary =>
        simp only [ht,hs,Option.bind_some] at h
        split_ifs at h with he
        cases h
        have htab := table_sound ht
        have hn := table_native htab.2
        have hc : censusGuard rows = true := by
          have hh : rows.length = 254 ∧ matchesFrom 0 rows = true ∧ censusGuard rows = true := by
            simpa only [tableCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using htab.2
          exact hh.2.2
        exact ⟨summary_sound hs,htab.1,hn.1,hn.2,he,hc⟩

theorem report_census {summaryRaw tableRaw : Json} {r : Report}
    (h : report? summaryRaw tableRaw = some r) :
    r.summary.regions = 254 ∧ r.summary.cuts = 8128 ∧
      r.summary.diagonal = 248 ∧ r.summary.coherent = 6 ∧
      r.summary.bothIsometry = 2 ∧ r.summary.failed = 252 ∧
      r.summary.ties = 68 ∧ r.summary.offBridgeNonzero = 252 ∧ r.summary.allMatch = false := by
  have hr := report_sound h
  have hc : coherentCount r.rows = 6 ∧ residualCount r.rows = 2 ∧ tiedCount r.rows = 68 :=
    of_decide_eq_true hr.2.2.2.2.2
  rw [hr.2.2.2.2.1]
  simp only [expectedSummary,hr.2.2.1,hc.1,hc.2.1,hc.2.2]
  norm_num

theorem report_covers {summaryRaw tableRaw : Json} {r : Report}
    (h : report? summaryRaw tableRaw = some r) (i : Fin 254) :
    ∃ row ∈ r.rows, RowNative i row := by
  have hr := report_sound h
  have hi : i.val < r.rows.length := by rw [hr.2.2.1]; exact i.isLt
  have hall := List.forall_mem_zipIdx'.mp hr.2.2.2.1
  obtain ⟨j,hj,hrow⟩ := hall i.val hi
  have he : j = i := Fin.ext hj
  refine ⟨r.rows[i.val],List.getElem_mem hi,?_⟩
  simpa only [he] using hrow

theorem report_all_proper_masks {summaryRaw tableRaw : Json} {r : Report}
    (h : report? summaryRaw tableRaw = some r) (S : Finset (Fin 8))
    (h0 : S ≠ ∅) (h1 : S ≠ Finset.univ) :
    ∃ row ∈ r.rows, ∃ i : Fin 254, physicalMask i = S ∧ RowNative i row := by
  obtain ⟨i,hi⟩ := Q5.properMaskNumber_covers S h0 h1
  obtain ⟨row,hr,hn⟩ := report_covers h i
  exact ⟨row,hr,i,hi,hn⟩

/-- The four original reported controls return to their accepted analytic
constructions; the filter formula string is a label for the displayed slope. -/
theorem report_controls {summaryRaw tableRaw : Json} {r : Report}
    (h : report? summaryRaw tableRaw = some r) :
    r.summary.controlFlat = true ∧ r.summary.controlFilter = "3*log(3)/8" ∧
    r.summary.controlScalar = 2 ∧ r.summary.controlNormalized = true ∧
    deriv (fun t => Q5.Control.flatProbability t 0) 0 = 11/1800 ∧
    deriv (fun t => vonNeumannEntropy (Q5.Control.flatState t).matrix) 0 = 0 ∧
    HasDerivAt (fun t => vonNeumannEntropy (Q5.Control.filterState t).matrix) (3*Real.log 3/8) 0 ∧
    HasDerivAt Q5.Control.scalarDefectCoefficient 2 0 ∧
    (∀ t : ℝ, t ≠ -1 → Q5.Control.scalarNormalized t = Q5.Control.referenceState.matrix) := by
  have he := (report_sound h).2.2.2.2.1
  have hflags : r.summary.controlFlat = true ∧ r.summary.controlFilter = "3*log(3)/8" ∧
      r.summary.controlScalar = 2 ∧ r.summary.controlNormalized = true := by rw [he]; exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨hflags.1,hflags.2.1,hflags.2.2.1,hflags.2.2.2,
    Q5.Control.flatState_probability_motion.1,Q5.Control.flatState_probability_motion.2,
    Q5.Control.filterState_entropy_hasDerivAt_zero,Q5.Control.scalarDefectCoefficient_hasDerivAt_zero,
    Q5.Control.scalarNormalized_eq⟩

theorem report_capacity_support {summaryRaw tableRaw : Json} {r : Report}
    (h : report? summaryRaw tableRaw = some r) :
    r.summary.uniform = (-1/100,1/100) ∧ r.summary.supportPositive = true ∧
    r.summary.capacities.length = 3 ∧
    ∀ t : ℝ, -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100 →
      (∀ e i : Fin 3, 0 < Q5.Curve.amplitude e t i) ∧
      (∀ e : Fin 3,
        ((r.summary.capacities.getD e.val (0,0)).1 : ℝ) ≤ vonNeumannEntropy (Q5.Curve.state t e).matrix ∧
          vonNeumannEntropy (Q5.Curve.state t e).matrix ≤ ((r.summary.capacities.getD e.val (0,0)).2 : ℝ)) := by
  rw [(report_sound h).2.2.2.2.1]
  refine ⟨rfl,rfl,?_,?_⟩
  · change referenceCapacities.length = 3
    rw [reference_capacities_return]
    exact List.length_ofFn
  · intro t ht
    have hu : |t| < 1 := by apply abs_lt.mpr; constructor <;> linarith [ht.1,ht.2]
    refine ⟨fun e i => Q5.Curve.amplitude_pos_unit e i t hu, ?_⟩
    intro e
    change ((referenceCapacities.getD e.val (0,0)).1 : ℝ) ≤ _ ∧ _ ≤ ((referenceCapacities.getD e.val (0,0)).2 : ℝ)
    rw [reference_capacities_return]
    have hg : (List.ofFn (fun e : Fin 3 => (q5CapacityDecimalLo e,q5CapacityDecimalHi e))).getD e.val (0,0) =
        (q5CapacityDecimalLo e,q5CapacityDecimalHi e) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos e.isLt, Option.getD_some]
    rw [hg]
    exact q5Original_capacity_decimal_box e t ht

end SixBirdsQGGR.Q5Report

end P4140_Part05

section P4140_Part06

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw001 : Json := Json.mkObj [("mask", .num ⟨.ofNat 1, 0⟩), ("region", .arr #[.str "L0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "475242/823543"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "504283442323/500000000000", .str "1008566884647/1000000000000"]), ("derivative_interval", .arr #[.str "8754398669/500000000000", .str "17508797339/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 1, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_001 : row? raw001 = some reference001 := by decide +kernel

theorem row_matches_001 : matchesAt 0 reference001 = true := by
  simpa only [reference_index_001] using matchesAt_reference ⟨0, by decide⟩

def raw002 : Json := Json.mkObj [("mask", .num ⟨.ofNat 2, 0⟩), ("region", .arr #[.str "L1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "21486534/13845841"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "193889901533/250000000000", .str "775559606133/1000000000000"]), ("derivative_interval", .arr #[.str "-10687763961/1000000000000", .str "-267194099/25000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 2, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_002 : row? raw002 = some reference002 := by decide +kernel

theorem row_matches_002 : matchesAt 1 reference002 = true := by
  simpa only [reference_index_002] using matchesAt_reference ⟨1, by decide⟩

def raw003 : Json := Json.mkObj [("mask", .num ⟨.ofNat 3, 0⟩), ("region", .arr #[.str "L0", .str "L1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "83036932906680/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 3, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_003 : row? raw003 = some reference003 := by decide +kernel

theorem row_matches_003 : matchesAt 2 reference003 = true := by
  simpa only [reference_index_003] using matchesAt_reference ⟨2, by decide⟩

def raw004 : Json := Json.mkObj [("mask", .num ⟨.ofNat 4, 0⟩), ("region", .arr #[.str "L2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "2129262/32166277"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "543796794819/500000000000", .str "1087593589639/1000000000000"]), ("derivative_interval", .arr #[.str "3009121493/500000000000", .str "6018242987/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 4, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_004 : row? raw004 = some reference004 := by decide +kernel

theorem row_matches_004 : matchesAt 3 reference004 = true := by
  simpa only [reference_index_004] using matchesAt_reference ⟨3, by decide⟩

def raw005 : Json := Json.mkObj [("mask", .num ⟨.ofNat 5, 0⟩), ("region", .arr #[.str "L0", .str "L2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "52132828619304/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 5, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_005 : row? raw005 = some reference005 := by decide +kernel

theorem row_matches_005 : matchesAt 4 reference005 = true := by
  simpa only [reference_index_005] using matchesAt_reference ⟨4, by decide⟩

def raw006 : Json := Json.mkObj [("mask", .num ⟨.ofNat 6, 0⟩), ("region", .arr #[.str "L1", .str "L2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 6, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_006 : row? raw006 = some reference006 := by decide +kernel

theorem row_matches_006 : matchesAt 5 reference006 = true := by
  simpa only [reference_index_006] using matchesAt_reference ⟨5, by decide⟩

def raw007 : Json := Json.mkObj [("mask", .num ⟨.ofNat 7, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 7, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_007 : row? raw007 = some reference007 := by decide +kernel

theorem row_matches_007 : matchesAt 6 reference007 = true := by
  simpa only [reference_index_007] using matchesAt_reference ⟨6, by decide⟩

def raw008 : Json := Json.mkObj [("mask", .num ⟨.ofNat 8, 0⟩), ("region", .arr #[.str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "603959452261469826/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "274584786739/250000000000", .str "1098339146957/1000000000000"]), ("derivative_interval", .arr #[.str "3741893/20000000000", .str "187094651/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 8, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_008 : row? raw008 = some reference008 := by decide +kernel

theorem row_matches_008 : matchesAt 7 reference008 = true := by
  simpa only [reference_index_008] using matchesAt_reference ⟨7, by decide⟩

def raw009 : Json := Json.mkObj [("mask", .num ⟨.ofNat 9, 0⟩), ("region", .arr #[.str "L0", .str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 9, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_009 : row? raw009 = some reference009 := by decide +kernel

theorem row_matches_009 : matchesAt 8 reference009 = true := by
  simpa only [reference_index_009] using matchesAt_reference ⟨8, by decide⟩

def raw010 : Json := Json.mkObj [("mask", .num ⟨.ofNat 10, 0⟩), ("region", .arr #[.str "L1", .str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 10, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_010 : row? raw010 = some reference010 := by decide +kernel

theorem row_matches_010 : matchesAt 9 reference010 = true := by
  simpa only [reference_index_010] using matchesAt_reference ⟨9, by decide⟩

def raw011 : Json := Json.mkObj [("mask", .num ⟨.ofNat 11, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 11, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_011 : row? raw011 = some reference011 := by decide +kernel

theorem row_matches_011 : matchesAt 10 reference011 = true := by
  simpa only [reference_index_011] using matchesAt_reference ⟨10, by decide⟩

def raw012 : Json := Json.mkObj [("mask", .num ⟨.ofNat 12, 0⟩), ("region", .arr #[.str "L2", .str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 12, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_012 : row? raw012 = some reference012 := by decide +kernel

theorem row_matches_012 : matchesAt 11 reference012 = true := by
  simpa only [reference_index_012] using matchesAt_reference ⟨11, by decide⟩

def raw013 : Json := Json.mkObj [("mask", .num ⟨.ofNat 13, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 13, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_013 : row? raw013 = some reference013 := by decide +kernel

theorem row_matches_013 : matchesAt 12 reference013 = true := by
  simpa only [reference_index_013] using matchesAt_reference ⟨12, by decide⟩

def raw014 : Json := Json.mkObj [("mask", .num ⟨.ofNat 14, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 14, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_014 : row? raw014 = some reference014 := by decide +kernel

theorem row_matches_014 : matchesAt 13 reference014 = true := by
  simpa only [reference_index_014] using matchesAt_reference ⟨13, by decide⟩

def raw015 : Json := Json.mkObj [("mask", .num ⟨.ofNat 15, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 1, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "5161228281/500000000000", .str "11714430439/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 15, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("zero_residual_certificate", .str "exact bridge factorization and both isometries")]

theorem row_decode_015 : row? raw015 = some reference015 := by decide +kernel

theorem row_matches_015 : matchesAt 14 reference015 = true := by
  simpa only [reference_index_015] using matchesAt_reference ⟨14, by decide⟩

def raw016 : Json := Json.mkObj [("mask", .num ⟨.ofNat 16, 0⟩), ("region", .arr #[.str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "475242/823543"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "504283442323/500000000000", .str "1008566884647/1000000000000"]), ("derivative_interval", .arr #[.str "8754398669/500000000000", .str "17508797339/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 16, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_016 : row? raw016 = some reference016 := by decide +kernel

theorem row_matches_016 : matchesAt 15 reference016 = true := by
  simpa only [reference_index_016] using matchesAt_reference ⟨15, by decide⟩

def rawChunk00 : List Json := [raw001, raw002, raw003, raw004, raw005, raw006, raw007, raw008, raw009, raw010, raw011, raw012, raw013, raw014, raw015, raw016]

theorem decodedChunk00 : traverse? row? rawChunk00 = some referenceChunk00 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_001 (List.Forall₂.cons row_decode_002 (List.Forall₂.cons row_decode_003 (List.Forall₂.cons row_decode_004 (List.Forall₂.cons row_decode_005 (List.Forall₂.cons row_decode_006 (List.Forall₂.cons row_decode_007 (List.Forall₂.cons row_decode_008 (List.Forall₂.cons row_decode_009 (List.Forall₂.cons row_decode_010 (List.Forall₂.cons row_decode_011 (List.Forall₂.cons row_decode_012 (List.Forall₂.cons row_decode_013 (List.Forall₂.cons row_decode_014 (List.Forall₂.cons row_decode_015 (List.Forall₂.cons row_decode_016 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk00 : matchesFrom 0 referenceChunk00 = true := by
  simp [matchesFrom, referenceChunk00, row_matches_001, row_matches_002, row_matches_003, row_matches_004, row_matches_005, row_matches_006, row_matches_007, row_matches_008, row_matches_009, row_matches_010, row_matches_011, row_matches_012, row_matches_013, row_matches_014, row_matches_015, row_matches_016]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part06

section P4140_Part07

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw017 : Json := Json.mkObj [("mask", .num ⟨.ofNat 17, 0⟩), ("region", .arr #[.str "L0", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "19100952/823543"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "504283442323/500000000000", .str "1008566884647/1000000000000"]), ("derivative_interval", .arr #[.str "8754398669/500000000000", .str "17508797339/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 17, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 6, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_017 : row? raw017 = some reference017 := by decide +kernel

theorem row_matches_017 : matchesAt 16 reference017 = true := by
  simpa only [reference_index_017] using matchesAt_reference ⟨16, by decide⟩

def raw018 : Json := Json.mkObj [("mask", .num ⟨.ofNat 18, 0⟩), ("region", .arr #[.str "L1", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "83036932906680/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 18, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_018 : row? raw018 = some reference018 := by decide +kernel

theorem row_matches_018 : matchesAt 17 reference018 = true := by
  simpa only [reference_index_018] using matchesAt_reference ⟨17, by decide⟩

def raw019 : Json := Json.mkObj [("mask", .num ⟨.ofNat 19, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 19, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_019 : row? raw019 = some reference019 := by decide +kernel

theorem row_matches_019 : matchesAt 18 reference019 = true := by
  simpa only [reference_index_019] using matchesAt_reference ⟨18, by decide⟩

def raw020 : Json := Json.mkObj [("mask", .num ⟨.ofNat 20, 0⟩), ("region", .arr #[.str "L2", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "52132828619304/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 20, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_020 : row? raw020 = some reference020 := by decide +kernel

theorem row_matches_020 : matchesAt 19 reference020 = true := by
  simpa only [reference_index_020] using matchesAt_reference ⟨19, by decide⟩

def raw021 : Json := Json.mkObj [("mask", .num ⟨.ofNat 21, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 21, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_021 : row? raw021 = some reference021 := by decide +kernel

theorem row_matches_021 : matchesAt 20 reference021 = true := by
  simpa only [reference_index_021] using matchesAt_reference ⟨20, by decide⟩

def raw022 : Json := Json.mkObj [("mask", .num ⟨.ofNat 22, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 22, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_022 : row? raw022 = some reference022 := by decide +kernel

theorem row_matches_022 : matchesAt 21 reference022 = true := by
  simpa only [reference_index_022] using matchesAt_reference ⟨21, by decide⟩

def raw023 : Json := Json.mkObj [("mask", .num ⟨.ofNat 23, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 23, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_023 : row? raw023 = some reference023 := by decide +kernel

theorem row_matches_023 : matchesAt 22 reference023 = true := by
  simpa only [reference_index_023] using matchesAt_reference ⟨22, by decide⟩

def raw024 : Json := Json.mkObj [("mask", .num ⟨.ofNat 24, 0⟩), ("region", .arr #[.str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 24, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_024 : row? raw024 = some reference024 := by decide +kernel

theorem row_matches_024 : matchesAt 23 reference024 = true := by
  simpa only [reference_index_024] using matchesAt_reference ⟨23, by decide⟩

def raw025 : Json := Json.mkObj [("mask", .num ⟨.ofNat 25, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 25, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_025 : row? raw025 = some reference025 := by decide +kernel

theorem row_matches_025 : matchesAt 24 reference025 = true := by
  simpa only [reference_index_025] using matchesAt_reference ⟨24, by decide⟩

def raw026 : Json := Json.mkObj [("mask", .num ⟨.ofNat 26, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 26, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_026 : row? raw026 = some reference026 := by decide +kernel

theorem row_matches_026 : matchesAt 25 reference026 = true := by
  simpa only [reference_index_026] using matchesAt_reference ⟨25, by decide⟩

def raw027 : Json := Json.mkObj [("mask", .num ⟨.ofNat 27, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 27, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_027 : row? raw027 = some reference027 := by decide +kernel

theorem row_matches_027 : matchesAt 26 reference027 = true := by
  simpa only [reference_index_027] using matchesAt_reference ⟨26, by decide⟩

def raw028 : Json := Json.mkObj [("mask", .num ⟨.ofNat 28, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 28, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_028 : row? raw028 = some reference028 := by decide +kernel

theorem row_matches_028 : matchesAt 27 reference028 = true := by
  simpa only [reference_index_028] using matchesAt_reference ⟨27, by decide⟩

def raw029 : Json := Json.mkObj [("mask", .num ⟨.ofNat 29, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 29, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_029 : row? raw029 = some reference029 := by decide +kernel

theorem row_matches_029 : matchesAt 28 reference029 = true := by
  simpa only [reference_index_029] using matchesAt_reference ⟨28, by decide⟩

def raw030 : Json := Json.mkObj [("mask", .num ⟨.ofNat 30, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 30, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_030 : row? raw030 = some reference030 := by decide +kernel

theorem row_matches_030 : matchesAt 29 reference030 = true := by
  simpa only [reference_index_030] using matchesAt_reference ⟨29, by decide⟩

def raw031 : Json := Json.mkObj [("mask", .num ⟨.ofNat 31, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R0"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 31, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_031 : row? raw031 = some reference031 := by decide +kernel

theorem row_matches_031 : matchesAt 30 reference031 = true := by
  simpa only [reference_index_031] using matchesAt_reference ⟨30, by decide⟩

def raw032 : Json := Json.mkObj [("mask", .num ⟨.ofNat 32, 0⟩), ("region", .arr #[.str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "21486534/13845841"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "193889901533/250000000000", .str "775559606133/1000000000000"]), ("derivative_interval", .arr #[.str "-10687763961/1000000000000", .str "-267194099/25000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 32, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_032 : row? raw032 = some reference032 := by decide +kernel

theorem row_matches_032 : matchesAt 31 reference032 = true := by
  simpa only [reference_index_032] using matchesAt_reference ⟨31, by decide⟩

def rawChunk01 : List Json := [raw017, raw018, raw019, raw020, raw021, raw022, raw023, raw024, raw025, raw026, raw027, raw028, raw029, raw030, raw031, raw032]

theorem decodedChunk01 : traverse? row? rawChunk01 = some referenceChunk01 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_017 (List.Forall₂.cons row_decode_018 (List.Forall₂.cons row_decode_019 (List.Forall₂.cons row_decode_020 (List.Forall₂.cons row_decode_021 (List.Forall₂.cons row_decode_022 (List.Forall₂.cons row_decode_023 (List.Forall₂.cons row_decode_024 (List.Forall₂.cons row_decode_025 (List.Forall₂.cons row_decode_026 (List.Forall₂.cons row_decode_027 (List.Forall₂.cons row_decode_028 (List.Forall₂.cons row_decode_029 (List.Forall₂.cons row_decode_030 (List.Forall₂.cons row_decode_031 (List.Forall₂.cons row_decode_032 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk01 : matchesFrom 16 referenceChunk01 = true := by
  simp [matchesFrom, referenceChunk01, row_matches_017, row_matches_018, row_matches_019, row_matches_020, row_matches_021, row_matches_022, row_matches_023, row_matches_024, row_matches_025, row_matches_026, row_matches_027, row_matches_028, row_matches_029, row_matches_030, row_matches_031, row_matches_032]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part07

section P4140_Part08

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw033 : Json := Json.mkObj [("mask", .num ⟨.ofNat 33, 0⟩), ("region", .arr #[.str "L0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "83036932906680/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 33, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_033 : row? raw033 = some reference033 := by decide +kernel

theorem row_matches_033 : matchesAt 32 reference033 = true := by
  simpa only [reference_index_033] using matchesAt_reference ⟨32, by decide⟩

def raw034 : Json := Json.mkObj [("mask", .num ⟨.ofNat 34, 0⟩), ("region", .arr #[.str "L1", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "442603944/13845841"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "193889901533/250000000000", .str "775559606133/1000000000000"]), ("derivative_interval", .arr #[.str "-10687763961/1000000000000", .str "-267194099/25000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 34, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 6, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_034 : row? raw034 = some reference034 := by decide +kernel

theorem row_matches_034 : matchesAt 33 reference034 = true := by
  simpa only [reference_index_034] using matchesAt_reference ⟨33, by decide⟩

def raw035 : Json := Json.mkObj [("mask", .num ⟨.ofNat 35, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 35, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_035 : row? raw035 = some reference035 := by decide +kernel

theorem row_matches_035 : matchesAt 34 reference035 = true := by
  simpa only [reference_index_035] using matchesAt_reference ⟨34, by decide⟩

def raw036 : Json := Json.mkObj [("mask", .num ⟨.ofNat 36, 0⟩), ("region", .arr #[.str "L2", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 36, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_036 : row? raw036 = some reference036 := by decide +kernel

theorem row_matches_036 : matchesAt 35 reference036 = true := by
  simpa only [reference_index_036] using matchesAt_reference ⟨35, by decide⟩

def raw037 : Json := Json.mkObj [("mask", .num ⟨.ofNat 37, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 37, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_037 : row? raw037 = some reference037 := by decide +kernel

theorem row_matches_037 : matchesAt 36 reference037 = true := by
  simpa only [reference_index_037] using matchesAt_reference ⟨36, by decide⟩

def raw038 : Json := Json.mkObj [("mask", .num ⟨.ofNat 38, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 38, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_038 : row? raw038 = some reference038 := by decide +kernel

theorem row_matches_038 : matchesAt 37 reference038 = true := by
  simpa only [reference_index_038] using matchesAt_reference ⟨37, by decide⟩

def raw039 : Json := Json.mkObj [("mask", .num ⟨.ofNat 39, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 39, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_039 : row? raw039 = some reference039 := by decide +kernel

theorem row_matches_039 : matchesAt 38 reference039 = true := by
  simpa only [reference_index_039] using matchesAt_reference ⟨38, by decide⟩

def raw040 : Json := Json.mkObj [("mask", .num ⟨.ofNat 40, 0⟩), ("region", .arr #[.str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 40, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_040 : row? raw040 = some reference040 := by decide +kernel

theorem row_matches_040 : matchesAt 39 reference040 = true := by
  simpa only [reference_index_040] using matchesAt_reference ⟨39, by decide⟩

def raw041 : Json := Json.mkObj [("mask", .num ⟨.ofNat 41, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 41, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_041 : row? raw041 = some reference041 := by decide +kernel

theorem row_matches_041 : matchesAt 40 reference041 = true := by
  simpa only [reference_index_041] using matchesAt_reference ⟨40, by decide⟩

def raw042 : Json := Json.mkObj [("mask", .num ⟨.ofNat 42, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 42, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_042 : row? raw042 = some reference042 := by decide +kernel

theorem row_matches_042 : matchesAt 41 reference042 = true := by
  simpa only [reference_index_042] using matchesAt_reference ⟨41, by decide⟩

def raw043 : Json := Json.mkObj [("mask", .num ⟨.ofNat 43, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 43, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_043 : row? raw043 = some reference043 := by decide +kernel

theorem row_matches_043 : matchesAt 42 reference043 = true := by
  simpa only [reference_index_043] using matchesAt_reference ⟨42, by decide⟩

def raw044 : Json := Json.mkObj [("mask", .num ⟨.ofNat 44, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 44, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_044 : row? raw044 = some reference044 := by decide +kernel

theorem row_matches_044 : matchesAt 43 reference044 = true := by
  simpa only [reference_index_044] using matchesAt_reference ⟨43, by decide⟩

def raw045 : Json := Json.mkObj [("mask", .num ⟨.ofNat 45, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 45, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_045 : row? raw045 = some reference045 := by decide +kernel

theorem row_matches_045 : matchesAt 44 reference045 = true := by
  simpa only [reference_index_045] using matchesAt_reference ⟨44, by decide⟩

def raw046 : Json := Json.mkObj [("mask", .num ⟨.ofNat 46, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 46, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_046 : row? raw046 = some reference046 := by decide +kernel

theorem row_matches_046 : matchesAt 45 reference046 = true := by
  simpa only [reference_index_046] using matchesAt_reference ⟨45, by decide⟩

def raw047 : Json := Json.mkObj [("mask", .num ⟨.ofNat 47, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 47, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_047 : row? raw047 = some reference047 := by decide +kernel

theorem row_matches_047 : matchesAt 46 reference047 = true := by
  simpa only [reference_index_047] using matchesAt_reference ⟨46, by decide⟩

def raw048 : Json := Json.mkObj [("mask", .num ⟨.ofNat 48, 0⟩), ("region", .arr #[.str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "83036932906680/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 48, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_048 : row? raw048 = some reference048 := by decide +kernel

theorem row_matches_048 : matchesAt 47 reference048 = true := by
  simpa only [reference_index_048] using matchesAt_reference ⟨47, by decide⟩

def rawChunk02 : List Json := [raw033, raw034, raw035, raw036, raw037, raw038, raw039, raw040, raw041, raw042, raw043, raw044, raw045, raw046, raw047, raw048]

theorem decodedChunk02 : traverse? row? rawChunk02 = some referenceChunk02 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_033 (List.Forall₂.cons row_decode_034 (List.Forall₂.cons row_decode_035 (List.Forall₂.cons row_decode_036 (List.Forall₂.cons row_decode_037 (List.Forall₂.cons row_decode_038 (List.Forall₂.cons row_decode_039 (List.Forall₂.cons row_decode_040 (List.Forall₂.cons row_decode_041 (List.Forall₂.cons row_decode_042 (List.Forall₂.cons row_decode_043 (List.Forall₂.cons row_decode_044 (List.Forall₂.cons row_decode_045 (List.Forall₂.cons row_decode_046 (List.Forall₂.cons row_decode_047 (List.Forall₂.cons row_decode_048 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk02 : matchesFrom 32 referenceChunk02 = true := by
  simp [matchesFrom, referenceChunk02, row_matches_033, row_matches_034, row_matches_035, row_matches_036, row_matches_037, row_matches_038, row_matches_039, row_matches_040, row_matches_041, row_matches_042, row_matches_043, row_matches_044, row_matches_045, row_matches_046, row_matches_047, row_matches_048]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part08

section P4140_Part09

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw049 : Json := Json.mkObj [("mask", .num ⟨.ofNat 49, 0⟩), ("region", .arr #[.str "L0", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 49, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_049 : row? raw049 = some reference049 := by decide +kernel

theorem row_matches_049 : matchesAt 48 reference049 = true := by
  simpa only [reference_index_049] using matchesAt_reference ⟨48, by decide⟩

def raw050 : Json := Json.mkObj [("mask", .num ⟨.ofNat 50, 0⟩), ("region", .arr #[.str "L1", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 50, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_050 : row? raw050 = some reference050 := by decide +kernel

theorem row_matches_050 : matchesAt 49 reference050 = true := by
  simpa only [reference_index_050] using matchesAt_reference ⟨49, by decide⟩

def raw051 : Json := Json.mkObj [("mask", .num ⟨.ofNat 51, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "25254644647434480/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL"), ("floating_diagnostic", Json.mkObj [("evidence", .str "FLOATING_MODULAR_PAIR_ONLY"), ("entropy", .num ⟨(1073020404002), 12⟩), ("modular_pair", .num ⟨(371461609), 11⟩), ("positive_eigenvalues", .arr #[.num ⟨(237530698319), 12⟩, .num ⟨(343708015595), 12⟩, .num ⟨(418761286085), 12⟩]), ("warning", .str "Rounded floating display only; exact block/log certificates are separate")]), ("entropy_interval", .arr #[.str "536510202001/500000000000", .str "1073020404003/1000000000000"]), ("derivative_interval", .arr #[.str "371461609/100000000000", .str "3714616091/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 51, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 78, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_051 : row? raw051 = some reference051 := by decide +kernel

theorem row_matches_051 : matchesAt 50 reference051 = true := by
  simpa only [reference_index_051] using matchesAt_reference ⟨50, by decide⟩

def raw052 : Json := Json.mkObj [("mask", .num ⟨.ofNat 52, 0⟩), ("region", .arr #[.str "L2", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 52, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_052 : row? raw052 = some reference052 := by decide +kernel

theorem row_matches_052 : matchesAt 51 reference052 = true := by
  simpa only [reference_index_052] using matchesAt_reference ⟨51, by decide⟩

def raw053 : Json := Json.mkObj [("mask", .num ⟨.ofNat 53, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 53, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_053 : row? raw053 = some reference053 := by decide +kernel

theorem row_matches_053 : matchesAt 52 reference053 = true := by
  simpa only [reference_index_053] using matchesAt_reference ⟨52, by decide⟩

def raw054 : Json := Json.mkObj [("mask", .num ⟨.ofNat 54, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 54, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_054 : row? raw054 = some reference054 := by decide +kernel

theorem row_matches_054 : matchesAt 53 reference054 = true := by
  simpa only [reference_index_054] using matchesAt_reference ⟨53, by decide⟩

def raw055 : Json := Json.mkObj [("mask", .num ⟨.ofNat 55, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 200, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_055 : row? raw055 = some reference055 := by decide +kernel

theorem row_matches_055 : matchesAt 54 reference055 = true := by
  simpa only [reference_index_055] using matchesAt_reference ⟨54, by decide⟩

def raw056 : Json := Json.mkObj [("mask", .num ⟨.ofNat 56, 0⟩), ("region", .arr #[.str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 56, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_056 : row? raw056 = some reference056 := by decide +kernel

theorem row_matches_056 : matchesAt 55 reference056 = true := by
  simpa only [reference_index_056] using matchesAt_reference ⟨55, by decide⟩

def raw057 : Json := Json.mkObj [("mask", .num ⟨.ofNat 57, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 57, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_057 : row? raw057 = some reference057 := by decide +kernel

theorem row_matches_057 : matchesAt 56 reference057 = true := by
  simpa only [reference_index_057] using matchesAt_reference ⟨56, by decide⟩

def raw058 : Json := Json.mkObj [("mask", .num ⟨.ofNat 58, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 58, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_058 : row? raw058 = some reference058 := by decide +kernel

theorem row_matches_058 : matchesAt 57 reference058 = true := by
  simpa only [reference_index_058] using matchesAt_reference ⟨57, by decide⟩

def raw059 : Json := Json.mkObj [("mask", .num ⟨.ofNat 59, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 196, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_059 : row? raw059 = some reference059 := by decide +kernel

theorem row_matches_059 : matchesAt 58 reference059 = true := by
  simpa only [reference_index_059] using matchesAt_reference ⟨58, by decide⟩

def raw060 : Json := Json.mkObj [("mask", .num ⟨.ofNat 60, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 60, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_060 : row? raw060 = some reference060 := by decide +kernel

theorem row_matches_060 : matchesAt 59 reference060 = true := by
  simpa only [reference_index_060] using matchesAt_reference ⟨59, by decide⟩

def raw061 : Json := Json.mkObj [("mask", .num ⟨.ofNat 61, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 61, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_061 : row? raw061 = some reference061 := by decide +kernel

theorem row_matches_061 : matchesAt 60 reference061 = true := by
  simpa only [reference_index_061] using matchesAt_reference ⟨60, by decide⟩

def raw062 : Json := Json.mkObj [("mask", .num ⟨.ofNat 62, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 62, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_062 : row? raw062 = some reference062 := by decide +kernel

theorem row_matches_062 : matchesAt 61 reference062 = true := by
  simpa only [reference_index_062] using matchesAt_reference ⟨61, by decide⟩

def raw063 : Json := Json.mkObj [("mask", .num ⟨.ofNat 63, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R0", .str "R1"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 192, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_063 : row? raw063 = some reference063 := by decide +kernel

theorem row_matches_063 : matchesAt 62 reference063 = true := by
  simpa only [reference_index_063] using matchesAt_reference ⟨62, by decide⟩

def raw064 : Json := Json.mkObj [("mask", .num ⟨.ofNat 64, 0⟩), ("region", .arr #[.str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "2129262/32166277"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "543796794819/500000000000", .str "1087593589639/1000000000000"]), ("derivative_interval", .arr #[.str "3009121493/500000000000", .str "6018242987/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 64, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_064 : row? raw064 = some reference064 := by decide +kernel

theorem row_matches_064 : matchesAt 63 reference064 = true := by
  simpa only [reference_index_064] using matchesAt_reference ⟨63, by decide⟩

def rawChunk03 : List Json := [raw049, raw050, raw051, raw052, raw053, raw054, raw055, raw056, raw057, raw058, raw059, raw060, raw061, raw062, raw063, raw064]

theorem decodedChunk03 : traverse? row? rawChunk03 = some referenceChunk03 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_049 (List.Forall₂.cons row_decode_050 (List.Forall₂.cons row_decode_051 (List.Forall₂.cons row_decode_052 (List.Forall₂.cons row_decode_053 (List.Forall₂.cons row_decode_054 (List.Forall₂.cons row_decode_055 (List.Forall₂.cons row_decode_056 (List.Forall₂.cons row_decode_057 (List.Forall₂.cons row_decode_058 (List.Forall₂.cons row_decode_059 (List.Forall₂.cons row_decode_060 (List.Forall₂.cons row_decode_061 (List.Forall₂.cons row_decode_062 (List.Forall₂.cons row_decode_063 (List.Forall₂.cons row_decode_064 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk03 : matchesFrom 48 referenceChunk03 = true := by
  simp [matchesFrom, referenceChunk03, row_matches_049, row_matches_050, row_matches_051, row_matches_052, row_matches_053, row_matches_054, row_matches_055, row_matches_056, row_matches_057, row_matches_058, row_matches_059, row_matches_060, row_matches_061, row_matches_062, row_matches_063, row_matches_064]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part09

section P4140_Part10

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw065 : Json := Json.mkObj [("mask", .num ⟨.ofNat 65, 0⟩), ("region", .arr #[.str "L0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "52132828619304/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 65, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_065 : row? raw065 = some reference065 := by decide +kernel

theorem row_matches_065 : matchesAt 64 reference065 = true := by
  simpa only [reference_index_065] using matchesAt_reference ⟨64, by decide⟩

def raw066 : Json := Json.mkObj [("mask", .num ⟨.ofNat 66, 0⟩), ("region", .arr #[.str "L1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 66, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_066 : row? raw066 = some reference066 := by decide +kernel

theorem row_matches_066 : matchesAt 65 reference066 = true := by
  simpa only [reference_index_066] using matchesAt_reference ⟨65, by decide⟩

def raw067 : Json := Json.mkObj [("mask", .num ⟨.ofNat 67, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 67, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_067 : row? raw067 = some reference067 := by decide +kernel

theorem row_matches_067 : matchesAt 66 reference067 = true := by
  simpa only [reference_index_067] using matchesAt_reference ⟨66, by decide⟩

def raw068 : Json := Json.mkObj [("mask", .num ⟨.ofNat 68, 0⟩), ("region", .arr #[.str "L2", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "598156344/32166277"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "543796794819/500000000000", .str "1087593589639/1000000000000"]), ("derivative_interval", .arr #[.str "3009121493/500000000000", .str "6018242987/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 68, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 6, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_068 : row? raw068 = some reference068 := by decide +kernel

theorem row_matches_068 : matchesAt 67 reference068 = true := by
  simpa only [reference_index_068] using matchesAt_reference ⟨67, by decide⟩

def raw069 : Json := Json.mkObj [("mask", .num ⟨.ofNat 69, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 69, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_069 : row? raw069 = some reference069 := by decide +kernel

theorem row_matches_069 : matchesAt 68 reference069 = true := by
  simpa only [reference_index_069] using matchesAt_reference ⟨68, by decide⟩

def raw070 : Json := Json.mkObj [("mask", .num ⟨.ofNat 70, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 70, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_070 : row? raw070 = some reference070 := by decide +kernel

theorem row_matches_070 : matchesAt 69 reference070 = true := by
  simpa only [reference_index_070] using matchesAt_reference ⟨69, by decide⟩

def raw071 : Json := Json.mkObj [("mask", .num ⟨.ofNat 71, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 71, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_071 : row? raw071 = some reference071 := by decide +kernel

theorem row_matches_071 : matchesAt 70 reference071 = true := by
  simpa only [reference_index_071] using matchesAt_reference ⟨70, by decide⟩

def raw072 : Json := Json.mkObj [("mask", .num ⟨.ofNat 72, 0⟩), ("region", .arr #[.str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 72, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_072 : row? raw072 = some reference072 := by decide +kernel

theorem row_matches_072 : matchesAt 71 reference072 = true := by
  simpa only [reference_index_072] using matchesAt_reference ⟨71, by decide⟩

def raw073 : Json := Json.mkObj [("mask", .num ⟨.ofNat 73, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 73, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_073 : row? raw073 = some reference073 := by decide +kernel

theorem row_matches_073 : matchesAt 72 reference073 = true := by
  simpa only [reference_index_073] using matchesAt_reference ⟨72, by decide⟩

def raw074 : Json := Json.mkObj [("mask", .num ⟨.ofNat 74, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 74, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_074 : row? raw074 = some reference074 := by decide +kernel

theorem row_matches_074 : matchesAt 73 reference074 = true := by
  simpa only [reference_index_074] using matchesAt_reference ⟨73, by decide⟩

def raw075 : Json := Json.mkObj [("mask", .num ⟨.ofNat 75, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 75, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_075 : row? raw075 = some reference075 := by decide +kernel

theorem row_matches_075 : matchesAt 74 reference075 = true := by
  simpa only [reference_index_075] using matchesAt_reference ⟨74, by decide⟩

def raw076 : Json := Json.mkObj [("mask", .num ⟨.ofNat 76, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 76, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_076 : row? raw076 = some reference076 := by decide +kernel

theorem row_matches_076 : matchesAt 75 reference076 = true := by
  simpa only [reference_index_076] using matchesAt_reference ⟨75, by decide⟩

def raw077 : Json := Json.mkObj [("mask", .num ⟨.ofNat 77, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 77, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_077 : row? raw077 = some reference077 := by decide +kernel

theorem row_matches_077 : matchesAt 76 reference077 = true := by
  simpa only [reference_index_077] using matchesAt_reference ⟨76, by decide⟩

def raw078 : Json := Json.mkObj [("mask", .num ⟨.ofNat 78, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 78, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_078 : row? raw078 = some reference078 := by decide +kernel

theorem row_matches_078 : matchesAt 77 reference078 = true := by
  simpa only [reference_index_078] using matchesAt_reference ⟨77, by decide⟩

def raw079 : Json := Json.mkObj [("mask", .num ⟨.ofNat 79, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 79, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_079 : row? raw079 = some reference079 := by decide +kernel

theorem row_matches_079 : matchesAt 78 reference079 = true := by
  simpa only [reference_index_079] using matchesAt_reference ⟨78, by decide⟩

def raw080 : Json := Json.mkObj [("mask", .num ⟨.ofNat 80, 0⟩), ("region", .arr #[.str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "52132828619304/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 80, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_080 : row? raw080 = some reference080 := by decide +kernel

theorem row_matches_080 : matchesAt 79 reference080 = true := by
  simpa only [reference_index_080] using matchesAt_reference ⟨79, by decide⟩

def rawChunk04 : List Json := [raw065, raw066, raw067, raw068, raw069, raw070, raw071, raw072, raw073, raw074, raw075, raw076, raw077, raw078, raw079, raw080]

theorem decodedChunk04 : traverse? row? rawChunk04 = some referenceChunk04 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_065 (List.Forall₂.cons row_decode_066 (List.Forall₂.cons row_decode_067 (List.Forall₂.cons row_decode_068 (List.Forall₂.cons row_decode_069 (List.Forall₂.cons row_decode_070 (List.Forall₂.cons row_decode_071 (List.Forall₂.cons row_decode_072 (List.Forall₂.cons row_decode_073 (List.Forall₂.cons row_decode_074 (List.Forall₂.cons row_decode_075 (List.Forall₂.cons row_decode_076 (List.Forall₂.cons row_decode_077 (List.Forall₂.cons row_decode_078 (List.Forall₂.cons row_decode_079 (List.Forall₂.cons row_decode_080 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk04 : matchesFrom 64 referenceChunk04 = true := by
  simp [matchesFrom, referenceChunk04, row_matches_065, row_matches_066, row_matches_067, row_matches_068, row_matches_069, row_matches_070, row_matches_071, row_matches_072, row_matches_073, row_matches_074, row_matches_075, row_matches_076, row_matches_077, row_matches_078, row_matches_079, row_matches_080]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part10

section P4140_Part11

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw081 : Json := Json.mkObj [("mask", .num ⟨.ofNat 81, 0⟩), ("region", .arr #[.str "L0", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 81, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_081 : row? raw081 = some reference081 := by decide +kernel

theorem row_matches_081 : matchesAt 80 reference081 = true := by
  simpa only [reference_index_081] using matchesAt_reference ⟨80, by decide⟩

def raw082 : Json := Json.mkObj [("mask", .num ⟨.ofNat 82, 0⟩), ("region", .arr #[.str "L1", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 82, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_082 : row? raw082 = some reference082 := by decide +kernel

theorem row_matches_082 : matchesAt 81 reference082 = true := by
  simpa only [reference_index_082] using matchesAt_reference ⟨81, by decide⟩

def raw083 : Json := Json.mkObj [("mask", .num ⟨.ofNat 83, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 83, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_083 : row? raw083 = some reference083 := by decide +kernel

theorem row_matches_083 : matchesAt 82 reference083 = true := by
  simpa only [reference_index_083] using matchesAt_reference ⟨82, by decide⟩

def raw084 : Json := Json.mkObj [("mask", .num ⟨.ofNat 84, 0⟩), ("region", .arr #[.str "L2", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 84, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_084 : row? raw084 = some reference084 := by decide +kernel

theorem row_matches_084 : matchesAt 83 reference084 = true := by
  simpa only [reference_index_084] using matchesAt_reference ⟨83, by decide⟩

def raw085 : Json := Json.mkObj [("mask", .num ⟨.ofNat 85, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "55911545258185152/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL"), ("floating_diagnostic", Json.mkObj [("evidence", .str "FLOATING_MODULAR_PAIR_ONLY"), ("entropy", .num ⟨(1097554669647), 12⟩), ("modular_pair", .num ⟨(789694316), 12⟩), ("positive_eigenvalues", .arr #[.num ⟨(315951373139), 12⟩, .num ⟨(330750494791), 12⟩, .num ⟨(35329813207), 11⟩]), ("warning", .str "Rounded floating display only; exact block/log certificates are separate")]), ("entropy_interval", .arr #[.str "548777334823/500000000000", .str "1097554669647/1000000000000"]), ("derivative_interval", .arr #[.str "197423579/250000000000", .str "789694317/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 85, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 78, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_085 : row? raw085 = some reference085 := by decide +kernel

theorem row_matches_085 : matchesAt 84 reference085 = true := by
  simpa only [reference_index_085] using matchesAt_reference ⟨84, by decide⟩

def raw086 : Json := Json.mkObj [("mask", .num ⟨.ofNat 86, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 86, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_086 : row? raw086 = some reference086 := by decide +kernel

theorem row_matches_086 : matchesAt 85 reference086 = true := by
  simpa only [reference_index_086] using matchesAt_reference ⟨85, by decide⟩

def raw087 : Json := Json.mkObj [("mask", .num ⟨.ofNat 87, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 168, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_087 : row? raw087 = some reference087 := by decide +kernel

theorem row_matches_087 : matchesAt 86 reference087 = true := by
  simpa only [reference_index_087] using matchesAt_reference ⟨86, by decide⟩

def raw088 : Json := Json.mkObj [("mask", .num ⟨.ofNat 88, 0⟩), ("region", .arr #[.str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 88, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_088 : row? raw088 = some reference088 := by decide +kernel

theorem row_matches_088 : matchesAt 87 reference088 = true := by
  simpa only [reference_index_088] using matchesAt_reference ⟨87, by decide⟩

def raw089 : Json := Json.mkObj [("mask", .num ⟨.ofNat 89, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 89, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_089 : row? raw089 = some reference089 := by decide +kernel

theorem row_matches_089 : matchesAt 88 reference089 = true := by
  simpa only [reference_index_089] using matchesAt_reference ⟨88, by decide⟩

def raw090 : Json := Json.mkObj [("mask", .num ⟨.ofNat 90, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 90, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_090 : row? raw090 = some reference090 := by decide +kernel

theorem row_matches_090 : matchesAt 89 reference090 = true := by
  simpa only [reference_index_090] using matchesAt_reference ⟨89, by decide⟩

def raw091 : Json := Json.mkObj [("mask", .num ⟨.ofNat 91, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 91, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_091 : row? raw091 = some reference091 := by decide +kernel

theorem row_matches_091 : matchesAt 90 reference091 = true := by
  simpa only [reference_index_091] using matchesAt_reference ⟨90, by decide⟩

def raw092 : Json := Json.mkObj [("mask", .num ⟨.ofNat 92, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 92, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_092 : row? raw092 = some reference092 := by decide +kernel

theorem row_matches_092 : matchesAt 91 reference092 = true := by
  simpa only [reference_index_092] using matchesAt_reference ⟨91, by decide⟩

def raw093 : Json := Json.mkObj [("mask", .num ⟨.ofNat 93, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 162, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_093 : row? raw093 = some reference093 := by decide +kernel

theorem row_matches_093 : matchesAt 92 reference093 = true := by
  simpa only [reference_index_093] using matchesAt_reference ⟨92, by decide⟩

def raw094 : Json := Json.mkObj [("mask", .num ⟨.ofNat 94, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 94, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_094 : row? raw094 = some reference094 := by decide +kernel

theorem row_matches_094 : matchesAt 93 reference094 = true := by
  simpa only [reference_index_094] using matchesAt_reference ⟨93, by decide⟩

def raw095 : Json := Json.mkObj [("mask", .num ⟨.ofNat 95, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R0", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 160, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_095 : row? raw095 = some reference095 := by decide +kernel

theorem row_matches_095 : matchesAt 94 reference095 = true := by
  simpa only [reference_index_095] using matchesAt_reference ⟨94, by decide⟩

def raw096 : Json := Json.mkObj [("mask", .num ⟨.ofNat 96, 0⟩), ("region", .arr #[.str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 96, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_096 : row? raw096 = some reference096 := by decide +kernel

theorem row_matches_096 : matchesAt 95 reference096 = true := by
  simpa only [reference_index_096] using matchesAt_reference ⟨95, by decide⟩

def rawChunk05 : List Json := [raw081, raw082, raw083, raw084, raw085, raw086, raw087, raw088, raw089, raw090, raw091, raw092, raw093, raw094, raw095, raw096]

theorem decodedChunk05 : traverse? row? rawChunk05 = some referenceChunk05 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_081 (List.Forall₂.cons row_decode_082 (List.Forall₂.cons row_decode_083 (List.Forall₂.cons row_decode_084 (List.Forall₂.cons row_decode_085 (List.Forall₂.cons row_decode_086 (List.Forall₂.cons row_decode_087 (List.Forall₂.cons row_decode_088 (List.Forall₂.cons row_decode_089 (List.Forall₂.cons row_decode_090 (List.Forall₂.cons row_decode_091 (List.Forall₂.cons row_decode_092 (List.Forall₂.cons row_decode_093 (List.Forall₂.cons row_decode_094 (List.Forall₂.cons row_decode_095 (List.Forall₂.cons row_decode_096 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk05 : matchesFrom 80 referenceChunk05 = true := by
  simp [matchesFrom, referenceChunk05, row_matches_081, row_matches_082, row_matches_083, row_matches_084, row_matches_085, row_matches_086, row_matches_087, row_matches_088, row_matches_089, row_matches_090, row_matches_091, row_matches_092, row_matches_093, row_matches_094, row_matches_095, row_matches_096]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part11

section P4140_Part12

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw097 : Json := Json.mkObj [("mask", .num ⟨.ofNat 97, 0⟩), ("region", .arr #[.str "L0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 97, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_097 : row? raw097 = some reference097 := by decide +kernel

theorem row_matches_097 : matchesAt 96 reference097 = true := by
  simpa only [reference_index_097] using matchesAt_reference ⟨96, by decide⟩

def raw098 : Json := Json.mkObj [("mask", .num ⟨.ofNat 98, 0⟩), ("region", .arr #[.str "L1", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 98, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_098 : row? raw098 = some reference098 := by decide +kernel

theorem row_matches_098 : matchesAt 97 reference098 = true := by
  simpa only [reference_index_098] using matchesAt_reference ⟨97, by decide⟩

def raw099 : Json := Json.mkObj [("mask", .num ⟨.ofNat 99, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 99, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_099 : row? raw099 = some reference099 := by decide +kernel

theorem row_matches_099 : matchesAt 98 reference099 = true := by
  simpa only [reference_index_099] using matchesAt_reference ⟨98, by decide⟩

def raw100 : Json := Json.mkObj [("mask", .num ⟨.ofNat 100, 0⟩), ("region", .arr #[.str "L2", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 100, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_100 : row? raw100 = some reference100 := by decide +kernel

theorem row_matches_100 : matchesAt 99 reference100 = true := by
  simpa only [reference_index_100] using matchesAt_reference ⟨99, by decide⟩

def raw101 : Json := Json.mkObj [("mask", .num ⟨.ofNat 101, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 101, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_101 : row? raw101 = some reference101 := by decide +kernel

theorem row_matches_101 : matchesAt 100 reference101 = true := by
  simpa only [reference_index_101] using matchesAt_reference ⟨100, by decide⟩

def raw102 : Json := Json.mkObj [("mask", .num ⟨.ofNat 102, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "943506125373219264/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL"), ("floating_diagnostic", Json.mkObj [("evidence", .str "FLOATING_MODULAR_PAIR_ONLY"), ("entropy", .num ⟨(1095803073768), 12⟩), ("modular_pair", .num ⟨(1354023498), 12⟩), ("positive_eigenvalues", .arr #[.num ⟨(312287663849), 12⟩, .num ⟨(318977151605), 12⟩, .num ⟨(368735184545), 12⟩]), ("warning", .str "Rounded floating display only; exact block/log certificates are separate")]), ("entropy_interval", .arr #[.str "136975384221/125000000000", .str "1095803073769/1000000000000"]), ("derivative_interval", .arr #[.str "1354023497/1000000000000", .str "677011749/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 102, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 78, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_102 : row? raw102 = some reference102 := by decide +kernel

theorem row_matches_102 : matchesAt 101 reference102 = true := by
  simpa only [reference_index_102] using matchesAt_reference ⟨101, by decide⟩

def raw103 : Json := Json.mkObj [("mask", .num ⟨.ofNat 103, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 152, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_103 : row? raw103 = some reference103 := by decide +kernel

theorem row_matches_103 : matchesAt 102 reference103 = true := by
  simpa only [reference_index_103] using matchesAt_reference ⟨102, by decide⟩

def raw104 : Json := Json.mkObj [("mask", .num ⟨.ofNat 104, 0⟩), ("region", .arr #[.str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 104, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_104 : row? raw104 = some reference104 := by decide +kernel

theorem row_matches_104 : matchesAt 103 reference104 = true := by
  simpa only [reference_index_104] using matchesAt_reference ⟨103, by decide⟩

def raw105 : Json := Json.mkObj [("mask", .num ⟨.ofNat 105, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 105, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_105 : row? raw105 = some reference105 := by decide +kernel

theorem row_matches_105 : matchesAt 104 reference105 = true := by
  simpa only [reference_index_105] using matchesAt_reference ⟨104, by decide⟩

def raw106 : Json := Json.mkObj [("mask", .num ⟨.ofNat 106, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 106, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_106 : row? raw106 = some reference106 := by decide +kernel

theorem row_matches_106 : matchesAt 105 reference106 = true := by
  simpa only [reference_index_106] using matchesAt_reference ⟨105, by decide⟩

def raw107 : Json := Json.mkObj [("mask", .num ⟨.ofNat 107, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 107, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_107 : row? raw107 = some reference107 := by decide +kernel

theorem row_matches_107 : matchesAt 106 reference107 = true := by
  simpa only [reference_index_107] using matchesAt_reference ⟨106, by decide⟩

def raw108 : Json := Json.mkObj [("mask", .num ⟨.ofNat 108, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 108, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_108 : row? raw108 = some reference108 := by decide +kernel

theorem row_matches_108 : matchesAt 107 reference108 = true := by
  simpa only [reference_index_108] using matchesAt_reference ⟨107, by decide⟩

def raw109 : Json := Json.mkObj [("mask", .num ⟨.ofNat 109, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 109, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_109 : row? raw109 = some reference109 := by decide +kernel

theorem row_matches_109 : matchesAt 108 reference109 = true := by
  simpa only [reference_index_109] using matchesAt_reference ⟨108, by decide⟩

def raw110 : Json := Json.mkObj [("mask", .num ⟨.ofNat 110, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 145, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_110 : row? raw110 = some reference110 := by decide +kernel

theorem row_matches_110 : matchesAt 109 reference110 = true := by
  simpa only [reference_index_110] using matchesAt_reference ⟨109, by decide⟩

def raw111 : Json := Json.mkObj [("mask", .num ⟨.ofNat 111, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 144, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_111 : row? raw111 = some reference111 := by decide +kernel

theorem row_matches_111 : matchesAt 110 reference111 = true := by
  simpa only [reference_index_111] using matchesAt_reference ⟨110, by decide⟩

def raw112 : Json := Json.mkObj [("mask", .num ⟨.ofNat 112, 0⟩), ("region", .arr #[.str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 112, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_112 : row? raw112 = some reference112 := by decide +kernel

theorem row_matches_112 : matchesAt 111 reference112 = true := by
  simpa only [reference_index_112] using matchesAt_reference ⟨111, by decide⟩

def rawChunk06 : List Json := [raw097, raw098, raw099, raw100, raw101, raw102, raw103, raw104, raw105, raw106, raw107, raw108, raw109, raw110, raw111, raw112]

theorem decodedChunk06 : traverse? row? rawChunk06 = some referenceChunk06 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_097 (List.Forall₂.cons row_decode_098 (List.Forall₂.cons row_decode_099 (List.Forall₂.cons row_decode_100 (List.Forall₂.cons row_decode_101 (List.Forall₂.cons row_decode_102 (List.Forall₂.cons row_decode_103 (List.Forall₂.cons row_decode_104 (List.Forall₂.cons row_decode_105 (List.Forall₂.cons row_decode_106 (List.Forall₂.cons row_decode_107 (List.Forall₂.cons row_decode_108 (List.Forall₂.cons row_decode_109 (List.Forall₂.cons row_decode_110 (List.Forall₂.cons row_decode_111 (List.Forall₂.cons row_decode_112 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk06 : matchesFrom 96 referenceChunk06 = true := by
  simp [matchesFrom, referenceChunk06, row_matches_097, row_matches_098, row_matches_099, row_matches_100, row_matches_101, row_matches_102, row_matches_103, row_matches_104, row_matches_105, row_matches_106, row_matches_107, row_matches_108, row_matches_109, row_matches_110, row_matches_111, row_matches_112]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part12

section P4140_Part13

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw113 : Json := Json.mkObj [("mask", .num ⟨.ofNat 113, 0⟩), ("region", .arr #[.str "L0", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 113, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_113 : row? raw113 = some reference113 := by decide +kernel

theorem row_matches_113 : matchesAt 112 reference113 = true := by
  simpa only [reference_index_113] using matchesAt_reference ⟨112, by decide⟩

def raw114 : Json := Json.mkObj [("mask", .num ⟨.ofNat 114, 0⟩), ("region", .arr #[.str "L1", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 114, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_114 : row? raw114 = some reference114 := by decide +kernel

theorem row_matches_114 : matchesAt 113 reference114 = true := by
  simpa only [reference_index_114] using matchesAt_reference ⟨113, by decide⟩

def raw115 : Json := Json.mkObj [("mask", .num ⟨.ofNat 115, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 140, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_115 : row? raw115 = some reference115 := by decide +kernel

theorem row_matches_115 : matchesAt 114 reference115 = true := by
  simpa only [reference_index_115] using matchesAt_reference ⟨114, by decide⟩

def raw116 : Json := Json.mkObj [("mask", .num ⟨.ofNat 116, 0⟩), ("region", .arr #[.str "L2", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 116, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_116 : row? raw116 = some reference116 := by decide +kernel

theorem row_matches_116 : matchesAt 115 reference116 = true := by
  simpa only [reference_index_116] using matchesAt_reference ⟨115, by decide⟩

def raw117 : Json := Json.mkObj [("mask", .num ⟨.ofNat 117, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 138, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_117 : row? raw117 = some reference117 := by decide +kernel

theorem row_matches_117 : matchesAt 116 reference117 = true := by
  simpa only [reference_index_117] using matchesAt_reference ⟨116, by decide⟩

def raw118 : Json := Json.mkObj [("mask", .num ⟨.ofNat 118, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 137, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_118 : row? raw118 = some reference118 := by decide +kernel

theorem row_matches_118 : matchesAt 117 reference118 = true := by
  simpa only [reference_index_118] using matchesAt_reference ⟨117, by decide⟩

def raw119 : Json := Json.mkObj [("mask", .num ⟨.ofNat 119, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "6607487363585151502152/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "274584786739/250000000000", .str "1098339146957/1000000000000"]), ("derivative_interval", .arr #[.str "3741893/20000000000", .str "187094651/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 136, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 726, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_119 : row? raw119 = some reference119 := by decide +kernel

theorem row_matches_119 : matchesAt 118 reference119 = true := by
  simpa only [reference_index_119] using matchesAt_reference ⟨118, by decide⟩

def raw120 : Json := Json.mkObj [("mask", .num ⟨.ofNat 120, 0⟩), ("region", .arr #[.str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 120, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_120 : row? raw120 = some reference120 := by decide +kernel

theorem row_matches_120 : matchesAt 119 reference120 = true := by
  simpa only [reference_index_120] using matchesAt_reference ⟨119, by decide⟩

def raw121 : Json := Json.mkObj [("mask", .num ⟨.ofNat 121, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 121, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_121 : row? raw121 = some reference121 := by decide +kernel

theorem row_matches_121 : matchesAt 120 reference121 = true := by
  simpa only [reference_index_121] using matchesAt_reference ⟨120, by decide⟩

def raw122 : Json := Json.mkObj [("mask", .num ⟨.ofNat 122, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 122, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_122 : row? raw122 = some reference122 := by decide +kernel

theorem row_matches_122 : matchesAt 121 reference122 = true := by
  simpa only [reference_index_122] using matchesAt_reference ⟨121, by decide⟩

def raw123 : Json := Json.mkObj [("mask", .num ⟨.ofNat 123, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 132, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_123 : row? raw123 = some reference123 := by decide +kernel

theorem row_matches_123 : matchesAt 122 reference123 = true := by
  simpa only [reference_index_123] using matchesAt_reference ⟨122, by decide⟩

def raw124 : Json := Json.mkObj [("mask", .num ⟨.ofNat 124, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 124, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_124 : row? raw124 = some reference124 := by decide +kernel

theorem row_matches_124 : matchesAt 123 reference124 = true := by
  simpa only [reference_index_124] using matchesAt_reference ⟨123, by decide⟩

def raw125 : Json := Json.mkObj [("mask", .num ⟨.ofNat 125, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 130, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_125 : row? raw125 = some reference125 := by decide +kernel

theorem row_matches_125 : matchesAt 124 reference125 = true := by
  simpa only [reference_index_125] using matchesAt_reference ⟨124, by decide⟩

def raw126 : Json := Json.mkObj [("mask", .num ⟨.ofNat 126, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 129, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_126 : row? raw126 = some reference126 := by decide +kernel

theorem row_matches_126 : matchesAt 125 reference126 = true := by
  simpa only [reference_index_126] using matchesAt_reference ⟨125, by decide⟩

def raw127 : Json := Json.mkObj [("mask", .num ⟨.ofNat 127, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R0", .str "R1", .str "R2"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "603959452261469826/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "274584786739/250000000000", .str "1098339146957/1000000000000"]), ("derivative_interval", .arr #[.str "3741893/20000000000", .str "187094651/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 128, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_127 : row? raw127 = some reference127 := by decide +kernel

theorem row_matches_127 : matchesAt 126 reference127 = true := by
  simpa only [reference_index_127] using matchesAt_reference ⟨126, by decide⟩

def raw128 : Json := Json.mkObj [("mask", .num ⟨.ofNat 128, 0⟩), ("region", .arr #[.str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "603959452261469826/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "274584786739/250000000000", .str "1098339146957/1000000000000"]), ("derivative_interval", .arr #[.str "3741893/20000000000", .str "187094651/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 128, 0⟩), ("ambient_dimension", .num ⟨.ofNat 3, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_128 : row? raw128 = some reference128 := by decide +kernel

theorem row_matches_128 : matchesAt 127 reference128 = true := by
  simpa only [reference_index_128] using matchesAt_reference ⟨127, by decide⟩

def rawChunk07 : List Json := [raw113, raw114, raw115, raw116, raw117, raw118, raw119, raw120, raw121, raw122, raw123, raw124, raw125, raw126, raw127, raw128]

theorem decodedChunk07 : traverse? row? rawChunk07 = some referenceChunk07 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_113 (List.Forall₂.cons row_decode_114 (List.Forall₂.cons row_decode_115 (List.Forall₂.cons row_decode_116 (List.Forall₂.cons row_decode_117 (List.Forall₂.cons row_decode_118 (List.Forall₂.cons row_decode_119 (List.Forall₂.cons row_decode_120 (List.Forall₂.cons row_decode_121 (List.Forall₂.cons row_decode_122 (List.Forall₂.cons row_decode_123 (List.Forall₂.cons row_decode_124 (List.Forall₂.cons row_decode_125 (List.Forall₂.cons row_decode_126 (List.Forall₂.cons row_decode_127 (List.Forall₂.cons row_decode_128 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk07 : matchesFrom 112 referenceChunk07 = true := by
  simp [matchesFrom, referenceChunk07, row_matches_113, row_matches_114, row_matches_115, row_matches_116, row_matches_117, row_matches_118, row_matches_119, row_matches_120, row_matches_121, row_matches_122, row_matches_123, row_matches_124, row_matches_125, row_matches_126, row_matches_127, row_matches_128]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part13

section P4140_Part14

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw129 : Json := Json.mkObj [("mask", .num ⟨.ofNat 129, 0⟩), ("region", .arr #[.str "L0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 129, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_129 : row? raw129 = some reference129 := by decide +kernel

theorem row_matches_129 : matchesAt 128 reference129 = true := by
  simpa only [reference_index_129] using matchesAt_reference ⟨128, by decide⟩

def raw130 : Json := Json.mkObj [("mask", .num ⟨.ofNat 130, 0⟩), ("region", .arr #[.str "L1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 130, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_130 : row? raw130 = some reference130 := by decide +kernel

theorem row_matches_130 : matchesAt 129 reference130 = true := by
  simpa only [reference_index_130] using matchesAt_reference ⟨129, by decide⟩

def raw131 : Json := Json.mkObj [("mask", .num ⟨.ofNat 131, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 131, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_131 : row? raw131 = some reference131 := by decide +kernel

theorem row_matches_131 : matchesAt 130 reference131 = true := by
  simpa only [reference_index_131] using matchesAt_reference ⟨130, by decide⟩

def raw132 : Json := Json.mkObj [("mask", .num ⟨.ofNat 132, 0⟩), ("region", .arr #[.str "L2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 132, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_132 : row? raw132 = some reference132 := by decide +kernel

theorem row_matches_132 : matchesAt 131 reference132 = true := by
  simpa only [reference_index_132] using matchesAt_reference ⟨131, by decide⟩

def raw133 : Json := Json.mkObj [("mask", .num ⟨.ofNat 133, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 133, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_133 : row? raw133 = some reference133 := by decide +kernel

theorem row_matches_133 : matchesAt 132 reference133 = true := by
  simpa only [reference_index_133] using matchesAt_reference ⟨132, by decide⟩

def raw134 : Json := Json.mkObj [("mask", .num ⟨.ofNat 134, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 134, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_134 : row? raw134 = some reference134 := by decide +kernel

theorem row_matches_134 : matchesAt 133 reference134 = true := by
  simpa only [reference_index_134] using matchesAt_reference ⟨133, by decide⟩

def raw135 : Json := Json.mkObj [("mask", .num ⟨.ofNat 135, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 135, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_135 : row? raw135 = some reference135 := by decide +kernel

theorem row_matches_135 : matchesAt 134 reference135 = true := by
  simpa only [reference_index_135] using matchesAt_reference ⟨134, by decide⟩

def raw136 : Json := Json.mkObj [("mask", .num ⟨.ofNat 136, 0⟩), ("region", .arr #[.str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "6607487363585151502152/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "274584786739/250000000000", .str "1098339146957/1000000000000"]), ("derivative_interval", .arr #[.str "3741893/20000000000", .str "187094651/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 136, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 6, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_136 : row? raw136 = some reference136 := by decide +kernel

theorem row_matches_136 : matchesAt 135 reference136 = true := by
  simpa only [reference_index_136] using matchesAt_reference ⟨135, by decide⟩

def raw137 : Json := Json.mkObj [("mask", .num ⟨.ofNat 137, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 137, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_137 : row? raw137 = some reference137 := by decide +kernel

theorem row_matches_137 : matchesAt 136 reference137 = true := by
  simpa only [reference_index_137] using matchesAt_reference ⟨136, by decide⟩

def raw138 : Json := Json.mkObj [("mask", .num ⟨.ofNat 138, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 138, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_138 : row? raw138 = some reference138 := by decide +kernel

theorem row_matches_138 : matchesAt 137 reference138 = true := by
  simpa only [reference_index_138] using matchesAt_reference ⟨137, by decide⟩

def raw139 : Json := Json.mkObj [("mask", .num ⟨.ofNat 139, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 139, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_139 : row? raw139 = some reference139 := by decide +kernel

theorem row_matches_139 : matchesAt 138 reference139 = true := by
  simpa only [reference_index_139] using matchesAt_reference ⟨138, by decide⟩

def raw140 : Json := Json.mkObj [("mask", .num ⟨.ofNat 140, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 140, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_140 : row? raw140 = some reference140 := by decide +kernel

theorem row_matches_140 : matchesAt 139 reference140 = true := by
  simpa only [reference_index_140] using matchesAt_reference ⟨139, by decide⟩

def raw141 : Json := Json.mkObj [("mask", .num ⟨.ofNat 141, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 141, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_141 : row? raw141 = some reference141 := by decide +kernel

theorem row_matches_141 : matchesAt 140 reference141 = true := by
  simpa only [reference_index_141] using matchesAt_reference ⟨140, by decide⟩

def raw142 : Json := Json.mkObj [("mask", .num ⟨.ofNat 142, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 142, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_142 : row? raw142 = some reference142 := by decide +kernel

theorem row_matches_142 : matchesAt 141 reference142 = true := by
  simpa only [reference_index_142] using matchesAt_reference ⟨141, by decide⟩

def raw143 : Json := Json.mkObj [("mask", .num ⟨.ofNat 143, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 143, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_143 : row? raw143 = some reference143 := by decide +kernel

theorem row_matches_143 : matchesAt 142 reference143 = true := by
  simpa only [reference_index_143] using matchesAt_reference ⟨142, by decide⟩

def raw144 : Json := Json.mkObj [("mask", .num ⟨.ofNat 144, 0⟩), ("region", .arr #[.str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 144, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_144 : row? raw144 = some reference144 := by decide +kernel

theorem row_matches_144 : matchesAt 143 reference144 = true := by
  simpa only [reference_index_144] using matchesAt_reference ⟨143, by decide⟩

def rawChunk08 : List Json := [raw129, raw130, raw131, raw132, raw133, raw134, raw135, raw136, raw137, raw138, raw139, raw140, raw141, raw142, raw143, raw144]

theorem decodedChunk08 : traverse? row? rawChunk08 = some referenceChunk08 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_129 (List.Forall₂.cons row_decode_130 (List.Forall₂.cons row_decode_131 (List.Forall₂.cons row_decode_132 (List.Forall₂.cons row_decode_133 (List.Forall₂.cons row_decode_134 (List.Forall₂.cons row_decode_135 (List.Forall₂.cons row_decode_136 (List.Forall₂.cons row_decode_137 (List.Forall₂.cons row_decode_138 (List.Forall₂.cons row_decode_139 (List.Forall₂.cons row_decode_140 (List.Forall₂.cons row_decode_141 (List.Forall₂.cons row_decode_142 (List.Forall₂.cons row_decode_143 (List.Forall₂.cons row_decode_144 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk08 : matchesFrom 128 referenceChunk08 = true := by
  simp [matchesFrom, referenceChunk08, row_matches_129, row_matches_130, row_matches_131, row_matches_132, row_matches_133, row_matches_134, row_matches_135, row_matches_136, row_matches_137, row_matches_138, row_matches_139, row_matches_140, row_matches_141, row_matches_142, row_matches_143, row_matches_144]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part14

section P4140_Part15

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw145 : Json := Json.mkObj [("mask", .num ⟨.ofNat 145, 0⟩), ("region", .arr #[.str "L0", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 145, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_145 : row? raw145 = some reference145 := by decide +kernel

theorem row_matches_145 : matchesAt 144 reference145 = true := by
  simpa only [reference_index_145] using matchesAt_reference ⟨144, by decide⟩

def raw146 : Json := Json.mkObj [("mask", .num ⟨.ofNat 146, 0⟩), ("region", .arr #[.str "L1", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 146, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_146 : row? raw146 = some reference146 := by decide +kernel

theorem row_matches_146 : matchesAt 145 reference146 = true := by
  simpa only [reference_index_146] using matchesAt_reference ⟨145, by decide⟩

def raw147 : Json := Json.mkObj [("mask", .num ⟨.ofNat 147, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 147, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_147 : row? raw147 = some reference147 := by decide +kernel

theorem row_matches_147 : matchesAt 146 reference147 = true := by
  simpa only [reference_index_147] using matchesAt_reference ⟨146, by decide⟩

def raw148 : Json := Json.mkObj [("mask", .num ⟨.ofNat 148, 0⟩), ("region", .arr #[.str "L2", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 148, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_148 : row? raw148 = some reference148 := by decide +kernel

theorem row_matches_148 : matchesAt 147 reference148 = true := by
  simpa only [reference_index_148] using matchesAt_reference ⟨147, by decide⟩

def raw149 : Json := Json.mkObj [("mask", .num ⟨.ofNat 149, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 149, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_149 : row? raw149 = some reference149 := by decide +kernel

theorem row_matches_149 : matchesAt 148 reference149 = true := by
  simpa only [reference_index_149] using matchesAt_reference ⟨148, by decide⟩

def raw150 : Json := Json.mkObj [("mask", .num ⟨.ofNat 150, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 150, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_150 : row? raw150 = some reference150 := by decide +kernel

theorem row_matches_150 : matchesAt 149 reference150 = true := by
  simpa only [reference_index_150] using matchesAt_reference ⟨149, by decide⟩

def raw151 : Json := Json.mkObj [("mask", .num ⟨.ofNat 151, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 151, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_151 : row? raw151 = some reference151 := by decide +kernel

theorem row_matches_151 : matchesAt 150 reference151 = true := by
  simpa only [reference_index_151] using matchesAt_reference ⟨150, by decide⟩

def raw152 : Json := Json.mkObj [("mask", .num ⟨.ofNat 152, 0⟩), ("region", .arr #[.str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 152, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_152 : row? raw152 = some reference152 := by decide +kernel

theorem row_matches_152 : matchesAt 151 reference152 = true := by
  simpa only [reference_index_152] using matchesAt_reference ⟨151, by decide⟩

def raw153 : Json := Json.mkObj [("mask", .num ⟨.ofNat 153, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "943506125373219264/445369156903957"), ("entropy", Json.mkObj [("evidence", .str "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL"), ("floating_diagnostic", Json.mkObj [("evidence", .str "FLOATING_MODULAR_PAIR_ONLY"), ("entropy", .num ⟨(1095803073768), 12⟩), ("modular_pair", .num ⟨(1354023498), 12⟩), ("positive_eigenvalues", .arr #[.num ⟨(312287663849), 12⟩, .num ⟨(318977151605), 12⟩, .num ⟨(368735184545), 12⟩]), ("warning", .str "Rounded floating display only; exact block/log certificates are separate")]), ("entropy_interval", .arr #[.str "136975384221/125000000000", .str "1095803073769/1000000000000"]), ("derivative_interval", .arr #[.str "1354023497/1000000000000", .str "677011749/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 102, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 78, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_153 : row? raw153 = some reference153 := by decide +kernel

theorem row_matches_153 : matchesAt 152 reference153 = true := by
  simpa only [reference_index_153] using matchesAt_reference ⟨152, by decide⟩

def raw154 : Json := Json.mkObj [("mask", .num ⟨.ofNat 154, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 154, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_154 : row? raw154 = some reference154 := by decide +kernel

theorem row_matches_154 : matchesAt 153 reference154 = true := by
  simpa only [reference_index_154] using matchesAt_reference ⟨153, by decide⟩

def raw155 : Json := Json.mkObj [("mask", .num ⟨.ofNat 155, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 100, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_155 : row? raw155 = some reference155 := by decide +kernel

theorem row_matches_155 : matchesAt 154 reference155 = true := by
  simpa only [reference_index_155] using matchesAt_reference ⟨154, by decide⟩

def raw156 : Json := Json.mkObj [("mask", .num ⟨.ofNat 156, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 156, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_156 : row? raw156 = some reference156 := by decide +kernel

theorem row_matches_156 : matchesAt 155 reference156 = true := by
  simpa only [reference_index_156] using matchesAt_reference ⟨155, by decide⟩

def raw157 : Json := Json.mkObj [("mask", .num ⟨.ofNat 157, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 98, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_157 : row? raw157 = some reference157 := by decide +kernel

theorem row_matches_157 : matchesAt 156 reference157 = true := by
  simpa only [reference_index_157] using matchesAt_reference ⟨156, by decide⟩

def raw158 : Json := Json.mkObj [("mask", .num ⟨.ofNat 158, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 158, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_158 : row? raw158 = some reference158 := by decide +kernel

theorem row_matches_158 : matchesAt 157 reference158 = true := by
  simpa only [reference_index_158] using matchesAt_reference ⟨157, by decide⟩

def raw159 : Json := Json.mkObj [("mask", .num ⟨.ofNat 159, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R0", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 96, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_159 : row? raw159 = some reference159 := by decide +kernel

theorem row_matches_159 : matchesAt 158 reference159 = true := by
  simpa only [reference_index_159] using matchesAt_reference ⟨158, by decide⟩

def raw160 : Json := Json.mkObj [("mask", .num ⟨.ofNat 160, 0⟩), ("region", .arr #[.str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 160, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_160 : row? raw160 = some reference160 := by decide +kernel

theorem row_matches_160 : matchesAt 159 reference160 = true := by
  simpa only [reference_index_160] using matchesAt_reference ⟨159, by decide⟩

def rawChunk09 : List Json := [raw145, raw146, raw147, raw148, raw149, raw150, raw151, raw152, raw153, raw154, raw155, raw156, raw157, raw158, raw159, raw160]

theorem decodedChunk09 : traverse? row? rawChunk09 = some referenceChunk09 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_145 (List.Forall₂.cons row_decode_146 (List.Forall₂.cons row_decode_147 (List.Forall₂.cons row_decode_148 (List.Forall₂.cons row_decode_149 (List.Forall₂.cons row_decode_150 (List.Forall₂.cons row_decode_151 (List.Forall₂.cons row_decode_152 (List.Forall₂.cons row_decode_153 (List.Forall₂.cons row_decode_154 (List.Forall₂.cons row_decode_155 (List.Forall₂.cons row_decode_156 (List.Forall₂.cons row_decode_157 (List.Forall₂.cons row_decode_158 (List.Forall₂.cons row_decode_159 (List.Forall₂.cons row_decode_160 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk09 : matchesFrom 144 referenceChunk09 = true := by
  simp [matchesFrom, referenceChunk09, row_matches_145, row_matches_146, row_matches_147, row_matches_148, row_matches_149, row_matches_150, row_matches_151, row_matches_152, row_matches_153, row_matches_154, row_matches_155, row_matches_156, row_matches_157, row_matches_158, row_matches_159, row_matches_160]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part15

section P4140_Part16

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw161 : Json := Json.mkObj [("mask", .num ⟨.ofNat 161, 0⟩), ("region", .arr #[.str "L0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 161, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_161 : row? raw161 = some reference161 := by decide +kernel

theorem row_matches_161 : matchesAt 160 reference161 = true := by
  simpa only [reference_index_161] using matchesAt_reference ⟨160, by decide⟩

def raw162 : Json := Json.mkObj [("mask", .num ⟨.ofNat 162, 0⟩), ("region", .arr #[.str "L1", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 162, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_162 : row? raw162 = some reference162 := by decide +kernel

theorem row_matches_162 : matchesAt 161 reference162 = true := by
  simpa only [reference_index_162] using matchesAt_reference ⟨161, by decide⟩

def raw163 : Json := Json.mkObj [("mask", .num ⟨.ofNat 163, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 163, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_163 : row? raw163 = some reference163 := by decide +kernel

theorem row_matches_163 : matchesAt 162 reference163 = true := by
  simpa only [reference_index_163] using matchesAt_reference ⟨162, by decide⟩

def raw164 : Json := Json.mkObj [("mask", .num ⟨.ofNat 164, 0⟩), ("region", .arr #[.str "L2", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 164, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_164 : row? raw164 = some reference164 := by decide +kernel

theorem row_matches_164 : matchesAt 163 reference164 = true := by
  simpa only [reference_index_164] using matchesAt_reference ⟨163, by decide⟩

def raw165 : Json := Json.mkObj [("mask", .num ⟨.ofNat 165, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 165, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_165 : row? raw165 = some reference165 := by decide +kernel

theorem row_matches_165 : matchesAt 164 reference165 = true := by
  simpa only [reference_index_165] using matchesAt_reference ⟨164, by decide⟩

def raw166 : Json := Json.mkObj [("mask", .num ⟨.ofNat 166, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 166, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_166 : row? raw166 = some reference166 := by decide +kernel

theorem row_matches_166 : matchesAt 165 reference166 = true := by
  simpa only [reference_index_166] using matchesAt_reference ⟨165, by decide⟩

def raw167 : Json := Json.mkObj [("mask", .num ⟨.ofNat 167, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 167, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_167 : row? raw167 = some reference167 := by decide +kernel

theorem row_matches_167 : matchesAt 166 reference167 = true := by
  simpa only [reference_index_167] using matchesAt_reference ⟨166, by decide⟩

def raw168 : Json := Json.mkObj [("mask", .num ⟨.ofNat 168, 0⟩), ("region", .arr #[.str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 168, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_168 : row? raw168 = some reference168 := by decide +kernel

theorem row_matches_168 : matchesAt 167 reference168 = true := by
  simpa only [reference_index_168] using matchesAt_reference ⟨167, by decide⟩

def raw169 : Json := Json.mkObj [("mask", .num ⟨.ofNat 169, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 169, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_169 : row? raw169 = some reference169 := by decide +kernel

theorem row_matches_169 : matchesAt 168 reference169 = true := by
  simpa only [reference_index_169] using matchesAt_reference ⟨168, by decide⟩

def raw170 : Json := Json.mkObj [("mask", .num ⟨.ofNat 170, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "55911545258185152/26490312259411"), ("entropy", Json.mkObj [("evidence", .str "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL"), ("floating_diagnostic", Json.mkObj [("evidence", .str "FLOATING_MODULAR_PAIR_ONLY"), ("entropy", .num ⟨(1097554669647), 12⟩), ("modular_pair", .num ⟨(789694316), 12⟩), ("positive_eigenvalues", .arr #[.num ⟨(315951373139), 12⟩, .num ⟨(330750494791), 12⟩, .num ⟨(35329813207), 11⟩]), ("warning", .str "Rounded floating display only; exact block/log certificates are separate")]), ("entropy_interval", .arr #[.str "548777334823/500000000000", .str "1097554669647/1000000000000"]), ("derivative_interval", .arr #[.str "197423579/250000000000", .str "789694317/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 85, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 78, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_170 : row? raw170 = some reference170 := by decide +kernel

theorem row_matches_170 : matchesAt 169 reference170 = true := by
  simpa only [reference_index_170] using matchesAt_reference ⟨169, by decide⟩

def raw171 : Json := Json.mkObj [("mask", .num ⟨.ofNat 171, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 84, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_171 : row? raw171 = some reference171 := by decide +kernel

theorem row_matches_171 : matchesAt 170 reference171 = true := by
  simpa only [reference_index_171] using matchesAt_reference ⟨170, by decide⟩

def raw172 : Json := Json.mkObj [("mask", .num ⟨.ofNat 172, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 172, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_172 : row? raw172 = some reference172 := by decide +kernel

theorem row_matches_172 : matchesAt 171 reference172 = true := by
  simpa only [reference_index_172] using matchesAt_reference ⟨171, by decide⟩

def raw173 : Json := Json.mkObj [("mask", .num ⟨.ofNat 173, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 173, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_173 : row? raw173 = some reference173 := by decide +kernel

theorem row_matches_173 : matchesAt 172 reference173 = true := by
  simpa only [reference_index_173] using matchesAt_reference ⟨172, by decide⟩

def raw174 : Json := Json.mkObj [("mask", .num ⟨.ofNat 174, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 81, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_174 : row? raw174 = some reference174 := by decide +kernel

theorem row_matches_174 : matchesAt 173 reference174 = true := by
  simpa only [reference_index_174] using matchesAt_reference ⟨173, by decide⟩

def raw175 : Json := Json.mkObj [("mask", .num ⟨.ofNat 175, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "52132828619304/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 80, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_175 : row? raw175 = some reference175 := by decide +kernel

theorem row_matches_175 : matchesAt 174 reference175 = true := by
  simpa only [reference_index_175] using matchesAt_reference ⟨174, by decide⟩

def raw176 : Json := Json.mkObj [("mask", .num ⟨.ofNat 176, 0⟩), ("region", .arr #[.str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 176, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_176 : row? raw176 = some reference176 := by decide +kernel

theorem row_matches_176 : matchesAt 175 reference176 = true := by
  simpa only [reference_index_176] using matchesAt_reference ⟨175, by decide⟩

def rawChunk10 : List Json := [raw161, raw162, raw163, raw164, raw165, raw166, raw167, raw168, raw169, raw170, raw171, raw172, raw173, raw174, raw175, raw176]

theorem decodedChunk10 : traverse? row? rawChunk10 = some referenceChunk10 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_161 (List.Forall₂.cons row_decode_162 (List.Forall₂.cons row_decode_163 (List.Forall₂.cons row_decode_164 (List.Forall₂.cons row_decode_165 (List.Forall₂.cons row_decode_166 (List.Forall₂.cons row_decode_167 (List.Forall₂.cons row_decode_168 (List.Forall₂.cons row_decode_169 (List.Forall₂.cons row_decode_170 (List.Forall₂.cons row_decode_171 (List.Forall₂.cons row_decode_172 (List.Forall₂.cons row_decode_173 (List.Forall₂.cons row_decode_174 (List.Forall₂.cons row_decode_175 (List.Forall₂.cons row_decode_176 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk10 : matchesFrom 160 referenceChunk10 = true := by
  simp [matchesFrom, referenceChunk10, row_matches_161, row_matches_162, row_matches_163, row_matches_164, row_matches_165, row_matches_166, row_matches_167, row_matches_168, row_matches_169, row_matches_170, row_matches_171, row_matches_172, row_matches_173, row_matches_174, row_matches_175, row_matches_176]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part16

section P4140_Part17

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw177 : Json := Json.mkObj [("mask", .num ⟨.ofNat 177, 0⟩), ("region", .arr #[.str "L0", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 177, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_177 : row? raw177 = some reference177 := by decide +kernel

theorem row_matches_177 : matchesAt 176 reference177 = true := by
  simpa only [reference_index_177] using matchesAt_reference ⟨176, by decide⟩

def raw178 : Json := Json.mkObj [("mask", .num ⟨.ofNat 178, 0⟩), ("region", .arr #[.str "L1", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 178, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_178 : row? raw178 = some reference178 := by decide +kernel

theorem row_matches_178 : matchesAt 177 reference178 = true := by
  simpa only [reference_index_178] using matchesAt_reference ⟨177, by decide⟩

def raw179 : Json := Json.mkObj [("mask", .num ⟨.ofNat 179, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 76, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_179 : row? raw179 = some reference179 := by decide +kernel

theorem row_matches_179 : matchesAt 178 reference179 = true := by
  simpa only [reference_index_179] using matchesAt_reference ⟨178, by decide⟩

def raw180 : Json := Json.mkObj [("mask", .num ⟨.ofNat 180, 0⟩), ("region", .arr #[.str "L2", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 180, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_180 : row? raw180 = some reference180 := by decide +kernel

theorem row_matches_180 : matchesAt 179 reference180 = true := by
  simpa only [reference_index_180] using matchesAt_reference ⟨179, by decide⟩

def raw181 : Json := Json.mkObj [("mask", .num ⟨.ofNat 181, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 181, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_181 : row? raw181 = some reference181 := by decide +kernel

theorem row_matches_181 : matchesAt 180 reference181 = true := by
  simpa only [reference_index_181] using matchesAt_reference ⟨180, by decide⟩

def raw182 : Json := Json.mkObj [("mask", .num ⟨.ofNat 182, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 182, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_182 : row? raw182 = some reference182 := by decide +kernel

theorem row_matches_182 : matchesAt 181 reference182 = true := by
  simpa only [reference_index_182] using matchesAt_reference ⟨181, by decide⟩

def raw183 : Json := Json.mkObj [("mask", .num ⟨.ofNat 183, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 72, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_183 : row? raw183 = some reference183 := by decide +kernel

theorem row_matches_183 : matchesAt 182 reference183 = true := by
  simpa only [reference_index_183] using matchesAt_reference ⟨182, by decide⟩

def raw184 : Json := Json.mkObj [("mask", .num ⟨.ofNat 184, 0⟩), ("region", .arr #[.str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 184, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_184 : row? raw184 = some reference184 := by decide +kernel

theorem row_matches_184 : matchesAt 183 reference184 = true := by
  simpa only [reference_index_184] using matchesAt_reference ⟨183, by decide⟩

def raw185 : Json := Json.mkObj [("mask", .num ⟨.ofNat 185, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 70, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_185 : row? raw185 = some reference185 := by decide +kernel

theorem row_matches_185 : matchesAt 184 reference185 = true := by
  simpa only [reference_index_185] using matchesAt_reference ⟨184, by decide⟩

def raw186 : Json := Json.mkObj [("mask", .num ⟨.ofNat 186, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 69, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_186 : row? raw186 = some reference186 := by decide +kernel

theorem row_matches_186 : matchesAt 185 reference186 = true := by
  simpa only [reference_index_186] using matchesAt_reference ⟨185, by decide⟩

def raw187 : Json := Json.mkObj [("mask", .num ⟨.ofNat 187, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "598156344/32166277"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "543796794819/500000000000", .str "1087593589639/1000000000000"]), ("derivative_interval", .arr #[.str "3009121493/500000000000", .str "6018242987/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 68, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 726, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_187 : row? raw187 = some reference187 := by decide +kernel

theorem row_matches_187 : matchesAt 186 reference187 = true := by
  simpa only [reference_index_187] using matchesAt_reference ⟨186, by decide⟩

def raw188 : Json := Json.mkObj [("mask", .num ⟨.ofNat 188, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 188, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_188 : row? raw188 = some reference188 := by decide +kernel

theorem row_matches_188 : matchesAt 187 reference188 = true := by
  simpa only [reference_index_188] using matchesAt_reference ⟨187, by decide⟩

def raw189 : Json := Json.mkObj [("mask", .num ⟨.ofNat 189, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 66, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_189 : row? raw189 = some reference189 := by decide +kernel

theorem row_matches_189 : matchesAt 188 reference189 = true := by
  simpa only [reference_index_189] using matchesAt_reference ⟨188, by decide⟩

def raw190 : Json := Json.mkObj [("mask", .num ⟨.ofNat 190, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "52132828619304/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 65, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_190 : row? raw190 = some reference190 := by decide +kernel

theorem row_matches_190 : matchesAt 189 reference190 = true := by
  simpa only [reference_index_190] using matchesAt_reference ⟨189, by decide⟩

def raw191 : Json := Json.mkObj [("mask", .num ⟨.ofNat 191, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R0", .str "R1", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "2129262/32166277"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "543796794819/500000000000", .str "1087593589639/1000000000000"]), ("derivative_interval", .arr #[.str "3009121493/500000000000", .str "6018242987/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 64, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_191 : row? raw191 = some reference191 := by decide +kernel

theorem row_matches_191 : matchesAt 190 reference191 = true := by
  simpa only [reference_index_191] using matchesAt_reference ⟨190, by decide⟩

def raw192 : Json := Json.mkObj [("mask", .num ⟨.ofNat 192, 0⟩), ("region", .arr #[.str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 192, 0⟩), ("ambient_dimension", .num ⟨.ofNat 9, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_192 : row? raw192 = some reference192 := by decide +kernel

theorem row_matches_192 : matchesAt 191 reference192 = true := by
  simpa only [reference_index_192] using matchesAt_reference ⟨191, by decide⟩

def rawChunk11 : List Json := [raw177, raw178, raw179, raw180, raw181, raw182, raw183, raw184, raw185, raw186, raw187, raw188, raw189, raw190, raw191, raw192]

theorem decodedChunk11 : traverse? row? rawChunk11 = some referenceChunk11 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_177 (List.Forall₂.cons row_decode_178 (List.Forall₂.cons row_decode_179 (List.Forall₂.cons row_decode_180 (List.Forall₂.cons row_decode_181 (List.Forall₂.cons row_decode_182 (List.Forall₂.cons row_decode_183 (List.Forall₂.cons row_decode_184 (List.Forall₂.cons row_decode_185 (List.Forall₂.cons row_decode_186 (List.Forall₂.cons row_decode_187 (List.Forall₂.cons row_decode_188 (List.Forall₂.cons row_decode_189 (List.Forall₂.cons row_decode_190 (List.Forall₂.cons row_decode_191 (List.Forall₂.cons row_decode_192 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk11 : matchesFrom 176 referenceChunk11 = true := by
  simp [matchesFrom, referenceChunk11, row_matches_177, row_matches_178, row_matches_179, row_matches_180, row_matches_181, row_matches_182, row_matches_183, row_matches_184, row_matches_185, row_matches_186, row_matches_187, row_matches_188, row_matches_189, row_matches_190, row_matches_191, row_matches_192]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part17

section P4140_Part18

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw193 : Json := Json.mkObj [("mask", .num ⟨.ofNat 193, 0⟩), ("region", .arr #[.str "L0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 193, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_193 : row? raw193 = some reference193 := by decide +kernel

theorem row_matches_193 : matchesAt 192 reference193 = true := by
  simpa only [reference_index_193] using matchesAt_reference ⟨192, by decide⟩

def raw194 : Json := Json.mkObj [("mask", .num ⟨.ofNat 194, 0⟩), ("region", .arr #[.str "L1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 194, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_194 : row? raw194 = some reference194 := by decide +kernel

theorem row_matches_194 : matchesAt 193 reference194 = true := by
  simpa only [reference_index_194] using matchesAt_reference ⟨193, by decide⟩

def raw195 : Json := Json.mkObj [("mask", .num ⟨.ofNat 195, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 195, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_195 : row? raw195 = some reference195 := by decide +kernel

theorem row_matches_195 : matchesAt 194 reference195 = true := by
  simpa only [reference_index_195] using matchesAt_reference ⟨194, by decide⟩

def raw196 : Json := Json.mkObj [("mask", .num ⟨.ofNat 196, 0⟩), ("region", .arr #[.str "L2", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 196, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_196 : row? raw196 = some reference196 := by decide +kernel

theorem row_matches_196 : matchesAt 195 reference196 = true := by
  simpa only [reference_index_196] using matchesAt_reference ⟨195, by decide⟩

def raw197 : Json := Json.mkObj [("mask", .num ⟨.ofNat 197, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 197, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_197 : row? raw197 = some reference197 := by decide +kernel

theorem row_matches_197 : matchesAt 196 reference197 = true := by
  simpa only [reference_index_197] using matchesAt_reference ⟨196, by decide⟩

def raw198 : Json := Json.mkObj [("mask", .num ⟨.ofNat 198, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 198, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_198 : row? raw198 = some reference198 := by decide +kernel

theorem row_matches_198 : matchesAt 197 reference198 = true := by
  simpa only [reference_index_198] using matchesAt_reference ⟨197, by decide⟩

def raw199 : Json := Json.mkObj [("mask", .num ⟨.ofNat 199, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 199, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_199 : row? raw199 = some reference199 := by decide +kernel

theorem row_matches_199 : matchesAt 198 reference199 = true := by
  simpa only [reference_index_199] using matchesAt_reference ⟨198, by decide⟩

def raw200 : Json := Json.mkObj [("mask", .num ⟨.ofNat 200, 0⟩), ("region", .arr #[.str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "21972376186160808708522/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 200, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 18, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_200 : row? raw200 = some reference200 := by decide +kernel

theorem row_matches_200 : matchesAt 199 reference200 = true := by
  simpa only [reference_index_200] using matchesAt_reference ⟨199, by decide⟩

def raw201 : Json := Json.mkObj [("mask", .num ⟨.ofNat 201, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 201, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_201 : row? raw201 = some reference201 := by decide +kernel

theorem row_matches_201 : matchesAt 200 reference201 = true := by
  simpa only [reference_index_201] using matchesAt_reference ⟨200, by decide⟩

def raw202 : Json := Json.mkObj [("mask", .num ⟨.ofNat 202, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 202, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_202 : row? raw202 = some reference202 := by decide +kernel

theorem row_matches_202 : matchesAt 201 reference202 = true := by
  simpa only [reference_index_202] using matchesAt_reference ⟨201, by decide⟩

def raw203 : Json := Json.mkObj [("mask", .num ⟨.ofNat 203, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 203, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_203 : row? raw203 = some reference203 := by decide +kernel

theorem row_matches_203 : matchesAt 202 reference203 = true := by
  simpa only [reference_index_203] using matchesAt_reference ⟨202, by decide⟩

def raw204 : Json := Json.mkObj [("mask", .num ⟨.ofNat 204, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "25254644647434480/11402645434663"), ("entropy", Json.mkObj [("evidence", .str "EXACT_ORTHOGONAL_BLOCK_LOG_INTERVAL"), ("floating_diagnostic", Json.mkObj [("evidence", .str "FLOATING_MODULAR_PAIR_ONLY"), ("entropy", .num ⟨(1073020404002), 12⟩), ("modular_pair", .num ⟨(371461609), 11⟩), ("positive_eigenvalues", .arr #[.num ⟨(237530698319), 12⟩, .num ⟨(343708015595), 12⟩, .num ⟨(418761286085), 12⟩]), ("warning", .str "Rounded floating display only; exact block/log certificates are separate")]), ("entropy_interval", .arr #[.str "536510202001/500000000000", .str "1073020404003/1000000000000"]), ("derivative_interval", .arr #[.str "371461609/100000000000", .str "3714616091/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 51, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 78, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_204 : row? raw204 = some reference204 := by decide +kernel

theorem row_matches_204 : matchesAt 203 reference204 = true := by
  simpa only [reference_index_204] using matchesAt_reference ⟨203, by decide⟩

def raw205 : Json := Json.mkObj [("mask", .num ⟨.ofNat 205, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 50, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_205 : row? raw205 = some reference205 := by decide +kernel

theorem row_matches_205 : matchesAt 204 reference205 = true := by
  simpa only [reference_index_205] using matchesAt_reference ⟨204, by decide⟩

def raw206 : Json := Json.mkObj [("mask", .num ⟨.ofNat 206, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 49, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_206 : row? raw206 = some reference206 := by decide +kernel

theorem row_matches_206 : matchesAt 205 reference206 = true := by
  simpa only [reference_index_206] using matchesAt_reference ⟨205, by decide⟩

def raw207 : Json := Json.mkObj [("mask", .num ⟨.ofNat 207, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "83036932906680/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 48, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_207 : row? raw207 = some reference207 := by decide +kernel

theorem row_matches_207 : matchesAt 206 reference207 = true := by
  simpa only [reference_index_207] using matchesAt_reference ⟨206, by decide⟩

def raw208 : Json := Json.mkObj [("mask", .num ⟨.ofNat 208, 0⟩), ("region", .arr #[.str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 208, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_208 : row? raw208 = some reference208 := by decide +kernel

theorem row_matches_208 : matchesAt 207 reference208 = true := by
  simpa only [reference_index_208] using matchesAt_reference ⟨207, by decide⟩

def rawChunk12 : List Json := [raw193, raw194, raw195, raw196, raw197, raw198, raw199, raw200, raw201, raw202, raw203, raw204, raw205, raw206, raw207, raw208]

theorem decodedChunk12 : traverse? row? rawChunk12 = some referenceChunk12 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_193 (List.Forall₂.cons row_decode_194 (List.Forall₂.cons row_decode_195 (List.Forall₂.cons row_decode_196 (List.Forall₂.cons row_decode_197 (List.Forall₂.cons row_decode_198 (List.Forall₂.cons row_decode_199 (List.Forall₂.cons row_decode_200 (List.Forall₂.cons row_decode_201 (List.Forall₂.cons row_decode_202 (List.Forall₂.cons row_decode_203 (List.Forall₂.cons row_decode_204 (List.Forall₂.cons row_decode_205 (List.Forall₂.cons row_decode_206 (List.Forall₂.cons row_decode_207 (List.Forall₂.cons row_decode_208 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk12 : matchesFrom 192 referenceChunk12 = true := by
  simp [matchesFrom, referenceChunk12, row_matches_193, row_matches_194, row_matches_195, row_matches_196, row_matches_197, row_matches_198, row_matches_199, row_matches_200, row_matches_201, row_matches_202, row_matches_203, row_matches_204, row_matches_205, row_matches_206, row_matches_207, row_matches_208]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part18

section P4140_Part19

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw209 : Json := Json.mkObj [("mask", .num ⟨.ofNat 209, 0⟩), ("region", .arr #[.str "L0", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 209, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_209 : row? raw209 = some reference209 := by decide +kernel

theorem row_matches_209 : matchesAt 208 reference209 = true := by
  simpa only [reference_index_209] using matchesAt_reference ⟨208, by decide⟩

def raw210 : Json := Json.mkObj [("mask", .num ⟨.ofNat 210, 0⟩), ("region", .arr #[.str "L1", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 210, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_210 : row? raw210 = some reference210 := by decide +kernel

theorem row_matches_210 : matchesAt 209 reference210 = true := by
  simpa only [reference_index_210] using matchesAt_reference ⟨209, by decide⟩

def raw211 : Json := Json.mkObj [("mask", .num ⟨.ofNat 211, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 211, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_211 : row? raw211 = some reference211 := by decide +kernel

theorem row_matches_211 : matchesAt 210 reference211 = true := by
  simpa only [reference_index_211] using matchesAt_reference ⟨210, by decide⟩

def raw212 : Json := Json.mkObj [("mask", .num ⟨.ofNat 212, 0⟩), ("region", .arr #[.str "L2", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 212, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_212 : row? raw212 = some reference212 := by decide +kernel

theorem row_matches_212 : matchesAt 211 reference212 = true := by
  simpa only [reference_index_212] using matchesAt_reference ⟨211, by decide⟩

def raw213 : Json := Json.mkObj [("mask", .num ⟨.ofNat 213, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "35269812508987297229994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 42, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_213 : row? raw213 = some reference213 := by decide +kernel

theorem row_matches_213 : matchesAt 212 reference213 = true := by
  simpa only [reference_index_213] using matchesAt_reference ⟨212, by decide⟩

def raw214 : Json := Json.mkObj [("mask", .num ⟨.ofNat 214, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 214, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_214 : row? raw214 = some reference214 := by decide +kernel

theorem row_matches_214 : matchesAt 213 reference214 = true := by
  simpa only [reference_index_214] using matchesAt_reference ⟨213, by decide⟩

def raw215 : Json := Json.mkObj [("mask", .num ⟨.ofNat 215, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 40, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_215 : row? raw215 = some reference215 := by decide +kernel

theorem row_matches_215 : matchesAt 214 reference215 = true := by
  simpa only [reference_index_215] using matchesAt_reference ⟨214, by decide⟩

def raw216 : Json := Json.mkObj [("mask", .num ⟨.ofNat 216, 0⟩), ("region", .arr #[.str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 216, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_216 : row? raw216 = some reference216 := by decide +kernel

theorem row_matches_216 : matchesAt 215 reference216 = true := by
  simpa only [reference_index_216] using matchesAt_reference ⟨215, by decide⟩

def raw217 : Json := Json.mkObj [("mask", .num ⟨.ofNat 217, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "43918515758892870/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 38, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_217 : row? raw217 = some reference217 := by decide +kernel

theorem row_matches_217 : matchesAt 216 reference217 = true := by
  simpa only [reference_index_217] using matchesAt_reference ⟨216, by decide⟩

def raw218 : Json := Json.mkObj [("mask", .num ⟨.ofNat 218, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 218, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_218 : row? raw218 = some reference218 := by decide +kernel

theorem row_matches_218 : matchesAt 217 reference218 = true := by
  simpa only [reference_index_218] using matchesAt_reference ⟨217, by decide⟩

def raw219 : Json := Json.mkObj [("mask", .num ⟨.ofNat 219, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 36, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_219 : row? raw219 = some reference219 := by decide +kernel

theorem row_matches_219 : matchesAt 218 reference219 = true := by
  simpa only [reference_index_219] using matchesAt_reference ⟨218, by decide⟩

def raw220 : Json := Json.mkObj [("mask", .num ⟨.ofNat 220, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 35, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_220 : row? raw220 = some reference220 := by decide +kernel

theorem row_matches_220 : matchesAt 219 reference220 = true := by
  simpa only [reference_index_220] using matchesAt_reference ⟨219, by decide⟩

def raw221 : Json := Json.mkObj [("mask", .num ⟨.ofNat 221, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "442603944/13845841"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "193889901533/250000000000", .str "775559606133/1000000000000"]), ("derivative_interval", .arr #[.str "-10687763961/1000000000000", .str "-267194099/25000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 34, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 726, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_221 : row? raw221 = some reference221 := by decide +kernel

theorem row_matches_221 : matchesAt 220 reference221 = true := by
  simpa only [reference_index_221] using matchesAt_reference ⟨220, by decide⟩

def raw222 : Json := Json.mkObj [("mask", .num ⟨.ofNat 222, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "83036932906680/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 33, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_222 : row? raw222 = some reference222 := by decide +kernel

theorem row_matches_222 : matchesAt 221 reference222 = true := by
  simpa only [reference_index_222] using matchesAt_reference ⟨221, by decide⟩

def raw223 : Json := Json.mkObj [("mask", .num ⟨.ofNat 223, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R0", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "21486534/13845841"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "193889901533/250000000000", .str "775559606133/1000000000000"]), ("derivative_interval", .arr #[.str "-10687763961/1000000000000", .str "-267194099/25000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 32, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_223 : row? raw223 = some reference223 := by decide +kernel

theorem row_matches_223 : matchesAt 222 reference223 = true := by
  simpa only [reference_index_223] using matchesAt_reference ⟨222, by decide⟩

def raw224 : Json := Json.mkObj [("mask", .num ⟨.ofNat 224, 0⟩), ("region", .arr #[.str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 224, 0⟩), ("ambient_dimension", .num ⟨.ofNat 27, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 0, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_224 : row? raw224 = some reference224 := by decide +kernel

theorem row_matches_224 : matchesAt 223 reference224 = true := by
  simpa only [reference_index_224] using matchesAt_reference ⟨223, by decide⟩

def rawChunk13 : List Json := [raw209, raw210, raw211, raw212, raw213, raw214, raw215, raw216, raw217, raw218, raw219, raw220, raw221, raw222, raw223, raw224]

theorem decodedChunk13 : traverse? row? rawChunk13 = some referenceChunk13 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_209 (List.Forall₂.cons row_decode_210 (List.Forall₂.cons row_decode_211 (List.Forall₂.cons row_decode_212 (List.Forall₂.cons row_decode_213 (List.Forall₂.cons row_decode_214 (List.Forall₂.cons row_decode_215 (List.Forall₂.cons row_decode_216 (List.Forall₂.cons row_decode_217 (List.Forall₂.cons row_decode_218 (List.Forall₂.cons row_decode_219 (List.Forall₂.cons row_decode_220 (List.Forall₂.cons row_decode_221 (List.Forall₂.cons row_decode_222 (List.Forall₂.cons row_decode_223 (List.Forall₂.cons row_decode_224 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk13 : matchesFrom 208 referenceChunk13 = true := by
  simp [matchesFrom, referenceChunk13, row_matches_209, row_matches_210, row_matches_211, row_matches_212, row_matches_213, row_matches_214, row_matches_215, row_matches_216, row_matches_217, row_matches_218, row_matches_219, row_matches_220, row_matches_221, row_matches_222, row_matches_223, row_matches_224]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part19

section P4140_Part20

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw225 : Json := Json.mkObj [("mask", .num ⟨.ofNat 225, 0⟩), ("region", .arr #[.str "L0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 225, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_225 : row? raw225 = some reference225 := by decide +kernel

theorem row_matches_225 : matchesAt 224 reference225 = true := by
  simpa only [reference_index_225] using matchesAt_reference ⟨224, by decide⟩

def raw226 : Json := Json.mkObj [("mask", .num ⟨.ofNat 226, 0⟩), ("region", .arr #[.str "L1", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 226, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_226 : row? raw226 = some reference226 := by decide +kernel

theorem row_matches_226 : matchesAt 225 reference226 = true := by
  simpa only [reference_index_226] using matchesAt_reference ⟨225, by decide⟩

def raw227 : Json := Json.mkObj [("mask", .num ⟨.ofNat 227, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 227, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_227 : row? raw227 = some reference227 := by decide +kernel

theorem row_matches_227 : matchesAt 226 reference227 = true := by
  simpa only [reference_index_227] using matchesAt_reference ⟨226, by decide⟩

def raw228 : Json := Json.mkObj [("mask", .num ⟨.ofNat 228, 0⟩), ("region", .arr #[.str "L2", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 228, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_228 : row? raw228 = some reference228 := by decide +kernel

theorem row_matches_228 : matchesAt 227 reference228 = true := by
  simpa only [reference_index_228] using matchesAt_reference ⟨227, by decide⟩

def raw229 : Json := Json.mkObj [("mask", .num ⟨.ofNat 229, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 229, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_229 : row? raw229 = some reference229 := by decide +kernel

theorem row_matches_229 : matchesAt 228 reference229 = true := by
  simpa only [reference_index_229] using matchesAt_reference ⟨228, by decide⟩

def raw230 : Json := Json.mkObj [("mask", .num ⟨.ofNat 230, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "25723087096516369997994/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 25, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_230 : row? raw230 = some reference230 := by decide +kernel

theorem row_matches_230 : matchesAt 229 reference230 = true := by
  simpa only [reference_index_230] using matchesAt_reference ⟨229, by decide⟩

def raw231 : Json := Json.mkObj [("mask", .num ⟨.ofNat 231, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 24, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_231 : row? raw231 = some reference231 := by decide +kernel

theorem row_matches_231 : matchesAt 230 reference231 = true := by
  simpa only [reference_index_231] using matchesAt_reference ⟨230, by decide⟩

def raw232 : Json := Json.mkObj [("mask", .num ⟨.ofNat 232, 0⟩), ("region", .arr #[.str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool false), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "135093051416529956819808/366780651584155459651"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 232, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_232 : row? raw232 = some reference232 := by decide +kernel

theorem row_matches_232 : matchesAt 231 reference232 = true := by
  simpa only [reference_index_232] using matchesAt_reference ⟨231, by decide⟩

def raw233 : Json := Json.mkObj [("mask", .num ⟨.ofNat 233, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 233, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_233 : row? raw233 = some reference233 := by decide +kernel

theorem row_matches_233 : matchesAt 232 reference233 = true := by
  simpa only [reference_index_233] using matchesAt_reference ⟨232, by decide⟩

def raw234 : Json := Json.mkObj [("mask", .num ⟨.ofNat 234, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1899672319581930/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 21, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_234 : row? raw234 = some reference234 := by decide +kernel

theorem row_matches_234 : matchesAt 233 reference234 = true := by
  simpa only [reference_index_234] using matchesAt_reference ⟨233, by decide⟩

def raw235 : Json := Json.mkObj [("mask", .num ⟨.ofNat 235, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "52132828619304/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 20, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_235 : row? raw235 = some reference235 := by decide +kernel

theorem row_matches_235 : matchesAt 234 reference235 = true := by
  simpa only [reference_index_235] using matchesAt_reference ⟨234, by decide⟩

def raw236 : Json := Json.mkObj [("mask", .num ⟨.ofNat 236, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1363075249631922/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 19, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 234, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_236 : row? raw236 = some reference236 := by decide +kernel

theorem row_matches_236 : matchesAt 235 reference236 = true := by
  simpa only [reference_index_236] using matchesAt_reference ⟨235, by decide⟩

def raw237 : Json := Json.mkObj [("mask", .num ⟨.ofNat 237, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "83036932906680/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 18, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_237 : row? raw237 = some reference237 := by decide +kernel

theorem row_matches_237 : matchesAt 236 reference237 = true := by
  simpa only [reference_index_237] using matchesAt_reference ⟨236, by decide⟩

def raw238 : Json := Json.mkObj [("mask", .num ⟨.ofNat 238, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "19100952/823543"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "504283442323/500000000000", .str "1008566884647/1000000000000"]), ("derivative_interval", .arr #[.str "8754398669/500000000000", .str "17508797339/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 17, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 726, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_238 : row? raw238 = some reference238 := by decide +kernel

theorem row_matches_238 : matchesAt 237 reference238 = true := by
  simpa only [reference_index_238] using matchesAt_reference ⟨237, by decide⟩

def raw239 : Json := Json.mkObj [("mask", .num ⟨.ofNat 239, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "L3", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "475242/823543"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "504283442323/500000000000", .str "1008566884647/1000000000000"]), ("derivative_interval", .arr #[.str "8754398669/500000000000", .str "17508797339/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 16, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_239 : row? raw239 = some reference239 := by decide +kernel

theorem row_matches_239 : matchesAt 238 reference239 = true := by
  simpa only [reference_index_239] using matchesAt_reference ⟨238, by decide⟩

def raw240 : Json := Json.mkObj [("mask", .num ⟨.ofNat 240, 0⟩), ("region", .arr #[.str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 30, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "5161228281/500000000000", .str "11714430439/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "0"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 240, 0⟩), ("ambient_dimension", .num ⟨.ofNat 81, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 54, 0⟩)]), ("cut_derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("zero_residual_certificate", .str "exact bridge factorization and both isometries")]

theorem row_decode_240 : row? raw240 = some reference240 := by decide +kernel

theorem row_matches_240 : matchesAt 239 reference240 = true := by
  simpa only [reference_index_240] using matchesAt_reference ⟨239, by decide⟩

def rawChunk14 : List Json := [raw225, raw226, raw227, raw228, raw229, raw230, raw231, raw232, raw233, raw234, raw235, raw236, raw237, raw238, raw239, raw240]

theorem decodedChunk14 : traverse? row? rawChunk14 = some referenceChunk14 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_225 (List.Forall₂.cons row_decode_226 (List.Forall₂.cons row_decode_227 (List.Forall₂.cons row_decode_228 (List.Forall₂.cons row_decode_229 (List.Forall₂.cons row_decode_230 (List.Forall₂.cons row_decode_231 (List.Forall₂.cons row_decode_232 (List.Forall₂.cons row_decode_233 (List.Forall₂.cons row_decode_234 (List.Forall₂.cons row_decode_235 (List.Forall₂.cons row_decode_236 (List.Forall₂.cons row_decode_237 (List.Forall₂.cons row_decode_238 (List.Forall₂.cons row_decode_239 (List.Forall₂.cons row_decode_240 (List.Forall₂.nil))))))))))))))))

theorem matchedChunk14 : matchesFrom 224 referenceChunk14 = true := by
  simp [matchesFrom, referenceChunk14, row_matches_225, row_matches_226, row_matches_227, row_matches_228, row_matches_229, row_matches_230, row_matches_231, row_matches_232, row_matches_233, row_matches_234, row_matches_235, row_matches_236, row_matches_237, row_matches_238, row_matches_239, row_matches_240]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part20

section P4140_Part21

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

-- Raw ASTs transcribed from the actual original regions.json, preserving every diagnostic field.
def raw241 : Json := Json.mkObj [("mask", .num ⟨.ofNat 241, 0⟩), ("region", .arr #[.str "L0", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 241, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_241 : row? raw241 = some reference241 := by decide +kernel

theorem row_matches_241 : matchesAt 240 reference241 = true := by
  simpa only [reference_index_241] using matchesAt_reference ⟨240, by decide⟩

def raw242 : Json := Json.mkObj [("mask", .num ⟨.ofNat 242, 0⟩), ("region", .arr #[.str "L1", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 242, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_242 : row? raw242 = some reference242 := by decide +kernel

theorem row_matches_242 : matchesAt 241 reference242 = true := by
  simpa only [reference_index_242] using matchesAt_reference ⟨241, by decide⟩

def raw243 : Json := Json.mkObj [("mask", .num ⟨.ofNat 243, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "240691222290712654152/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2160613993641/1000000000000", .str "1080306996821/500000000000"]), ("derivative_interval", .arr #[.str "9732859077/1000000000000", .str "4866429539/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 12, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_243 : row? raw243 = some reference243 := by decide +kernel

theorem row_matches_243 : matchesAt 242 reference243 = true := by
  simpa only [reference_index_243] using matchesAt_reference ⟨242, by decide⟩

def raw244 : Json := Json.mkObj [("mask", .num ⟨.ofNat 244, 0⟩), ("region", .arr #[.str "L2", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 244, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_244 : row? raw244 = some reference244 := by decide +kernel

theorem row_matches_244 : matchesAt 243 reference244 = true := by
  simpa only [reference_index_244] using matchesAt_reference ⟨243, by decide⟩

def raw245 : Json := Json.mkObj [("mask", .num ⟨.ofNat 245, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "1718184147049211378760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1873114275779/1000000000000", .str "93655713789/50000000000"]), ("derivative_interval", .arr #[.str "-1979613929/200000000000", .str "-2474517411/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 10, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_245 : row? raw245 = some reference245 := by decide +kernel

theorem row_matches_245 : matchesAt 244 reference245 = true := by
  simpa only [reference_index_245] using matchesAt_reference ⟨244, by decide⟩

def raw246 : Json := Json.mkObj [("mask", .num ⟨.ofNat 246, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "657436878996886130760/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1052184979207/500000000000", .str "420873991683/200000000000"]), ("derivative_interval", .arr #[.str "3772564167/200000000000", .str "4715705209/250000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 9, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_246 : row? raw246 = some reference246 := by decide +kernel

theorem row_matches_246 : matchesAt 245 reference246 = true := by
  simpa only [reference_index_246] using matchesAt_reference ⟨245, by decide⟩

def raw247 : Json := Json.mkObj [("mask", .num ⟨.ofNat 247, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L2", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "603959452261469826/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "274584786739/250000000000", .str "1098339146957/1000000000000"]), ("derivative_interval", .arr #[.str "3741893/20000000000", .str "187094651/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 8, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_247 : row? raw247 = some reference247 := by decide +kernel

theorem row_matches_247 : matchesAt 246 reference247 = true := by
  simpa only [reference_index_247] using matchesAt_reference ⟨246, by decide⟩

def raw248 : Json := Json.mkObj [("mask", .num ⟨.ofNat 248, 0⟩), ("region", .arr #[.str "L3", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "336135368499/500000000000", .str "338361064329/500000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "8408287317766308039594/366780651584155459651"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "2871720080417/1000000000000", .str "1435860040209/500000000000"]), ("derivative_interval", .arr #[.str "3209819091/250000000000", .str "2567855273/200000000000"]), ("fixed_support_size", .num ⟨.ofNat 27, 0⟩), ("readout_mask", .num ⟨.ofNat 248, 0⟩), ("ambient_dimension", .num ⟨.ofNat 243, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 216, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_248 : row? raw248 = some reference248 := by decide +kernel

theorem row_matches_248 : matchesAt 247 reference248 = true := by
  simpa only [reference_index_248] using matchesAt_reference ⟨247, by decide⟩

def raw249 : Json := Json.mkObj [("mask", .num ⟨.ofNat 249, 0⟩), ("region", .arr #[.str "L0", .str "L3", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "2207620142897688/445369156903957"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "1863153195771/1000000000000", .str "465788298943/250000000000"]), ("derivative_interval", .arr #[.str "-2334760487/500000000000", .str "-4669520973/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 6, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_249 : row? raw249 = some reference249 := by decide +kernel

theorem row_matches_249 : matchesAt 248 reference249 = true := by
  simpa only [reference_index_249] using matchesAt_reference ⟨248, by decide⟩

def raw250 : Json := Json.mkObj [("mask", .num ⟨.ofNat 250, 0⟩), ("region", .arr #[.str "L1", .str "L3", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "52132828619304/26490312259411"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "524040118571/250000000000", .str "419232094857/200000000000"]), ("derivative_interval", .arr #[.str "5881760081/250000000000", .str "941081613/40000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 5, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_250 : row? raw250 = some reference250 := by decide +kernel

theorem row_matches_250 : matchesAt 249 reference250 = true := by
  simpa only [reference_index_250] using matchesAt_reference ⟨249, by decide⟩

def raw251 : Json := Json.mkObj [("mask", .num ⟨.ofNat 251, 0⟩), ("region", .arr #[.str "L0", .str "L1", .str "L3", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "2129262/32166277"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "543796794819/500000000000", .str "1087593589639/1000000000000"]), ("derivative_interval", .arr #[.str "3009121493/500000000000", .str "6018242987/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 4, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_251 : row? raw251 = some reference251 := by decide +kernel

theorem row_matches_251 : matchesAt 250 reference251 = true := by
  simpa only [reference_index_251] using matchesAt_reference ⟨250, by decide⟩

def raw252 : Json := Json.mkObj [("mask", .num ⟨.ofNat 252, 0⟩), ("region", .arr #[.str "L2", .str "L3", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "83036932906680/11402645434663"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "892063245389/500000000000", .str "1784126490779/1000000000000"]), ("derivative_interval", .arr #[.str "6821033377/1000000000000", .str "3410516689/500000000000"]), ("fixed_support_size", .num ⟨.ofNat 9, 0⟩), ("readout_mask", .num ⟨.ofNat 3, 0⟩), ("ambient_dimension", .num ⟨.ofNat 729, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 720, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_252 : row? raw252 = some reference252 := by decide +kernel

theorem row_matches_252 : matchesAt 251 reference252 = true := by
  simpa only [reference_index_252] using matchesAt_reference ⟨251, by decide⟩

def raw253 : Json := Json.mkObj [("mask", .num ⟨.ofNat 253, 0⟩), ("region", .arr #[.str "L0", .str "L2", .str "L3", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "21486534/13845841"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "193889901533/250000000000", .str "775559606133/1000000000000"]), ("derivative_interval", .arr #[.str "-10687763961/1000000000000", .str "-267194099/25000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 2, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_253 : row? raw253 = some reference253 := by decide +kernel

theorem row_matches_253 : matchesAt 252 reference253 = true := by
  simpa only [reference_index_253] using matchesAt_reference ⟨252, by decide⟩

def raw254 : Json := Json.mkObj [("mask", .num ⟨.ofNat 254, 0⟩), ("region", .arr #[.str "L1", .str "L2", .str "L3", .str "R0", .str "R1", .str "R2", .str "R3"]), ("cut_incidence", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩]), ("minimizing_assignments", .arr #[.num ⟨.ofNat 31, 0⟩]), ("unique_cut", .bool true), ("gap_to_different_cost_interval", .arr #[.str "1873515633553/1000000000000", .str "1874828624847/1000000000000"]), ("capacity_type", .str "actual normalized qutrit bond von Neumann entropy; natural log"), ("left_isometry_defect_squared", .str "475242/823543"), ("right_isometry_defect_squared", .str "0"), ("entropy", Json.mkObj [("evidence", .str "EXACT_DIAGONAL_SUPPORT_LOG_INTERVAL"), ("entropy_interval", .arr #[.str "504283442323/500000000000", .str "1008566884647/1000000000000"]), ("derivative_interval", .arr #[.str "8754398669/500000000000", .str "17508797339/1000000000000"]), ("fixed_support_size", .num ⟨.ofNat 3, 0⟩), ("readout_mask", .num ⟨.ofNat 1, 0⟩), ("ambient_dimension", .num ⟨.ofNat 2187, 0⟩), ("zero_eigenvalues", .num ⟨.ofNat 2184, 0⟩)]), ("cut_derivative_interval", .arr #[.str "0", .str "0"]), ("zero_residual_certificate", Json.null)]

theorem row_decode_254 : row? raw254 = some reference254 := by decide +kernel

theorem row_matches_254 : matchesAt 253 reference254 = true := by
  simpa only [reference_index_254] using matchesAt_reference ⟨253, by decide⟩

def rawChunk15 : List Json := [raw241, raw242, raw243, raw244, raw245, raw246, raw247, raw248, raw249, raw250, raw251, raw252, raw253, raw254]

theorem decodedChunk15 : traverse? row? rawChunk15 = some referenceChunk15 := by
  apply (traverse_iff _ _ _).mpr
  exact List.Forall₂.cons row_decode_241 (List.Forall₂.cons row_decode_242 (List.Forall₂.cons row_decode_243 (List.Forall₂.cons row_decode_244 (List.Forall₂.cons row_decode_245 (List.Forall₂.cons row_decode_246 (List.Forall₂.cons row_decode_247 (List.Forall₂.cons row_decode_248 (List.Forall₂.cons row_decode_249 (List.Forall₂.cons row_decode_250 (List.Forall₂.cons row_decode_251 (List.Forall₂.cons row_decode_252 (List.Forall₂.cons row_decode_253 (List.Forall₂.cons row_decode_254 (List.Forall₂.nil))))))))))))))

theorem matchedChunk15 : matchesFrom 240 referenceChunk15 = true := by
  simp [matchesFrom, referenceChunk15, row_matches_241, row_matches_242, row_matches_243, row_matches_244, row_matches_245, row_matches_246, row_matches_247, row_matches_248, row_matches_249, row_matches_250, row_matches_251, row_matches_252, row_matches_253, row_matches_254]

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part21

section P4140_Part22

namespace SixBirdsQGGR.Q5Report.Actual
open Lean

def rawRowsList : List Json := rawChunk00 ++ rawChunk01 ++ rawChunk02 ++ rawChunk03 ++ rawChunk04 ++ rawChunk05 ++ rawChunk06 ++ rawChunk07 ++ rawChunk08 ++ rawChunk09 ++ rawChunk10 ++ rawChunk11 ++ rawChunk12 ++ rawChunk13 ++ rawChunk14 ++ rawChunk15
def rawRows : Json := .arr rawRowsList.toArray

def rawSummary : Json := Json.mkObj [("status", .str "PASS"), ("evidence", .str "EXACT_PYTHON_CERTIFICATES_WITH_LABELLED_FLOATING_DIAGNOSTICS"), ("regions", .num ⟨.ofNat 254, 0⟩), ("enumerated_cuts", .num ⟨.ofNat 8128, 0⟩), ("exact_diagonal_derivative_rows", .num ⟨.ofNat 248, 0⟩), ("exact_coherent_block_derivative_rows", .num ⟨.ofNat 6, 0⟩), ("uncertified_derivative_rows", .num ⟨.ofNat 0, 0⟩), ("exact_both_isometry_regions", .num ⟨.ofNat 2, 0⟩), ("exact_failed_wedge_regions", .num ⟨.ofNat 252, 0⟩), ("tied_cut_regions", .num ⟨.ofNat 68, 0⟩), ("uniform_interval", .arr #[.str "-1/100", .str "1/100"]), ("support_positive", .bool true), ("nonflat_bridge_capacity_intervals", .arr #[.arr #[.str "1007694111219/1000000000000", .str "100944053771/100000000000"], .arr #[.str "154980668977/200000000000", .str "776216336179/1000000000000"], .arr #[.str "1086897858229/1000000000000", .str "544144916053/500000000000"]]), ("named_off_bridge_failure_masks", .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 3, 0⟩, .num ⟨.ofNat 17, 0⟩]), ("exact_off_bridge_nonzero_derivative_rows", .num ⟨.ofNat 252, 0⟩), ("controls", Json.mkObj [("flat_nonzero_probability_tangent_stationary", .bool true), ("interior_filter_slope", .str "3*log(3)/8"), ("scalar_defect_derivative", .num ⟨.ofNat 2, 0⟩), ("normalized_scalar_state_constant", .bool true)]), ("all_region_match", .bool false)]

theorem original_summary_decodes : summary? rawSummary = some referenceSummary := by decide +kernel

theorem original_rows_graph : List.Forall₂ (fun raw r => row? raw = some r) rawRowsList referenceRows := by
  exact (List.rel_append ((traverse_iff _ _ _).mp decodedChunk00) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk01) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk02) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk03) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk04) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk05) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk06) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk07) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk08) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk09) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk10) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk11) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk12) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk13) (List.rel_append ((traverse_iff _ _ _).mp decodedChunk14) ((traverse_iff _ _ _).mp decodedChunk15))))))))))))))))

theorem original_rows_parse : list? row? rawRows = some referenceRows := by
  simpa only [rawRows, list?, List.toList_toArray] using (traverse_iff _ _ _).mpr original_rows_graph

theorem original_rows_match : matchesFrom 0 referenceRows = true := by
  simp [referenceRows, matchesFrom_append, referenceChunk00_length, referenceChunk01_length, referenceChunk02_length, referenceChunk03_length, referenceChunk04_length, referenceChunk05_length, referenceChunk06_length, referenceChunk07_length, referenceChunk08_length, referenceChunk09_length, referenceChunk10_length, referenceChunk11_length, referenceChunk12_length, referenceChunk13_length, referenceChunk14_length, referenceChunk15_length, matchedChunk00, matchedChunk01, matchedChunk02, matchedChunk03, matchedChunk04, matchedChunk05, matchedChunk06, matchedChunk07, matchedChunk08, matchedChunk09, matchedChunk10, matchedChunk11, matchedChunk12, matchedChunk13, matchedChunk14, matchedChunk15]

theorem coherent_count_chunk00 : coherentCount referenceChunk00 = 0 := by decide +kernel

theorem residual_count_chunk00 : residualCount referenceChunk00 = 1 := by decide +kernel

theorem tied_count_chunk00 : tiedCount referenceChunk00 = 0 := by decide +kernel

theorem coherent_count_chunk01 : coherentCount referenceChunk01 = 0 := by decide +kernel

theorem residual_count_chunk01 : residualCount referenceChunk01 = 0 := by decide +kernel

theorem tied_count_chunk01 : tiedCount referenceChunk01 = 4 := by decide +kernel

theorem coherent_count_chunk02 : coherentCount referenceChunk02 = 0 := by decide +kernel

theorem residual_count_chunk02 : residualCount referenceChunk02 = 0 := by decide +kernel

theorem tied_count_chunk02 : tiedCount referenceChunk02 = 4 := by decide +kernel

theorem coherent_count_chunk03 : coherentCount referenceChunk03 = 1 := by decide +kernel

theorem residual_count_chunk03 : residualCount referenceChunk03 = 0 := by decide +kernel

theorem tied_count_chunk03 : tiedCount referenceChunk03 = 6 := by decide +kernel

theorem coherent_count_chunk04 : coherentCount referenceChunk04 = 0 := by decide +kernel

theorem residual_count_chunk04 : residualCount referenceChunk04 = 0 := by decide +kernel

theorem tied_count_chunk04 : tiedCount referenceChunk04 = 4 := by decide +kernel

theorem coherent_count_chunk05 : coherentCount referenceChunk05 = 1 := by decide +kernel

theorem residual_count_chunk05 : residualCount referenceChunk05 = 0 := by decide +kernel

theorem tied_count_chunk05 : tiedCount referenceChunk05 = 6 := by decide +kernel

theorem coherent_count_chunk06 : coherentCount referenceChunk06 = 1 := by decide +kernel

theorem residual_count_chunk06 : residualCount referenceChunk06 = 0 := by decide +kernel

theorem tied_count_chunk06 : tiedCount referenceChunk06 = 6 := by decide +kernel

theorem coherent_count_chunk07 : coherentCount referenceChunk07 = 0 := by decide +kernel

theorem residual_count_chunk07 : residualCount referenceChunk07 = 0 := by decide +kernel

theorem tied_count_chunk07 : tiedCount referenceChunk07 = 4 := by decide +kernel

theorem coherent_count_chunk08 : coherentCount referenceChunk08 = 0 := by decide +kernel

theorem residual_count_chunk08 : residualCount referenceChunk08 = 0 := by decide +kernel

theorem tied_count_chunk08 : tiedCount referenceChunk08 = 4 := by decide +kernel

theorem coherent_count_chunk09 : coherentCount referenceChunk09 = 1 := by decide +kernel

theorem residual_count_chunk09 : residualCount referenceChunk09 = 0 := by decide +kernel

theorem tied_count_chunk09 : tiedCount referenceChunk09 = 6 := by decide +kernel

theorem coherent_count_chunk10 : coherentCount referenceChunk10 = 1 := by decide +kernel

theorem residual_count_chunk10 : residualCount referenceChunk10 = 0 := by decide +kernel

theorem tied_count_chunk10 : tiedCount referenceChunk10 = 6 := by decide +kernel

theorem coherent_count_chunk11 : coherentCount referenceChunk11 = 0 := by decide +kernel

theorem residual_count_chunk11 : residualCount referenceChunk11 = 0 := by decide +kernel

theorem tied_count_chunk11 : tiedCount referenceChunk11 = 4 := by decide +kernel

theorem coherent_count_chunk12 : coherentCount referenceChunk12 = 1 := by decide +kernel

theorem residual_count_chunk12 : residualCount referenceChunk12 = 0 := by decide +kernel

theorem tied_count_chunk12 : tiedCount referenceChunk12 = 6 := by decide +kernel

theorem coherent_count_chunk13 : coherentCount referenceChunk13 = 0 := by decide +kernel

theorem residual_count_chunk13 : residualCount referenceChunk13 = 0 := by decide +kernel

theorem tied_count_chunk13 : tiedCount referenceChunk13 = 4 := by decide +kernel

theorem coherent_count_chunk14 : coherentCount referenceChunk14 = 0 := by decide +kernel

theorem residual_count_chunk14 : residualCount referenceChunk14 = 1 := by decide +kernel

theorem tied_count_chunk14 : tiedCount referenceChunk14 = 4 := by decide +kernel

theorem coherent_count_chunk15 : coherentCount referenceChunk15 = 0 := by decide +kernel

theorem residual_count_chunk15 : residualCount referenceChunk15 = 0 := by decide +kernel

theorem tied_count_chunk15 : tiedCount referenceChunk15 = 0 := by decide +kernel


theorem original_row_count : referenceRows.length = 254 := by
  simp only [referenceRows, List.length_append, referenceChunk00_length, referenceChunk01_length, referenceChunk02_length, referenceChunk03_length, referenceChunk04_length, referenceChunk05_length, referenceChunk06_length, referenceChunk07_length, referenceChunk08_length, referenceChunk09_length, referenceChunk10_length, referenceChunk11_length, referenceChunk12_length, referenceChunk13_length, referenceChunk14_length, referenceChunk15_length]

theorem original_coherent_count : coherentCount referenceRows = 6 := by
  simp only [referenceRows, coherentCount_append, coherent_count_chunk00, coherent_count_chunk01, coherent_count_chunk02, coherent_count_chunk03, coherent_count_chunk04, coherent_count_chunk05, coherent_count_chunk06, coherent_count_chunk07, coherent_count_chunk08, coherent_count_chunk09, coherent_count_chunk10, coherent_count_chunk11, coherent_count_chunk12, coherent_count_chunk13, coherent_count_chunk14, coherent_count_chunk15]

theorem original_residual_count : residualCount referenceRows = 2 := by
  simp only [referenceRows, residualCount_append, residual_count_chunk00, residual_count_chunk01, residual_count_chunk02, residual_count_chunk03, residual_count_chunk04, residual_count_chunk05, residual_count_chunk06, residual_count_chunk07, residual_count_chunk08, residual_count_chunk09, residual_count_chunk10, residual_count_chunk11, residual_count_chunk12, residual_count_chunk13, residual_count_chunk14, residual_count_chunk15]

theorem original_tied_count : tiedCount referenceRows = 68 := by
  simp only [referenceRows, tiedCount_append, tied_count_chunk00, tied_count_chunk01, tied_count_chunk02, tied_count_chunk03, tied_count_chunk04, tied_count_chunk05, tied_count_chunk06, tied_count_chunk07, tied_count_chunk08, tied_count_chunk09, tied_count_chunk10, tied_count_chunk11, tied_count_chunk12, tied_count_chunk13, tied_count_chunk14, tied_count_chunk15]

theorem original_census : censusGuard referenceRows = true := by
  simp only [censusGuard, original_coherent_count, original_residual_count, original_tied_count]
  decide

theorem original_summary_matches : referenceSummary = expectedSummary referenceRows := by
  apply summary_ext <;>
    simp only [referenceSummary, expectedSummary, referenceCapacities,
      original_row_count, original_coherent_count, original_residual_count, original_tied_count]

theorem original_table_accepts : table? rawRows = some referenceRows := by
  have hc : tableCheck referenceRows = true := by
    simp [tableCheck, original_row_count, original_rows_match, original_census]
  change Option.bind (list? row? rawRows) (fun rows => if tableCheck rows = true then some rows else none) = some referenceRows
  rw [original_rows_parse,Option.bind_some,if_pos hc]

theorem original_report_accepts : report? rawSummary rawRows = some ⟨referenceSummary,referenceRows⟩ := by
  change Option.bind (table? rawRows) (fun rows =>
    Option.bind (summary? rawSummary) (fun summary =>
      if summary = expectedSummary rows then some (Report.mk summary rows) else none)) = some (Report.mk referenceSummary referenceRows)
  rw [original_table_accepts,Option.bind_some,original_summary_decodes,Option.bind_some,if_pos original_summary_matches]

theorem original_indexed_runtime_reference :
    ∀ p ∈ referenceRows.zipIdx 0, ∃ i : Fin 254,
      i.val = p.2 ∧ p.1 = referenceRow i := by
  intro p hp
  have hm := (List.all_eq_true.mp original_rows_match) p hp
  obtain ⟨hn, he⟩ := matchesAt_sound hm
  exact ⟨⟨p.2, hn⟩, rfl, he⟩

theorem original_report_native : referenceRows.length = 254 ∧
    ∀ p ∈ referenceRows.zipIdx 0, ∃ i : Fin 254, i.val = p.2 ∧ RowNative i p.1 := by
  have h := report_sound original_report_accepts
  exact ⟨h.2.2.1,h.2.2.2.1⟩

theorem original_report_census : referenceSummary.regions = 254 ∧ referenceSummary.cuts = 8128 ∧
    referenceSummary.diagonal = 248 ∧ referenceSummary.coherent = 6 ∧
    referenceSummary.bothIsometry = 2 ∧ referenceSummary.failed = 252 ∧
    referenceSummary.ties = 68 ∧ referenceSummary.offBridgeNonzero = 252 ∧ referenceSummary.allMatch = false :=
  report_census original_report_accepts

theorem original_all_proper_regions (S : Finset (Fin 8)) (h0 : S ≠ ∅) (h1 : S ≠ Finset.univ) :
    ∃ row ∈ referenceRows, ∃ i : Fin 254, physicalMask i = S ∧ RowNative i row :=
  report_all_proper_masks original_report_accepts S h0 h1

end SixBirdsQGGR.Q5Report.Actual
end P4140_Part22
