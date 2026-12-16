import SixBirdsQGGR.Substrate.RationalGeometryClassifier
import Init.Data.Array.OfFn

/-!
P3363 computable exact producer Source, not execution evidence.
Only the representation of the rational input table changes. The canonical
classifier, predicate, candidate order, raw input decoder and real-return
parents remain unchanged. No native_decide, target oracle, axiom, floating
arithmetic, collector, runtime command or resource override is introduced.
-/
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.CachedGeometryClassifier
open SixBirdsQGGR.Substrate RationalGeometryClassifier

abbrev Cache := Array (Array ℚ)

/-- Total lookup: an absent outer row is empty, and an absent scalar is zero. -/
def entry (A : Cache) (i j : ℕ) : ℚ := (A.getD i #[]).getD j 0

def readAs (r c : ℕ) (A : Cache) : Fin r → Fin c → ℚ :=
  fun i j => entry A i.val j.val

abbrev readMatrix (n : ℕ) (A : Cache) : Matrix (Fin n) (Fin n) ℚ := readAs n n A
abbrev readTable (A : Cache) : Table := readAs 32 4 A

/-- Array.ofFn evaluates each scalar and stores it in the resulting array. -/
def materialize (r c : ℕ) (f : Fin r → Fin c → ℚ) : Cache :=
  Array.ofFn (fun i => Array.ofFn (fun j => f i j))

def HasShape (r c : ℕ) (A : Cache) : Prop :=
  A.size = r ∧ ∀ i : Fin r, (A.getD i.val #[]).size = c

theorem getD_ofFn_fin {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (fallback : α) :
    (Array.ofFn f).getD i.val fallback = f i := by
  rcases i with ⟨i,hi⟩
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi]

theorem getD_out {α : Type*} (xs : Array α) (i : ℕ) (fallback : α) (hi : xs.size ≤ i) :
    xs.getD i fallback = fallback := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hi] <;> rfl

theorem entry_row_out (A : Cache) (i j : ℕ) (hi : A.size ≤ i) : entry A i j = 0 := by
  unfold entry
  rw [getD_out A i #[] hi] <;> exact getD_out #[] j 0 (by simp)

theorem entry_col_out (A : Cache) (i j : ℕ) (hj : (A.getD i #[]).size ≤ j) :
    entry A i j = 0 := getD_out (A.getD i #[]) j 0 hj

theorem materialize_shape (r c : ℕ) (f : Fin r → Fin c → ℚ) :
    HasShape r c (materialize r c f) := by
  constructor
  · simp [HasShape, materialize]
  · intro i
    rw [materialize, getD_ofFn_fin]
    exact Array.size_ofFn

theorem entry_materialize (r c : ℕ) (f : Fin r → Fin c → ℚ) (i : Fin r) (j : Fin c) :
    entry (materialize r c f) i.val j.val = f i j := by
  unfold entry materialize
  rw [getD_ofFn_fin, getD_ofFn_fin]

theorem read_materialize (r c : ℕ) (f : Fin r → Fin c → ℚ) :
    readAs r c (materialize r c f) = f := by
  funext i j
  exact entry_materialize r c f i j

theorem materialize_zero_rows (c : ℕ) (f : Fin 0 → Fin c → ℚ) :
    materialize 0 c f = #[] := by simp [materialize]

/-- Every multiplication output is an actual freshly materialized n-by-n array.
The inputs may even be ragged: their semantic entries use the total zero lookup. -/
def arrayIdentity (n : ℕ) : Cache :=
  materialize n n (fun i j => if i = j then 1 else 0)

def arrayMul (n : ℕ) (A B : Cache) : Cache :=
  materialize n n (fun i j => ∑ k : Fin n, entry A i.val k.val * entry B k.val j.val)

theorem arrayIdentity_shape (n : ℕ) : HasShape n n (arrayIdentity n) :=
  materialize_shape n n _

theorem arrayMul_shape (n : ℕ) (A B : Cache) : HasShape n n (arrayMul n A B) :=
  materialize_shape n n _

theorem read_arrayIdentity (n : ℕ) : readMatrix n (arrayIdentity n) = 1 := by
  ext i j
  change entry (arrayIdentity n) i.val j.val = _
  rw [arrayIdentity, entry_materialize] <;> rfl

theorem read_arrayMul (n : ℕ) (A B : Cache) :
    readMatrix n (arrayMul n A B) = readMatrix n A * readMatrix n B := by
  ext i j
  change entry (arrayMul n A B) i.val j.val = _
  rw [arrayMul, entry_materialize] <;> rfl

/-- Exponent zero is the materialized identity; exponent one snapshots the input.
Each later step computes the PREVIOUS ARRAY once, then materializes its product
with the fixed base. No matrix-valued function power occurs in executable code. -/
def arrayPower (n : ℕ) (A : Cache) (m : ℕ) : Cache :=
  Nat.rec (arrayIdentity n) (fun k previous =>
    match k with
    | 0 => materialize n n (readMatrix n A)
    | _ + 1 => arrayMul n previous A) m

theorem arrayPower_shape (n : ℕ) (A : Cache) (m : ℕ) :
    HasShape n n (arrayPower n A m) := by
  cases m with
  | zero => exact arrayIdentity_shape n
  | succ m =>
    cases m with
    | zero => exact materialize_shape n n _
    | succ m => exact arrayMul_shape n _ A

/-- All dimensions, all arrays and all Nat powers, including n=0 and m=0. -/
theorem read_arrayPower (n : ℕ) (A : Cache) (m : ℕ) :
    readMatrix n (arrayPower n A m) = readMatrix n A ^ m := by
  induction m with
  | zero => simpa only [arrayPower, pow_zero] using read_arrayIdentity n
  | succ m ih =>
    cases m with
    | zero =>
      change readMatrix n (materialize n n (readMatrix n A)) = readMatrix n A ^ 1
      simpa only [readMatrix, pow_one] using read_materialize n n (readMatrix n A)
    | succ m =>
      change readMatrix n (arrayMul n (arrayPower n A (m + 1)) A) = _
      rw [read_arrayMul, ih] <;> exact (pow_succ (readMatrix n A) (m + 1)).symm

/-- The canonical decoder is unchanged. Each decoded input row is held while
its 32 exact rational coefficients are stored, then the full raw matrix is held. -/
def rawCache (a : Fin 2122) : Cache :=
  Array.ofFn (fun i : Fin 32 =>
    let row := InputCode.caseCode a i
    Array.ofFn (fun j : Fin 32 => coefficientQ row j))

theorem rawCache_eq_materialize (a : Fin 2122) :
    rawCache a = materialize 32 32 (rawQ a) := rfl

theorem rawCache_shape (a : Fin 2122) : HasShape 32 32 (rawCache a) := by
  rw [rawCache_eq_materialize]
  exact materialize_shape 32 32 _

theorem read_rawCache (a : Fin 2122) : readMatrix 32 (rawCache a) = rawQ a := by
  rw [rawCache_eq_materialize]
  exact read_materialize 32 32 _

/-- Zero time needs no decoding of a. For each positive query, one raw array is
constructed and passed as a value through the entire cached power recursion. -/
def cachedRawPower (a : Fin 2122) (m : ℕ) : Cache :=
  match m with
  | 0 => arrayIdentity 32
  | m + 1 =>
      let base := rawCache a
      arrayPower 32 base (m + 1)

theorem cachedRawPower_shape (a : Fin 2122) (m : ℕ) :
    HasShape 32 32 (cachedRawPower a m) := by
  cases m with
  | zero => exact arrayIdentity_shape 32
  | succ m => exact arrayPower_shape 32 (rawCache a) (m + 1)

theorem read_cachedRawPower (a : Fin 2122) (m : ℕ) :
    readMatrix 32 (cachedRawPower a m) = rawQ a ^ m := by
  cases m with
  | zero => simpa only [cachedRawPower, pow_zero] using read_arrayIdentity 32
  | succ m =>
      change readMatrix 32 (arrayPower 32 (rawCache a) (m + 1)) = _
      rw [read_arrayPower, read_rawCache]

/-- Group the RAW power, without row normalization, and store every 32-by-4 entry. -/
def groupArray (A : Cache) : Cache :=
  materialize 32 4 (fun i b =>
    ∑ j : Fin 32, if InputFamily.primaryLens j = b then entry A i.val j.val else 0)

theorem groupArray_shape (A : Cache) : HasShape 32 4 (groupArray A) :=
  materialize_shape 32 4 _

theorem read_groupArray (A : Cache) :
    readTable (groupArray A) = groupedQ (readMatrix 32 A) := by
  funext i b
  change entry (groupArray A) i.val b.val = _
  rw [groupArray, entry_materialize]
  rfl

def cachedGrouped (a : Fin 2122) (m : ℕ) : Cache :=
  let power := cachedRawPower a m
  groupArray power

theorem cachedGrouped_shape (a : Fin 2122) (m : ℕ) :
    HasShape 32 4 (cachedGrouped a m) := groupArray_shape _

theorem read_cachedGrouped (a : Fin 2122) (m : ℕ) :
    readTable (cachedGrouped a m) = groupedQ (rawQ a ^ m) := by
  change readTable (groupArray (cachedRawPower a m)) = _
  rw [read_groupArray, read_cachedRawPower]

/-- Primitive data only: no validity, factor, split or target field is an input. -/
structure Prepared where
  tableCache : Cache
  result : Option Certificate

/-- One prepared object permits both classification and subsequent ValidData
validation to retain the SAME grouped array. Do not rebuild a functional B at
the validation call site; use readTable prepared.tableCache. -/
def prepare (a : Fin 2122) (m : ℕ) : Prepared :=
  let table := cachedGrouped a m
  { tableCache := table, result := classify (readTable table) }

def cachedClassifyInput (a : Fin 2122) (m : ℕ) : Option Certificate := (prepare a m).result

theorem prepare_table_shape (a : Fin 2122) (m : ℕ) :
    HasShape 32 4 (prepare a m).tableCache := cachedGrouped_shape a m

theorem prepare_table_return (a : Fin 2122) (m : ℕ) :
    readTable (prepare a m).tableCache = groupedQ (rawQ a ^ m) := read_cachedGrouped a m

/-- Exactly the same deterministic Option Certificate, not only the same tag,
at every actual input and every Nat power. All finite search order is unchanged. -/
theorem cachedClassifyInput_eq (a : Fin 2122) (m : ℕ) :
    cachedClassifyInput a m = classifyInput a m := by
  change classify (readTable (cachedGrouped a m)) = classify (groupedQ (rawQ a ^ m))
  rw [read_cachedGrouped]

/-- The future executable validity decision can run on the stored cache. -/
theorem prepare_valid (a : Fin 2122) (m : ℕ) (d : Certificate)
    (h : (prepare a m).result = some d) : ValidData (readTable (prepare a m).tableCache) d := by
  change classify (readTable (prepare a m).tableCache) = some d at h
  exact classify_valid _ d h

theorem prepare_valid_canonical (a : Fin 2122) (m : ℕ) (d : Certificate)
    (h : (prepare a m).result = some d) : ValidData (groupedQ (rawQ a ^ m)) d := by
  have hv := prepare_valid a m d h
  rw [prepare_table_return] at hv
  exact hv

theorem cachedClassifyInput_total (a : Fin 2122) (m : ℕ) :
    (cachedClassifyInput a m).isSome := by
  rw [cachedClassifyInput_eq]
  exact classifyInput_total a m

/-- Same exact raw powers BEFORE normalization, returned to the genuine real
matrix by the existing all-Nat cast theorem, not a new rational surrogate. -/
theorem cachedRawPower_real_return (a : Fin 2122) (m : ℕ) (i j : Fin 32) :
    (readMatrix 32 (cachedRawPower a m) i j : ℝ) = (InputCode.retainedK a ^ m) i j := by
  rw [read_cachedRawPower]
  exact rawQ_power_cast a m i j

theorem cachedGrouped_real_return (a : Fin 2122) (m : ℕ) (i : Fin 32) (b : Fin 4) :
    (readTable (prepare a m).tableCache i b : ℝ) =
      CanonicalGeometrySupport.grouped (InputCode.retainedK a ^ m) i b := by
  rw [prepare_table_return]
  exact groupedQ_power_cast a m i b

theorem cachedGrouped_mass_positive (a : Fin 2122) (m : ℕ) (i : Fin 32) :
    0 < mass (readTable (prepare a m).tableCache) i := by
  rw [prepare_table_return]
  exact actual_mass_positive a m i

end SixBirdsQGGR.Substrate.CachedGeometryClassifier


/-! P3394 unexecuted Source. Pure mirror of the held-value staging below.
No IO is part of this builder; exact whole Prepared equality includes both the
stored table and the full Option Certificate, not only a tag or validity. -/
namespace SixBirdsQGGR.Substrate.StagedGeometryQuery
open SixBirdsQGGR.Substrate RationalGeometryClassifier CachedGeometryClassifier

def stagedPrepare (a : Fin 2122) (m : ℕ) : Prepared :=
  let power := match m with
    | 0 => arrayIdentity 32
    | m + 1 =>
        let base := rawCache a
        arrayPower 32 base (m + 1)
  let table := groupArray power
  let B := readTable table
  let result := classify B
  { tableCache := table, result := result }

theorem stagedPrepare_eq (a : Fin 2122) (m : ℕ) :
    stagedPrepare a m = CachedGeometryClassifier.prepare a m := by
  cases m <;> rfl

end SixBirdsQGGR.Substrate.StagedGeometryQuery


/-! P3368 UNEXECUTED Source. The same ten finite-producer observations use
one stored cache per actual query. The future cache import is Source only;
Root owns actual typing, strict-module preparation and execution.
The JSON records remain EXECUTABLE_DATA_ONLY, with no theorem or census credit.
No real decision, native_decide or resource setting is introduced.
-/
open Lean
namespace SixBirdsQGGR.Substrate.CachedGeometryExecutableChecks
open SixBirdsQGGR.Substrate RationalGeometryClassifier

def resetTable : Table := fun _ b => if b=0 then 1 else 0

def compatibleTable : Table := fun i b =>
  if b=InputFamily.primaryLens i then 1 else 0

def pointTable : Table := fun i b =>
  if b=(if i=4 then (1 : Fin 4) else 0) then 1 else 0

def halfTable : Table := fun i b =>
  (if i=4 then (2 : ℚ) else 1)*
    (if b=(if InputFamily.primaryLens i=0 then (0 : Fin 4) else 1) then 1 else 0)

def tagName : Certificate → String
  | .reset => "reset"
  | .compatible => "compatible"
  | .point _ _ _ => "point"
  | .half _ _ _ _ => "half"

def certificateJson (d : Certificate) : Json :=
  let coordinates : List (String × Json) := match d with
    | .reset => []
    | .compatible => []
    | .point i j b => [("i",toJson i.val),("j",toJson j.val),("b",toJson b.val)]
    | .half i j k b =>
        [("i",toJson i.val),("j",toJson j.val),("k",toJson k.val),("b",toJson b.val)]
  Json.mkObj (("tag",toJson (tagName d)) :: coordinates)

/-! P3394 diagnostic-only Source. Root supplies the progress callback and owns
its output path. This definition runs no command merely by being elaborated.
The staged builder holds the same base, raw power, grouped table and full
classifier result as StagedGeometryQuery.stagedPrepare. -/
def runChecks (progress : String → Lean.Elab.Command.CommandElabM Unit) :
    Lean.Elab.Command.CommandElabM Unit := do
  progress "runtime_command_entered"
  let prepareWithProgress : Fin 2122 → ℕ →
      Lean.Elab.Command.CommandElabM CachedGeometryClassifier.Prepared := fun a m => do
    let mark := fun (phase : String) => progress s!"actual:a={a.val}:m={m}:{phase}"
    let power ← match m with
      | 0 => do
          mark "identity_before"
          let power := CachedGeometryClassifier.arrayIdentity 32
          mark "identity_after"
          pure power
      | m + 1 => do
          mark "raw_cache_before"
          let base := CachedGeometryClassifier.rawCache a
          mark "raw_cache_after"
          mark "power_before"
          let power := CachedGeometryClassifier.arrayPower 32 base (m + 1)
          mark "power_after"
          pure power
    mark "group_before"
    let table := CachedGeometryClassifier.groupArray power
    mark "group_after"
    let B := CachedGeometryClassifier.readTable table
    mark "classify_before"
    let result := classify B
    mark "classify_after"
    pure { tableCache := table, result := result }
  let emit := fun (marker : String) (record : Json) =>
    Lean.Elab.Command.liftIO do
      IO.println (marker ++ record.compress)
      let stdout ← IO.getStdout
      stdout.flush
  let check : Json → Table → Option Certificate → Option String →
      Lean.Elab.Command.CommandElabM Unit := fun label B result expected => do
    let expectedJson := match expected with
      | none => Json.null
      | some tag => toJson tag
    let some d := result |
      emit "P3325_EXECUTABLE_CHECK:" (Json.mkObj [
        ("schema",toJson "P3325_GEOMETRY_EXECUTABLE_DATA_V1"),
        ("evidence_grade",toJson "EXECUTABLE_DATA_ONLY"),("input",label),
        ("status",toJson "FAIL"),("reason",toJson "classifier_returned_none"),
        ("computed_tag",Json.null),("valid_data",toJson false),
        ("expected_tag",expectedJson)])
      throwError "P3325 finite classifier returned none for {label.compress}"
    progress ("valid_data_before:" ++ label.compress)
    let valid : Bool := decide (ValidData B d)
    progress ("valid_data_after:" ++ label.compress)
    let tagMatches : Bool := match expected with
      | none => true
      | some tag => tagName d == tag
    emit "P3325_EXECUTABLE_CHECK:" (Json.mkObj [
      ("schema",toJson "P3325_GEOMETRY_EXECUTABLE_DATA_V1"),
      ("evidence_grade",toJson "EXECUTABLE_DATA_ONLY"),("input",label),
      ("status",toJson (if valid && tagMatches then "PASS" else "FAIL")),
      ("computed_tag",certificateJson d),("valid_data",toJson valid),
      ("expected_tag",expectedJson),("expected_tag_matches",toJson tagMatches)])
    unless valid do
      throwError "P3325 computed certificate failed finite ValidData for {label.compress}"
    unless tagMatches do
      throwError "P3325 synthetic branch mismatch for {label.compress}"
  let mut checks := 0
  for (a,m) in ([(0,0),(0,1),(0,2),(557,0),(557,1),(557,2)] :
      List (Fin 2122 × ℕ)) do
    progress s!"actual_query_before:a={a.val}:m={m}"
    let prepared ← prepareWithProgress a m
    let B : Table := CachedGeometryClassifier.readTable prepared.tableCache
    let label := Json.mkObj [("kind",toJson "actual_input"),
      ("a",toJson a.val),("m",toJson m)]
    check label B prepared.result none
    progress s!"actual_query_after:a={a.val}:m={m}"
    checks := checks+1
  for (name,B,expected) in ([
      ("reset_delta0",resetTable,"reset"),
      ("compatible_primary_label",compatibleTable,"compatible"),
      ("point_row4_delta1",pointTable,"point"),
      ("half_mass_row4_double",halfTable,"half")] : List (String × Table × String)) do
    progress ("synthetic_control_before:" ++ name)
    let label := Json.mkObj [("kind",toJson "synthetic_table"),("table",toJson name)]
    check label B (classify B) (some expected)
    progress ("synthetic_control_after:" ++ name)
    checks := checks+1
  unless checks=10 do throwError "P3325 expected exactly ten executable observations"
  emit "P3325_EXECUTABLE_SUMMARY:" (Json.mkObj [
    ("schema",toJson "P3325_GEOMETRY_EXECUTABLE_SUMMARY_V1"),
    ("evidence_grade",toJson "EXECUTABLE_DATA_ONLY"),("status",toJson "PASS"),
    ("checks",toJson checks),("actual_inputs",toJson (6 : ℕ)),
    ("synthetic_controls",toJson (4 : ℕ)),
    ("coverage",toJson "Only the six fixed actual queries and four synthetic finite tables")])
  Lean.Elab.Command.liftIO do
    let stdout ← IO.getStdout
    stdout.flush

end SixBirdsQGGR.Substrate.CachedGeometryExecutableChecks
