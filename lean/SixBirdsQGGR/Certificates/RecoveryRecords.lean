import SixBirdsQGGR.Certificates.OriginalMatrixReturns

/-! Candidate for the original I.CERT recovery-record obligation.
The input is Lean.Json, not JSON bytes or a Python runtime. The scalar parser is
the accepted broad Fraction grammar; its four-coordinate carrier is unchanged.
No theorem/check result is a field of any decoded data structure.

The source check_recovery_certificate checks forward all-state intertwining.
It does NOT check the stronger same-physical-operator adjoint equation used by
recovery_extraction_certificates.py. This module retains that exact distinction.
-/
namespace SixBirdsQGGR.Certificate.Recovery
open Lean
open scoped BigOperators Matrix

inductive Side where
  | a | b
  deriving DecidableEq, Repr

def Side.text : Side → String | .a => "a" | .b => "b"
def Side.dimension (da db : ℕ) : Side → ℕ | .a => da | .b => db

structure Key where
  side : Side
  sector : ℕ
  row : ℕ
  column : ℕ
  deriving DecidableEq, Repr

structure Record where
  key : Key
  logical : SparseData
  physical : SparseData
  deriving DecidableEq, Repr

structure Data where
  version : ℕ
  dimensions : ℕ × ℕ
  sectors : List (ℕ × ℕ)
  encoding : SparseData
  records : List Record
  deriving DecidableEq, Repr

def Data.logicalDimension (d : Data) : ℕ := (d.sectors.map fun s => s.1*s.2).sum
abbrev Data.physicalDimension (d : Data) : ℕ := d.dimensions.1*d.dimensions.2

def field (raw : Json) (key : String) : Option Json :=
  match raw with | .obj fs => field? fs key | _ => none

/-- Actual object lookup, with no requirement that the object have no extra keys.
This follows the source's top-level/record lookup behavior. Matrix envelopes
continue to require exactly shape/entries, through the P36 decoder. -/
def HasField (raw : Json) (key : String) (v : Json) : Prop :=
  match raw with | .obj fs => field? fs key=some v | _ => False

theorem field_iff (raw : Json) (key : String) (v : Json) :
    field raw key=some v ↔ HasField raw key v := by
  cases raw <;> simp [field,HasField]

def get? {α : Type} (raw : Json) (key : String) (f : Json → Option α) : Option α :=
  (field raw key).bind f

theorem bind_some_iff {α β : Type} (o : Option α) (f : α → Option β) (y : β) :
    o.bind f=some y ↔ ∃ x,o=some x ∧ f x=some y := by
  cases o <;> simp

theorem get_sound {α : Type} {raw : Json} {key : String}
    {f : Json → Option α} {x : α} (h : get? raw key f=some x) :
    ∃ v,HasField raw key v ∧ f v=some x := by
  obtain ⟨v,hv,hf⟩ := (bind_some_iff _ _ _).mp h
  exact ⟨v,(field_iff _ _ _).mp hv,hf⟩

def side? : Json → Option Side
  | .str "a" => some .a
  | .str "b" => some .b
  | _ => none

theorem side_sound {raw : Json} {s : Side} (h : side? raw=some s) :
    raw=.str s.text := by
  unfold side? at h
  split at h <;> first | cases h; rfl | contradiction

def array? {α : Type} (f : Json → Option α) : Json → Option (List α)
  | .arr xs => decodeList f xs.toList
  | _ => none

theorem array_sound {α : Type} {f : Json → Option α} {raw : Json} {ys : List α}
    (h : array? f raw=some ys) :
    ∃ xs,raw=.arr xs ∧ List.Forall₂ (fun x y => f x=some y) xs.toList ys := by
  cases raw with
  | arr xs => exact ⟨xs,rfl,(decodeList_iff _ _ _).mp h⟩
  | _ => simp [array?] at h

def key? (raw : Json) : Option Key := do
  let s ← get? raw "side" side?
  let g ← get? raw "sector" natural?
  let i ← get? raw "row" natural?
  let j ← get? raw "column" natural?
  some ⟨s,g,i,j⟩

def KeyDenotes (raw : Json) (k : Key) : Prop :=
  HasField raw "side" (.str k.side.text) ∧
  HasField raw "sector" (.num ⟨.ofNat k.sector,0⟩) ∧
  HasField raw "row" (.num ⟨.ofNat k.row,0⟩) ∧
  HasField raw "column" (.num ⟨.ofNat k.column,0⟩)

theorem key_sound {raw : Json} {k : Key} (h : key? raw=some k) : KeyDenotes raw k := by
  simp only [key?,bind,pure,bind_some_iff,Option.some.injEq] at h
  obtain ⟨s,hs,g,hg,i,hi,j,hj,he⟩ := h
  cases he
  obtain ⟨sv,hsv,hsv'⟩ := get_sound hs
  obtain ⟨gv,hgv,hgv'⟩ := get_sound hg
  obtain ⟨iv,hiv,hiv'⟩ := get_sound hi
  obtain ⟨jv,hjv,hjv'⟩ := get_sound hj
  exact ⟨side_sound hsv' ▸ hsv,(natural_iff _ _).mp hgv' ▸ hgv,
    (natural_iff _ _).mp hiv' ▸ hiv,(natural_iff _ _).mp hjv' ▸ hjv⟩

def record? (raw : Json) : Option Record := do
  let k ← key? raw
  let l ← get? raw "logical" matrix?
  let u ← get? raw "physical" matrix?
  some ⟨k,l,u⟩

def RecordDenotes (raw : Json) (r : Record) : Prop :=
  KeyDenotes raw r.key ∧
  (∃ l,HasField raw "logical" l ∧ MatrixDenotes l r.logical) ∧
  (∃ u,HasField raw "physical" u ∧ MatrixDenotes u r.physical)

theorem record_sound {raw : Json} {r : Record} (h : record? raw=some r) :
    RecordDenotes raw r := by
  simp only [record?,bind,pure,bind_some_iff,Option.some.injEq] at h
  obtain ⟨k,hk,l,hl,u,hu,he⟩ := h
  cases he
  obtain ⟨jl,hjl,hml⟩ := get_sound hl
  obtain ⟨ju,hju,hmu⟩ := get_sound hu
  exact ⟨key_sound hk,⟨jl,hjl,matrix_sound hml⟩,⟨ju,hju,matrix_sound hmu⟩⟩

def decode? (raw : Json) : Option Data := do
  let version ← get? raw "schema_version" natural?
  let dimensions ← get? raw "physical_dimensions" shape?
  let sectors ← get? raw "sector_dimensions" (array? shape?)
  let encoding ← get? raw "encoding" matrix?
  let records ← get? raw "recoveries" (array? record?)
  some ⟨version,dimensions,sectors,encoding,records⟩

/-- Independent format/denotation only: no isometry, coverage or recovery premise. -/
def Denotes (raw : Json) (d : Data) : Prop :=
  HasField raw "schema_version" (.num ⟨.ofNat d.version,0⟩) ∧
  (∃ v,HasField raw "physical_dimensions" v ∧ ShapeDenotes v d.dimensions) ∧
  (∃ xs,HasField raw "sector_dimensions" (.arr xs) ∧
    List.Forall₂ ShapeDenotes xs.toList d.sectors) ∧
  (∃ v,HasField raw "encoding" v ∧ MatrixDenotes v d.encoding) ∧
  (∃ xs,HasField raw "recoveries" (.arr xs) ∧
    List.Forall₂ RecordDenotes xs.toList d.records)

theorem decode_sound {raw : Json} {d : Data} (h : decode? raw=some d) : Denotes raw d := by
  simp only [decode?,bind,pure,bind_some_iff,Option.some.injEq] at h
  obtain ⟨version,hv,dims,hd,sectors,hs,encoding,he,records,hr,hout⟩ := h
  cases hout
  obtain ⟨jv,hjv,hmv⟩ := get_sound hv
  obtain ⟨jd,hjd,hmd⟩ := get_sound hd
  obtain ⟨js,hjs,hms⟩ := get_sound hs
  obtain ⟨je,hje,hme⟩ := get_sound he
  obtain ⟨jr,hjr,hmr⟩ := get_sound hr
  obtain ⟨ss,hss,hsectors⟩ := array_sound hms
  obtain ⟨rs,hrs,hrecords⟩ := array_sound hmr
  exact ⟨(natural_iff _ _).mp hmv ▸ hjv,⟨jd,hjd,shape_sound hmd⟩,
    ⟨ss,hss ▸ hjs,hsectors.imp (fun _ _ hh => shape_sound hh)⟩,
    ⟨je,hje,matrix_sound hme⟩,
    ⟨rs,hrs ▸ hjr,hrecords.imp (fun _ _ hh => record_sound hh)⟩⟩

/-- The ordered enumeration of both sides' sector matrix-unit bases.
List membership is the source set comprehension; the final check separately
requires uniqueness and permutation, so record order is immaterial. -/
def expectedKeys (sectors : List (ℕ × ℕ)) : List Key :=
  [Side.a,Side.b].flatMap fun s => (List.range sectors.length).flatMap fun g =>
    let sector := sectors[g]!
    let n := s.dimension sector.1 sector.2
    (List.range n).flatMap fun i => (List.range n).map fun j => ⟨s,g,i,j⟩

theorem key_mem_expected {sectors : List (ℕ × ℕ)} (k : Key)
    (hg : k.sector<sectors.length)
    (hi : k.row<k.side.dimension (sectors[k.sector]!).1 (sectors[k.sector]!).2)
    (hj : k.column<k.side.dimension (sectors[k.sector]!).1 (sectors[k.sector]!).2) :
    k∈expectedKeys sectors := by
  apply List.mem_flatMap.mpr
  refine ⟨k.side,?_,?_⟩
  · cases k.side <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨k.sector,List.mem_range.mpr hg,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨k.row,List.mem_range.mpr hi,?_⟩
  exact List.mem_map.mpr ⟨k.column,List.mem_range.mpr hj,by cases k; rfl⟩

def sectorOffset (sectors : List (ℕ × ℕ)) (g : ℕ) : ℕ :=
  ((sectors.take g).map fun s => s.1*s.2).sum

def spectatorCount (sectors : List (ℕ × ℕ)) (k : Key) : ℕ :=
  match k.side with | .a => (sectors[k.sector]!).2 | .b => (sectors[k.sector]!).1

def unitPositions (sectors : List (ℕ × ℕ)) (k : Key) (t : ℕ) : ℕ × ℕ :=
  let offset := sectorOffset sectors k.sector
  let b := (sectors[k.sector]!).2
  match k.side with
  | .a => (offset+k.row*b+t,offset+k.column*b+t)
  | .b => (offset+t*b+k.row,offset+t*b+k.column)

/-- Independent complex direct-sum wedge matrix unit in the source flat order.
Side a is E(row,column) tensor I_b; side b is I_a tensor E(row,column).
The sum retains the spectator multiplicity and the actual sector offset. -/
noncomputable def logicalUnit (sectors : List (ℕ × ℕ)) (k : Key) (n : ℕ) :
    CMatrix (Fin n) (Fin n) := fun i j =>
  ((List.range (spectatorCount sectors k)).map fun t =>
    if i.val=(unitPositions sectors k t).1 ∧ j.val=(unitPositions sectors k t).2
    then (1:ℂ) else 0).sum

def intended (sectors : List (ℕ × ℕ)) (k : Key) (n : ℕ) : ExactMatrix n n := fun i j =>
  scalarSum ((List.range (spectatorCount sectors k)).map fun t =>
    if i.val=(unitPositions sectors k t).1 ∧ j.val=(unitPositions sectors k t).2
    then ExactScalar.one else ExactScalar.zero)

theorem intended_value (sectors : List (ℕ × ℕ)) (k : Key) (n : ℕ) :
    (intended sectors k n).value=logicalUnit sectors k n := by
  ext i j
  simp only [intended,ExactMatrix.value,scalarSum_value,List.map_map,logicalUnit]
  congr 1
  apply List.map_congr_left
  intro t ht
  by_cases hc : i.val=(unitPositions sectors k t).1 ∧ j.val=(unitPositions sectors k t).2 <;>
    simp [hc]

/-- Shape checking is separate; view does not change coefficients. -/
def view (m n : ℕ) (d : SparseData) : ExactMatrix m n :=
  fun i j => entryLookup d.entries i.val j.val

theorem view_denotes {m n : ℕ} {raw : Json} {d : SparseData}
    (hd : MatrixDenotes raw d) (hm : d.rows=m) (hn : d.columns=n) :
    MatrixOnDenotes raw (view m n d) := by
  rcases d with ⟨r,c,es⟩
  cases hm
  cases hn
  exact ⟨es,hd,rfl⟩

/-- Exact tensor with the spectator identity, in row-major finite-product order. -/
def lift (da db : ℕ) (s : Side) :
    ExactMatrix (s.dimension da db) (s.dimension da db) → ExactMatrix (da*db) (da*db) :=
  match s with
  | .a => fun R i j =>
      if (finProdFinEquiv.symm i : Fin da × Fin db).2=(finProdFinEquiv.symm j).2
      then R (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else ExactScalar.zero
  | .b => fun R i j =>
      if (finProdFinEquiv.symm i : Fin da × Fin db).1=(finProdFinEquiv.symm j).1
      then R (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 else ExactScalar.zero

noncomputable def tensorLift (da db : ℕ) (s : Side) :
    CMatrix (Fin (s.dimension da db)) (Fin (s.dimension da db)) →
      CMatrix (Fin (da*db)) (Fin (da*db)) :=
  match s with
  | .a => fun R => (Matrix.kronecker R (1 : CMatrix (Fin db) (Fin db))).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm
  | .b => fun R => (Matrix.kronecker (1 : CMatrix (Fin da) (Fin da)) R).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm

/-- The product reindexing is precisely the source's row-major da-by-db
flattening, rather than an unspecified isomorphism of equal-size carriers. -/
theorem physical_flat_val {da db : ℕ} (i : Fin da) (j : Fin db) :
    (finProdFinEquiv (i,j)).val=db*i.val+j.val := by
  change j.val+db*i.val=db*i.val+j.val
  omega

theorem physical_unflat_val {da db : ℕ} (i : Fin (da*db)) :
    (finProdFinEquiv.symm i : Fin da × Fin db).1.val=i.val/db ∧
    (finProdFinEquiv.symm i : Fin da × Fin db).2.val=i.val%db := by
  constructor <;> rfl

theorem lift_value (da db : ℕ) (s : Side)
    (R : ExactMatrix (s.dimension da db) (s.dimension da db)) :
    (lift da db s R).value=tensorLift da db s R.value := by
  cases s <;> ext i j <;>
    simp only [lift,tensorLift,ExactMatrix.value,Matrix.submatrix_apply,
      Matrix.kronecker_apply,Matrix.one_apply] <;>
    split <;> simp_all <;> rfl

def recordCarrier (d : Data) (r : Record) : Prop :=
  r.logical.rows=d.logicalDimension ∧ r.logical.columns=d.logicalDimension ∧
  r.physical.rows=r.key.side.dimension d.dimensions.1 d.dimensions.2 ∧
  r.physical.columns=r.key.side.dimension d.dimensions.1 d.dimensions.2

instance recordCarrier_decidable (d : Data) (r : Record) : Decidable (recordCarrier d r) := by
  unfold recordCarrier; infer_instance

def recordCheck (d : Data) (r : Record) : Bool :=
  decide (recordCarrier d r) &&
  ExactMatrix.equal? (view d.logicalDimension d.logicalDimension r.logical)
    (intended d.sectors r.key d.logicalDimension) &&
  ExactMatrix.intertwines?
    (lift d.dimensions.1 d.dimensions.2 r.key.side
      (view (r.key.side.dimension d.dimensions.1 d.dimensions.2)
        (r.key.side.dimension d.dimensions.1 d.dimensions.2) r.physical))
    (view d.physicalDimension d.logicalDimension d.encoding)
    (view d.logicalDimension d.logicalDimension r.logical)

def headerChecks (d : Data) : Prop :=
  d.version=1 ∧ 0<d.dimensions.1 ∧ 0<d.dimensions.2 ∧ d.sectors≠[] ∧
  (∀ s∈d.sectors,0<s.1 ∧ 0<s.2) ∧
  d.encoding.rows=d.physicalDimension ∧ d.encoding.columns=d.logicalDimension ∧
  (d.records.map Record.key).Nodup ∧ (d.records.map Record.key).Perm (expectedKeys d.sectors)

instance headerChecks_decidable (d : Data) : Decidable (headerChecks d) := by
  unfold headerChecks; infer_instance

def check (d : Data) : Bool :=
  decide (headerChecks d) &&
  ExactMatrix.isometry? (view d.physicalDimension d.logicalDimension d.encoding) &&
  d.records.all (recordCheck d)

def accepts (raw : Json) : Bool :=
  match decode? raw with | none => false | some d => check d

/-- This is a conclusion predicate, never part of decoded input. -/
def RecordCorrect (d : Data) (r : Record) : Prop :=
  recordCarrier d r ∧
  (view d.logicalDimension d.logicalDimension r.logical).value=
    logicalUnit d.sectors r.key d.logicalDimension ∧
  tensorLift d.dimensions.1 d.dimensions.2 r.key.side
    (view (r.key.side.dimension d.dimensions.1 d.dimensions.2)
      (r.key.side.dimension d.dimensions.1 d.dimensions.2) r.physical).value *
    (view d.physicalDimension d.logicalDimension d.encoding).value =
  (view d.physicalDimension d.logicalDimension d.encoding).value *
    logicalUnit d.sectors r.key d.logicalDimension

theorem recordCheck_sound {d : Data} {r : Record} (h : recordCheck d r=true) :
    RecordCorrect d r := by
  simp only [recordCheck,Bool.and_eq_true] at h
  obtain ⟨⟨hc,hb⟩,he⟩ := h
  have hb' := (ExactMatrix.equal_sound hb).trans (intended_value _ _ _)
  have he' := ExactMatrix.intertwines_sound he
  rw [lift_value,hb'] at he'
  exact ⟨of_decide_eq_true hc,hb',he'⟩

def Correct (d : Data) : Prop :=
  headerChecks d ∧ IsEncoding (view d.physicalDimension d.logicalDimension d.encoding).value ∧
  ∀ r∈d.records,RecordCorrect d r

theorem check_sound {d : Data} (h : check d=true) : Correct d := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨hh,hi⟩,hrs⟩ := h
  refine ⟨of_decide_eq_true hh,ExactMatrix.isometry_sound hi,?_⟩
  intro r hr
  exact recordCheck_sound ((List.all_eq_true.mp hrs) r hr)

/-- Universal full-record soundness: finite certificate acceptance constructs
the declared isometry, complete unique two-sided basis and every actual
Kronecker-lift recovery equation. All field and coefficient denotations remain
associated with the accepted source AST. -/
theorem accepts_sound {raw : Json} (h : accepts raw=true) :
    ∃ d,Denotes raw d ∧ Correct d := by
  unfold accepts at h
  cases hd : decode? raw with
  | none => simp [hd] at h
  | some d => exact ⟨d,decode_sound hd,check_sound (by simpa [hd] using h)⟩

theorem RecordCorrect.all_states {d : Data} {r : Record} (h : RecordCorrect d r)
    (ψ : Fin d.logicalDimension → ℂ) :
    tensorLift d.dimensions.1 d.dimensions.2 r.key.side
      (view (r.key.side.dimension d.dimensions.1 d.dimensions.2)
        (r.key.side.dimension d.dimensions.1 d.dimensions.2) r.physical).value *ᵥ
      ((view d.physicalDimension d.logicalDimension d.encoding).value *ᵥ ψ) =
    (view d.physicalDimension d.logicalDimension d.encoding).value *ᵥ
      (logicalUnit d.sectors r.key d.logicalDimension *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h.2.2]

/-- The coverage check supplies a recovery for EACH requested sector basis unit;
it is not merely a theorem about whichever records happen to be present. -/
theorem Correct.covers {d : Data} (h : Correct d) {k : Key}
    (hk : k∈expectedKeys d.sectors) :
    ∃ r∈d.records,r.key=k ∧ RecordCorrect d r := by
  have hp : (d.records.map Record.key).Perm (expectedKeys d.sectors) :=
    h.1.2.2.2.2.2.2.2.2
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (hp.mem_iff.mpr hk)
  exact ⟨r,hr,he,h.2.2 r hr⟩

theorem Correct.covers_legal {d : Data} (h : Correct d) (k : Key)
    (hg : k.sector<d.sectors.length)
    (hi : k.row<k.side.dimension (d.sectors[k.sector]!).1 (d.sectors[k.sector]!).2)
    (hj : k.column<k.side.dimension (d.sectors[k.sector]!).1 (d.sectors[k.sector]!).2) :
    ∃ r∈d.records,r.key=k ∧ RecordCorrect d r :=
  h.covers (key_mem_expected k hg hi hj)

/-- Source matrix denotations and checked carrier sizes combine without any
supplied reconstruction equation. These are the actual decoded operators used
by the all-state theorem. -/
theorem RecordDenotes.matrix_returns {raw : Json} {d : Data} {r : Record}
    (hd : RecordDenotes raw r) (hc : recordCarrier d r) :
    (∃ l,HasField raw "logical" l ∧
      MatrixOnDenotes l (view d.logicalDimension d.logicalDimension r.logical)) ∧
    (∃ u,HasField raw "physical" u ∧
      MatrixOnDenotes u
        (view (r.key.side.dimension d.dimensions.1 d.dimensions.2)
          (r.key.side.dimension d.dimensions.1 d.dimensions.2) r.physical)) := by
  obtain ⟨lr,hl,hml⟩ := hd.2.1
  obtain ⟨ur,hu,hmu⟩ := hd.2.2
  exact ⟨⟨lr,hl,view_denotes hml hc.1 hc.2.1⟩,
    ⟨ur,hu,view_denotes hmu hc.2.2.1 hc.2.2.2⟩⟩

theorem RecordCorrect.compression {d : Data} {r : Record} (hr : RecordCorrect d r)
    (hi : Correct d) :
    (view d.physicalDimension d.logicalDimension d.encoding).value.conjTranspose *
      tensorLift d.dimensions.1 d.dimensions.2 r.key.side
        (view (r.key.side.dimension d.dimensions.1 d.dimensions.2)
          (r.key.side.dimension d.dimensions.1 d.dimensions.2) r.physical).value *
      (view d.physicalDimension d.logicalDimension d.encoding).value =
    logicalUnit d.sectors r.key d.logicalDimension := by
  rw [Matrix.mul_assoc,hr.2.2,← Matrix.mul_assoc,hi.2.1,Matrix.one_mul]

/-- Original comparison readout: ordinary trace, all complex logical matrices.
No positivity, Hermiticity, normalized state or real-only restriction is added. -/
theorem RecordCorrect.expectation {d : Data} {r : Record} (hi : Correct d)
    (hr : RecordCorrect d r) (A : CMatrix (Fin d.logicalDimension) (Fin d.logicalDimension)) :
    Matrix.trace (tensorLift d.dimensions.1 d.dimensions.2 r.key.side
      (view (r.key.side.dimension d.dimensions.1 d.dimensions.2)
        (r.key.side.dimension d.dimensions.1 d.dimensions.2) r.physical).value *
      ((view d.physicalDimension d.logicalDimension d.encoding).value * A *
        (view d.physicalDimension d.logicalDimension d.encoding).value.conjTranspose)) =
    Matrix.trace (logicalUnit d.sectors r.key d.logicalDimension * A) := by
  rw [trace_encoded_pairing,hr.compression hi]

end SixBirdsQGGR.Certificate.Recovery
