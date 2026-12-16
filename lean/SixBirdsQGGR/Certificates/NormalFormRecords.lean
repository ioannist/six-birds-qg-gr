/- P4166 single new owner: generic decoder/checker/native adapters and actual
P7 AST binding. Only NEW packet sources are combined; no accepted source body
or object is copied/rebuilt. Root owns all compiler/IR/axiom/owner checks. -/
import SixBirdsQGGR.Certificates.RecoveryRecords
import SixBirdsQGGR.OperatorAlgebra.WedgeDimensions
import SixBirdsQGGR.OperatorAlgebra.WedgeProjections
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Enum
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Reindex

/- P4166 SOURCE CONSTRUCTION, not a compiler/IR/owner acceptance receipt.
The scientific inputs are ordinary decoded sparse matrices, dimensions and
keys. No native algebra, commutant, center, basis or rank assertion is an input.
All new runtime definitions call existing library combinators; there is no
handwritten recursion. The original source's redundant rank tests are replaced
by a proved complete represented basis, not by numerical-rank assumptions.

AST grammar: dimensions/carrier/matrix indices are strict natural Json tokens.
Version and basis indices additionally retain the easy Python Bool 0/1 aliases.
This is not a CPython floating-point/hash/interpreter equivalence theorem.
-/
namespace SixBirdsQGGR.Certificate.NormalFormRecord
open Lean Module
open scoped BigOperators Matrix Kronecker
namespace R
export Recovery (HasField field get? get_sound array? array_sound bind_some_iff)
end R

inductive Side where | left | right | native
  deriving DecidableEq, Repr

def Side.text : Side → String | .left => "left" | .right => "right" | .native => "native"
def Side.dimension (da db : ℕ) : Side → ℕ
  | .left => da | .right => db | .native => da*db

structure Key where
  sector : ℕ
  row : ℕ
  column : ℕ
  deriving DecidableEq, Repr

structure Record where
  key : Key
  matrix : SparseData
  deriving DecidableEq, Repr

structure Data where
  version : ℕ
  sectors : List (ℕ × ℕ)
  carrier : ℕ
  left : List Record
  right : List Record
  native : List Record
  projectors : List SparseData
  deriving DecidableEq, Repr

def Data.basis (d : Data) : Side → List Record
  | .left => d.left | .right => d.right | .native => d.native

/-- Easy equality aliases in the Python schema/key tests, but not in carrier,
factor dimensions or sparse-entry coordinates, whose source tests are strict. -/
def index? : Json → Option ℕ
  | .bool false => some 0
  | .bool true => some 1
  | raw => natural? raw

def IndexDenotes (raw : Json) (n : ℕ) : Prop :=
  raw = .num ⟨.ofNat n,0⟩ ∨ (raw = .bool false ∧ n=0) ∨ (raw = .bool true ∧ n=1)

theorem index_iff (raw : Json) (n : ℕ) : index? raw = some n ↔ IndexDenotes raw n := by
  cases raw with
  | bool b => cases b <;> simp [index?,IndexDenotes,eq_comm]
  | _ => simp [index?,IndexDenotes,natural_iff]

def key? (raw : Json) : Option Key := do
  let a ← R.get? raw "sector" index?
  let i ← R.get? raw "row" index?
  let j ← R.get? raw "column" index?
  some ⟨a,i,j⟩

def KeyDenotes (raw : Json) (k : Key) : Prop :=
  (∃ a,R.HasField raw "sector" a ∧ IndexDenotes a k.sector) ∧
  (∃ i,R.HasField raw "row" i ∧ IndexDenotes i k.row) ∧
  (∃ j,R.HasField raw "column" j ∧ IndexDenotes j k.column)

theorem key_sound {raw : Json} {k : Key} (h : key? raw = some k) : KeyDenotes raw k := by
  simp only [key?,bind,pure,R.bind_some_iff,Option.some.injEq] at h
  obtain ⟨a,ha,i,hi,j,hj,he⟩ := h
  cases he
  obtain ⟨ja,hja,hpa⟩ := R.get_sound ha
  obtain ⟨ji,hji,hpi⟩ := R.get_sound hi
  obtain ⟨jj,hjj,hpj⟩ := R.get_sound hj
  exact ⟨⟨ja,hja,(index_iff _ _).mp hpa⟩,⟨ji,hji,(index_iff _ _).mp hpi⟩,
    ⟨jj,hjj,(index_iff _ _).mp hpj⟩⟩

def record? (raw : Json) : Option Record := do
  let k ← key? raw
  let m ← R.get? raw "matrix" matrix?
  some ⟨k,m⟩

def RecordDenotes (raw : Json) (r : Record) : Prop :=
  KeyDenotes raw r.key ∧ ∃ m,R.HasField raw "matrix" m ∧ MatrixDenotes m r.matrix

theorem record_sound {raw : Json} {r : Record} (h : record? raw = some r) :
    RecordDenotes raw r := by
  simp only [record?,bind,pure,R.bind_some_iff,Option.some.injEq] at h
  obtain ⟨k,hk,m,hm,he⟩ := h
  cases he
  obtain ⟨jm,hjm,hpm⟩ := R.get_sound hm
  exact ⟨key_sound hk,⟨jm,hjm,matrix_sound hpm⟩⟩

def BasesEnvelope (raw : Json) : Prop :=
  match raw with | .obj fs => fs.keys.Perm ["left","right","native"] | _ => False

instance (raw : Json) : Decidable (BasesEnvelope raw) := by
  cases raw <;> simp only [BasesEnvelope] <;> infer_instance

def bases? : Json → Option (List Record × List Record × List Record)
  | .obj fs =>
      if fs.keys.Perm ["left","right","native"] then do
        let l ← R.get? (.obj fs) "left" (R.array? record?)
        let r ← R.get? (.obj fs) "right" (R.array? record?)
        let n ← R.get? (.obj fs) "native" (R.array? record?)
        some (l,r,n)
      else none
  | _ => none

def BasisDenotes (raw : Json) (side : Side) (rs : List Record) : Prop :=
  ∃ xs,R.HasField raw side.text (.arr xs) ∧ List.Forall₂ RecordDenotes xs.toList rs

theorem bases_sound {raw : Json} {p : List Record × List Record × List Record}
    (h : bases? raw = some p) : BasesEnvelope raw ∧
      BasisDenotes raw .left p.1 ∧ BasisDenotes raw .right p.2.1 ∧
      BasisDenotes raw .native p.2.2 := by
  cases raw with
  | obj fs =>
    change (if fs.keys.Perm ["left","right","native"] then
      Option.bind (R.get? (.obj fs) "left" (R.array? record?)) (fun l =>
      Option.bind (R.get? (.obj fs) "right" (R.array? record?)) (fun r =>
      Option.bind (R.get? (.obj fs) "native" (R.array? record?)) (fun n => some (l,r,n))))
      else none) = some p at h
    split_ifs at h with hk
    · simp only [R.bind_some_iff,Option.some.injEq] at h
      obtain ⟨l,hl,r,hr,n,hn,he⟩ := h
      cases he
      have one (side : Side) (rs : List Record)
          (hh : R.get? (.obj fs) side.text (R.array? record?) = some rs) :
          BasisDenotes (.obj fs) side rs := by
        obtain ⟨v,hv,hp⟩ := R.get_sound hh
        obtain ⟨xs,hxs,he⟩ := R.array_sound hp
        exact ⟨xs,hxs ▸ hv,he.imp (fun _ _ h => record_sound h)⟩
      exact ⟨hk,one .left l hl,one .right r hr,one .native n hn⟩
  | _ => simp [bases?] at h

def decode? (raw : Json) : Option Data := do
  let v ← R.get? raw "schema_version" index?
  let ds ← R.get? raw "sector_dimensions" (R.array? shape?)
  let n ← R.get? raw "carrier" natural?
  let bs ← R.get? raw "bases" bases?
  let ps ← R.get? raw "projectors" (R.array? matrix?)
  some ⟨v,ds,n,bs.1,bs.2.1,bs.2.2,ps⟩

/-- Independent format semantics, with no native algebra or rank predicate. -/
def Denotes (raw : Json) (d : Data) : Prop :=
  (∃ v,R.HasField raw "schema_version" v ∧ IndexDenotes v d.version) ∧
  (∃ xs,R.HasField raw "sector_dimensions" (.arr xs) ∧
    List.Forall₂ ShapeDenotes xs.toList d.sectors) ∧
  R.HasField raw "carrier" (.num ⟨.ofNat d.carrier,0⟩) ∧
  (∃ bs,R.HasField raw "bases" bs ∧ BasesEnvelope bs ∧
    ∀ side,BasisDenotes bs side (d.basis side)) ∧
  (∃ xs,R.HasField raw "projectors" (.arr xs) ∧
    List.Forall₂ MatrixDenotes xs.toList d.projectors)

theorem decode_sound {raw : Json} {d : Data} (h : decode? raw = some d) : Denotes raw d := by
  simp only [decode?,bind,pure,R.bind_some_iff,Option.some.injEq] at h
  obtain ⟨v,hv,ds,hds,n,hn,bs,hbs,ps,hps,he⟩ := h
  cases he
  obtain ⟨jv,hjv,hpv⟩ := R.get_sound hv
  obtain ⟨jds,hjds,hpds⟩ := R.get_sound hds
  obtain ⟨jn,hjn,hpn⟩ := R.get_sound hn
  obtain ⟨jbs,hjbs,hpbs⟩ := R.get_sound hbs
  obtain ⟨jps,hjps,hpps⟩ := R.get_sound hps
  obtain ⟨xs,hxs,hsectors⟩ := R.array_sound hpds
  obtain ⟨ys,hys,hprojectors⟩ := R.array_sound hpps
  have hb := bases_sound hpbs
  refine ⟨⟨jv,hjv,(index_iff _ _).mp hpv⟩,
    ⟨xs,hxs ▸ hjds,hsectors.imp (fun _ _ hh => shape_sound hh)⟩,
    (natural_iff _ _).mp hpn ▸ hjn,⟨jbs,hjbs,hb.1,?_⟩,
    ⟨ys,hys ▸ hjps,hprojectors.imp (fun _ _ hh => matrix_sound hh)⟩⟩
  intro side
  cases side
  · exact hb.2.1
  · exact hb.2.2.1
  · exact hb.2.2.2

theorem get_complete {α : Type} {raw : Json} {key : String} {f : Json → Option α} {x : α}
    (h : ∃ v,R.HasField raw key v ∧ f v=some x) : R.get? raw key f=some x := by
  obtain ⟨v,hv,hf⟩ := h
  change Option.bind (Recovery.field raw key) f=some x
  exact (R.bind_some_iff _ _ _).mpr ⟨v,(Recovery.field_iff _ _ _).mpr hv,hf⟩

theorem array_complete {α : Type} {f : Json → Option α} {raw : Json} {ys : List α}
    (h : ∃ xs,raw=.arr xs ∧ List.Forall₂ (fun x y => f x=some y) xs.toList ys) :
    R.array? f raw=some ys := by
  obtain ⟨xs,rfl,hxy⟩ := h
  change decodeList f xs.toList=some ys
  exact (decodeList_iff _ _ _).mpr hxy

theorem key_complete {raw : Json} {k : Key} (h : KeyDenotes raw k) : key? raw=some k := by
  have ha := get_complete (h.1.imp (fun v hv => ⟨hv.1,(index_iff _ _).mpr hv.2⟩))
  have hi := get_complete (h.2.1.imp (fun v hv => ⟨hv.1,(index_iff _ _).mpr hv.2⟩))
  have hj := get_complete (h.2.2.imp (fun v hv => ⟨hv.1,(index_iff _ _).mpr hv.2⟩))
  change Option.bind (R.get? raw "sector" index?) (fun a =>
    Option.bind (R.get? raw "row" index?) (fun i =>
    Option.bind (R.get? raw "column" index?) (fun j => some ⟨a,i,j⟩)))=some k
  simp only [ha,hi,hj,Option.bind_some]

theorem record_complete {raw : Json} {r : Record} (h : RecordDenotes raw r) : record? raw=some r := by
  have hm := get_complete (h.2.imp (fun m hm => ⟨hm.1,matrix_complete hm.2⟩))
  change Option.bind (key? raw) (fun k =>
    Option.bind (R.get? raw "matrix" matrix?) (fun m => some ⟨k,m⟩))=some r
  simp only [key_complete h.1,hm,Option.bind_some]

theorem basis_complete {raw : Json} {side : Side} {rs : List Record} (h : BasisDenotes raw side rs) :
    R.get? raw side.text (R.array? record?)=some rs := by
  obtain ⟨xs,hxs,hr⟩ := h
  exact get_complete ⟨.arr xs,hxs,array_complete ⟨xs,rfl,hr.imp (fun _ _ hh => record_complete hh)⟩⟩

theorem bases_complete {raw : Json} {l r n : List Record} (he : BasesEnvelope raw)
    (hl : BasisDenotes raw .left l) (hr : BasisDenotes raw .right r) (hn : BasisDenotes raw .native n) :
    bases? raw=some (l,r,n) := by
  cases raw with
  | obj fs =>
    change (if fs.keys.Perm ["left","right","native"] then
      Option.bind (R.get? (.obj fs) "left" (R.array? record?)) (fun l =>
      Option.bind (R.get? (.obj fs) "right" (R.array? record?)) (fun r =>
      Option.bind (R.get? (.obj fs) "native" (R.array? record?)) (fun n => some (l,r,n))))
      else none)=some (l,r,n)
    have hk : fs.keys.Perm ["left","right","native"] := he
    have hl' : R.get? (.obj fs) "left" (R.array? record?) = some l := basis_complete hl
    have hr' : R.get? (.obj fs) "right" (R.array? record?) = some r := basis_complete hr
    have hn' : R.get? (.obj fs) "native" (R.array? record?) = some n := basis_complete hn
    rw [if_pos hk,hl',Option.bind_some,hr',Option.bind_some,hn']
    rfl
  | _ => contradiction

/-- Completeness is for the explicitly declared Lean AST grammar, including
the easy Bool aliases; it is not completeness for all Python numeric inputs. -/
theorem decode_complete {raw : Json} {d : Data} (h : Denotes raw d) : decode? raw=some d := by
  obtain ⟨hv,⟨xs,hxs,hs⟩,hn,⟨bs,hbs,hbe,hb⟩,⟨ys,hys,hps⟩⟩ := h
  have hv' : R.get? raw "schema_version" index?=some d.version :=
    get_complete (hv.imp (fun v hv => ⟨hv.1,(index_iff _ _).mpr hv.2⟩))
  have hs' : R.get? raw "sector_dimensions" (R.array? shape?)=some d.sectors :=
    get_complete ⟨.arr xs,hxs,array_complete ⟨xs,rfl,hs.imp (fun _ _ hh => shape_complete hh)⟩⟩
  have hn' : R.get? raw "carrier" natural?=some d.carrier :=
    get_complete ⟨_,hn,(natural_iff _ _).mpr rfl⟩
  have hb' : R.get? raw "bases" bases?=some (d.left,d.right,d.native) :=
    get_complete ⟨bs,hbs,bases_complete hbe (hb .left) (hb .right) (hb .native)⟩
  have hp' : R.get? raw "projectors" (R.array? matrix?)=some d.projectors :=
    get_complete ⟨.arr ys,hys,array_complete ⟨ys,rfl,hps.imp (fun _ _ hh => matrix_complete hh)⟩⟩
  change Option.bind (R.get? raw "schema_version" index?) (fun v =>
    Option.bind (R.get? raw "sector_dimensions" (R.array? shape?)) (fun ds =>
    Option.bind (R.get? raw "carrier" natural?) (fun n =>
    Option.bind (R.get? raw "bases" bases?) (fun bs =>
    Option.bind (R.get? raw "projectors" (R.array? matrix?)) (fun ps =>
      some ⟨v,ds,n,bs.1,bs.2.1,bs.2.2,ps⟩)))))=some d
  simp only [hv',hs',hn',hb',hp',Option.bind_some]

theorem decode_iff (raw : Json) (d : Data) : decode? raw=some d ↔ Denotes raw d :=
  ⟨decode_sound,decode_complete⟩

abbrev Sector (ds : List (ℕ × ℕ)) := Fin ds.length
abbrev A (ds : List (ℕ × ℕ)) (a : Sector ds) := Fin (ds.get a).1
abbrev B (ds : List (ℕ × ℕ)) (a : Sector ds) := Fin (ds.get a).2
abbrev Coordinate (ds : List (ℕ × ℕ)) := NormalForm.Carrier (A ds) (B ds)

/-- The actual source enumeration order: sectors, then a-major, then b. -/
def coordinates (ds : List (ℕ × ℕ)) : List (Coordinate ds) :=
  (List.finRange ds.length).sigma (fun a => (List.finRange (ds.get a).1).product (List.finRange (ds.get a).2))
def dimension (ds : List (ℕ × ℕ)) : ℕ := (coordinates ds).length

theorem coordinates_nodup (ds : List (ℕ × ℕ)) : (coordinates ds).Nodup :=
  (List.nodup_finRange _).sigma (fun a => (List.nodup_finRange _).product (List.nodup_finRange _))
theorem mem_coordinates (ds : List (ℕ × ℕ)) (p : Coordinate ds) : p ∈ coordinates ds := by
  rcases p with ⟨a,x,y⟩
  exact List.mem_sigma.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩

def coordinateEquiv (ds : List (ℕ × ℕ)) : Fin (dimension ds) ≃ Coordinate ds :=
  List.Nodup.getEquivOfForallMemList (coordinates ds) (coordinates_nodup ds) (mem_coordinates ds)
theorem coordinateEquiv_apply (ds : List (ℕ × ℕ)) (i : Fin (dimension ds)) :
    coordinateEquiv ds i = (coordinates ds).get i := rfl

def eraseCoordinate {ds : List (ℕ × ℕ)} (p : Coordinate ds) : ℕ × ℕ × ℕ :=
  (p.1.val,p.2.1.val,p.2.2.val)
def sourceCoordinates (ds : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range ds.length).flatMap fun a => (List.range (ds.getD a (0,0)).1).flatMap fun x =>
    (List.range (ds.getD a (0,0)).2).map fun y => (a,x,y)

/-- Literal equality with the source's mathematical comprehension order.
No unproved cardinality-only bijection is used for sparse matrix positions. -/
theorem coordinates_source_order (ds : List (ℕ × ℕ)) :
    (coordinates ds).map eraseCoordinate=sourceCoordinates ds := by
  change ((List.finRange ds.length).flatMap (fun a =>
    ((List.finRange (ds.get a).1).flatMap (fun x =>
      (List.finRange (ds.get a).2).map (fun y => (x,y)))).map (Sigma.mk a))).map eraseCoordinate=_
  simp only [List.map_flatMap,List.map_map]
  change (List.finRange ds.length).flatMap (fun a => (List.finRange (ds.get a).1).flatMap
    (fun x => (List.finRange (ds.get a).2).map (fun y => (a.val,x.val,y.val))))=sourceCoordinates ds
  change _=(List.range ds.length).flatMap (fun a => (List.range (ds.getD a (0,0)).1).flatMap
    (fun x => (List.range (ds.getD a (0,0)).2).map (fun y => (a,x,y))))
  rw [← List.map_coe_finRange_eq_range (n := ds.length),List.flatMap_map]
  congr 1
  funext a
  have hg : ds.getD a.val (0,0) = ds.get a := by simp [List.getD_eq_getElem?_getD]
  rw [hg]
  rw [← List.map_coe_finRange_eq_range (n := (ds.get a).1),← List.map_coe_finRange_eq_range (n := (ds.get a).2)]
  simp only [List.flatMap_map,List.map_map,Function.comp_def]

theorem dimension_source (ds : List (ℕ × ℕ)) : dimension ds=(sourceCoordinates ds).length := by
  rw [← coordinates_source_order,List.length_map]
  rfl

abbrev UnitIndex (ds : List (ℕ × ℕ)) (side : Side) :=
  Σ a : Sector ds, Fin (side.dimension (ds.get a).1 (ds.get a).2) ×
    Fin (side.dimension (ds.get a).1 (ds.get a).2)

def indices (ds : List (ℕ × ℕ)) (side : Side) : List (UnitIndex ds side) :=
  (List.finRange ds.length).sigma (fun a =>
    (List.finRange (side.dimension (ds.get a).1 (ds.get a).2)).product
      (List.finRange (side.dimension (ds.get a).1 (ds.get a).2)))
def natKey {ds : List (ℕ × ℕ)} {side : Side} (u : UnitIndex ds side) : Key :=
  ⟨u.1.val,u.2.1.val,u.2.2.val⟩
def expectedKeys (ds : List (ℕ × ℕ)) (side : Side) : List Key := (indices ds side).map natKey

theorem mem_indices (ds : List (ℕ × ℕ)) (side : Side) (u : UnitIndex ds side) : u ∈ indices ds side := by
  rcases u with ⟨a,i,j⟩
  exact List.mem_sigma.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩
theorem indices_nodup (ds : List (ℕ × ℕ)) (side : Side) : (indices ds side).Nodup :=
  (List.nodup_finRange _).sigma (fun _ => (List.nodup_finRange _).product (List.nodup_finRange _))
theorem natKey_injective {ds : List (ℕ × ℕ)} {side : Side} : Function.Injective (@natKey ds side) := by
  rintro ⟨a,i,j⟩ ⟨b,k,l⟩ h
  have ha : a=b := Fin.ext (congrArg Key.sector h)
  subst b
  have hi : i=k := Fin.ext (congrArg Key.row h)
  have hj : j=l := Fin.ext (congrArg Key.column h)
  cases hi
  cases hj
  rfl
theorem key_mem_expected {ds : List (ℕ × ℕ)} {side : Side} (u : UnitIndex ds side) :
    natKey u ∈ expectedKeys ds side := List.mem_map.mpr ⟨u,mem_indices ds side u,rfl⟩
theorem expectedKeys_nodup (ds : List (ℕ × ℕ)) (side : Side) : (expectedKeys ds side).Nodup :=
  (indices_nodup ds side).map natKey_injective
theorem mem_expected_iff {ds : List (ℕ × ℕ)} {side : Side} (k : Key) :
    k ∈ expectedKeys ds side ↔ ∃ u : UnitIndex ds side,natKey u=k := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := List.mem_map.mp h
    exact ⟨u,hu⟩
  · rintro ⟨u,rfl⟩
    exact key_mem_expected u

theorem mem_expected_bounds (ds : List (ℕ × ℕ)) (side : Side) (k : Key) :
    k∈expectedKeys ds side ↔ k.sector<ds.length ∧
      k.row<side.dimension (ds.getD k.sector (0,0)).1 (ds.getD k.sector (0,0)).2 ∧
      k.column<side.dimension (ds.getD k.sector (0,0)).1 (ds.getD k.sector (0,0)).2 := by
  rw [mem_expected_iff]
  constructor
  · rintro ⟨u,rfl⟩
    have hg : ds.getD u.1.val (0,0)=ds.get u.1 := by simp [List.getD_eq_getElem?_getD]
    exact ⟨u.1.isLt,by simpa only [natKey,hg] using u.2.1.isLt,
      by simpa only [natKey,hg] using u.2.2.isLt⟩
  · rintro ⟨ha,hi,hj⟩
    let a : Sector ds := ⟨k.sector,ha⟩
    have hg : ds.getD k.sector (0,0)=ds.get a := by simp [a,ha,List.getD_eq_getElem?_getD]
    refine ⟨⟨a,(⟨k.row,by simpa only [hg] using hi⟩,⟨k.column,by simpa only [hg] using hj⟩)⟩,?_⟩
    rfl

/-- The direct source entry formula, independently of the NormalForm homs. -/
def entryPredicate (ds : List (ℕ × ℕ)) (side : Side) (k : Key) (p q : Coordinate ds) : Prop :=
  p.1.val=k.sector ∧ q.1.val=k.sector ∧
  match side with
  | .left => p.2.1.val=k.row ∧ q.2.1.val=k.column ∧ p.2.2.val=q.2.2.val
  | .right => p.2.2.val=k.row ∧ q.2.2.val=k.column ∧ p.2.1.val=q.2.1.val
  | .native =>
      p.2.1.val*(ds.getD k.sector (0,0)).2+p.2.2.val=k.row ∧
      q.2.1.val*(ds.getD k.sector (0,0)).2+q.2.2.val=k.column

instance (ds : List (ℕ × ℕ)) (side : Side) (k : Key) (p q : Coordinate ds) :
    Decidable (entryPredicate ds side k p q) := by cases side <;> unfold entryPredicate <;> infer_instance

def intended (ds : List (ℕ × ℕ)) (side : Side) (k : Key) :
    ExactMatrix (dimension ds) (dimension ds) := fun i j =>
  if entryPredicate ds side k ((coordinates ds).get i) ((coordinates ds).get j)
  then ExactScalar.one else ExactScalar.zero

def projector (ds : List (ℕ × ℕ)) (a : ℕ) : ExactMatrix (dimension ds) (dimension ds) := fun i j =>
  if i=j ∧ ((coordinates ds).get i).1.val=a then ExactScalar.one else ExactScalar.zero

def view (n : ℕ) (m : SparseData) : ExactMatrix n n := fun i j => entryLookup m.entries i.val j.val
def shapeB (n : ℕ) (m : SparseData) : Bool := decide (m.rows=n ∧ m.columns=n)
def recordCheck (ds : List (ℕ × ℕ)) (side : Side) (r : Record) : Bool :=
  shapeB (dimension ds) r.matrix && ExactMatrix.equal? (view (dimension ds) r.matrix) (intended ds side r.key)
def familyCheck (d : Data) (side : Side) : Bool :=
  decide (((d.basis side).map Record.key).Nodup) &&
  decide (((d.basis side).map Record.key).Perm (expectedKeys d.sectors side)) &&
  (d.basis side).all (recordCheck d.sectors side)
def projectionCheck (d : Data) (p : SparseData × ℕ) : Bool :=
  shapeB (dimension d.sectors) p.1 &&
    ExactMatrix.equal? (view (dimension d.sectors) p.1) (projector d.sectors p.2)

def header (d : Data) : Prop := d.version=1 ∧ d.sectors≠[] ∧
  (∀ p∈d.sectors,0<p.1 ∧ 0<p.2) ∧ d.carrier=dimension d.sectors ∧
  d.projectors.length=d.sectors.length
instance (d : Data) : Decidable (header d) := by unfold header; infer_instance

def check (d : Data) : Bool := decide (header d) &&
  ([Side.left,Side.right,Side.native].all (familyCheck d)) &&
  (d.projectors.zipIdx).all (projectionCheck d)
def accepts (raw : Json) : Bool := match decode? raw with | none => false | some d => check d

def RecordCorrect (ds : List (ℕ × ℕ)) (side : Side) (r : Record) : Prop :=
  r.matrix.rows=dimension ds ∧ r.matrix.columns=dimension ds ∧
    (view (dimension ds) r.matrix).value=(intended ds side r.key).value

def Correct (d : Data) : Prop := header d ∧
  (∀ side,((d.basis side).map Record.key).Nodup ∧
    ((d.basis side).map Record.key).Perm (expectedKeys d.sectors side) ∧
    ∀ r∈d.basis side,RecordCorrect d.sectors side r) ∧
  ∀ p∈d.projectors.zipIdx,
    p.1.rows=dimension d.sectors ∧ p.1.columns=dimension d.sectors ∧
    (view (dimension d.sectors) p.1).value=(projector d.sectors p.2).value

theorem recordCheck_sound {ds : List (ℕ × ℕ)} {side : Side} {r : Record}
    (h : recordCheck ds side r=true) : RecordCorrect ds side r := by
  change (shapeB (dimension ds) r.matrix && ExactMatrix.equal? _ _) = true at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hs,he⟩ := h
  have hp : r.matrix.rows=dimension ds ∧ r.matrix.columns=dimension ds := of_decide_eq_true hs
  exact ⟨hp.1,hp.2,ExactMatrix.equal_sound he⟩

theorem familyCheck_sound {d : Data} {side : Side} (h : familyCheck d side=true) :
    ((d.basis side).map Record.key).Nodup ∧
    ((d.basis side).map Record.key).Perm (expectedKeys d.sectors side) ∧
    ∀ r∈d.basis side,RecordCorrect d.sectors side r := by
  have hh : ((d.basis side).map Record.key).Nodup ∧
      ((d.basis side).map Record.key).Perm (expectedKeys d.sectors side) ∧
      (d.basis side).all (recordCheck d.sectors side)=true := by
    simpa only [familyCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
  exact ⟨hh.1,hh.2.1,fun r hr => recordCheck_sound ((List.all_eq_true.mp hh.2.2) r hr)⟩

theorem check_sound {d : Data} (h : check d=true) : Correct d := by
  change (decide (header d) && ([Side.left,Side.right,Side.native].all (familyCheck d)) &&
    (d.projectors.zipIdx).all (projectionCheck d)) = true at h
  have hh : header d ∧ ([Side.left,Side.right,Side.native].all (familyCheck d))=true ∧
      (d.projectors.zipIdx).all (projectionCheck d)=true := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
  refine ⟨hh.1,?_,?_⟩
  · intro side
    apply familyCheck_sound
    exact (List.all_eq_true.mp hh.2.1) side (by cases side <;> simp)
  · intro p hp
    have he := (List.all_eq_true.mp hh.2.2) p hp
    change (shapeB (dimension d.sectors) p.1 && ExactMatrix.equal? _ _) = true at he
    rw [Bool.and_eq_true] at he
    obtain ⟨hs,hv⟩ := he
    have hs' : p.1.rows=dimension d.sectors ∧ p.1.columns=dimension d.sectors := of_decide_eq_true hs
    exact ⟨hs'.1,hs'.2,ExactMatrix.equal_sound hv⟩

theorem accepts_sound {raw : Json} (h : accepts raw=true) : ∃ d,Denotes raw d ∧ Correct d := by
  change (match decode? raw with | none => false | some d => check d) = true at h
  cases hd : decode? raw with
  | none => simp only [hd,Bool.false_eq_true] at h
  | some d => exact ⟨d,decode_sound hd,check_sound (by simpa only [hd] using h)⟩

theorem Correct.covers {d : Data} (h : Correct d) (side : Side) (u : UnitIndex d.sectors side) :
    ∃ r∈d.basis side,r.key=natKey u ∧ RecordCorrect d.sectors side r := by
  obtain ⟨r,hr,hk⟩ := List.mem_map.mp ((h.2.1 side).2.1.mem_iff.mpr (key_mem_expected u))
  exact ⟨r,hr,hk,(h.2.1 side).2.2 r hr⟩

theorem Correct.no_extra {d : Data} (h : Correct d) (side : Side) (r : Record) (hr : r∈d.basis side) :
    ∃ u : UnitIndex d.sectors side,natKey u=r.key := by
  exact (mem_expected_iff r.key).mp ((h.2.1 side).2.1.mem_iff.mp (List.mem_map.mpr ⟨r,hr,rfl⟩))

/- Entry-level adapters and basis returns. These are new compatibility proofs
to the accepted NormalForm homs, not a re-ownership of T1 classification. -/
noncomputable section
open scoped Classical

def flatten (ds : List (ℕ × ℕ)) :
    CMatrix (Coordinate ds) (Coordinate ds) ≃ₐ[ℂ] CMatrix (Fin (dimension ds)) (Fin (dimension ds)) :=
  Matrix.reindexAlgEquiv ℂ ℂ (coordinateEquiv ds).symm

theorem flatten_entry (ds : List (ℕ × ℕ)) (M : CMatrix (Coordinate ds) (Coordinate ds))
    (i j : Fin (dimension ds)) : flatten ds M i j=M (coordinateEquiv ds i) (coordinateEquiv ds j) := rfl

theorem flatten_adjoint (ds : List (ℕ × ℕ)) (M : CMatrix (Coordinate ds) (Coordinate ds)) :
    flatten ds Mᴴ=(flatten ds M)ᴴ := by ext i j; rfl

def formula (ds : List (ℕ × ℕ)) (side : Side) (k : Key) : CMatrix (Coordinate ds) (Coordinate ds) :=
  fun p q => if entryPredicate ds side k p q then 1 else 0

theorem intended_value (ds : List (ℕ × ℕ)) (side : Side) (k : Key) :
    (intended ds side k).value=flatten ds (formula ds side k) := by
  ext i j
  change (if entryPredicate ds side k ((coordinates ds).get i) ((coordinates ds).get j)
    then ExactScalar.one else ExactScalar.zero).value = _
  rw [flatten_entry,coordinateEquiv_apply,coordinateEquiv_apply]
  by_cases h : entryPredicate ds side k ((coordinates ds).get i) ((coordinates ds).get j)
  · simp only [formula,if_pos h,ExactScalar.value_one]
  · simp only [formula,if_neg h,ExactScalar.value_zero]

abbrev Domain (ds : List (ℕ × ℕ)) (side : Side) :=
  ∀ a : Sector ds, CMatrix (Fin (side.dimension (ds.get a).1 (ds.get a).2))
    (Fin (side.dimension (ds.get a).1 (ds.get a).2))

def nativeBlockEquiv (ds : List (ℕ × ℕ)) : Domain ds .native ≃ₐ[ℂ] NormalForm.Blocks (A ds) (B ds) :=
  AlgEquiv.piCongrRight (fun _ => Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv.symm)

theorem nativeBlockEquiv_apply (ds : List (ℕ × ℕ)) (M : Domain ds .native)
    (a : Sector ds) (x y : A ds a × B ds a) :
    nativeBlockEquiv ds M a x y = M a (finProdFinEquiv x) (finProdFinEquiv y) := rfl

def coordinateHom (ds : List (ℕ × ℕ)) : (side : Side) → Domain ds side →ₐ[ℂ]
    CMatrix (Coordinate ds) (Coordinate ds)
  | .left => NormalForm.leftHom (A ds) (B ds)
  | .right => NormalForm.rightHom (A ds) (B ds)
  | .native => (NormalForm.nativeHom (A ds) (B ds)).comp (nativeBlockEquiv ds).toAlgHom

def physicalHom (ds : List (ℕ × ℕ)) (side : Side) : Domain ds side →ₐ[ℂ]
    CMatrix (Fin (dimension ds)) (Fin (dimension ds)) :=
  (flatten ds).toAlgHom.comp (coordinateHom ds side)
def physicalAlgebra (ds : List (ℕ × ℕ)) (side : Side) := (physicalHom ds side).range

def tupleUnit {ds : List (ℕ × ℕ)} {side : Side} (u : UnitIndex ds side) : Domain ds side :=
  Pi.single u.1 (Matrix.single u.2.1 u.2.2 1)

theorem formula_left (ds : List (ℕ × ℕ)) (u : UnitIndex ds .left) :
    formula ds .left (natKey u)=coordinateHom ds .left (tupleUnit u) := by
  rcases u with ⟨c,i,j⟩
  ext ⟨a,x,y⟩ ⟨b,v,w⟩
  change (if entryPredicate ds .left (natKey ⟨c,(i,j)⟩) ⟨a,(x,y)⟩ ⟨b,(v,w)⟩ then (1:ℂ) else 0)=
    NormalForm.leftHom (A ds) (B ds) (Pi.single c (Matrix.single i j 1)) _ _
  rw [NormalForm.leftHom_apply]
  by_cases hab : a=b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hac : a=c
    · subst a
      by_cases hx : x=i <;> by_cases hv : v=j <;> by_cases hy : y=w <;>
        simp_all [entryPredicate,natKey,Matrix.kronecker_apply,Matrix.single_apply,Matrix.one_apply,
          Fin.ext_iff,and_left_comm,and_assoc,eq_comm]
    · have hav : a.val≠c.val := fun h => hac (Fin.ext h)
      simp [entryPredicate,natKey,hav,Pi.single_eq_of_ne hac]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    have hn : ¬ (a.val=c.val ∧ b.val=c.val) := by
      rintro ⟨ha,hb⟩
      exact hab (Fin.ext (ha.trans hb.symm))
    have hg : ¬ entryPredicate ds .left (natKey ⟨c,(i,j)⟩) ⟨a,(x,y)⟩ ⟨b,(v,w)⟩ :=
      fun h => hn ⟨h.1,h.2.1⟩
    exact if_neg hg

theorem formula_right (ds : List (ℕ × ℕ)) (u : UnitIndex ds .right) :
    formula ds .right (natKey u)=coordinateHom ds .right (tupleUnit u) := by
  rcases u with ⟨c,i,j⟩
  ext ⟨a,x,y⟩ ⟨b,v,w⟩
  change (if entryPredicate ds .right (natKey ⟨c,(i,j)⟩) ⟨a,(x,y)⟩ ⟨b,(v,w)⟩ then (1:ℂ) else 0)=
    NormalForm.rightHom (A ds) (B ds) (Pi.single c (Matrix.single i j 1)) _ _
  rw [NormalForm.rightHom_apply]
  by_cases hab : a=b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hac : a=c
    · subst a
      by_cases hy : y=i <;> by_cases hw : w=j <;> by_cases hx : x=v <;>
        simp_all [entryPredicate,natKey,Matrix.kronecker_apply,Matrix.single_apply,Matrix.one_apply,
          Fin.ext_iff,and_left_comm,and_assoc,eq_comm]
    · have hav : a.val≠c.val := fun h => hac (Fin.ext h)
      simp [entryPredicate,natKey,hav,Pi.single_eq_of_ne hac]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    have hn : ¬ (a.val=c.val ∧ b.val=c.val) := by
      rintro ⟨ha,hb⟩
      exact hab (Fin.ext (ha.trans hb.symm))
    have hg : ¬ entryPredicate ds .right (natKey ⟨c,(i,j)⟩) ⟨a,(x,y)⟩ ⟨b,(v,w)⟩ :=
      fun h => hn ⟨h.1,h.2.1⟩
    exact if_neg hg

theorem formula_native (ds : List (ℕ × ℕ)) (u : UnitIndex ds .native) :
    formula ds .native (natKey u)=coordinateHom ds .native (tupleUnit u) := by
  rcases u with ⟨c,i,j⟩
  ext ⟨a,x,y⟩ ⟨b,v,w⟩
  change (if entryPredicate ds .native (natKey ⟨c,(i,j)⟩) ⟨a,(x,y)⟩ ⟨b,(v,w)⟩ then (1:ℂ) else 0)=
    NormalForm.nativeHom (A ds) (B ds)
      (nativeBlockEquiv ds (Pi.single c (Matrix.single i j 1))) _ _
  rw [NormalForm.nativeHom_apply]
  by_cases hab : a=b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hac : a=c
    · subst a
      rw [nativeBlockEquiv_apply,Pi.single_eq_same]
      have hg : ds.getD c.val (0,0) = ds.get c := by simp [List.getD_eq_getElem?_getD]
      simp [entryPredicate,natKey,hg,Matrix.single_apply,Fin.ext_iff,
        Recovery.physical_flat_val,Nat.mul_comm,Nat.add_comm,ite_and,and_left_comm,and_assoc,eq_comm]
    · have hav : a.val≠c.val := fun h => hac (Fin.ext h)
      rw [nativeBlockEquiv_apply]
      simp [entryPredicate,natKey,hav,Pi.single_eq_of_ne hac]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    have hn : ¬ (a.val=c.val ∧ b.val=c.val) := by
      rintro ⟨ha,hb⟩
      exact hab (Fin.ext (ha.trans hb.symm))
    have hg : ¬ entryPredicate ds .native (natKey ⟨c,(i,j)⟩) ⟨a,(x,y)⟩ ⟨b,(v,w)⟩ :=
      fun h => hn ⟨h.1,h.2.1⟩
    exact if_neg hg

theorem formula_unit (ds : List (ℕ × ℕ)) (side : Side) (u : UnitIndex ds side) :
    formula ds side (natKey u)=coordinateHom ds side (tupleUnit u) := by
  cases side
  · exact formula_left ds u
  · exact formula_right ds u
  · exact formula_native ds u

theorem intended_unit (ds : List (ℕ × ℕ)) (side : Side) (u : UnitIndex ds side) :
    (intended ds side (natKey u)).value=physicalHom ds side (tupleUnit u) := by
  rw [intended_value,formula_unit]
  rfl

/-- The matrix entry readout is on the ORIGINAL Fin n carrier. Reindexing is
the proved exact sector/a/b list enumeration, not a cardinality-only choice. -/
theorem RecordCorrect.native_unit {ds : List (ℕ × ℕ)} {side : Side} {r : Record}
    (h : RecordCorrect ds side r) (u : UnitIndex ds side) (hk : r.key=natKey u) :
    (view (dimension ds) r.matrix).value=physicalHom ds side (tupleUnit u) := by
  rw [h.2.2,hk,intended_unit]

def TupleCoordinates (ds : List (ℕ × ℕ)) (side : Side) :
    (UnitIndex ds side → ℂ) ≃ₗ[ℂ] Domain ds side where
  toFun f a i j := f ⟨a,(i,j)⟩
  invFun M u := M u.1 u.2.1 u.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tupleCoordinates_single (ds : List (ℕ × ℕ)) (side : Side) (u : UnitIndex ds side) :
    TupleCoordinates ds side (Pi.single u 1)=tupleUnit u := by
  rcases u with ⟨a,i,j⟩
  funext b v w
  by_cases h : b=a
  · subst b
    simp [TupleCoordinates,tupleUnit,Pi.single_apply,Matrix.single_apply,
      Sigma.mk.inj_iff,Prod.ext_iff,and_left_comm,and_assoc,eq_comm]
  · have hs : (⟨b,(v,w)⟩ : UnitIndex ds side)≠⟨a,(i,j)⟩ := fun he => h (congrArg Sigma.fst he)
    simp [TupleCoordinates,tupleUnit,Pi.single_eq_of_ne h,h,hs,Ne.symm hs]

def DomainBasis (ds : List (ℕ × ℕ)) (side : Side) : Basis (UnitIndex ds side) ℂ (Domain ds side) :=
  (Pi.basisFun ℂ (UnitIndex ds side)).map (TupleCoordinates ds side)
theorem DomainBasis_apply (ds : List (ℕ × ℕ)) (side : Side) (u : UnitIndex ds side) :
    DomainBasis ds side u=tupleUnit u := by
  rw [DomainBasis,Basis.map_apply,Pi.basisFun_apply,tupleCoordinates_single]

theorem Correct.positive_A {d : Data} (h : Correct d) (a : Sector d.sectors) : 0<(d.sectors.get a).1 :=
  (h.1.2.2.1 _ (List.get_mem _ _)).1
theorem Correct.positive_B {d : Data} (h : Correct d) (a : Sector d.sectors) : 0<(d.sectors.get a).2 :=
  (h.1.2.2.1 _ (List.get_mem _ _)).2

theorem Correct.carrier_eq {d : Data} (h : Correct d) : d.carrier=dimension d.sectors := h.1.2.2.2.1
theorem Correct.carrier_positive {d : Data} (h : Correct d) : 0<d.carrier := by
  let a : Sector d.sectors := ⟨0,List.length_pos_iff.mpr h.1.2.1⟩
  let p : Coordinate d.sectors := ⟨a,(⟨0,h.positive_A a⟩,⟨0,h.positive_B a⟩)⟩
  rw [h.carrier_eq]
  exact List.length_pos_of_mem (mem_coordinates d.sectors p)

theorem coordinateHom_injective (ds : List (ℕ × ℕ))
    [∀ a,Nonempty (A ds a)] [∀ a,Nonempty (B ds a)] (side : Side) :
    Function.Injective (coordinateHom ds side) := by
  cases side
  · exact NormalForm.leftHom_injective (A ds) (B ds)
  · exact NormalForm.rightHom_injective (A ds) (B ds)
  · exact (NormalForm.nativeHom_injective (A ds) (B ds)).comp (nativeBlockEquiv ds).injective

theorem physicalHom_injective (ds : List (ℕ × ℕ))
    [∀ a,Nonempty (A ds a)] [∀ a,Nonempty (B ds a)] (side : Side) :
    Function.Injective (physicalHom ds side) :=
  (flatten ds).injective.comp (coordinateHom_injective ds side)

def representedBasis (ds : List (ℕ × ℕ))
    [∀ a,Nonempty (A ds a)] [∀ a,Nonempty (B ds a)] (side : Side) :
    Basis (UnitIndex ds side) ℂ (physicalAlgebra ds side) :=
  (DomainBasis ds side).map
    (AlgEquiv.ofInjective (physicalHom ds side) (physicalHom_injective ds side)).toLinearEquiv

theorem representedBasis_coe (ds : List (ℕ × ℕ))
    [∀ a,Nonempty (A ds a)] [∀ a,Nonempty (B ds a)] (side : Side) (u : UnitIndex ds side) :
    ((representedBasis ds side u : physicalAlgebra ds side) : CMatrix (Fin (dimension ds)) (Fin (dimension ds)))=
      physicalHom ds side (tupleUnit u) := by
  simp only [representedBasis,Basis.map_apply,DomainBasis_apply,AlgEquiv.ofInjective_apply]
  all_goals rfl

def parsedMatrices (d : Data) (side : Side) : Set (CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))) :=
  {M | ∃ r∈d.basis side,M=(view (dimension d.sectors) r.matrix).value}

/-- Full parsed matrix families ARE represented bases, not merely independent
equations about whichever records happened to be present. Order is arbitrary,
keys are complete and unique; positional projector order remains separate. -/
theorem Correct.complete_basis {d : Data} (h : Correct d) (side : Side) :
    ∃ b : Basis (UnitIndex d.sectors side) ℂ (physicalAlgebra d.sectors side),
      Set.range (fun u => ((b u : physicalAlgebra d.sectors side) :
        CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))))=parsedMatrices d side := by
  letI : ∀ a,Nonempty (A d.sectors a) := fun a => ⟨⟨0,h.positive_A a⟩⟩
  letI : ∀ a,Nonempty (B d.sectors a) := fun a => ⟨⟨0,h.positive_B a⟩⟩
  refine ⟨representedBasis d.sectors side,?_⟩
  ext M
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨r,hr,hk,hc⟩ := h.covers side u
    exact ⟨r,hr,(representedBasis_coe d.sectors side u).trans (hc.native_unit u hk).symm⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨u,hu⟩ := h.no_extra side r hr
    exact ⟨u,(representedBasis_coe d.sectors side u).trans
      (((h.2.1 side).2.2 r hr).native_unit u hu.symm).symm⟩

theorem Correct.unique_key {d : Data} (h : Correct d) (side : Side)
    {r s : Record} (hr : r∈d.basis side) (hs : s∈d.basis side) (hk : r.key=s.key) : r=s :=
  List.inj_on_of_nodup_map (h.2.1 side).1 hr hs hk

def indexAt (d : Data) (h : Correct d) (side : Side) (i : Fin (d.basis side).length) :
    UnitIndex d.sectors side :=
  Classical.choose (h.no_extra side ((d.basis side).get i) (List.get_mem _ _))

theorem indexAt_key (d : Data) (h : Correct d) (side : Side) (i : Fin (d.basis side).length) :
    natKey (indexAt d h side i)=((d.basis side).get i).key :=
  Classical.choose_spec (h.no_extra side ((d.basis side).get i) (List.get_mem _ _))

theorem indexAt_bijective (d : Data) (h : Correct d) (side : Side) :
    Function.Bijective (indexAt d h side) := by
  constructor
  · intro i j he
    have hrecords : (d.basis side).Nodup := List.Nodup.of_map _ (h.2.1 side).1
    apply hrecords.injective_get
    apply h.unique_key side (List.get_mem _ _) (List.get_mem _ _)
    exact (indexAt_key d h side i).symm.trans ((congrArg natKey he).trans (indexAt_key d h side j))
  · intro u
    obtain ⟨r,hr,hk,_⟩ := h.covers side u
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    refine ⟨i,natKey_injective ?_⟩
    exact (indexAt_key d h side i).trans ((congrArg Record.key hi).trans hk)

/-- The supplied list itself, in its original order, is a genuine complex
linear basis. In particular the source's column-rank conclusion is earned
without assuming any numerical-rank or commutator-kernel calculation. -/
theorem Correct.ordered_basis {d : Data} (h : Correct d) (side : Side) :
    ∃ b : Basis (Fin (d.basis side).length) ℂ (physicalAlgebra d.sectors side),
      ∀ i,((b i : physicalAlgebra d.sectors side) :
        CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors)))=
          (view (dimension d.sectors) ((d.basis side).get i).matrix).value := by
  letI : ∀ a,Nonempty (A d.sectors a) := fun a => ⟨⟨0,h.positive_A a⟩⟩
  letI : ∀ a,Nonempty (B d.sectors a) := fun a => ⟨⟨0,h.positive_B a⟩⟩
  let e : Fin (d.basis side).length ≃ UnitIndex d.sectors side :=
    Equiv.ofBijective (indexAt d h side) (indexAt_bijective d h side)
  refine ⟨(representedBasis d.sectors side).reindex e.symm,?_⟩
  intro i
  rw [Basis.reindex_apply,representedBasis_coe]
  exact (((h.2.1 side).2.2 _ (List.get_mem _ _)).native_unit (indexAt d h side i)
    (indexAt_key d h side i).symm).symm

theorem expectedKeys_length (ds : List (ℕ × ℕ)) (side : Side) :
    (expectedKeys ds side).length=Fintype.card (UnitIndex ds side) := by
  let e := List.Nodup.getEquivOfForallMemList (indices ds side) (indices_nodup ds side) (mem_indices ds side)
  simpa only [expectedKeys,List.length_map,Fintype.card_fin] using Fintype.card_congr e

theorem Correct.algebra_dimension {d : Data} (h : Correct d) (side : Side) :
    Module.finrank ℂ (physicalAlgebra d.sectors side)=(d.basis side).length := by
  obtain ⟨b,_⟩ := h.complete_basis side
  have hk : (d.basis side).length=Fintype.card (UnitIndex d.sectors side) := by
    calc
      (d.basis side).length=((d.basis side).map Record.key).length := (List.length_map _).symm
      _=(expectedKeys d.sectors side).length := (h.2.1 side).2.1.length_eq
      _=Fintype.card (UnitIndex d.sectors side) := expectedKeys_length _ _
  exact (Module.finrank_eq_card_basis b).trans hk.symm

def parsedAlgebra (d : Data) (side : Side) := Algebra.adjoin ℂ (parsedMatrices d side)

theorem adjoin_basis {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    (S : Subalgebra ℂ (CMatrix ι ι)) (b : Basis η ℂ S) :
    Algebra.adjoin ℂ (Set.range (fun u => ((b u : S) : CMatrix ι ι)))=S := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro M ⟨u,rfl⟩
    exact (b u).property
  · intro M hM
    have he : ∑ u,b.repr ⟨M,hM⟩ u • ((b u : S) : CMatrix ι ι)=M := by
      simpa only [map_sum,map_smul] using
        congrArg (S.val : S → CMatrix ι ι) (b.sum_repr ⟨M,hM⟩)
    rw [← he]
    apply Subalgebra.sum_mem
    intro u _
    have hu : ((b u : S) : CMatrix ι ι) ∈ Set.range (fun v => ((b v : S) : CMatrix ι ι)) := ⟨u,rfl⟩
    exact (Algebra.adjoin ℂ (Set.range (fun v => ((b v : S) : CMatrix ι ι)))).smul_mem
      (Algebra.subset_adjoin (R := ℂ) hu) _

theorem Correct.parsed_algebra {d : Data} (h : Correct d) (side : Side) :
    parsedAlgebra d side=physicalAlgebra d.sectors side := by
  obtain ⟨b,hb⟩ := h.complete_basis side
  change Algebra.adjoin ℂ (parsedMatrices d side)=_
  rw [← hb]
  exact adjoin_basis _ b

/-- Exact ambient commutator constraints of the supplied record list. This
identifies the mathematical kernel readout; it is not a SymPy rank claim. -/
theorem commutes_records_iff (d : Data) (side : Side)
    (H : CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))) :
    (∀ r∈d.basis side,(view (dimension d.sectors) r.matrix).value*H=
      H*(view (dimension d.sectors) r.matrix).value) ↔
      H∈Subalgebra.centralizer ℂ (parsedAlgebra d side : Set _) := by
  constructor
  · intro hc
    have hle : parsedAlgebra d side≤Subalgebra.centralizer ℂ ({H} : Set _) := by
      apply Algebra.adjoin_le
      rintro M ⟨r,hr,rfl⟩
      change ∀ N ∈ ({H} : Set _), N * (view (dimension d.sectors) r.matrix).value =
        (view (dimension d.sectors) r.matrix).value * N
      intro N hN
      have he : N=H := Set.mem_singleton_iff.mp hN
      subst N
      exact (hc r hr).symm
    rw [Subalgebra.mem_centralizer_iff ℂ]
    intro M hM
    exact (((Subalgebra.mem_centralizer_iff ℂ).mp (hle hM)) H (Set.mem_singleton H)).symm
  · intro hc r hr
    exact ((Subalgebra.mem_centralizer_iff ℂ).mp hc) _ (Algebra.subset_adjoin (R := ℂ) ⟨r,hr,rfl⟩)

theorem center_records_iff (d : Data) (side : Side) (M : parsedAlgebra d side) :
    M∈Subalgebra.center ℂ (parsedAlgebra d side) ↔
      ∀ r∈d.basis side,(view (dimension d.sectors) r.matrix).value*(M : CMatrix _ _)=
        (M : CMatrix _ _)*(view (dimension d.sectors) r.matrix).value := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hc r hr
    exact congrArg (fun N : parsedAlgebra d side => N.val)
      (hc ⟨_,Algebra.subset_adjoin (R := ℂ) ⟨r,hr,rfl⟩⟩)
  · intro hc N
    apply Subtype.ext
    exact ((Subalgebra.mem_centralizer_iff ℂ).mp ((commutes_records_iff d side (M : CMatrix _ _)).mp hc)) (N : CMatrix _ _) N.property

def baseAlgebra (ds : List (ℕ × ℕ)) : Side → Subalgebra ℂ (CMatrix (Coordinate ds) (Coordinate ds))
  | .left => NormalForm.leftAlgebra (A ds) (B ds)
  | .right => NormalForm.rightAlgebra (A ds) (B ds)
  | .native => (NormalForm.nativeHom (A ds) (B ds)).range

theorem physical_eq_map (ds : List (ℕ × ℕ)) (side : Side) :
    physicalAlgebra ds side=(baseAlgebra ds side).map (flatten ds).toAlgHom := by
  cases side
  · ext M
    constructor
    · rintro ⟨O,rfl⟩
      exact ⟨NormalForm.leftHom (A ds) (B ds) O,⟨O,rfl⟩,rfl⟩
    · rintro ⟨_,⟨O,rfl⟩,rfl⟩
      exact ⟨O,rfl⟩
  · ext M
    constructor
    · rintro ⟨O,rfl⟩
      exact ⟨NormalForm.rightHom (A ds) (B ds) O,⟨O,rfl⟩,rfl⟩
    · rintro ⟨_,⟨O,rfl⟩,rfl⟩
      exact ⟨O,rfl⟩
  · ext M
    constructor
    · rintro ⟨O,rfl⟩
      exact ⟨NormalForm.nativeHom (A ds) (B ds) (nativeBlockEquiv ds O),⟨_,rfl⟩,rfl⟩
    · rintro ⟨_,⟨O,rfl⟩,rfl⟩
      refine ⟨(nativeBlockEquiv ds).symm O,?_⟩
      change flatten ds (NormalForm.nativeHom (A ds) (B ds)
        (nativeBlockEquiv ds ((nativeBlockEquiv ds).symm O)))=flatten ds (NormalForm.nativeHom (A ds) (B ds) O)
      rw [AlgEquiv.apply_symm_apply]

/-- Only transport through an explicitly constructed algebra equivalence.
No new commutant classification theorem is asserted here. -/
theorem centralizer_map {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : CMatrix X X ≃ₐ[ℂ] CMatrix Y Y) (S : Subalgebra ℂ (CMatrix X X)) :
    Subalgebra.centralizer ℂ (S.map e.toAlgHom : Set _)=
      (Subalgebra.centralizer ℂ (S : Set _)).map e.toAlgHom := by
  ext M
  constructor
  · intro hc
    refine ⟨e.symm M,?_,e.apply_symm_apply M⟩
    rw [Subalgebra.mem_centralizer_iff ℂ] at hc
    change ∀ N ∈ S, N * e.symm M = e.symm M * N
    intro N hN
    apply e.injective
    simpa only [map_mul,AlgEquiv.apply_symm_apply] using hc (e N) ⟨N,hN,rfl⟩
  · rintro ⟨N,hN,rfl⟩
    change ∀ P ∈ S, P * N = N * P at hN
    rw [Subalgebra.mem_centralizer_iff ℂ]
    rintro _ ⟨P,hP,rfl⟩
    simpa only [map_mul] using congrArg e (hN P hP)

theorem physical_centralizer_left (ds : List (ℕ × ℕ))
    [∀ a,Nonempty (A ds a)] [∀ a,Nonempty (B ds a)] :
    Subalgebra.centralizer ℂ (physicalAlgebra ds .left : Set _)=physicalAlgebra ds .right := by
  rw [physical_eq_map ds .left,centralizer_map]
  change (Subalgebra.centralizer ℂ (NormalForm.leftAlgebra (A ds) (B ds) : Set (CMatrix (Coordinate ds) (Coordinate ds)))).map _=_
  rw [NormalForm.centralizer_left]
  exact (physical_eq_map ds .right).symm

theorem physical_centralizer_right (ds : List (ℕ × ℕ))
    [∀ a,Nonempty (A ds a)] [∀ a,Nonempty (B ds a)] :
    Subalgebra.centralizer ℂ (physicalAlgebra ds .right : Set _)=physicalAlgebra ds .left := by
  rw [physical_eq_map ds .right,centralizer_map]
  change (Subalgebra.centralizer ℂ (NormalForm.rightAlgebra (A ds) (B ds) : Set (CMatrix (Coordinate ds) (Coordinate ds)))).map _=_
  rw [NormalForm.centralizer_right]
  exact (physical_eq_map ds .left).symm

theorem physical_generation (ds : List (ℕ × ℕ)) :
    physicalAlgebra ds .left ⊔ physicalAlgebra ds .right=physicalAlgebra ds .native := by
  rw [physical_eq_map ds .left,physical_eq_map ds .right,physical_eq_map ds .native,
    ← Algebra.map_sup]
  change (NormalForm.leftAlgebra (A ds) (B ds) ⊔ NormalForm.rightAlgebra (A ds) (B ds)).map _=_
  rw [NormalForm.left_sup_right]
  rfl

/-- Generic center transport, preserving actual multiplication and scalars. -/
def centerEquiv {X Y : Type*} [Ring X] [Ring Y] [Algebra ℂ X] [Algebra ℂ Y] (e : X ≃ₐ[ℂ] Y) :
    Subalgebra.center ℂ X ≃ₗ[ℂ] Subalgebra.center ℂ Y where
  toFun z := ⟨e z,by
    rw [Subalgebra.mem_center_iff]
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    simpa only [map_mul] using congrArg e ((Subalgebra.mem_center_iff.mp z.property) a)⟩
  invFun z := ⟨e.symm z,by
    rw [Subalgebra.mem_center_iff]
    intro b
    obtain ⟨a,rfl⟩ := e.symm.surjective b
    simpa only [map_mul] using congrArg e.symm ((Subalgebra.mem_center_iff.mp z.property) a)⟩
  left_inv z := by apply Subtype.ext; exact e.symm_apply_apply z
  right_inv z := by apply Subtype.ext; exact e.apply_symm_apply z
  map_add' z w := by apply Subtype.ext; exact e.map_add _ _
  map_smul' c z := by
    apply Subtype.ext
    exact e.toLinearMap.map_smul c (z : X)

theorem physical_center_dimension (ds : List (ℕ × ℕ))
    [∀ a,Nonempty (A ds a)] [∀ a,Nonempty (B ds a)] (side : Side) :
    Module.finrank ℂ (Subalgebra.center ℂ (physicalAlgebra ds side))=ds.length := by
  rw [physical_eq_map]
  let e := Subalgebra.equivMapOfInjective (baseAlgebra ds side) (flatten ds).toAlgHom (flatten ds).injective
  rw [← (centerEquiv e).finrank_eq]
  cases side
  · exact (NormalForm.finrank_left_center (A ds) (B ds)).trans (Fintype.card_fin _)
  · exact (NormalForm.finrank_right_center (A ds) (B ds)).trans (Fintype.card_fin _)
  · change Module.finrank ℂ (Subalgebra.center ℂ ((NormalForm.nativeHom (A ds) (B ds)).range))=_
    rw [NormalForm.finrank_center_eq_ambient,← NormalForm.left_center_eq_native_center,
      ← NormalForm.finrank_center_eq_ambient,NormalForm.finrank_left_center,Fintype.card_fin]

theorem Correct.mutual_commutants {d : Data} (h : Correct d) :
    Subalgebra.centralizer ℂ (parsedAlgebra d .left : Set (CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))))=parsedAlgebra d .right ∧
    Subalgebra.centralizer ℂ (parsedAlgebra d .right : Set (CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))))=parsedAlgebra d .left := by
  letI : ∀ a,Nonempty (A d.sectors a) := fun a => ⟨⟨0,h.positive_A a⟩⟩
  letI : ∀ a,Nonempty (B d.sectors a) := fun a => ⟨⟨0,h.positive_B a⟩⟩
  rw [h.parsed_algebra .left,h.parsed_algebra .right]
  exact ⟨physical_centralizer_left d.sectors,physical_centralizer_right d.sectors⟩

theorem Correct.full_ambient_commutant {d : Data} (h : Correct d)
    (H : CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))) :
    ((∀ r∈d.left,(view (dimension d.sectors) r.matrix).value*H=
        H*(view (dimension d.sectors) r.matrix).value) ↔ H∈parsedAlgebra d .right) ∧
    ((∀ r∈d.right,(view (dimension d.sectors) r.matrix).value*H=
        H*(view (dimension d.sectors) r.matrix).value) ↔ H∈parsedAlgebra d .left) := by
  constructor
  · have he := commutes_records_iff d .left H
    rw [h.mutual_commutants.1] at he
    exact he
  · have he := commutes_records_iff d .right H
    rw [h.mutual_commutants.2] at he
    exact he

theorem Correct.native_generated {d : Data} (h : Correct d) :
    parsedAlgebra d .left ⊔ parsedAlgebra d .right=parsedAlgebra d .native := by
  rw [h.parsed_algebra .left,h.parsed_algebra .right,h.parsed_algebra .native]
  exact physical_generation d.sectors

theorem Correct.centers {d : Data} (h : Correct d) (side : Side) :
    Module.finrank ℂ (Subalgebra.center ℂ (parsedAlgebra d side))=d.sectors.length := by
  letI : ∀ a,Nonempty (A d.sectors a) := fun a => ⟨⟨0,h.positive_A a⟩⟩
  letI : ∀ a,Nonempty (B d.sectors a) := fun a => ⟨⟨0,h.positive_B a⟩⟩
  rw [h.parsed_algebra]
  exact physical_center_dimension d.sectors side

theorem Correct.commutant_dimensions {d : Data} (h : Correct d) :
    Module.finrank ℂ (Subalgebra.centralizer ℂ (parsedAlgebra d .left : Set (CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors)))))=d.right.length ∧
    Module.finrank ℂ (Subalgebra.centralizer ℂ (parsedAlgebra d .right : Set (CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors)))))=d.left.length := by
  rw [h.mutual_commutants.1,h.mutual_commutants.2,h.parsed_algebra .left,h.parsed_algebra .right]
  exact ⟨h.algebra_dimension .right,h.algebra_dimension .left⟩

def leftIndex {ds : List (ℕ × ℕ)} (u : UnitIndex ds .native) : UnitIndex ds .left :=
  ⟨u.1,((finProdFinEquiv.symm u.2.1 : A ds u.1 × B ds u.1).1,
    (finProdFinEquiv.symm u.2.2 : A ds u.1 × B ds u.1).1)⟩
def rightIndex {ds : List (ℕ × ℕ)} (u : UnitIndex ds .native) : UnitIndex ds .right :=
  ⟨u.1,((finProdFinEquiv.symm u.2.1 : A ds u.1 × B ds u.1).2,
    (finProdFinEquiv.symm u.2.2 : A ds u.1 × B ds u.1).2)⟩

theorem factor_indices {ds : List (ℕ × ℕ)} (u : UnitIndex ds .native) :
    (natKey (leftIndex u)).row=u.2.1.val/(ds.get u.1).2 ∧
    (natKey (leftIndex u)).column=u.2.2.val/(ds.get u.1).2 ∧
    (natKey (rightIndex u)).row=u.2.1.val%(ds.get u.1).2 ∧
    (natKey (rightIndex u)).column=u.2.2.val%(ds.get u.1).2 := ⟨rfl,rfl,rfl,rfl⟩

theorem nativeBlockEquiv_unit {ds : List (ℕ × ℕ)} (u : UnitIndex ds .native) :
    nativeBlockEquiv ds (tupleUnit u)=Pi.single u.1
      (Matrix.single (finProdFinEquiv.symm u.2.1 : A ds u.1 × B ds u.1)
        (finProdFinEquiv.symm u.2.2 : A ds u.1 × B ds u.1) 1) := by
  rcases u with ⟨a,i,j⟩
  funext b
  ext x y
  rw [nativeBlockEquiv_apply]
  by_cases h : b=a
  · subst b
    simp only [tupleUnit,Pi.single_eq_same]
    exact congrFun (congrFun
      (Matrix.submatrix_single_equiv finProdFinEquiv finProdFinEquiv i j (1:ℂ)) x) y
  · simp only [tupleUnit,Pi.single_eq_of_ne h,Matrix.zero_apply]

theorem physical_factorization (ds : List (ℕ × ℕ)) (u : UnitIndex ds .native) :
    physicalHom ds .left (tupleUnit (leftIndex u))*physicalHom ds .right (tupleUnit (rightIndex u))=
      physicalHom ds .native (tupleUnit u) := by
  have hc : coordinateHom ds .left (tupleUnit (leftIndex u))*coordinateHom ds .right (tupleUnit (rightIndex u))=
      coordinateHom ds .native (tupleUnit u) := by
    change NormalForm.leftHom (A ds) (B ds) (tupleUnit (leftIndex u))*
      NormalForm.rightHom (A ds) (B ds) (tupleUnit (rightIndex u))=
        NormalForm.nativeHom (A ds) (B ds) (nativeBlockEquiv ds (tupleUnit u))
    rw [nativeBlockEquiv_unit]
    exact NormalForm.factor_units (A ds) (B ds) u.1 _ _ _ _ 1
  simpa only [map_mul] using congrArg (flatten ds) hc

/-- Every supplied native matrix is the product of the corresponding SAME
decoded left/right matrices at quotient/remainder keys, on the original carrier. -/
theorem Correct.native_products {d : Data} (h : Correct d) (u : UnitIndex d.sectors .native) :
    ∃ l∈d.left,∃ r∈d.right,∃ n∈d.native,
      l.key=natKey (leftIndex u) ∧ r.key=natKey (rightIndex u) ∧ n.key=natKey u ∧
      (view (dimension d.sectors) l.matrix).value*(view (dimension d.sectors) r.matrix).value=
        (view (dimension d.sectors) n.matrix).value := by
  obtain ⟨l,hl,hkl,hcl⟩ := h.covers .left (leftIndex u)
  obtain ⟨r,hr,hkr,hcr⟩ := h.covers .right (rightIndex u)
  obtain ⟨n,hn,hkn,hcn⟩ := h.covers .native u
  refine ⟨l,hl,r,hr,n,hn,hkl,hkr,hkn,?_⟩
  rw [hcl.native_unit _ hkl,hcr.native_unit _ hkr,hcn.native_unit _ hkn]
  exact physical_factorization d.sectors u

theorem Correct.bases_commute {d : Data} (h : Correct d) (l r : Record)
    (hl : l∈d.left) (hr : r∈d.right) :
    (view (dimension d.sectors) l.matrix).value*(view (dimension d.sectors) r.matrix).value=
      (view (dimension d.sectors) r.matrix).value*(view (dimension d.sectors) l.matrix).value := by
  have hL : (view (dimension d.sectors) l.matrix).value∈parsedAlgebra d .left :=
    Algebra.subset_adjoin (R := ℂ) ⟨l,hl,rfl⟩
  have hR : (view (dimension d.sectors) r.matrix).value∈parsedAlgebra d .right :=
    Algebra.subset_adjoin (R := ℂ) ⟨r,hr,rfl⟩
  rw [← h.mutual_commutants.1] at hR
  exact ((Subalgebra.mem_centralizer_iff ℂ).mp hR) _ hL

theorem projector_value (ds : List (ℕ × ℕ)) (a : Sector ds) :
    (projector ds a.val).value=flatten ds (NormalForm.sectorProjector (A ds) (B ds) a) := by
  ext i j
  rw [flatten_entry]
  change (if i=j ∧ ((coordinates ds).get i).1.val=a.val then ExactScalar.one else ExactScalar.zero).value=
    Matrix.diagonal (fun p : Coordinate ds => if p.1=a then (1:ℂ) else 0)
      (coordinateEquiv ds i) (coordinateEquiv ds j)
  by_cases hij : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,coordinateEquiv_apply]
    by_cases ha : ((coordinates ds).get i).1.val=a.val
    · have he : ((coordinates ds).get i).1=a := Fin.ext ha
      simp only [ha,he,true_and,if_true,ExactScalar.value_one]
    · have he : ((coordinates ds).get i).1≠a := fun h => ha (congrArg Fin.val h)
      simp only [ha,he,and_false,if_false,ExactScalar.value_zero]
  · have he : coordinateEquiv ds i≠coordinateEquiv ds j := fun h => hij ((coordinateEquiv ds).injective h)
    rw [Matrix.diagonal_apply_ne _ he]
    have hp : ¬ (i=j ∧ ((coordinates ds).get i).1.val=a.val) := fun h => hij h.1
    simp only [if_neg hp,ExactScalar.value_zero]

def suppliedProjector (d : Data) (h : Correct d) (a : Sector d.sectors) :
    CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors)) :=
  (view (dimension d.sectors) (d.projectors.get ⟨a.val,by
    rw [h.1.2.2.2.2]
    exact a.isLt⟩)).value

theorem Correct.projector_return {d : Data} (h : Correct d) (a : Sector d.sectors) :
    suppliedProjector d h a=flatten d.sectors (NormalForm.sectorProjector (A d.sectors) (B d.sectors) a) := by
  have ha : a.val<d.projectors.length := by rw [h.1.2.2.2.2]; exact a.isLt
  have hall := List.forall_mem_zipIdx'.mp h.2.2
  have hp := hall a.val ha
  change (view (dimension d.sectors) (d.projectors.get ⟨a.val,ha⟩)).value=_
  exact hp.2.2.trans (projector_value d.sectors a)

theorem Correct.projector_hermitian {d : Data} (h : Correct d) (a : Sector d.sectors) :
    (suppliedProjector d h a).IsHermitian := by
  change (suppliedProjector d h a)ᴴ=suppliedProjector d h a
  rw [h.projector_return,← flatten_adjoint]
  exact congrArg (flatten d.sectors) (NormalForm.sectorProjector_hermitian (A d.sectors) (B d.sectors) a)

theorem Correct.projector_mul {d : Data} (h : Correct d) (a b : Sector d.sectors) :
    suppliedProjector d h a*suppliedProjector d h b=
      if a=b then suppliedProjector d h a else 0 := by
  rw [h.projector_return a,h.projector_return b,← map_mul,NormalForm.sectorProjector_mul]
  by_cases hab : a=b
  · rw [if_pos hab,if_pos hab]
  · rw [if_neg hab,if_neg hab,map_zero]

theorem Correct.projector_sum {d : Data} (h : Correct d) :
    ∑ a,suppliedProjector d h a=1 := by
  calc
    ∑ a,suppliedProjector d h a = flatten d.sectors (∑ a,NormalForm.sectorProjector (A d.sectors) (B d.sectors) a) := by
      simp only [map_sum,h.projector_return]
    _=1 := by rw [NormalForm.sectorProjector_sum,map_one]

theorem Correct.pinching {d : Data} (h : Correct d)
    (M : CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))) :
    ∑ a,suppliedProjector d h a*M*suppliedProjector d h a=
      flatten d.sectors (pinching Sigma.fst ((flatten d.sectors).symm M)) := by
  calc
    ∑ a,suppliedProjector d h a*M*suppliedProjector d h a =
        flatten d.sectors (∑ a,NormalForm.sectorProjector (A d.sectors) (B d.sectors) a*
          ((flatten d.sectors).symm M)*NormalForm.sectorProjector (A d.sectors) (B d.sectors) a) := by
      simp only [map_sum,map_mul,AlgEquiv.apply_symm_apply,h.projector_return]
    _=_ := by rw [NormalForm.sectorProjector_pinching]

/-- Pinching at EVERY supplied ambient complex matrix, including the n²
ambient units checked by the source, with its exact sector-entry readout. -/
theorem Correct.pinching_entry {d : Data} (h : Correct d)
    (M : CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors)))
    (i j : Fin (dimension d.sectors)) :
    (∑ a,suppliedProjector d h a*M*suppliedProjector d h a) i j=
      if ((coordinates d.sectors).get i).1.val=((coordinates d.sectors).get j).1.val then M i j else 0 := by
  rw [h.pinching,flatten_entry]
  change (if (coordinateEquiv d.sectors i).1=(coordinateEquiv d.sectors j).1 then
    ((flatten d.sectors).symm M) (coordinateEquiv d.sectors i) (coordinateEquiv d.sectors j) else 0)=_
  have he : ((flatten d.sectors).symm M) (coordinateEquiv d.sectors i) (coordinateEquiv d.sectors j)=M i j := by
    exact congrArg (fun N => N i j) ((flatten d.sectors).apply_symm_apply M)
  rw [he,coordinateEquiv_apply,coordinateEquiv_apply]
  simp only [Fin.ext_iff]

/-- Parsed coefficient denotation remains coupled to the SAME accepted record
and its checked shape, independently of the NormalForm comparison matrix. -/
theorem RecordDenotes.matrix_return {raw : Json} {ds : List (ℕ × ℕ)} {side : Side} {r : Record}
    (hd : RecordDenotes raw r) (hc : RecordCorrect ds side r) :
    ∃ m,R.HasField raw "matrix" m ∧ MatrixOnDenotes m (view (dimension ds) r.matrix) := by
  obtain ⟨m,hm,hmd⟩ := hd.2
  exact ⟨m,hm,Recovery.view_denotes hmd hc.1 hc.2.1⟩

theorem check_rejects_header {d : Data} (h : ¬ header d) : check d=false := by simp [check,h]
theorem check_rejects_empty {d : Data} (h : d.sectors=[]) : check d=false := by
  apply check_rejects_header
  intro hh
  exact hh.2.1 h
theorem check_rejects_zero_factor {d : Data} (p : ℕ × ℕ) (hp : p∈d.sectors)
    (hz : p.1=0 ∨ p.2=0) : check d=false := by
  apply check_rejects_header
  intro hh
  have hpos := hh.2.2.1 p hp
  rcases hz with ha | hb
  · omega
  · omega

/-- Family-level native return. Algebra and center conclusions are proved
from the accepted entry comparisons and exhaustive key coverage. They are
never fields in decoded Data or assumptions on a source-to-target record. -/
theorem accepts_native {raw : Json} (ha : accepts raw=true) :
    ∃ d,∃ hc : Correct d,Denotes raw d ∧
      (∀ side,∃ b : Basis (UnitIndex d.sectors side) ℂ (physicalAlgebra d.sectors side),
        Set.range (fun u => ((b u : physicalAlgebra d.sectors side) :
          CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))))=parsedMatrices d side) ∧
      (∀ side,Module.finrank ℂ (parsedAlgebra d side)=(d.basis side).length) ∧
      Subalgebra.centralizer ℂ (parsedAlgebra d .left : Set (CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))))=parsedAlgebra d .right ∧
      Subalgebra.centralizer ℂ (parsedAlgebra d .right : Set (CMatrix (Fin (dimension d.sectors)) (Fin (dimension d.sectors))))=parsedAlgebra d .left ∧
      parsedAlgebra d .left ⊔ parsedAlgebra d .right=parsedAlgebra d .native ∧
      (∀ side,Module.finrank ℂ (Subalgebra.center ℂ (parsedAlgebra d side))=d.sectors.length) ∧
      (∀ a,(suppliedProjector d hc a).IsHermitian) ∧
      (∑ a,suppliedProjector d hc a)=1 := by
  obtain ⟨d,hd,hc⟩ := accepts_sound ha
  refine ⟨d,hc,hd,hc.complete_basis,?_,hc.mutual_commutants.1,hc.mutual_commutants.2,
    hc.native_generated,hc.centers,hc.projector_hermitian,hc.projector_sum⟩
  intro side
  rw [hc.parsed_algebra]
  exact hc.algebra_dimension side

end
end SixBirdsQGGR.Certificate.NormalFormRecord




/- P4166 ACTUAL ORIGINAL P7 AST TRANSCRIPTION. Source-only; no scientific
checker/generator/compiler was invoked. Append after NormalFormRecords in
the SAME new owner. Every raw field/array comes from the pinned certificate
bytes, not from the expected native units. -/
namespace SixBirdsQGGR.Certificate.NormalFormRecord.Original
open Lean Module

-- Actual certificate SHA256 e96c17202cc35b490e7b5f8091af6e1748fd6aba38c7e9a93fcb649d2c06731e
def sectorDimensions : List (ℕ × ℕ) := [(2,2),(1,2),(2,1)]

def left001 : Record := ⟨⟨0,0,0⟩,⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft001 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left001 : record? rawLeft001=some left001 := by decide +kernel
theorem checked_left001 : recordCheck sectorDimensions .left left001=true := by decide +kernel

def left002 : Record := ⟨⟨0,0,1⟩,⟨8,8,[⟨0,2,⟨1,0,0,0⟩⟩, ⟨1,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft002 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left002 : record? rawLeft002=some left002 := by decide +kernel
theorem checked_left002 : recordCheck sectorDimensions .left left002=true := by decide +kernel

def left003 : Record := ⟨⟨0,1,0⟩,⟨8,8,[⟨2,0,⟨1,0,0,0⟩⟩, ⟨3,1,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft003 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left003 : record? rawLeft003=some left003 := by decide +kernel
theorem checked_left003 : recordCheck sectorDimensions .left left003=true := by decide +kernel

def left004 : Record := ⟨⟨0,1,1⟩,⟨8,8,[⟨2,2,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft004 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left004 : record? rawLeft004=some left004 := by decide +kernel
theorem checked_left004 : recordCheck sectorDimensions .left left004=true := by decide +kernel

def left005 : Record := ⟨⟨1,0,0⟩,⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩, ⟨5,5,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft005 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 4,0⟩, .num ⟨.ofNat 4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 5,0⟩, .num ⟨.ofNat 5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left005 : record? rawLeft005=some left005 := by decide +kernel
theorem checked_left005 : recordCheck sectorDimensions .left left005=true := by decide +kernel

def left006 : Record := ⟨⟨2,0,0⟩,⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft006 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 6,0⟩, .num ⟨.ofNat 6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left006 : record? rawLeft006=some left006 := by decide +kernel
theorem checked_left006 : recordCheck sectorDimensions .left left006=true := by decide +kernel

def left007 : Record := ⟨⟨2,0,1⟩,⟨8,8,[⟨6,7,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft007 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 6,0⟩, .num ⟨.ofNat 7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left007 : record? rawLeft007=some left007 := by decide +kernel
theorem checked_left007 : recordCheck sectorDimensions .left left007=true := by decide +kernel

def left008 : Record := ⟨⟨2,1,0⟩,⟨8,8,[⟨7,6,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft008 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 7,0⟩, .num ⟨.ofNat 6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left008 : record? rawLeft008=some left008 := by decide +kernel
theorem checked_left008 : recordCheck sectorDimensions .left left008=true := by decide +kernel

def left009 : Record := ⟨⟨2,1,1⟩,⟨8,8,[⟨7,7,⟨1,0,0,0⟩⟩]⟩⟩
def rawLeft009 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 7,0⟩, .num ⟨.ofNat 7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_left009 : record? rawLeft009=some left009 := by decide +kernel
theorem checked_left009 : recordCheck sectorDimensions .left left009=true := by decide +kernel

def leftRecords : List Record := [left001, left002, left003, left004, left005, left006, left007, left008, left009]
def rawLeftRecords : List Json := [rawLeft001, rawLeft002, rawLeft003, rawLeft004, rawLeft005, rawLeft006, rawLeft007, rawLeft008, rawLeft009]
theorem graph_left : List.Forall₂ RecordDenotes rawLeftRecords leftRecords := by
  exact List.Forall₂.cons (record_sound decode_left001) (List.Forall₂.cons (record_sound decode_left002) (List.Forall₂.cons (record_sound decode_left003) (List.Forall₂.cons (record_sound decode_left004) (List.Forall₂.cons (record_sound decode_left005) (List.Forall₂.cons (record_sound decode_left006) (List.Forall₂.cons (record_sound decode_left007) (List.Forall₂.cons (record_sound decode_left008) (List.Forall₂.cons (record_sound decode_left009) (List.Forall₂.nil)))))))))

def right001 : Record := ⟨⟨0,0,0⟩,⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨2,2,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight001 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right001 : record? rawRight001=some right001 := by decide +kernel
theorem checked_right001 : recordCheck sectorDimensions .right right001=true := by decide +kernel

def right002 : Record := ⟨⟨0,0,1⟩,⟨8,8,[⟨0,1,⟨1,0,0,0⟩⟩, ⟨2,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight002 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right002 : record? rawRight002=some right002 := by decide +kernel
theorem checked_right002 : recordCheck sectorDimensions .right right002=true := by decide +kernel

def right003 : Record := ⟨⟨0,1,0⟩,⟨8,8,[⟨1,0,⟨1,0,0,0⟩⟩, ⟨3,2,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight003 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right003 : record? rawRight003=some right003 := by decide +kernel
theorem checked_right003 : recordCheck sectorDimensions .right right003=true := by decide +kernel

def right004 : Record := ⟨⟨0,1,1⟩,⟨8,8,[⟨1,1,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight004 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right004 : record? rawRight004=some right004 := by decide +kernel
theorem checked_right004 : recordCheck sectorDimensions .right right004=true := by decide +kernel

def right005 : Record := ⟨⟨1,0,0⟩,⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight005 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 4,0⟩, .num ⟨.ofNat 4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right005 : record? rawRight005=some right005 := by decide +kernel
theorem checked_right005 : recordCheck sectorDimensions .right right005=true := by decide +kernel

def right006 : Record := ⟨⟨1,0,1⟩,⟨8,8,[⟨4,5,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight006 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 4,0⟩, .num ⟨.ofNat 5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right006 : record? rawRight006=some right006 := by decide +kernel
theorem checked_right006 : recordCheck sectorDimensions .right right006=true := by decide +kernel

def right007 : Record := ⟨⟨1,1,0⟩,⟨8,8,[⟨5,4,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight007 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 5,0⟩, .num ⟨.ofNat 4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right007 : record? rawRight007=some right007 := by decide +kernel
theorem checked_right007 : recordCheck sectorDimensions .right right007=true := by decide +kernel

def right008 : Record := ⟨⟨1,1,1⟩,⟨8,8,[⟨5,5,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight008 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 5,0⟩, .num ⟨.ofNat 5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right008 : record? rawRight008=some right008 := by decide +kernel
theorem checked_right008 : recordCheck sectorDimensions .right right008=true := by decide +kernel

def right009 : Record := ⟨⟨2,0,0⟩,⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩, ⟨7,7,⟨1,0,0,0⟩⟩]⟩⟩
def rawRight009 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 6,0⟩, .num ⟨.ofNat 6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 7,0⟩, .num ⟨.ofNat 7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_right009 : record? rawRight009=some right009 := by decide +kernel
theorem checked_right009 : recordCheck sectorDimensions .right right009=true := by decide +kernel

def rightRecords : List Record := [right001, right002, right003, right004, right005, right006, right007, right008, right009]
def rawRightRecords : List Json := [rawRight001, rawRight002, rawRight003, rawRight004, rawRight005, rawRight006, rawRight007, rawRight008, rawRight009]
theorem graph_right : List.Forall₂ RecordDenotes rawRightRecords rightRecords := by
  exact List.Forall₂.cons (record_sound decode_right001) (List.Forall₂.cons (record_sound decode_right002) (List.Forall₂.cons (record_sound decode_right003) (List.Forall₂.cons (record_sound decode_right004) (List.Forall₂.cons (record_sound decode_right005) (List.Forall₂.cons (record_sound decode_right006) (List.Forall₂.cons (record_sound decode_right007) (List.Forall₂.cons (record_sound decode_right008) (List.Forall₂.cons (record_sound decode_right009) (List.Forall₂.nil)))))))))

def native001 : Record := ⟨⟨0,0,0⟩,⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative001 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native001 : record? rawNative001=some native001 := by decide +kernel
theorem checked_native001 : recordCheck sectorDimensions .native native001=true := by decide +kernel

def native002 : Record := ⟨⟨0,0,1⟩,⟨8,8,[⟨0,1,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative002 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native002 : record? rawNative002=some native002 := by decide +kernel
theorem checked_native002 : recordCheck sectorDimensions .native native002=true := by decide +kernel

def native003 : Record := ⟨⟨0,0,2⟩,⟨8,8,[⟨0,2,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative003 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 2,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native003 : record? rawNative003=some native003 := by decide +kernel
theorem checked_native003 : recordCheck sectorDimensions .native native003=true := by decide +kernel

def native004 : Record := ⟨⟨0,0,3⟩,⟨8,8,[⟨0,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative004 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 3,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native004 : record? rawNative004=some native004 := by decide +kernel
theorem checked_native004 : recordCheck sectorDimensions .native native004=true := by decide +kernel

def native005 : Record := ⟨⟨0,1,0⟩,⟨8,8,[⟨1,0,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative005 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native005 : record? rawNative005=some native005 := by decide +kernel
theorem checked_native005 : recordCheck sectorDimensions .native native005=true := by decide +kernel

def native006 : Record := ⟨⟨0,1,1⟩,⟨8,8,[⟨1,1,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative006 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native006 : record? rawNative006=some native006 := by decide +kernel
theorem checked_native006 : recordCheck sectorDimensions .native native006=true := by decide +kernel

def native007 : Record := ⟨⟨0,1,2⟩,⟨8,8,[⟨1,2,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative007 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 2,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native007 : record? rawNative007=some native007 := by decide +kernel
theorem checked_native007 : recordCheck sectorDimensions .native native007=true := by decide +kernel

def native008 : Record := ⟨⟨0,1,3⟩,⟨8,8,[⟨1,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative008 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 3,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native008 : record? rawNative008=some native008 := by decide +kernel
theorem checked_native008 : recordCheck sectorDimensions .native native008=true := by decide +kernel

def native009 : Record := ⟨⟨0,2,0⟩,⟨8,8,[⟨2,0,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative009 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 2,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native009 : record? rawNative009=some native009 := by decide +kernel
theorem checked_native009 : recordCheck sectorDimensions .native native009=true := by decide +kernel

def native010 : Record := ⟨⟨0,2,1⟩,⟨8,8,[⟨2,1,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative010 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 2,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native010 : record? rawNative010=some native010 := by decide +kernel
theorem checked_native010 : recordCheck sectorDimensions .native native010=true := by decide +kernel

def native011 : Record := ⟨⟨0,2,2⟩,⟨8,8,[⟨2,2,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative011 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 2,0⟩), ("column", .num ⟨.ofNat 2,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native011 : record? rawNative011=some native011 := by decide +kernel
theorem checked_native011 : recordCheck sectorDimensions .native native011=true := by decide +kernel

def native012 : Record := ⟨⟨0,2,3⟩,⟨8,8,[⟨2,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative012 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 2,0⟩), ("column", .num ⟨.ofNat 3,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native012 : record? rawNative012=some native012 := by decide +kernel
theorem checked_native012 : recordCheck sectorDimensions .native native012=true := by decide +kernel

def native013 : Record := ⟨⟨0,3,0⟩,⟨8,8,[⟨3,0,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative013 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 3,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native013 : record? rawNative013=some native013 := by decide +kernel
theorem checked_native013 : recordCheck sectorDimensions .native native013=true := by decide +kernel

def native014 : Record := ⟨⟨0,3,1⟩,⟨8,8,[⟨3,1,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative014 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 3,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native014 : record? rawNative014=some native014 := by decide +kernel
theorem checked_native014 : recordCheck sectorDimensions .native native014=true := by decide +kernel

def native015 : Record := ⟨⟨0,3,2⟩,⟨8,8,[⟨3,2,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative015 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 3,0⟩), ("column", .num ⟨.ofNat 2,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native015 : record? rawNative015=some native015 := by decide +kernel
theorem checked_native015 : recordCheck sectorDimensions .native native015=true := by decide +kernel

def native016 : Record := ⟨⟨0,3,3⟩,⟨8,8,[⟨3,3,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative016 : Json := Json.mkObj [("sector", .num ⟨.ofNat 0,0⟩), ("row", .num ⟨.ofNat 3,0⟩), ("column", .num ⟨.ofNat 3,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native016 : record? rawNative016=some native016 := by decide +kernel
theorem checked_native016 : recordCheck sectorDimensions .native native016=true := by decide +kernel

def native017 : Record := ⟨⟨1,0,0⟩,⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative017 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 4,0⟩, .num ⟨.ofNat 4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native017 : record? rawNative017=some native017 := by decide +kernel
theorem checked_native017 : recordCheck sectorDimensions .native native017=true := by decide +kernel

def native018 : Record := ⟨⟨1,0,1⟩,⟨8,8,[⟨4,5,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative018 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 4,0⟩, .num ⟨.ofNat 5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native018 : record? rawNative018=some native018 := by decide +kernel
theorem checked_native018 : recordCheck sectorDimensions .native native018=true := by decide +kernel

def native019 : Record := ⟨⟨1,1,0⟩,⟨8,8,[⟨5,4,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative019 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 5,0⟩, .num ⟨.ofNat 4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native019 : record? rawNative019=some native019 := by decide +kernel
theorem checked_native019 : recordCheck sectorDimensions .native native019=true := by decide +kernel

def native020 : Record := ⟨⟨1,1,1⟩,⟨8,8,[⟨5,5,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative020 : Json := Json.mkObj [("sector", .num ⟨.ofNat 1,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 5,0⟩, .num ⟨.ofNat 5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native020 : record? rawNative020=some native020 := by decide +kernel
theorem checked_native020 : recordCheck sectorDimensions .native native020=true := by decide +kernel

def native021 : Record := ⟨⟨2,0,0⟩,⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative021 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 6,0⟩, .num ⟨.ofNat 6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native021 : record? rawNative021=some native021 := by decide +kernel
theorem checked_native021 : recordCheck sectorDimensions .native native021=true := by decide +kernel

def native022 : Record := ⟨⟨2,0,1⟩,⟨8,8,[⟨6,7,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative022 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 0,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 6,0⟩, .num ⟨.ofNat 7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native022 : record? rawNative022=some native022 := by decide +kernel
theorem checked_native022 : recordCheck sectorDimensions .native native022=true := by decide +kernel

def native023 : Record := ⟨⟨2,1,0⟩,⟨8,8,[⟨7,6,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative023 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 0,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 7,0⟩, .num ⟨.ofNat 6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native023 : record? rawNative023=some native023 := by decide +kernel
theorem checked_native023 : recordCheck sectorDimensions .native native023=true := by decide +kernel

def native024 : Record := ⟨⟨2,1,1⟩,⟨8,8,[⟨7,7,⟨1,0,0,0⟩⟩]⟩⟩
def rawNative024 : Json := Json.mkObj [("sector", .num ⟨.ofNat 2,0⟩), ("row", .num ⟨.ofNat 1,0⟩), ("column", .num ⟨.ofNat 1,0⟩), ("matrix", Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 7,0⟩, .num ⟨.ofNat 7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])])]
theorem decode_native024 : record? rawNative024=some native024 := by decide +kernel
theorem checked_native024 : recordCheck sectorDimensions .native native024=true := by decide +kernel

def nativeRecords : List Record := [native001, native002, native003, native004, native005, native006, native007, native008, native009, native010, native011, native012, native013, native014, native015, native016, native017, native018, native019, native020, native021, native022, native023, native024]
def rawNativeRecords : List Json := [rawNative001, rawNative002, rawNative003, rawNative004, rawNative005, rawNative006, rawNative007, rawNative008, rawNative009, rawNative010, rawNative011, rawNative012, rawNative013, rawNative014, rawNative015, rawNative016, rawNative017, rawNative018, rawNative019, rawNative020, rawNative021, rawNative022, rawNative023, rawNative024]
theorem graph_native : List.Forall₂ RecordDenotes rawNativeRecords nativeRecords := by
  exact List.Forall₂.cons (record_sound decode_native001) (List.Forall₂.cons (record_sound decode_native002) (List.Forall₂.cons (record_sound decode_native003) (List.Forall₂.cons (record_sound decode_native004) (List.Forall₂.cons (record_sound decode_native005) (List.Forall₂.cons (record_sound decode_native006) (List.Forall₂.cons (record_sound decode_native007) (List.Forall₂.cons (record_sound decode_native008) (List.Forall₂.cons (record_sound decode_native009) (List.Forall₂.cons (record_sound decode_native010) (List.Forall₂.cons (record_sound decode_native011) (List.Forall₂.cons (record_sound decode_native012) (List.Forall₂.cons (record_sound decode_native013) (List.Forall₂.cons (record_sound decode_native014) (List.Forall₂.cons (record_sound decode_native015) (List.Forall₂.cons (record_sound decode_native016) (List.Forall₂.cons (record_sound decode_native017) (List.Forall₂.cons (record_sound decode_native018) (List.Forall₂.cons (record_sound decode_native019) (List.Forall₂.cons (record_sound decode_native020) (List.Forall₂.cons (record_sound decode_native021) (List.Forall₂.cons (record_sound decode_native022) (List.Forall₂.cons (record_sound decode_native023) (List.Forall₂.cons (record_sound decode_native024) (List.Forall₂.nil))))))))))))))))))))))))

def projector001 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩, ⟨2,2,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩]⟩
def rawProjector001 : Json := Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0,0⟩, .num ⟨.ofNat 0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 3,0⟩, .num ⟨.ofNat 3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_projector001 : matrix? rawProjector001=some projector001 := by decide +kernel

def projector002 : SparseData := ⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩, ⟨5,5,⟨1,0,0,0⟩⟩]⟩
def rawProjector002 : Json := Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 4,0⟩, .num ⟨.ofNat 4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 5,0⟩, .num ⟨.ofNat 5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_projector002 : matrix? rawProjector002=some projector002 := by decide +kernel

def projector003 : SparseData := ⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩, ⟨7,7,⟨1,0,0,0⟩⟩]⟩
def rawProjector003 : Json := Json.mkObj [("shape", .arr #[.num ⟨.ofNat 8,0⟩, .num ⟨.ofNat 8,0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 6,0⟩, .num ⟨.ofNat 6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨.ofNat 7,0⟩, .num ⟨.ofNat 7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_projector003 : matrix? rawProjector003=some projector003 := by decide +kernel

def projectorRecords : List SparseData := [projector001,projector002,projector003]
def rawProjectorRecords : List Json := [rawProjector001,rawProjector002,rawProjector003]
def rawSectors : Array Json := #[.arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 2,0⟩], .arr #[.num ⟨.ofNat 1,0⟩, .num ⟨.ofNat 2,0⟩], .arr #[.num ⟨.ofNat 2,0⟩, .num ⟨.ofNat 1,0⟩]]
def rawBases : Json := Json.mkObj [("left",.arr rawLeftRecords.toArray),("right",.arr rawRightRecords.toArray),("native",.arr rawNativeRecords.toArray)]
def raw : Json := Json.mkObj [("schema_version",.num ⟨.ofNat 1,0⟩),("sector_dimensions",.arr rawSectors),("carrier",.num ⟨.ofNat 8,0⟩),("bases",rawBases),("projectors",.arr rawProjectorRecords.toArray)]
def certificate : Data := ⟨1,sectorDimensions,8,leftRecords,rightRecords,nativeRecords,projectorRecords⟩

theorem bases_envelope : BasesEnvelope rawBases := by decide +kernel
theorem denotes : Denotes raw certificate := by
  refine ⟨⟨.num ⟨.ofNat 1,0⟩,by rfl,Or.inl rfl⟩,⟨rawSectors,by rfl,?_⟩,by rfl,
    ⟨rawBases,by rfl,bases_envelope,?_⟩,⟨rawProjectorRecords.toArray,by rfl,?_⟩⟩
  · exact List.Forall₂.cons (shape_sound (by decide +kernel)) (List.Forall₂.cons (shape_sound (by decide +kernel)) (List.Forall₂.cons (shape_sound (by decide +kernel)) (List.Forall₂.nil)))
  · intro side
    cases side
    · exact ⟨rawLeftRecords.toArray,by rfl,by simpa only [List.toList_toArray] using graph_left⟩
    · exact ⟨rawRightRecords.toArray,by rfl,by simpa only [List.toList_toArray] using graph_right⟩
    · exact ⟨rawNativeRecords.toArray,by rfl,by simpa only [List.toList_toArray] using graph_native⟩
  · simpa only [List.toList_toArray] using List.Forall₂.cons (matrix_sound decode_projector001) (List.Forall₂.cons (matrix_sound decode_projector002) (List.Forall₂.cons (matrix_sound decode_projector003) (List.Forall₂.nil)))

theorem decoded : decode? raw=some certificate := decode_complete denotes

theorem family_left : familyCheck certificate .left=true := by
  have hn : decide ((leftRecords.map Record.key).Nodup)=true := by decide +kernel
  have hp : decide ((leftRecords.map Record.key).Perm (expectedKeys sectorDimensions .left))=true := by decide +kernel
  change (decide ((leftRecords.map Record.key).Nodup) &&
    decide ((leftRecords.map Record.key).Perm (expectedKeys sectorDimensions .left)) &&
    leftRecords.all (recordCheck sectorDimensions .left))=true
  rewrite [hn,hp]
  simp only [leftRecords,List.all_cons,List.all_nil,Bool.true_and,checked_left001, checked_left002, checked_left003, checked_left004, checked_left005, checked_left006, checked_left007, checked_left008, checked_left009]

theorem family_right : familyCheck certificate .right=true := by
  have hn : decide ((rightRecords.map Record.key).Nodup)=true := by decide +kernel
  have hp : decide ((rightRecords.map Record.key).Perm (expectedKeys sectorDimensions .right))=true := by decide +kernel
  change (decide ((rightRecords.map Record.key).Nodup) &&
    decide ((rightRecords.map Record.key).Perm (expectedKeys sectorDimensions .right)) &&
    rightRecords.all (recordCheck sectorDimensions .right))=true
  rewrite [hn,hp]
  simp only [rightRecords,List.all_cons,List.all_nil,Bool.true_and,checked_right001, checked_right002, checked_right003, checked_right004, checked_right005, checked_right006, checked_right007, checked_right008, checked_right009]

theorem family_native : familyCheck certificate .native=true := by
  have hn : decide ((nativeRecords.map Record.key).Nodup)=true := by decide +kernel
  have hp : decide ((nativeRecords.map Record.key).Perm (expectedKeys sectorDimensions .native))=true := by decide +kernel
  change (decide ((nativeRecords.map Record.key).Nodup) &&
    decide ((nativeRecords.map Record.key).Perm (expectedKeys sectorDimensions .native)) &&
    nativeRecords.all (recordCheck sectorDimensions .native))=true
  rewrite [hn,hp]
  simp only [nativeRecords,List.all_cons,List.all_nil,Bool.true_and,checked_native001, checked_native002, checked_native003, checked_native004, checked_native005, checked_native006, checked_native007, checked_native008, checked_native009, checked_native010, checked_native011, checked_native012, checked_native013, checked_native014, checked_native015, checked_native016, checked_native017, checked_native018, checked_native019, checked_native020, checked_native021, checked_native022, checked_native023, checked_native024]

theorem checked_projector001 : projectionCheck certificate (projector001,0)=true := by decide +kernel
theorem checked_projector002 : projectionCheck certificate (projector002,1)=true := by decide +kernel
theorem checked_projector003 : projectionCheck certificate (projector003,2)=true := by decide +kernel

theorem checked : check certificate=true := by
  have hh : decide (header certificate)=true := by decide +kernel
  have hf : [Side.left,Side.right,Side.native].all (familyCheck certificate)=true := by
    simp only [List.all_cons,List.all_nil,family_left,family_right,family_native,Bool.true_and]
  have hp : (certificate.projectors.zipIdx).all (projectionCheck certificate)=true := by
    change (projectionCheck certificate (projector001,0) &&
      (projectionCheck certificate (projector002,1) && (projectionCheck certificate (projector003,2) && true)))=true
    rewrite [checked_projector001,checked_projector002,checked_projector003]
    rfl
  change (decide (header certificate) && [Side.left,Side.right,Side.native].all (familyCheck certificate) &&
    (certificate.projectors.zipIdx).all (projectionCheck certificate))=true
  rewrite [hh,hf,hp]
  rfl

theorem accepted : accepts raw=true := by
  change (match decode? raw with | none => false | some d => check d)=true
  rewrite [decoded]
  exact checked

theorem correct : Correct certificate := check_sound checked

theorem census : certificate.carrier=8 ∧ certificate.sectors.length=3 ∧ certificate.left.length=9 ∧
    certificate.right.length=9 ∧ certificate.native.length=24 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_ordered_bases (side : Side) :
    ∃ b : Basis (Fin (certificate.basis side).length) ℂ (physicalAlgebra certificate.sectors side),
      ∀ i,((b i : physicalAlgebra certificate.sectors side) :
        CMatrix (Fin (dimension certificate.sectors)) (Fin (dimension certificate.sectors)))=
          (view (dimension certificate.sectors) ((certificate.basis side).get i).matrix).value :=
  correct.ordered_basis side

theorem actual_mutual_commutants :
    Subalgebra.centralizer ℂ (parsedAlgebra certificate .left : Set (CMatrix (Fin (dimension certificate.sectors)) (Fin (dimension certificate.sectors))))=parsedAlgebra certificate .right ∧
    Subalgebra.centralizer ℂ (parsedAlgebra certificate .right : Set (CMatrix (Fin (dimension certificate.sectors)) (Fin (dimension certificate.sectors))))=parsedAlgebra certificate .left :=
  correct.mutual_commutants

theorem actual_algebra_dimensions :
    Module.finrank ℂ (parsedAlgebra certificate .left)=9 ∧
    Module.finrank ℂ (parsedAlgebra certificate .right)=9 ∧
    Module.finrank ℂ (parsedAlgebra certificate .native)=24 := by
  refine ⟨?_,?_,?_⟩
  · rw [correct.parsed_algebra]
    exact correct.algebra_dimension .left
  · rw [correct.parsed_algebra]
    exact correct.algebra_dimension .right
  · rw [correct.parsed_algebra]
    exact correct.algebra_dimension .native

theorem actual_commutant_dimensions :
    Module.finrank ℂ (Subalgebra.centralizer ℂ (parsedAlgebra certificate .left : Set (CMatrix (Fin (dimension certificate.sectors)) (Fin (dimension certificate.sectors)))))=9 ∧
    Module.finrank ℂ (Subalgebra.centralizer ℂ (parsedAlgebra certificate .right : Set (CMatrix (Fin (dimension certificate.sectors)) (Fin (dimension certificate.sectors)))))=9 :=
  correct.commutant_dimensions

theorem actual_centers (side : Side) : Module.finrank ℂ
    (Subalgebra.center ℂ (parsedAlgebra certificate side))=3 := correct.centers side

theorem actual_generated : parsedAlgebra certificate .left ⊔ parsedAlgebra certificate .right=
    parsedAlgebra certificate .native := correct.native_generated

end SixBirdsQGGR.Certificate.NormalFormRecord.Original
