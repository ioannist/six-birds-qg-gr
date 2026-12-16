import Mathlib.Data.Matrix.ColumnRowPartitioned

import SixBirdsQGGR.Certificates.ExpectationRecords
import SixBirdsQGGR.OperatorAlgebra.HierarchyOrder

/- P4772 SOURCE CONSTRUCTION. All structures contain original data only.
AST denotation is independent of decoding. CPython numeric coercion, binary64,
JSON bytes, SymPy and source-language execution are separate bridges. -/
namespace SixBirdsQGGR.Certificate.HierarchyRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
namespace E
export ExpectationRecord (Name names Four FieldDenotes ArrayDenotes field_iff array_iff
  rational? RationalDenotes rational_iff four? FourDenotes four_iff FourEnvelope
  view rat scale add vec unvec vector unvector vector_unvector unvector_vector
  vector_injective vector_row_major Equation equation equation_iff rat_value)
end E
namespace N
export NormalFormRecord (Sector A B Coordinate coordinates dimension coordinateEquiv
  coordinateEquiv_apply coordinates_source_order dimension_source flatten flatten_entry)
end N
namespace R
export Recovery (HasField get? bind_some_iff)
end R

inductive Direction where | rightThroughLeft | leftThroughRight
  deriving DecidableEq, Repr, Fintype

def Direction.text : Direction → String
  | .rightThroughLeft => "right_through_left" | .leftThroughRight => "left_through_right"
def Direction.same : Direction → E.Name
  | .rightThroughLeft => .left | .leftThroughRight => .right
def Direction.different : Direction → E.Name
  | .rightThroughLeft => .right | .leftThroughRight => .left
def Direction.factor : Direction → (ℕ × ℕ) → ℕ
  | .rightThroughLeft => Prod.snd | .leftThroughRight => Prod.fst
def Direction.denominator : Direction → (ℕ × ℕ) → ℕ
  | .rightThroughLeft => Prod.fst | .leftThroughRight => Prod.snd

def directions : List Direction := [.rightThroughLeft,.leftThroughRight]

structure Pair where
  sector : ℕ
  states : List SparseData
  outputs : List SparseData
  gapSquared : ℚ
  deriving DecidableEq, Repr
structure Splits where
  rightThroughLeft : List Pair
  leftThroughRight : List Pair
  deriving DecidableEq, Repr

def Splits.get (s : Splits) : Direction → List Pair
  | .rightThroughLeft => s.rightThroughLeft | .leftThroughRight => s.leftThroughRight
structure Data where
  version : ℕ
  sectors : List (ℕ × ℕ)
  carrier : ℕ
  maps : E.Four SparseData
  splits : Splits
  deriving DecidableEq, Repr

def pair? (j : Json) : Option Pair := do
  let a ← R.get? j "sector" natural?
  let ss ← R.get? j "states" (Recovery.array? matrix?)
  let os ← R.get? j "outputs" (Recovery.array? matrix?)
  let gap ← R.get? j "gap_squared" E.rational?
  some ⟨a,ss,os,gap⟩

def PairDenotes (j : Json) (p : Pair) : Prop :=
  E.FieldDenotes (fun j n => j=.num ⟨.ofNat n,0⟩) j "sector" p.sector ∧
  E.FieldDenotes (E.ArrayDenotes MatrixDenotes) j "states" p.states ∧
  E.FieldDenotes (E.ArrayDenotes MatrixDenotes) j "outputs" p.outputs ∧
  E.FieldDenotes E.RationalDenotes j "gap_squared" p.gapSquared

theorem pair_iff (j : Json) (p : Pair) : pair? j=some p ↔ PairDenotes j p := by
  cases p with
  | mk a ss os gap =>
    simp only [pair?,bind,pure,R.bind_some_iff,Option.some.injEq,PairDenotes]
    constructor
    · rintro ⟨a,ha,ss,hs,os,ho,gap,hg,he⟩
      cases he
      exact ⟨(E.field_iff natural? _ natural_iff _ _ _).mp ha,
        (E.field_iff _ _ (E.array_iff matrix? MatrixDenotes matrix_iff) _ _ _).mp hs,
        (E.field_iff _ _ (E.array_iff matrix? MatrixDenotes matrix_iff) _ _ _).mp ho,
        (E.field_iff _ _ E.rational_iff _ _ _).mp hg⟩
    · rintro ⟨ha,hs,ho,hg⟩
      exact ⟨a,(E.field_iff natural? _ natural_iff _ _ _).mpr ha,
        ss,(E.field_iff _ _ (E.array_iff matrix? MatrixDenotes matrix_iff) _ _ _).mpr hs,
        os,(E.field_iff _ _ (E.array_iff matrix? MatrixDenotes matrix_iff) _ _ _).mpr ho,
        gap,(E.field_iff _ _ E.rational_iff _ _ _).mpr hg,rfl⟩

def SplitsEnvelope (j : Json) : Prop := match j with
  | .obj fs => fs.keys.Perm ["right_through_left","left_through_right"] | _ => False
instance (j : Json) : Decidable (SplitsEnvelope j) := by
  cases j <;> simp only [SplitsEnvelope] <;> infer_instance

def splits? (j : Json) : Option Splits :=
  if SplitsEnvelope j then do
    let r ← R.get? j "right_through_left" (Recovery.array? pair?)
    let l ← R.get? j "left_through_right" (Recovery.array? pair?)
    some ⟨r,l⟩
  else none

def SplitsDenotes (j : Json) (s : Splits) : Prop :=
  SplitsEnvelope j ∧ ∀ d,E.FieldDenotes (E.ArrayDenotes PairDenotes) j d.text (s.get d)

theorem splits_iff (j : Json) (s : Splits) : splits? j=some s ↔ SplitsDenotes j s := by
  cases s with
  | mk r l =>
    by_cases he : SplitsEnvelope j
    · simp only [splits?,if_pos he,bind,pure,R.bind_some_iff,Option.some.injEq]
      constructor
      · rintro ⟨r,hr,l,hl,h⟩
        cases h
        refine ⟨he,?_⟩
        intro d; cases d
        · exact (E.field_iff _ _ (E.array_iff pair? PairDenotes pair_iff) _ _ _).mp hr
        · exact (E.field_iff _ _ (E.array_iff pair? PairDenotes pair_iff) _ _ _).mp hl
      · intro h
        exact ⟨r,(E.field_iff _ _ (E.array_iff pair? PairDenotes pair_iff) _ _ _).mpr (h.2 .rightThroughLeft),
          l,(E.field_iff _ _ (E.array_iff pair? PairDenotes pair_iff) _ _ _).mpr (h.2 .leftThroughRight),rfl⟩
    · simp [splits?,he,SplitsDenotes]

def decode? (j : Json) : Option Data := do
  let v ← R.get? j "schema_version" StrictnessRecord.version?
  let ds ← R.get? j "sector_dimensions" (Recovery.array? shape?)
  let n ← R.get? j "carrier" natural?
  let ms ← R.get? j "maps" (E.four? matrix?)
  let ps ← R.get? j "split_pairs" splits?
  some ⟨v,ds,n,ms,ps⟩

def Denotes (j : Json) (d : Data) : Prop :=
  E.FieldDenotes StrictnessRecord.VersionDenotes j "schema_version" d.version ∧
  E.FieldDenotes (E.ArrayDenotes ShapeDenotes) j "sector_dimensions" d.sectors ∧
  E.FieldDenotes (fun j n => j=.num ⟨.ofNat n,0⟩) j "carrier" d.carrier ∧
  E.FieldDenotes (E.FourDenotes MatrixDenotes) j "maps" d.maps ∧
  E.FieldDenotes SplitsDenotes j "split_pairs" d.splits

theorem decode_iff (j : Json) (d : Data) : decode? j=some d ↔ Denotes j d := by
  cases d with
  | mk v ds n ms ps =>
    simp only [decode?,bind,pure,R.bind_some_iff,Option.some.injEq,Denotes]
    constructor
    · rintro ⟨v,hv,ds,hd,n,hn,ms,hm,ps,hp,he⟩
      cases he
      exact ⟨(E.field_iff _ _ StrictnessRecord.version_iff _ _ _).mp hv,
        (E.field_iff _ _ (E.array_iff shape? ShapeDenotes shape_iff) _ _ _).mp hd,
        (E.field_iff _ _ natural_iff _ _ _).mp hn,
        (E.field_iff _ _ (E.four_iff matrix? MatrixDenotes matrix_iff) _ _ _).mp hm,
        (E.field_iff _ _ splits_iff _ _ _).mp hp⟩
    · rintro ⟨hv,hd,hn,hm,hp⟩
      exact ⟨v,(E.field_iff _ _ StrictnessRecord.version_iff _ _ _).mpr hv,
        ds,(E.field_iff _ _ (E.array_iff shape? ShapeDenotes shape_iff) _ _ _).mpr hd,
        n,(E.field_iff _ _ natural_iff _ _ _).mpr hn,
        ms,(E.field_iff _ _ (E.four_iff matrix? MatrixDenotes matrix_iff) _ _ _).mpr hm,
        ps,(E.field_iff _ _ splits_iff _ _ _).mpr hp,rfl⟩

theorem decode_sound {j : Json} {d : Data} (h : decode? j=some d) : Denotes j d :=
  (decode_iff j d).mp h
theorem decode_complete {j : Json} {d : Data} (h : Denotes j d) : decode? j=some d :=
  (decode_iff j d).mpr h
end SixBirdsQGGR.Certificate.HierarchyRecord

namespace SixBirdsQGGR.Certificate.HierarchyRecord
open Lean
open scoped BigOperators Matrix ComplexOrder

def Header (d : Data) : Prop := d.version=1 ∧ d.sectors≠[] ∧
  (∀ s∈d.sectors,0<s.1 ∧ 0<s.2) ∧ d.carrier=N.dimension d.sectors ∧
  ∀ k : E.Name,(d.maps.get k).rows=N.dimension d.sectors*N.dimension d.sectors ∧
    (d.maps.get k).columns=N.dimension d.sectors*N.dimension d.sectors
instance (d : Data) : Decidable (Header d) := by unfold Header; infer_instance

def full (d : Data) (k : E.Name) : ExactMatrix (N.dimension d.sectors*N.dimension d.sectors)
    (N.dimension d.sectors*N.dimension d.sectors) :=
  E.view _ _ (d.maps.get k)

/-- Literal four-map tensor-entry formula, with the original a/x/y order.
Only sector numbers and coordinate values are compared; no rank is input. -/
def entryPredicate (ds : List (ℕ × ℕ)) (k : E.Name)
    (p q r s : N.Coordinate ds) : Prop :=
  p.1=q.1 ∧ p.1=r.1 ∧ p.1=s.1 ∧ match k with
  | .pinching => p.2.1.val=r.2.1.val ∧ p.2.2.val=r.2.2.val ∧
      q.2.1.val=s.2.1.val ∧ q.2.2.val=s.2.2.val
  | .center => p.2.1.val=q.2.1.val ∧ p.2.2.val=q.2.2.val ∧
      r.2.1.val=s.2.1.val ∧ r.2.2.val=s.2.2.val
  | .left => p.2.1.val=r.2.1.val ∧ q.2.1.val=s.2.1.val ∧
      p.2.2.val=q.2.2.val ∧ r.2.2.val=s.2.2.val
  | .right => p.2.2.val=r.2.2.val ∧ q.2.2.val=s.2.2.val ∧
      p.2.1.val=q.2.1.val ∧ r.2.1.val=s.2.1.val
instance (ds : List (ℕ × ℕ)) (k : E.Name) (p q r s : N.Coordinate ds) :
    Decidable (entryPredicate ds k p q r s) := by
  unfold entryPredicate; cases k <;> infer_instance

def entryWeight (ds : List (ℕ × ℕ)) (k : E.Name) (a : N.Sector ds) : ℚ :=
  match k with
  | .pinching => 1 | .center => 1/((ds.get a).1*(ds.get a).2 : ℚ)
  | .left => 1/((ds.get a).2 : ℚ) | .right => 1/((ds.get a).1 : ℚ)

def intended (ds : List (ℕ × ℕ)) (k : E.Name) :
    ExactMatrix (N.dimension ds*N.dimension ds) (N.dimension ds*N.dimension ds) := fun o i =>
  let p := (N.coordinates ds).get (finProdFinEquiv.symm o).1
  let q := (N.coordinates ds).get (finProdFinEquiv.symm o).2
  let r := (N.coordinates ds).get (finProdFinEquiv.symm i).1
  let s := (N.coordinates ds).get (finProdFinEquiv.symm i).2
  if entryPredicate ds k p q r s then E.rat (entryWeight ds k p.1) else ExactScalar.zero

def mapTasks (d : Data) (k : E.Name) : List E.Equation :=
  [E.equation (full d k) (intended d.sectors k),
   E.equation (ExactMatrix.mul (full d k) (full d k)) (full d k)]

def compositionTasks (d : Data) : List E.Equation :=
  [E.equation (ExactMatrix.mul (full d .left) (full d .right)) (full d .center),
   E.equation (ExactMatrix.mul (full d .right) (full d .left)) (full d .center)] ++
  ([.left,.right] : List E.Name).flatMap (fun k =>
    [E.equation (ExactMatrix.mul (full d k) (full d .pinching)) (full d k),
     E.equation (ExactMatrix.mul (full d .center) (full d k)) (full d .center),
     E.equation (ExactMatrix.mul (full d k) (full d .center)) (full d .center)])

def expected (ds : List (ℕ × ℕ)) (dir : Direction) : List ℕ :=
  (List.range ds.length).filter (fun a => decide (2 ≤ dir.factor (ds.getD a (0,0))))

def FamilyShape (d : Data) (dir : Direction) : Prop :=
  ((d.splits.get dir).map Pair.sector).Nodup ∧
  ((d.splits.get dir).map Pair.sector).Perm (expected d.sectors dir)
instance (d : Data) (dir : Direction) : Decidable (FamilyShape d dir) := by
  unfold FamilyShape; infer_instance

def offset (ds : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  (NormalFormRecord.sourceCoordinates ds).findIdx (fun p => p=(a,0,0))
def step (ds : List (ℕ × ℕ)) (dir : Direction) (a : ℕ) : ℕ :=
  match dir with | .rightThroughLeft => 1 | .leftThroughRight => (ds.getD a (0,0)).2

def position (d : Data) (dir : Direction) (p : Pair) (t : ℕ) : ℕ :=
  offset d.sectors p.sector+t*step d.sectors dir p.sector

def sparseDefault : SparseData := ⟨1,1,[]⟩
def state (d : Data) (p : Pair) (t : ℕ) : ExactMatrix (N.dimension d.sectors) (N.dimension d.sectors) :=
  E.view _ _ (p.states.getD t sparseDefault)
def output (d : Data) (p : Pair) (t : ℕ) : ExactMatrix (N.dimension d.sectors) (N.dimension d.sectors) :=
  E.view _ _ (p.outputs.getD t sparseDefault)
def pure (n p : ℕ) : ExactMatrix n n := fun i j =>
  if i.val=p ∧ j.val=p then ExactScalar.one else ExactScalar.zero

def difference {m n : ℕ} (A B : ExactMatrix m n) : ExactMatrix m n := E.add A (E.scale (-1) B)
def hsSquared {n : ℕ} (A : ExactMatrix n n) : ExactMatrix 1 1 :=
  ExpectationRecord.traceMatrix (ExactMatrix.mul (ExactMatrix.adjoint A) A)
def traceOne (n : ℕ) : ExactMatrix 1 1 := fun _ _ => ExactScalar.one

def PairShape (d : Data) (dir : Direction) (p : Pair) : Prop :=
  p.states.length=2 ∧ p.outputs.length=2 ∧
  (∀ m∈p.states++p.outputs,m.rows=N.dimension d.sectors ∧ m.columns=N.dimension d.sectors) ∧
  p.gapSquared=2/(dir.denominator (d.sectors.getD p.sector (0,0)) : ℚ) ∧ 0<p.gapSquared
instance (d : Data) (dir : Direction) (p : Pair) : Decidable (PairShape d dir p) := by
  unfold PairShape; infer_instance

def stateTasks (d : Data) (dir : Direction) (p : Pair) (t : ℕ) : List E.Equation :=
    [E.equation (state d p t) (pure _ (position d dir p t)),
     E.equation (ExactMatrix.adjoint (state d p t)) (state d p t),
     E.equation (ExactMatrix.mul (state d p t) (state d p t)) (state d p t),
     E.equation (ExpectationRecord.traceMatrix (state d p t)) (traceOne 1),
     E.equation (E.vec (output d p t)) (ExactMatrix.mul (full d dir.different) (E.vec (state d p t))),
     E.equation (ExpectationRecord.traceMatrix (output d p t)) (traceOne 1)]

def pairTasks (d : Data) (dir : Direction) (p : Pair) : List E.Equation :=
  (List.range 2).flatMap (stateTasks d dir p) ++
  [E.equation (ExactMatrix.mul (full d dir.same) (E.vec (difference (state d p 0) (state d p 1))))
      (fun _ _ => ExactScalar.zero),
   E.equation (hsSquared (difference (output d p 0) (output d p 1)))
      (fun _ _ => E.rat p.gapSquared)]

def OutputSigns (d : Data) (p : Pair) : Prop := ∀ t : Fin 2,
  (∀ i j : Fin (N.dimension d.sectors),i≠j → output d p t.val i j=ExactScalar.zero) ∧
  (∀ i : Fin (N.dimension d.sectors),StrictnessRecord.nonnegative? (output d p t.val i i)=true)
instance (d : Data) (p : Pair) : Decidable (OutputSigns d p) := by unfold OutputSigns; infer_instance

def recoveryTasks (d : Data) (dir : Direction) : List E.Equation :=
  if expected d.sectors dir=[] then
    [E.equation (ExactMatrix.mul (full d dir.different) (full d dir.same)) (full d dir.different)]
  else []

def tasks (d : Data) : List E.Equation :=
  (E.names.flatMap (mapTasks d)) ++ (compositionTasks d ++
  (directions.flatMap fun dir => (d.splits.get dir).flatMap (pairTasks d dir) ++ recoveryTasks d dir))

/- Exact list preservation for EVERY Data; there is no new mathematical premise.
Materialized vectors are shared as data, following the accepted P9 cache. -/
def cachedMapTasks (d : Data) (k : E.Name) : List E.Equation :=
  let entries := ExpectationRecord.cacheMatrixValues (full d k)
  let p := ExpectationRecord.cacheMatrixFromValues entries
  [E.equation p (intended d.sectors k),
   E.equation (ExactMatrix.mul p p) p]

theorem cachedMapTasks_eq (d : Data) (k : E.Name) :
    cachedMapTasks d k=mapTasks d k := by
  simp only [cachedMapTasks,mapTasks,ExpectationRecord.cacheMatrix_eq]

def cachedCompositionTasks (d : Data) : List E.Equation :=
  let pv := ExpectationRecord.cacheMatrixValues (full d .pinching)
  let zv := ExpectationRecord.cacheMatrixValues (full d .center)
  let lv := ExpectationRecord.cacheMatrixValues (full d .left)
  let rv := ExpectationRecord.cacheMatrixValues (full d .right)
  let p := ExpectationRecord.cacheMatrixFromValues pv
  let z := ExpectationRecord.cacheMatrixFromValues zv
  let l := ExpectationRecord.cacheMatrixFromValues lv
  let r := ExpectationRecord.cacheMatrixFromValues rv
  [E.equation (ExactMatrix.mul l r) z,
   E.equation (ExactMatrix.mul r l) z,
   E.equation (ExactMatrix.mul l p) l,
   E.equation (ExactMatrix.mul z l) z,
   E.equation (ExactMatrix.mul l z) z,
   E.equation (ExactMatrix.mul r p) r,
   E.equation (ExactMatrix.mul z r) z,
   E.equation (ExactMatrix.mul r z) z]

theorem cachedCompositionTasks_eq (d : Data) :
    cachedCompositionTasks d=compositionTasks d := by
  simp only [cachedCompositionTasks,compositionTasks,ExpectationRecord.cacheMatrix_eq] <;> rfl

def cachedTasks (d : Data) : List E.Equation :=
  (E.names.flatMap (cachedMapTasks d)) ++ (cachedCompositionTasks d ++
    (directions.flatMap fun dir =>
      (d.splits.get dir).flatMap (pairTasks d dir) ++ recoveryTasks d dir))

theorem cachedTasks_eq (d : Data) : cachedTasks d=tasks d := by
  unfold cachedTasks tasks
  rw [funext (cachedMapTasks_eq d),cachedCompositionTasks_eq]


def Structural (d : Data) : Prop := Header d ∧ ∀ dir : Direction,
  FamilyShape d dir ∧ ∀ p∈d.splits.get dir,PairShape d dir p
instance (d : Data) : Decidable (Structural d) := by unfold Structural; infer_instance

def uncachedCheck (d : Data) : Bool := decide (Structural d) &&
  (tasks d).all ExpectationRecord.Equation.check &&
  decide (∀ dir : Direction,∀ p∈d.splits.get dir,OutputSigns d p)

def check (d : Data) : Bool := decide (Structural d) &&
  (cachedTasks d).all ExpectationRecord.Equation.check &&
  decide (∀ dir : Direction,∀ p∈d.splits.get dir,OutputSigns d p)

theorem check_cache_preserves (d : Data) : check d=uncachedCheck d := by
  simp only [check,uncachedCheck,cachedTasks_eq]

def accepts (j : Json) : Bool := match decode? j with | none => false | some d => check d

noncomputable def OutputNonnegative (d : Data) (p : Pair) : Prop := ∀ t : Fin 2,
  (∀ i j : Fin (N.dimension d.sectors),i≠j → (output d p t.val).value i j=0) ∧
  (∀ i : Fin (N.dimension d.sectors),StrictnessRecord.Nonnegative (output d p t.val i i))

/-- Every original finite matrix equation, interpreted over ordinary complex
matrices. No numeric rank, desired theorem, or proof-carrying field is supplied. -/
noncomputable def Correct (d : Data) : Prop := Structural d ∧
  (∀ e∈tasks d,e.Holds) ∧ ∀ dir : Direction,∀ p∈d.splits.get dir,OutputNonnegative d p

theorem outputSigns_iff (d : Data) (p : Pair) : OutputSigns d p ↔ OutputNonnegative d p := by
  constructor
  · intro h t
    refine ⟨?_,fun i => (StrictnessRecord.nonnegative_iff _).mp ((h t).2 i)⟩
    intro i j hij
    change (output d p t.val i j).value=0
    rw [(h t).1 i j hij,ExactScalar.value_zero]
  · intro h t
    refine ⟨?_,fun i => (StrictnessRecord.nonnegative_iff _).mpr ((h t).2 i)⟩
    intro i j hij
    apply ExactScalar.value_injective
    exact ((h t).1 i j hij).trans ExactScalar.value_zero.symm

/- Component equations are independently checked; this lemma assembles them
for every Data without unfolding its original supplied matrices or fields. -/
theorem check_of_components (d : Data) (hs : Structural d)
    (hm : ∀ k : E.Name,(mapTasks d k).all ExpectationRecord.Equation.check=true)
    (hc : (compositionTasks d).all ExpectationRecord.Equation.check=true)
    (hp : ∀ dir : Direction,∀ p∈d.splits.get dir,
      (pairTasks d dir p).all ExpectationRecord.Equation.check=true)
    (hr : ∀ dir : Direction,(recoveryTasks d dir).all ExpectationRecord.Equation.check=true)
    (ho : ∀ dir : Direction,∀ p∈d.splits.get dir,OutputSigns d p) : check d=true := by
  rw [check_cache_preserves]
  simp only [uncachedCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hs,?_⟩,ho⟩
  simp only [tasks,List.all_append,Bool.and_eq_true]
  refine ⟨?_,hc,?_⟩
  · rw [List.all_flatMap]
    exact List.all_eq_true.mpr (fun k _ => hm k)
  · rw [List.all_flatMap]
    apply List.all_eq_true.mpr
    intro dir _
    simp only [List.all_append,Bool.and_eq_true]
    refine ⟨?_,hr dir⟩
    rw [List.all_flatMap]
    exact List.all_eq_true.mpr (fun p h => hp dir p h)


theorem check_iff (d : Data) : check d=true ↔ Correct d := by
  rw [check_cache_preserves]
  simp only [uncachedCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Correct]
  constructor
  · rintro ⟨⟨hs,he⟩,hp⟩
    exact ⟨hs,fun e hm => (E.equation_iff e).mp (he e hm),
      fun dir p hm => (outputSigns_iff d p).mp (hp dir p hm)⟩
  · rintro ⟨hs,he,hp⟩
    exact ⟨⟨hs,fun e hm => (E.equation_iff e).mpr (he e hm)⟩,
      fun dir p hm => (outputSigns_iff d p).mpr (hp dir p hm)⟩
theorem check_sound {d : Data} (h : check d=true) : Correct d := (check_iff d).mp h
theorem check_complete {d : Data} (h : Correct d) : check d=true := (check_iff d).mpr h

theorem accepts_iff (j : Json) : accepts j=true ↔ ∃ d,Denotes j d ∧ Correct d := by
  unfold accepts
  cases h : decode? j with
  | none =>
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨d,hd,_⟩
    have := decode_complete hd
    rw [h] at this
    cases this
  | some d =>
    constructor
    · intro hc; exact ⟨d,decode_sound h,check_sound hc⟩
    · rintro ⟨x,hx,hc⟩
      have he : x=d := by have := decode_complete hx; rw [h] at this; exact Option.some.inj this.symm
      subst x; exact check_complete hc

theorem Correct.map_equations {d : Data} (h : Correct d) (k : E.Name)
    (e : E.Equation) (he : e∈mapTasks d k) : e.Holds := by
  apply h.2.1 e
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨k,by cases k <;> simp [E.names,ExpectationRecord.names],he⟩

theorem Correct.composition_equations {d : Data} (h : Correct d)
    (e : E.Equation) (he : e∈compositionTasks d) : e.Holds := by
  apply h.2.1 e
  exact List.mem_append_right _ (List.mem_append_left _ he)

theorem Correct.pair_equations {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (e : E.Equation) (he : e∈pairTasks d dir p) : e.Holds := by
  apply h.2.1 e
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨dir,by cases dir <;> simp [directions],List.mem_append_left _ ?_⟩
  exact List.mem_flatMap.mpr ⟨p,hp,he⟩

end SixBirdsQGGR.Certificate.HierarchyRecord

namespace SixBirdsQGGR.Certificate.HierarchyRecord
open scoped BigOperators Matrix ComplexOrder
noncomputable section

def physical (d : Data) (k : E.Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :=
  E.unvector ((full d k).value *ᵥ E.vector M)

theorem physical_composition (d : Data) (k l : E.Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d k (physical d l M)=
      E.unvector (((full d k).value*(full d l).value) *ᵥ E.vector M) := by
  simp only [physical,E.vector_unvector,Matrix.mulVec_mulVec]

theorem Correct.formula {d : Data} (h : Correct d) (k : E.Name) :
    (full d k).value=(intended d.sectors k).value := by
  exact h.map_equations k (E.equation (full d k) (intended d.sectors k))
    (by simp only [mapTasks,List.mem_cons]; exact Or.inl True.intro)

theorem Correct.projection {d : Data} (h : Correct d) (k : E.Name) :
    (full d k).value*(full d k).value=(full d k).value := by
  have he := h.map_equations k (E.equation (ExactMatrix.mul (full d k) (full d k)) (full d k))
    (by simp [mapTasks])
  exact (ExactMatrix.value_mul _ _).symm.trans he

theorem Correct.left_right {d : Data} (h : Correct d) :
    (full d .left).value*(full d .right).value=(full d .center).value := by
  have he := h.composition_equations
    (E.equation (ExactMatrix.mul (full d .left) (full d .right)) (full d .center))
    (by simp [compositionTasks])
  exact (ExactMatrix.value_mul _ _).symm.trans he

theorem Correct.right_left {d : Data} (h : Correct d) :
    (full d .right).value*(full d .left).value=(full d .center).value := by
  have he := h.composition_equations
    (E.equation (ExactMatrix.mul (full d .right) (full d .left)) (full d .center))
    (by simp [compositionTasks])
  exact (ExactMatrix.value_mul _ _).symm.trans he

theorem Correct.idempotent {d : Data} (h : Correct d) (k : E.Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d k (physical d k M)=physical d k M := by
  rw [physical_composition,h.projection]; rfl

theorem Correct.center_meet {d : Data} (h : Correct d) {Y : Type*}
    (F : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)) → Y) :
    Hierarchy.Factors (physical d .center) F ↔
      Hierarchy.Factors (physical d .left) F ∧ Hierarchy.Factors (physical d .right) F := by
  apply Hierarchy.common_factor_iff _ _ _ F (h.idempotent .left) (h.idempotent .right)
  · intro M; rw [physical_composition,h.left_right]; rfl
  · intro M; rw [physical_composition,h.right_left]; rfl

/-- Actual ranges, derived from equations. No numerical rank or intersection
hypothesis appears in this general projection lemma. -/
theorem commuting_projection_range {n : ℕ} (L R Z : CMatrix (Fin n) (Fin n))
    (hL : L*L=L) (hR : R*R=R) (hLR : L*R=Z) (hRL : R*L=Z) :
    LinearMap.range Z.mulVecLin=LinearMap.range L.mulVecLin ⊓ LinearMap.range R.mulVecLin := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    constructor
    · refine ⟨R *ᵥ x,?_⟩
      change L *ᵥ (R *ᵥ x)=Z *ᵥ x
      rw [Matrix.mulVec_mulVec,hLR]
    · refine ⟨L *ᵥ x,?_⟩
      change R *ᵥ (L *ᵥ x)=Z *ᵥ x
      rw [Matrix.mulVec_mulVec,hRL]
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    change L *ᵥ u=y at hu
    change R *ᵥ v=y at hv
    have hLf : L *ᵥ y=y := by rw [← hu,Matrix.mulVec_mulVec,hL]
    have hRf : R *ᵥ y=y := by rw [← hv,Matrix.mulVec_mulVec,hR]
    refine ⟨y,?_⟩
    change Z *ᵥ y=y
    rw [← hLR,← Matrix.mulVec_mulVec,hRf,hLf]

theorem Correct.range_intersection {d : Data} (h : Correct d) :
    LinearMap.range (full d .left).value.mulVecLin ⊓ LinearMap.range (full d .right).value.mulVecLin=
      LinearMap.range (full d .center).value.mulVecLin :=
  (commuting_projection_range _ _ _ (h.projection .left) (h.projection .right)
    h.left_right h.right_left).symm

end

/-- The center section is CONSTRUCTED from the dimensions, not supplied in the
certificate and not checked as an additional assumption. -/
def centerObservation (ds : List (ℕ × ℕ)) : ExactMatrix ds.length (N.dimension ds*N.dimension ds) :=
  fun a flat =>
    let p := (N.coordinates ds).get (finProdFinEquiv.symm flat).1
    let q := (N.coordinates ds).get (finProdFinEquiv.symm flat).2
    if p=q ∧ p.1=a then ExactScalar.one else ExactScalar.zero

def centerLift (ds : List (ℕ × ℕ)) : ExactMatrix (N.dimension ds*N.dimension ds) ds.length :=
  fun flat a => ExactScalar.mul (E.rat (1/((ds.get a).1*(ds.get a).2 : ℚ)))
    (centerObservation ds a flat)

noncomputable section

theorem center_predicate (ds : List (ℕ × ℕ)) (p q r s : N.Coordinate ds) :
    entryPredicate ds .center p q r s ↔ p=q ∧ r=s ∧ p.1=r.1 := by
  rcases p with ⟨a,x,y⟩
  rcases q with ⟨b,u,z⟩
  rcases r with ⟨c,i,j⟩
  rcases s with ⟨e,k,l⟩
  constructor
  · rintro ⟨hab,hac,hae,hxu,hyz,hik,hjl⟩
    dsimp at hab hac hae hxu hyz hik hjl
    subst b; subst c; subst e
    have hxu' := Fin.ext hxu
    have hyz' := Fin.ext hyz
    have hik' := Fin.ext hik
    have hjl' := Fin.ext hjl
    subst u; subst z; subst k; subst l
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨h₁,h₂,h₃⟩
    cases h₁; cases h₂; cases h₃
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem center_support_sum {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq κ]
    (sector : κ → ι) (weight : ι → ℂ) (p q r s : κ) :
    (∑ a : ι,
      (weight a * (if p=q ∧ sector p=a then (1 : ℂ) else 0)) *
        (if r=s ∧ sector r=a then (1 : ℂ) else 0)) =
      if p=q ∧ r=s ∧ sector p=sector r then weight (sector p) else 0 := by
  calc
    (∑ a : ι,
      (weight a * (if p=q ∧ sector p=a then (1 : ℂ) else 0)) *
        (if r=s ∧ sector r=a then (1 : ℂ) else 0)) =
      (weight (sector p) *
        (if p=q ∧ sector p=sector p then (1 : ℂ) else 0)) *
          (if r=s ∧ sector r=sector p then (1 : ℂ) else 0) := by
        apply Finset.sum_eq_single (sector p)
        · intro a _ hne
          have hz : ¬ (p=q ∧ sector p=a) := by
            intro h
            exact hne h.2.symm
          rw [if_neg hz,mul_zero,zero_mul]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ (sector p)))
    _ = if p=q ∧ r=s ∧ sector p=sector r then weight (sector p) else 0 := by
      by_cases hp : p=q
      · by_cases hr : r=s
        · by_cases hs : sector p=sector r
          · have hL : p=q ∧ sector p=sector p := ⟨hp,rfl⟩
            have hR : r=s ∧ sector r=sector p := ⟨hr,hs.symm⟩
            have hT : p=q ∧ r=s ∧ sector p=sector r := ⟨hp,hr,hs⟩
            rw [if_pos hL,if_pos hR,if_pos hT,mul_one,mul_one]
          · have hR : ¬ (r=s ∧ sector r=sector p) := fun h => hs h.2.symm
            have hT : ¬ (p=q ∧ r=s ∧ sector p=sector r) := fun h => hs h.2.2
            rw [if_neg hR,if_neg hT,mul_zero]
        · have hR : ¬ (r=s ∧ sector r=sector p) := fun h => hr h.1
          have hT : ¬ (p=q ∧ r=s ∧ sector p=sector r) := fun h => hr h.2.1
          rw [if_neg hR,if_neg hT,mul_zero]
      · have hL : ¬ (p=q ∧ sector p=sector p) := fun h => hp h.1
        have hT : ¬ (p=q ∧ r=s ∧ sector p=sector r) := fun h => hp h.1
        rw [if_neg hL,if_neg hT,mul_zero,zero_mul]

theorem center_factorization (ds : List (ℕ × ℕ)) :
    (centerLift ds).value*(centerObservation ds).value=(intended ds .center).value := by
  ext o i
  let p := (N.coordinates ds).get (finProdFinEquiv.symm o).1
  let q := (N.coordinates ds).get (finProdFinEquiv.symm o).2
  let r := (N.coordinates ds).get (finProdFinEquiv.symm i).1
  let s := (N.coordinates ds).get (finProdFinEquiv.symm i).2
  change (∑ a : Fin ds.length,
    (ExactScalar.mul (E.rat (1/((ds.get a).1*(ds.get a).2 : ℚ)))
      (if p=q ∧ p.1=a then ExactScalar.one else ExactScalar.zero)).value *
      (if r=s ∧ r.1=a then ExactScalar.one else ExactScalar.zero).value)=
    (if entryPredicate ds .center p q r s then E.rat (entryWeight ds .center p.1)
      else ExactScalar.zero).value
  have hv (P : Prop) [Decidable P] (A B : ExactScalar) :
      (if P then A else B).value = if P then A.value else B.value := by
    split_ifs <;> rfl
  simp only [ExactScalar.value_mul,hv,E.rat_value,ExactScalar.value_one,
    ExactScalar.value_zero,center_predicate,entryWeight]
  exact center_support_sum (fun t : N.Coordinate ds => t.1)
    (fun a => (((1/((ds.get a).1*(ds.get a).2 : ℚ)) : ℚ) : ℂ)) p q r s

/-- The original coordinate-counting proof is retained. Only the final
cancellation of its already observed residual is added. -/

theorem center_section {ds : List (ℕ × ℕ)}
    (hd : ∀ s∈ds,0<s.1 ∧ 0<s.2) :
    (centerObservation ds).value*(centerLift ds).value=1 := by
  ext a b
  have hn : ((ds.get b).1 : ℂ)*((ds.get b).2 : ℂ)≠0 := by
    apply mul_ne_zero
    · exact_mod_cast (ne_of_gt ((hd _ (List.get_mem ds b)).1))
    · exact_mod_cast (ne_of_gt ((hd _ (List.get_mem ds b)).2))
  rw [Matrix.mul_apply,← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type,ExactMatrix.value,centerObservation,centerLift,Equiv.symm_apply_apply]
  change (∑ i : Fin (N.dimension ds),∑ j : Fin (N.dimension ds),
    (if (N.coordinateEquiv ds i)=(N.coordinateEquiv ds j) ∧ (N.coordinateEquiv ds i).1=a
      then ExactScalar.one else ExactScalar.zero).value *
    (ExactScalar.mul (E.rat (1/((ds.get b).1*(ds.get b).2 : ℚ)))
      (if (N.coordinateEquiv ds i)=(N.coordinateEquiv ds j) ∧ (N.coordinateEquiv ds i).1=b
        then ExactScalar.one else ExactScalar.zero)).value)=(1 : CMatrix (Fin ds.length) (Fin ds.length)) a b
  simp only [ExactScalar.value_mul,E.rat_value,apply_ite,ExactScalar.value_one,ExactScalar.value_zero,
    Equiv.apply_eq_iff_eq,ite_and,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Equiv.sum_comp (N.coordinateEquiv ds).symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_sigma,Fintype.sum_prod_type]
  by_cases hab : a=b
  · subst b
    simp [Rat.cast_div,Rat.cast_natCast,Nat.cast_mul,Matrix.one_apply,hn]
    field_simp
    change (((ds.get a).1 : ℂ)*((ds.get a).2 : ℂ)) /
      (((ds.get a).1 : ℂ)*((ds.get a).2 : ℂ))=1
    exact div_self hn
  · simp [hab,Ne.symm hab,Matrix.one_apply]

theorem center_rank {ds : List (ℕ × ℕ)}
    (hd : ∀ s∈ds,0<s.1 ∧ 0<s.2) :
    (intended ds .center).value.rank=ds.length := by
  let U := (centerLift ds).value
  let Q := (centerObservation ds).value
  have hQU : Q*U=1 := center_section hd
  have hZU : (U*Q)*U=U := by rw [Matrix.mul_assoc,hQU,Matrix.mul_one]
  have hU : U.rank=ds.length := by
    apply Nat.le_antisymm
    · simpa using Matrix.rank_le_card_width U
    · have hh := Matrix.rank_mul_le_right Q U
      rw [hQU,Matrix.rank_one] at hh
      simpa using hh
  rw [← center_factorization]
  apply Nat.le_antisymm
  · exact (Matrix.rank_mul_le_left U Q).trans_eq hU
  · have hh := Matrix.rank_mul_le_left (U*Q) U
    rw [hZU,hU] at hh
    exact hh

theorem Correct.range_intersection_dimension {d : Data} (h : Correct d) :
    Module.finrank ℂ
      ↥(LinearMap.range (full d .left).value.mulVecLin ⊓ LinearMap.range (full d .right).value.mulVecLin)=
        d.sectors.length := by
  rw [h.range_intersection]
  change (full d .center).value.rank=d.sectors.length
  rw [h.formula .center]
  exact center_rank h.1.1.2.2.1

end
end SixBirdsQGGR.Certificate.HierarchyRecord

namespace SixBirdsQGGR.Certificate.HierarchyRecord
open scoped BigOperators Matrix ComplexOrder
noncomputable section

theorem traceMatrix_entry {n : ℕ} (M : ExactMatrix n n) :
    (ExpectationRecord.traceMatrix M).value 0 0=Matrix.trace M.value := by
  exact congrFun (congrFun (ExpectationRecord.traceMatrix_value M) (0 : Fin 1)) (0 : Fin 1)

theorem difference_value {m n : ℕ} (A B : ExactMatrix m n) :
    (difference A B).value=A.value-B.value := by
  have ha : (difference A B).value=A.value+(ExpectationRecord.scale (-1) B).value := by
    ext i j
    exact ExactScalar.value_add (A i j) (ExpectationRecord.scale (-1) B i j)
  rw [ha,ExpectationRecord.scale_value]
  simp only [Rat.cast_neg,Rat.cast_one,neg_one_smul,sub_eq_add_neg]

theorem hsSquared_entry {n : ℕ} (A : ExactMatrix n n) :
    (hsSquared A).value 0 0=Matrix.trace (A.value.conjTranspose*A.value) := by
  rw [hsSquared,traceMatrix_entry,ExactMatrix.value_mul,ExactMatrix.value_adjoint]

theorem pure_positive (n p : ℕ) : (pure n p).value.PosSemidef := by
  have he : (pure n p).value=Matrix.diagonal (fun i : Fin n => if i.val=p then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases hi : i.val=p <;> simp [pure,ExactMatrix.value,hi]
    · by_cases hi : i.val=p <;> by_cases hj : j.val=p <;>
        simp_all [pure,ExactMatrix.value,Matrix.diagonal_apply,Fin.ext_iff]
  rw [he]
  exact Matrix.PosSemidef.diagonal (fun i => by split_ifs <;> norm_num)

theorem Correct.stage_equations {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2)
    (e : E.Equation) (he : e∈stateTasks d dir p t.val) : e.Holds := by
  apply h.pair_equations dir p hp e
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨t.val,List.mem_range.mpr t.isLt,he⟩

theorem Correct.state_return {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) :
    (state d p t.val).value=(pure _ (position d dir p t.val)).value := by
  exact h.stage_equations dir p hp t
    (E.equation (state d p t.val) (pure (N.dimension d.sectors) (position d dir p t.val)))
    (by simp only [stateTasks,List.mem_cons]; exact Or.inl True.intro)

theorem Correct.state_trace {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) :
    Matrix.trace (state d p t.val).value=1 := by
  have he := h.stage_equations dir p hp t
    (E.equation (ExpectationRecord.traceMatrix (state d p t.val)) (traceOne 1))
    (by simp [stateTasks])
  dsimp only [SixBirdsQGGR.Certificate.ExpectationRecord.Equation.Holds,E.equation] at he
  have hh := congrFun (congrFun he (0 : Fin 1)) (0 : Fin 1)
  change (ExpectationRecord.traceMatrix (state d p t.val)).value (0 : Fin 1) (0 : Fin 1)=
    (traceOne 1).value (0 : Fin 1) (0 : Fin 1) at hh
  rw [traceMatrix_entry] at hh
  simpa only [traceOne,ExactMatrix.value,ExactScalar.value_one] using hh

def Correct.inputDensity {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) : Density (Fin (N.dimension d.sectors)) where
  matrix := (state d p t.val).value
  positive := by rw [h.state_return dir p hp t]; exact pure_positive _ _
  trace_one := h.state_trace dir p hp t

theorem Correct.input_pure {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) :
    (h.inputDensity dir p hp t).matrix.conjTranspose=(h.inputDensity dir p hp t).matrix ∧
    (h.inputDensity dir p hp t).matrix*(h.inputDensity dir p hp t).matrix=
      (h.inputDensity dir p hp t).matrix := by
  constructor
  · have he := h.stage_equations dir p hp t
      (E.equation (ExactMatrix.adjoint (state d p t.val)) (state d p t.val))
      (by simp [stateTasks])
    exact (ExactMatrix.value_adjoint _).symm.trans he
  · have he := h.stage_equations dir p hp t
      (E.equation (ExactMatrix.mul (state d p t.val) (state d p t.val)) (state d p t.val))
      (by simp [stateTasks])
    exact (ExactMatrix.value_mul _ _).symm.trans he

theorem Correct.output_return {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) :
    (output d p t.val).value=physical d dir.different (state d p t.val).value := by
  have he := h.stage_equations dir p hp t
    (E.equation (E.vec (output d p t.val))
      (ExactMatrix.mul (full d dir.different) (E.vec (state d p t.val))))
    (by simp [stateTasks])
  apply E.vector_injective
  rw [physical,E.vector_unvector]
  funext i
  dsimp only [SixBirdsQGGR.Certificate.ExpectationRecord.Equation.Holds,E.equation] at he
  have hi := congrFun (congrFun he i) (0 : Fin 1)
  simpa only [ExpectationRecord.vec_value_entry,ExpectationRecord.mul_vec_value] using hi

theorem Correct.output_positive {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) :
    (output d p t.val).value.PosSemidef := by
  have hn := h.2.2 dir p hp t
  have he : (output d p t.val).value=Matrix.diagonal (fun i => (output d p t.val).value i i) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simpa [Matrix.diagonal_apply,hij] using hn.1 i j hij
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro i
  obtain ⟨r,hr,hp⟩ := hn.2 i
  change 0 ≤ (output d p t.val i i).value
  rw [hr]
  exact Complex.nonneg_iff.mpr ⟨by simpa using hp,by simp⟩

theorem Correct.output_trace {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) :
    Matrix.trace (output d p t.val).value=1 := by
  have he := h.stage_equations dir p hp t
    (E.equation (ExpectationRecord.traceMatrix (output d p t.val)) (traceOne 1))
    (by simp [stateTasks])
  dsimp only [SixBirdsQGGR.Certificate.ExpectationRecord.Equation.Holds,E.equation] at he
  have hh := congrFun (congrFun he (0 : Fin 1)) (0 : Fin 1)
  change (ExpectationRecord.traceMatrix (output d p t.val)).value (0 : Fin 1) (0 : Fin 1)=
    (traceOne 1).value (0 : Fin 1) (0 : Fin 1) at hh
  rw [traceMatrix_entry] at hh
  simpa only [traceOne,ExactMatrix.value,ExactScalar.value_one] using hh

def Correct.outputDensity {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) (t : Fin 2) : Density (Fin (N.dimension d.sectors)) where
  matrix := (output d p t.val).value
  positive := h.output_positive dir p hp t
  trace_one := h.output_trace dir p hp t

theorem Correct.same_readout {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) :
    physical d dir.same (state d p 0).value=physical d dir.same (state d p 1).value := by
  have he := h.pair_equations dir p hp
    (E.equation (ExactMatrix.mul (full d dir.same) (E.vec (difference (state d p 0) (state d p 1))))
      (fun _ _ => ExactScalar.zero))
    (by simp [pairTasks])
  have hv : (full d dir.same).value *ᵥ E.vector ((state d p 0).value-(state d p 1).value)=0 := by
    funext i
    dsimp only [SixBirdsQGGR.Certificate.ExpectationRecord.Equation.Holds,E.equation] at he
    have hi := congrFun (congrFun he i) (0 : Fin 1)
    rw [ExpectationRecord.mul_vec_value,difference_value] at hi
    simpa only [ExactMatrix.value,ExactScalar.value_zero] using hi
  apply E.vector_injective
  simp only [physical,E.vector_unvector]
  apply sub_eq_zero.mp
  have hs : E.vector ((state d p 0).value-(state d p 1).value)=
      E.vector (state d p 0).value-E.vector (state d p 1).value := rfl
  rw [hs,Matrix.mulVec_sub] at hv
  exact hv

theorem Correct.gap {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) :
    Matrix.trace (((output d p 0).value-(output d p 1).value).conjTranspose*
      ((output d p 0).value-(output d p 1).value))=(p.gapSquared : ℂ) ∧
    p.gapSquared=2/(dir.denominator (d.sectors.getD p.sector (0,0)) : ℚ) ∧ 0<p.gapSquared := by
  have he := h.pair_equations dir p hp
    (E.equation (hsSquared (difference (output d p 0) (output d p 1)))
      (fun _ _ => E.rat p.gapSquared)) (by simp [pairTasks])
  dsimp only [SixBirdsQGGR.Certificate.ExpectationRecord.Equation.Holds,E.equation] at he
  have hi := congrFun (congrFun he (0 : Fin 1)) (0 : Fin 1)
  rw [hsSquared_entry,difference_value] at hi
  have hs := (h.1.2 dir).2 p hp
  refine ⟨?_,hs.2.2.2⟩
  simpa only [ExactMatrix.value,E.rat_value] using hi

theorem Correct.output_ne {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) : (output d p 0).value≠(output d p 1).value := by
  intro he
  have hg := (h.gap dir p hp).1
  rw [he,sub_self,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero] at hg
  have hz : p.gapSquared=0 := by exact_mod_cast hg.symm
  have hp0 := (h.gap dir p hp).2.2
  rw [hz] at hp0
  exact (lt_irrefl _ hp0)

/-- Full canonical lawful pair, for EVERY supplied pair in EITHER direction. -/
theorem Correct.lawful_split {d : Data} (h : Correct d) (dir : Direction)
    (p : Pair) (hp : p∈d.splits.get dir) :
    physical d dir.same (h.inputDensity dir p hp 0).matrix=
      physical d dir.same (h.inputDensity dir p hp 1).matrix ∧
    physical d dir.different (h.inputDensity dir p hp 0).matrix≠
      physical d dir.different (h.inputDensity dir p hp 1).matrix ∧
    (∀ t : Fin 2,(h.inputDensity dir p hp t).matrix.conjTranspose=(h.inputDensity dir p hp t).matrix ∧
      (h.inputDensity dir p hp t).matrix*(h.inputDensity dir p hp t).matrix=(h.inputDensity dir p hp t).matrix) ∧
    (∀ t : Fin 2,(h.outputDensity dir p hp t).matrix=
      physical d dir.different (h.inputDensity dir p hp t).matrix) := by
  refine ⟨h.same_readout dir p hp,?_,h.input_pure dir p hp,?_⟩
  · intro he
    apply h.output_ne dir p hp
    exact (h.output_return dir p hp (0 : Fin 2)).trans
      (he.trans (h.output_return dir p hp (1 : Fin 2)).symm)
  · intro t; exact h.output_return dir p hp t

end
end SixBirdsQGGR.Certificate.HierarchyRecord

namespace SixBirdsQGGR.Certificate.HierarchyRecord
open scoped BigOperators Matrix ComplexOrder
noncomputable section

/-- Entry equality is checked on the full n² by n² superoperator, so this
quantifies over EVERY matrix unit and EVERY output entry. -/
theorem Correct.entries {d : Data} (h : Correct d) (k : E.Name)
    (o i : Fin (N.dimension d.sectors*N.dimension d.sectors)) :
    (full d k).value o i=(intended d.sectors k).value o i :=
  congrFun (congrFun (h.formula k) o) i

theorem matrix_unit_action {n : ℕ} (A : CMatrix (Fin (n*n)) (Fin (n*n)))
    (p q i j : Fin n) :
    E.unvector (A *ᵥ E.vector (Matrix.single i j 1)) p q=
      A (finProdFinEquiv (p,q)) (finProdFinEquiv (i,j)) := by
  change (∑ t : Fin (n*n),A (finProdFinEquiv (p,q)) t*E.vector (Matrix.single i j 1) t)=_
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp [Fintype.sum_prod_type,E.vector_row_major,Matrix.single_apply,mul_ite]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem Correct.all_matrix_units {d : Data} (h : Correct d) (k : E.Name)
    (p q i j : Fin (N.dimension d.sectors)) :
    physical d k (Matrix.single i j 1) p q=
      (intended d.sectors k).value (finProdFinEquiv (p,q)) (finProdFinEquiv (i,j)) := by
  rw [physical,matrix_unit_action]
  exact h.entries k _ _

theorem Correct.wedge_pinching {d : Data} (h : Correct d) (k : E.Name)
    (hk : k=.left ∨ k=.right) :
    (full d k).value*(full d .pinching).value=(full d k).value := by
  have he := h.composition_equations
    (E.equation (ExactMatrix.mul (full d k) (full d .pinching)) (full d k))
    (by rcases hk with rfl|rfl <;> simp [compositionTasks])
  exact (ExactMatrix.value_mul _ _).symm.trans he

theorem Correct.center_wedge {d : Data} (h : Correct d) (k : E.Name)
    (hk : k=.left ∨ k=.right) :
    (full d .center).value*(full d k).value=(full d .center).value ∧
    (full d k).value*(full d .center).value=(full d .center).value := by
  constructor
  · have he := h.composition_equations
      (E.equation (ExactMatrix.mul (full d .center) (full d k)) (full d .center))
      (by rcases hk with rfl|rfl <;> simp [compositionTasks])
    exact (ExactMatrix.value_mul _ _).symm.trans he
  · have he := h.composition_equations
      (E.equation (ExactMatrix.mul (full d k) (full d .center)) (full d .center))
      (by rcases hk with rfl|rfl <;> simp [compositionTasks])
    exact (ExactMatrix.value_mul _ _).symm.trans he

/-- The source's complete composition suite, on every complex input matrix. -/
theorem Correct.composition_suite {d : Data} (h : Correct d)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d .left (physical d .right M)=physical d .center M ∧
    physical d .right (physical d .left M)=physical d .center M ∧
    (∀ k : E.Name,k=.left ∨ k=.right →
      physical d k (physical d .pinching M)=physical d k M ∧
      physical d .center (physical d k M)=physical d .center M ∧
      physical d k (physical d .center M)=physical d .center M) := by
  refine ⟨?_,?_,?_⟩
  · rw [physical_composition,h.left_right]; rfl
  · rw [physical_composition,h.right_left]; rfl
  · intro k hk
    refine ⟨?_,?_,?_⟩
    · rw [physical_composition,h.wedge_pinching k hk]; rfl
    · rw [physical_composition,(h.center_wedge k hk).1]; rfl
    · rw [physical_composition,(h.center_wedge k hk).2]; rfl

end
end SixBirdsQGGR.Certificate.HierarchyRecord

namespace SixBirdsQGGR.Certificate.HierarchyRecord
open scoped BigOperators Matrix ComplexOrder

theorem getD_sector (ds : List (ℕ × ℕ)) (a : Fin ds.length) : ds.getD a.val (0,0)=ds.get a := by
  simp [List.getD_eq_getElem?_getD]

theorem expected_member_iff (ds : List (ℕ × ℕ)) (dir : Direction) (a : ℕ) :
    a∈expected ds dir ↔ a<ds.length ∧ 2≤dir.factor (ds.getD a (0,0)) := by
  simp [expected,List.mem_filter,List.mem_range]

/-- The scalar recovery branches are exactly the source's empty expected sets.
This holds for every nonempty positive factor list, including unequal sectors. -/
theorem expected_nil_iff_scalar {ds : List (ℕ × ℕ)}
    (hd : ∀ s∈ds,0<s.1 ∧ 0<s.2) (dir : Direction) :
    expected ds dir=[] ↔ ∀ a : Fin ds.length,dir.factor (ds.get a)=1 := by
  constructor
  · intro he a
    have hp : 0<dir.factor (ds.get a) := by
      have hs := hd _ (List.get_mem ds a)
      cases dir with
      | rightThroughLeft => exact hs.2
      | leftThroughRight => exact hs.1
    have hn : ¬2≤dir.factor (ds.get a) := by
      intro ha
      have hm : a.val∈expected ds dir := (expected_member_iff _ _ _).mpr
        ⟨a.isLt,by simpa only [getD_sector] using ha⟩
      rw [he] at hm
      cases hm
    omega
  · intro hs
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hb,hf⟩ := (expected_member_iff _ _ _).mp ha
    have h := hs ⟨a,hb⟩
    rw [getD_sector ds ⟨a,hb⟩,h] at hf
    omega

theorem Correct.complete_pairs {d : Data} (h : Correct d) (dir : Direction)
    (a : ℕ) (ha : a∈expected d.sectors dir) :
    ∃ p∈d.splits.get dir,p.sector=a := by
  have hm : a∈(d.splits.get dir).map Pair.sector := ((h.1.2 dir).1.2.mem_iff).mpr ha
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
  exact ⟨p,hp,he⟩

theorem Correct.pair_count {d : Data} (h : Correct d) (dir : Direction) :
    (d.splits.get dir).length=(expected d.sectors dir).length := by
  simpa only [List.length_map] using (h.1.2 dir).1.2.length_eq

theorem Correct.no_duplicate_pairs {d : Data} (h : Correct d) (dir : Direction) :
    ((d.splits.get dir).map Pair.sector).Nodup := (h.1.2 dir).1.1

noncomputable section

theorem Correct.scalar_recovery {d : Data} (h : Correct d) (dir : Direction)
    (he : expected d.sectors dir=[]) :
    (full d dir.different).value*(full d dir.same).value=(full d dir.different).value := by
  have hh := h.2.1
    (E.equation (ExactMatrix.mul (full d dir.different) (full d dir.same)) (full d dir.different))
    (by
      apply List.mem_append_right
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨dir,by cases dir <;> simp [directions],?_⟩
      apply List.mem_append_right
      simp [recoveryTasks,he])
  exact (ExactMatrix.value_mul _ _).symm.trans hh

/-- Explicit TOTAL postprocessor: apply the target channel to the supplied
same readout. The equality holds on every complex matrix, hence on densities. -/
theorem Correct.scalar_recovery_total {d : Data} (h : Correct d) (dir : Direction)
    (hs : ∀ a : Fin d.sectors.length,dir.factor (d.sectors.get a)=1)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d dir.different (physical d dir.same M)=physical d dir.different M := by
  have he := (expected_nil_iff_scalar h.1.1.2.2.1 dir).mpr hs
  rw [physical_composition,h.scalar_recovery dir he]
  rfl

def densityReadout (d : Data) (k : E.Name) : Density (Fin (N.dimension d.sectors)) →
    CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)) := fun ρ => physical d k ρ.matrix

/-- Exact global nonlinear nonfactorization on the WHOLE lawful density input
carrier. The split list is exhaustive; no linearity is imposed on f. -/
theorem Correct.nonfactorization_iff {d : Data} (h : Correct d) (dir : Direction) :
    ¬Hierarchy.Factors (densityReadout d dir.same) (densityReadout d dir.different) ↔
      expected d.sectors dir≠[] := by
  constructor
  · intro hn he
    apply hn
    refine ⟨physical d dir.different,?_⟩
    intro ρ
    change physical d dir.different ρ.matrix=physical d dir.different (physical d dir.same ρ.matrix)
    rw [physical_composition,h.scalar_recovery dir he]
    rfl
  · intro he hf
    obtain ⟨a,ha⟩ : ∃ a,a∈expected d.sectors dir := by
      cases hx : expected d.sectors dir with
      | nil => exact False.elim (he hx)
      | cons a as => exact ⟨a,by simp [hx]⟩
    obtain ⟨p,hp,_⟩ := h.complete_pairs dir a ha
    obtain ⟨same,ne,_,_⟩ := h.lawful_split dir p hp
    obtain ⟨f,hf⟩ := hf
    apply ne
    change densityReadout d dir.different (h.inputDensity dir p hp 0)=
      densityReadout d dir.different (h.inputDensity dir p hp 1)
    rw [hf (h.inputDensity dir p hp 0),hf (h.inputDensity dir p hp 1)]
    exact congrArg f same

theorem Correct.nonfactorization_scalar_iff {d : Data} (h : Correct d) (dir : Direction) :
    Hierarchy.Factors (densityReadout d dir.same) (densityReadout d dir.different) ↔
      ∀ a : Fin d.sectors.length,dir.factor (d.sectors.get a)=1 := by
  rw [← expected_nil_iff_scalar h.1.1.2.2.1 dir]
  have hh := h.nonfactorization_iff dir
  tauto

theorem Correct.siblings_iff {d : Data} (h : Correct d) :
    (¬Hierarchy.Factors (densityReadout d .left) (densityReadout d .right) ∧
     ¬Hierarchy.Factors (densityReadout d .right) (densityReadout d .left)) ↔
      expected d.sectors .rightThroughLeft≠[] ∧ expected d.sectors .leftThroughRight≠[] := by
  exact and_congr (h.nonfactorization_iff .rightThroughLeft) (h.nonfactorization_iff .leftThroughRight)

theorem Correct.siblings_of_same_sector {d : Data} (h : Correct d) (a : Fin d.sectors.length)
    (ha : 2≤(d.sectors.get a).1) (hb : 2≤(d.sectors.get a).2) :
    ¬Hierarchy.Factors (densityReadout d .left) (densityReadout d .right) ∧
    ¬Hierarchy.Factors (densityReadout d .right) (densityReadout d .left) := by
  apply h.siblings_iff.mpr
  constructor
  · intro he
    have hm := (expected_member_iff d.sectors .rightThroughLeft a.val).mpr
      ⟨a.isLt,by simpa [Direction.factor,getD_sector] using hb⟩
    rw [he] at hm; cases hm
  · intro he
    have hm := (expected_member_iff d.sectors .leftThroughRight a.val).mpr
      ⟨a.isLt,by simpa [Direction.factor,getD_sector] using ha⟩
    rw [he] at hm; cases hm

/-- The source row_join is horizontal concatenation. This proof identifies its
actual range as the sum of ranges, before taking any dimensions. -/
theorem range_fromCols {n : ℕ} (L R : CMatrix (Fin n) (Fin n)) :
    LinearMap.range (Matrix.fromCols L R).mulVecLin=
      LinearMap.range L.mulVecLin ⊔ LinearMap.range R.mulVecLin := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    have he := Matrix.fromCols_mulVec L R v
    change (Matrix.fromCols L R) *ᵥ v∈_
    rw [he]
    exact Submodule.add_mem_sup ⟨v ∘ Sum.inl,rfl⟩ ⟨v ∘ Sum.inr,rfl⟩
  · intro hy
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hy
    obtain ⟨x,hx⟩ := hu
    obtain ⟨z,hz⟩ := hv
    refine ⟨Sum.elim x z,?_⟩
    change (Matrix.fromCols L R) *ᵥ Sum.elim x z=y
    change L *ᵥ x=u at hx
    change R *ᵥ z=v at hz
    rw [Matrix.fromCols_mulVec_sumElim,hx,hz,he]

/-- The exact rank arithmetic used by hierarchy_certificates.py, derived from
actual range intersection and the proven concrete center section. -/
theorem Correct.source_rank_arithmetic {d : Data} (h : Correct d) :
    (full d .left).value.rank+(full d .right).value.rank-
      (Matrix.fromCols (full d .left).value (full d .right).value).rank=d.sectors.length ∧
    (full d .center).value.rank=d.sectors.length := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (full d .left).value.mulVecLin)
    (LinearMap.range (full d .right).value.mulVecLin)
  have hc : Module.finrank ℂ ↥(LinearMap.range (full d .center).value.mulVecLin)=d.sectors.length := by
    change (full d .center).value.rank=d.sectors.length
    rw [h.formula .center]
    exact center_rank h.1.1.2.2.1
  rw [h.range_intersection,hc] at hdim
  constructor
  · change Module.finrank ℂ ↥(LinearMap.range (full d .left).value.mulVecLin)+
      Module.finrank ℂ ↥(LinearMap.range (full d .right).value.mulVecLin)-
      Module.finrank ℂ ↥(LinearMap.range (Matrix.fromCols (full d .left).value (full d .right).value).mulVecLin)=_
    rw [range_fromCols]
    omega
  · exact hc

def rowJoin {n : ℕ} (L R : CMatrix (Fin n) (Fin n)) :
    CMatrix (Fin n) (Fin (n+n)) :=
  (Matrix.fromCols L R).reindex (Equiv.refl _) finSumFinEquiv

theorem rowJoin_left {n : ℕ} (L R : CMatrix (Fin n) (Fin n)) (i j : Fin n) :
    rowJoin L R i (Fin.castAdd n j)=L i j := by
  simp [rowJoin,Matrix.reindex_apply,finSumFinEquiv_symm_apply_castAdd]

theorem rowJoin_right {n : ℕ} (L R : CMatrix (Fin n) (Fin n)) (i j : Fin n) :
    rowJoin L R i (Fin.natAdd n j)=R i j := by
  change Matrix.fromCols L R i (finSumFinEquiv.symm (Fin.natAdd n j))=R i j
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem Correct.source_rowJoin_arithmetic {d : Data} (h : Correct d) :
    (full d .left).value.rank+(full d .right).value.rank-
      (rowJoin (full d .left).value (full d .right).value).rank=d.sectors.length := by
  rw [rowJoin,Matrix.rank_reindex]
  exact h.source_rank_arithmetic.1

/-- Acceptance returns original data, ALL finite source equations, actual
intersection/rank arithmetic, BOTH complete witness families, the exact gap,
and both scalar-factor total recovery branches. -/
theorem accepts_native {j : Lean.Json} (hj : accepts j=true) :
    ∃ d,Denotes j d ∧ Correct d ∧
      (Module.finrank ℂ ↥(LinearMap.range (full d .left).value.mulVecLin ⊓
        LinearMap.range (full d .right).value.mulVecLin)=d.sectors.length) ∧
      (∀ dir : Direction,(d.splits.get dir).length=(expected d.sectors dir).length) ∧
      (∀ dir : Direction,∀ p∈d.splits.get dir,
        Matrix.trace (((output d p 0).value-(output d p 1).value).conjTranspose*
          ((output d p 0).value-(output d p 1).value))=(p.gapSquared : ℂ) ∧ 0<p.gapSquared) ∧
      (∀ dir : Direction,Hierarchy.Factors (densityReadout d dir.same) (densityReadout d dir.different) ↔
        ∀ a : Fin d.sectors.length,dir.factor (d.sectors.get a)=1) := by
  obtain ⟨d,hd,hc⟩ := (accepts_iff j).mp hj
  exact ⟨d,hd,hc,hc.range_intersection_dimension,hc.pair_count,
    fun dir p hp => ⟨(hc.gap dir p hp).1,(hc.gap dir p hp).2.2⟩,
    hc.nonfactorization_scalar_iff⟩

end
end SixBirdsQGGR.Certificate.HierarchyRecord

/- P4772 COMPLETE ORIGINAL P10 AST and all matrix leaves. Source only. -/
namespace SixBirdsQGGR.Certificate.HierarchyRecord.Original
open Lean
open scoped BigOperators Matrix ComplexOrder

def matrix0 : SparseData := ⟨64,64,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩, ⟨2,2,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩, ⟨8,8,⟨1,0,0,0⟩⟩, ⟨9,9,⟨1,0,0,0⟩⟩, ⟨10,10,⟨1,0,0,0⟩⟩, ⟨11,11,⟨1,0,0,0⟩⟩, ⟨16,16,⟨1,0,0,0⟩⟩, ⟨17,17,⟨1,0,0,0⟩⟩, ⟨18,18,⟨1,0,0,0⟩⟩, ⟨19,19,⟨1,0,0,0⟩⟩, ⟨24,24,⟨1,0,0,0⟩⟩, ⟨25,25,⟨1,0,0,0⟩⟩, ⟨26,26,⟨1,0,0,0⟩⟩, ⟨27,27,⟨1,0,0,0⟩⟩, ⟨36,36,⟨1,0,0,0⟩⟩, ⟨37,37,⟨1,0,0,0⟩⟩, ⟨44,44,⟨1,0,0,0⟩⟩, ⟨45,45,⟨1,0,0,0⟩⟩, ⟨54,54,⟨1,0,0,0⟩⟩, ⟨55,55,⟨1,0,0,0⟩⟩, ⟨62,62,⟨1,0,0,0⟩⟩, ⟨63,63,⟨1,0,0,0⟩⟩]⟩
def rawMatrix0 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨9,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨10,0⟩, .num ⟨10,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨11,0⟩, .num ⟨11,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨16,0⟩, .num ⟨16,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨17,0⟩, .num ⟨17,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨18,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨19,0⟩, .num ⟨19,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨24,0⟩, .num ⟨24,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨25,0⟩, .num ⟨25,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨26,0⟩, .num ⟨26,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨27,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨36,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨37,0⟩, .num ⟨37,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨44,0⟩, .num ⟨44,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨45,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨54,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨55,0⟩, .num ⟨55,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨62,0⟩, .num ⟨62,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨63,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix0 : matrix? rawMatrix0=some matrix0 := by decide +kernel

def matrix1 : SparseData := ⟨64,64,[⟨0,0,⟨(1/4),0,0,0⟩⟩, ⟨0,9,⟨(1/4),0,0,0⟩⟩, ⟨0,18,⟨(1/4),0,0,0⟩⟩, ⟨0,27,⟨(1/4),0,0,0⟩⟩, ⟨9,0,⟨(1/4),0,0,0⟩⟩, ⟨9,9,⟨(1/4),0,0,0⟩⟩, ⟨9,18,⟨(1/4),0,0,0⟩⟩, ⟨9,27,⟨(1/4),0,0,0⟩⟩, ⟨18,0,⟨(1/4),0,0,0⟩⟩, ⟨18,9,⟨(1/4),0,0,0⟩⟩, ⟨18,18,⟨(1/4),0,0,0⟩⟩, ⟨18,27,⟨(1/4),0,0,0⟩⟩, ⟨27,0,⟨(1/4),0,0,0⟩⟩, ⟨27,9,⟨(1/4),0,0,0⟩⟩, ⟨27,18,⟨(1/4),0,0,0⟩⟩, ⟨27,27,⟨(1/4),0,0,0⟩⟩, ⟨36,36,⟨(1/2),0,0,0⟩⟩, ⟨36,45,⟨(1/2),0,0,0⟩⟩, ⟨45,36,⟨(1/2),0,0,0⟩⟩, ⟨45,45,⟨(1/2),0,0,0⟩⟩, ⟨54,54,⟨(1/2),0,0,0⟩⟩, ⟨54,63,⟨(1/2),0,0,0⟩⟩, ⟨63,54,⟨(1/2),0,0,0⟩⟩, ⟨63,63,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix1 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨9,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨18,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨27,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨9,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨18,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨27,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨9,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨18,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨27,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨9,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨18,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨27,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨36,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨45,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨36,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨45,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨54,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨63,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨54,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨63,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix1 : matrix? rawMatrix1=some matrix1 := by decide +kernel

def matrix2 : SparseData := ⟨64,64,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,9,⟨(1/2),0,0,0⟩⟩, ⟨2,2,⟨(1/2),0,0,0⟩⟩, ⟨2,11,⟨(1/2),0,0,0⟩⟩, ⟨9,0,⟨(1/2),0,0,0⟩⟩, ⟨9,9,⟨(1/2),0,0,0⟩⟩, ⟨11,2,⟨(1/2),0,0,0⟩⟩, ⟨11,11,⟨(1/2),0,0,0⟩⟩, ⟨16,16,⟨(1/2),0,0,0⟩⟩, ⟨16,25,⟨(1/2),0,0,0⟩⟩, ⟨18,18,⟨(1/2),0,0,0⟩⟩, ⟨18,27,⟨(1/2),0,0,0⟩⟩, ⟨25,16,⟨(1/2),0,0,0⟩⟩, ⟨25,25,⟨(1/2),0,0,0⟩⟩, ⟨27,18,⟨(1/2),0,0,0⟩⟩, ⟨27,27,⟨(1/2),0,0,0⟩⟩, ⟨36,36,⟨(1/2),0,0,0⟩⟩, ⟨36,45,⟨(1/2),0,0,0⟩⟩, ⟨45,36,⟨(1/2),0,0,0⟩⟩, ⟨45,45,⟨(1/2),0,0,0⟩⟩, ⟨54,54,⟨1,0,0,0⟩⟩, ⟨55,55,⟨1,0,0,0⟩⟩, ⟨62,62,⟨1,0,0,0⟩⟩, ⟨63,63,⟨1,0,0,0⟩⟩]⟩
def rawMatrix2 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨9,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨11,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨9,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨11,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨11,0⟩, .num ⟨11,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨16,0⟩, .num ⟨16,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨16,0⟩, .num ⟨25,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨18,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨27,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨25,0⟩, .num ⟨16,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨25,0⟩, .num ⟨25,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨18,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨27,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨36,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨45,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨36,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨45,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨54,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨55,0⟩, .num ⟨55,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨62,0⟩, .num ⟨62,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨63,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix2 : matrix? rawMatrix2=some matrix2 := by decide +kernel

def matrix3 : SparseData := ⟨64,64,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,18,⟨(1/2),0,0,0⟩⟩, ⟨1,1,⟨(1/2),0,0,0⟩⟩, ⟨1,19,⟨(1/2),0,0,0⟩⟩, ⟨8,8,⟨(1/2),0,0,0⟩⟩, ⟨8,26,⟨(1/2),0,0,0⟩⟩, ⟨9,9,⟨(1/2),0,0,0⟩⟩, ⟨9,27,⟨(1/2),0,0,0⟩⟩, ⟨18,0,⟨(1/2),0,0,0⟩⟩, ⟨18,18,⟨(1/2),0,0,0⟩⟩, ⟨19,1,⟨(1/2),0,0,0⟩⟩, ⟨19,19,⟨(1/2),0,0,0⟩⟩, ⟨26,8,⟨(1/2),0,0,0⟩⟩, ⟨26,26,⟨(1/2),0,0,0⟩⟩, ⟨27,9,⟨(1/2),0,0,0⟩⟩, ⟨27,27,⟨(1/2),0,0,0⟩⟩, ⟨36,36,⟨1,0,0,0⟩⟩, ⟨37,37,⟨1,0,0,0⟩⟩, ⟨44,44,⟨1,0,0,0⟩⟩, ⟨45,45,⟨1,0,0,0⟩⟩, ⟨54,54,⟨(1/2),0,0,0⟩⟩, ⟨54,63,⟨(1/2),0,0,0⟩⟩, ⟨63,54,⟨(1/2),0,0,0⟩⟩, ⟨63,63,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix3 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨18,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨19,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨26,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨9,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨27,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨18,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨19,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨19,0⟩, .num ⟨19,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨26,0⟩, .num ⟨8,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨26,0⟩, .num ⟨26,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨9,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨27,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨36,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨37,0⟩, .num ⟨37,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨44,0⟩, .num ⟨44,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨45,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨54,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨63,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨54,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨63,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix3 : matrix? rawMatrix3=some matrix3 := by decide +kernel

def matrix4 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩]⟩
def rawMatrix4 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix4 : matrix? rawMatrix4=some matrix4 := by decide +kernel

def matrix5 : SparseData := ⟨8,8,[⟨1,1,⟨1,0,0,0⟩⟩]⟩
def rawMatrix5 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix5 : matrix? rawMatrix5=some matrix5 := by decide +kernel

def matrix6 : SparseData := ⟨8,8,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨2,2,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix6 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix6 : matrix? rawMatrix6=some matrix6 := by decide +kernel

def matrix7 : SparseData := ⟨8,8,[⟨1,1,⟨(1/2),0,0,0⟩⟩, ⟨3,3,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix7 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix7 : matrix? rawMatrix7=some matrix7 := by decide +kernel

def matrix8 : SparseData := ⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩]⟩
def rawMatrix8 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix8 : matrix? rawMatrix8=some matrix8 := by decide +kernel

def matrix9 : SparseData := ⟨8,8,[⟨5,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix9 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix9 : matrix? rawMatrix9=some matrix9 := by decide +kernel

def matrix10 : SparseData := ⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩]⟩
def rawMatrix10 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix10 : matrix? rawMatrix10=some matrix10 := by decide +kernel

def matrix11 : SparseData := ⟨8,8,[⟨5,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix11 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix11 : matrix? rawMatrix11=some matrix11 := by decide +kernel

def matrix12 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩]⟩
def rawMatrix12 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix12 : matrix? rawMatrix12=some matrix12 := by decide +kernel

def matrix13 : SparseData := ⟨8,8,[⟨2,2,⟨1,0,0,0⟩⟩]⟩
def rawMatrix13 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix13 : matrix? rawMatrix13=some matrix13 := by decide +kernel

def matrix14 : SparseData := ⟨8,8,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨1,1,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix14 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix14 : matrix? rawMatrix14=some matrix14 := by decide +kernel

def matrix15 : SparseData := ⟨8,8,[⟨2,2,⟨(1/2),0,0,0⟩⟩, ⟨3,3,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix15 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix15 : matrix? rawMatrix15=some matrix15 := by decide +kernel

def matrix16 : SparseData := ⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩]⟩
def rawMatrix16 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix16 : matrix? rawMatrix16=some matrix16 := by decide +kernel

def matrix17 : SparseData := ⟨8,8,[⟨7,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix17 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix17 : matrix? rawMatrix17=some matrix17 := by decide +kernel

def matrix18 : SparseData := ⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩]⟩
def rawMatrix18 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix18 : matrix? rawMatrix18=some matrix18 := by decide +kernel

def matrix19 : SparseData := ⟨8,8,[⟨7,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix19 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix19 : matrix? rawMatrix19=some matrix19 := by decide +kernel

def right_through_leftPair0 : Pair := ⟨0,[matrix4,matrix5],[matrix6,matrix7],1⟩
def right_through_leftPair1 : Pair := ⟨1,[matrix8,matrix9],[matrix10,matrix11],2⟩
def left_through_rightPair0 : Pair := ⟨0,[matrix12,matrix13],[matrix14,matrix15],1⟩
def left_through_rightPair1 : Pair := ⟨2,[matrix16,matrix17],[matrix18,matrix19],2⟩

def certificate : Data := ⟨1,[(2,2),(1,2),(2,1)],8,⟨matrix0,matrix1,matrix2,matrix3⟩,⟨[right_through_leftPair0,right_through_leftPair1],[left_through_rightPair0,left_through_rightPair1]⟩⟩
def raw : Json := Json.mkObj [("schema_version", .num ⟨1,0⟩), ("sector_dimensions", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨2,0⟩], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩]]), ("carrier", .num ⟨8,0⟩), ("maps", Json.mkObj [("pinching", rawMatrix0), ("center", rawMatrix1), ("left", rawMatrix2), ("right", rawMatrix3)]), ("split_pairs", Json.mkObj [("right_through_left", .arr #[Json.mkObj [("sector", .num ⟨0,0⟩), ("states", .arr #[rawMatrix4, rawMatrix5]), ("outputs", .arr #[rawMatrix6, rawMatrix7]), ("gap_squared", .str "1")], Json.mkObj [("sector", .num ⟨1,0⟩), ("states", .arr #[rawMatrix8, rawMatrix9]), ("outputs", .arr #[rawMatrix10, rawMatrix11]), ("gap_squared", .str "2")]]), ("left_through_right", .arr #[Json.mkObj [("sector", .num ⟨0,0⟩), ("states", .arr #[rawMatrix12, rawMatrix13]), ("outputs", .arr #[rawMatrix14, rawMatrix15]), ("gap_squared", .str "1")], Json.mkObj [("sector", .num ⟨2,0⟩), ("states", .arr #[rawMatrix16, rawMatrix17]), ("outputs", .arr #[rawMatrix18, rawMatrix19]), ("gap_squared", .str "2")]])])]

/- P4812 SOURCE ONLY / UNCOMPILED. Insert inside HierarchyRecord.Original,
   after `raw`, before `decoded`. No original definitions are replaced. -/

private theorem p4812_difference_value {m n : ℕ} (A B : ExactMatrix m n) :
    (difference A B).value=A.value-B.value := by
  ext i j
  change (ExactScalar.add (A i j) (ExactScalar.mul (E.rat (-1)) (B i j))).value=
    (A i j).value-(B i j).value
  rw [ExactScalar.value_add,ExactScalar.value_mul,E.rat_value]
  simp only [Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg]

private theorem p4812_mul_difference {m n k : ℕ} (A : ExactMatrix m n)
    (B C : ExactMatrix n k) :
    ExactMatrix.mul A (difference B C)=
      difference (ExactMatrix.mul A B) (ExactMatrix.mul A C) := by
  apply ExpectationRecord.exact_eq_of_value
  rw [ExactMatrix.value_mul,p4812_difference_value,p4812_difference_value,
    ExactMatrix.value_mul,ExactMatrix.value_mul,Matrix.mul_sub]

private theorem p4812_basis_action {m n : ℕ} (A : ExactMatrix m n)
    (V : ExactMatrix n 1) (W : ExactMatrix m 1) (r : Fin n)
    (hv : V=ExpectationRecord.basisColumn n r)
    (hc : (fun i (_ : Fin 1) => A i r)=W) : ExactMatrix.mul A V=W := by
  rw [hv,ExpectationRecord.exact_mul_basisColumn]
  exact hc

private theorem p4812_basis_kernel {n : ℕ} (A : ExactMatrix (n*n) (n*n))
    (S₀ S₁ : ExactMatrix n n) (r₀ r₁ : Fin (n*n))
    (h₀ : E.vec S₀=ExpectationRecord.basisColumn (n*n) r₀)
    (h₁ : E.vec S₁=ExpectationRecord.basisColumn (n*n) r₁)
    (hc : (fun i (_ : Fin 1) => A i r₀)=(fun i (_ : Fin 1) => A i r₁)) :
    ExactMatrix.mul A (E.vec (difference S₀ S₁))=(fun _ _ => ExactScalar.zero) := by
  change ExactMatrix.mul A (difference (E.vec S₀) (E.vec S₁))=_
  rw [p4812_mul_difference,h₀,h₁,ExpectationRecord.exact_mul_basisColumn,
    ExpectationRecord.exact_mul_basisColumn,hc]
  apply ExpectationRecord.exact_eq_of_value
  rw [p4812_difference_value,sub_self]
  ext i j
  simp only [Matrix.zero_apply,ExactMatrix.value,ExactScalar.value_zero]

private theorem p4812_equation_checked_of_exact {m n : ℕ} {A B : ExactMatrix m n}
    (h : A=B) : ExpectationRecord.Equation.check (E.equation A B)=true := by
  apply (E.equation_iff _).mpr
  change A.value=B.value
  exact congrArg ExactMatrix.value h

private theorem p4812_pair_assembly (d : Data) (dir : Direction) (p : Pair)
    (hs₀ : (stateTasks d dir p 0).all ExpectationRecord.Equation.check=true)
    (hs₁ : (stateTasks d dir p 1).all ExpectationRecord.Equation.check=true)
    (hk : ExpectationRecord.Equation.check
      (E.equation (ExactMatrix.mul (full d dir.same)
        (E.vec (difference (state d p 0) (state d p 1))))
        (fun _ _ => ExactScalar.zero))=true)
    (hg : ExpectationRecord.Equation.check
      (E.equation (hsSquared (difference (output d p 0) (output d p 1)))
        (fun _ _ => E.rat p.gapSquared))=true) :
    (pairTasks d dir p).all ExpectationRecord.Equation.check=true := by
  apply List.all_eq_true.mpr
  intro e he
  unfold pairTasks at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_flatMap.mp he with ⟨t,ht,he⟩
    have hlt : t<2 := List.mem_range.mp ht
    have ht : t=0 ∨ t=1 := by omega
    rcases ht with rfl | rfl
    · exact List.all_eq_true.mp hs₀ e he
    · exact List.all_eq_true.mp hs₁ e he
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact hk
    · exact hg

private theorem p4812_right_through_leftPair0_basis0 :
    E.vec (state certificate right_through_leftPair0 0)=
      ExpectationRecord.basisColumn 64 ⟨0,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix4)=
    ExpectationRecord.basisColumn 64 ⟨0,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix4) i j=
        ExpectationRecord.basisColumn 64 ⟨0,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair0_action0 :
    E.vec (output certificate right_through_leftPair0 0)=
      ExactMatrix.mul (full certificate .right) (E.vec (state certificate right_through_leftPair0 0)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨0,by decide +kernel⟩ : Fin 64)
    p4812_right_through_leftPair0_basis0
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .right i ⟨0,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix6) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair0_state0_checked :
    (stateTasks certificate .rightThroughLeft right_through_leftPair0 0).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_right_through_leftPair0_action0
  · decide +kernel

private theorem p4812_right_through_leftPair0_basis1 :
    E.vec (state certificate right_through_leftPair0 1)=
      ExpectationRecord.basisColumn 64 ⟨9,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix5)=
    ExpectationRecord.basisColumn 64 ⟨9,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix5) i j=
        ExpectationRecord.basisColumn 64 ⟨9,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair0_action1 :
    E.vec (output certificate right_through_leftPair0 1)=
      ExactMatrix.mul (full certificate .right) (E.vec (state certificate right_through_leftPair0 1)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨9,by decide +kernel⟩ : Fin 64)
    p4812_right_through_leftPair0_basis1
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .right i ⟨9,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix7) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair0_state1_checked :
    (stateTasks certificate .rightThroughLeft right_through_leftPair0 1).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_right_through_leftPair0_action1
  · decide +kernel

private theorem p4812_right_through_leftPair0_kernel :
    ExactMatrix.mul (full certificate .left)
      (E.vec (difference (state certificate right_through_leftPair0 0) (state certificate right_through_leftPair0 1)))=
      (fun _ _ => ExactScalar.zero) := by
  apply p4812_basis_kernel _ _ _
    (⟨0,by decide +kernel⟩ : Fin 64) (⟨9,by decide +kernel⟩ : Fin 64)
    p4812_right_through_leftPair0_basis0 p4812_right_through_leftPair0_basis1
  have h : ∀ (i : Fin 64),
      full certificate .left i ⟨0,by decide +kernel⟩=
        full certificate .left i ⟨9,by decide +kernel⟩ := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (fun _ => h i))

private theorem p4812_right_through_leftPair1_basis0 :
    E.vec (state certificate right_through_leftPair1 0)=
      ExpectationRecord.basisColumn 64 ⟨36,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix8)=
    ExpectationRecord.basisColumn 64 ⟨36,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix8) i j=
        ExpectationRecord.basisColumn 64 ⟨36,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair1_action0 :
    E.vec (output certificate right_through_leftPair1 0)=
      ExactMatrix.mul (full certificate .right) (E.vec (state certificate right_through_leftPair1 0)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨36,by decide +kernel⟩ : Fin 64)
    p4812_right_through_leftPair1_basis0
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .right i ⟨36,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix10) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair1_state0_checked :
    (stateTasks certificate .rightThroughLeft right_through_leftPair1 0).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_right_through_leftPair1_action0
  · decide +kernel

private theorem p4812_right_through_leftPair1_basis1 :
    E.vec (state certificate right_through_leftPair1 1)=
      ExpectationRecord.basisColumn 64 ⟨45,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix9)=
    ExpectationRecord.basisColumn 64 ⟨45,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix9) i j=
        ExpectationRecord.basisColumn 64 ⟨45,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair1_action1 :
    E.vec (output certificate right_through_leftPair1 1)=
      ExactMatrix.mul (full certificate .right) (E.vec (state certificate right_through_leftPair1 1)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨45,by decide +kernel⟩ : Fin 64)
    p4812_right_through_leftPair1_basis1
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .right i ⟨45,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix11) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_right_through_leftPair1_state1_checked :
    (stateTasks certificate .rightThroughLeft right_through_leftPair1 1).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_right_through_leftPair1_action1
  · decide +kernel

private theorem p4812_right_through_leftPair1_kernel :
    ExactMatrix.mul (full certificate .left)
      (E.vec (difference (state certificate right_through_leftPair1 0) (state certificate right_through_leftPair1 1)))=
      (fun _ _ => ExactScalar.zero) := by
  apply p4812_basis_kernel _ _ _
    (⟨36,by decide +kernel⟩ : Fin 64) (⟨45,by decide +kernel⟩ : Fin 64)
    p4812_right_through_leftPair1_basis0 p4812_right_through_leftPair1_basis1
  have h : ∀ (i : Fin 64),
      full certificate .left i ⟨36,by decide +kernel⟩=
        full certificate .left i ⟨45,by decide +kernel⟩ := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (fun _ => h i))

private theorem p4812_left_through_rightPair0_basis0 :
    E.vec (state certificate left_through_rightPair0 0)=
      ExpectationRecord.basisColumn 64 ⟨0,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix12)=
    ExpectationRecord.basisColumn 64 ⟨0,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix12) i j=
        ExpectationRecord.basisColumn 64 ⟨0,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair0_action0 :
    E.vec (output certificate left_through_rightPair0 0)=
      ExactMatrix.mul (full certificate .left) (E.vec (state certificate left_through_rightPair0 0)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨0,by decide +kernel⟩ : Fin 64)
    p4812_left_through_rightPair0_basis0
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .left i ⟨0,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix14) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair0_state0_checked :
    (stateTasks certificate .leftThroughRight left_through_rightPair0 0).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_left_through_rightPair0_action0
  · decide +kernel

private theorem p4812_left_through_rightPair0_basis1 :
    E.vec (state certificate left_through_rightPair0 1)=
      ExpectationRecord.basisColumn 64 ⟨18,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix13)=
    ExpectationRecord.basisColumn 64 ⟨18,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix13) i j=
        ExpectationRecord.basisColumn 64 ⟨18,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair0_action1 :
    E.vec (output certificate left_through_rightPair0 1)=
      ExactMatrix.mul (full certificate .left) (E.vec (state certificate left_through_rightPair0 1)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨18,by decide +kernel⟩ : Fin 64)
    p4812_left_through_rightPair0_basis1
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .left i ⟨18,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix15) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair0_state1_checked :
    (stateTasks certificate .leftThroughRight left_through_rightPair0 1).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_left_through_rightPair0_action1
  · decide +kernel

private theorem p4812_left_through_rightPair0_kernel :
    ExactMatrix.mul (full certificate .right)
      (E.vec (difference (state certificate left_through_rightPair0 0) (state certificate left_through_rightPair0 1)))=
      (fun _ _ => ExactScalar.zero) := by
  apply p4812_basis_kernel _ _ _
    (⟨0,by decide +kernel⟩ : Fin 64) (⟨18,by decide +kernel⟩ : Fin 64)
    p4812_left_through_rightPair0_basis0 p4812_left_through_rightPair0_basis1
  have h : ∀ (i : Fin 64),
      full certificate .right i ⟨0,by decide +kernel⟩=
        full certificate .right i ⟨18,by decide +kernel⟩ := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (fun _ => h i))

private theorem p4812_left_through_rightPair1_basis0 :
    E.vec (state certificate left_through_rightPair1 0)=
      ExpectationRecord.basisColumn 64 ⟨54,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix16)=
    ExpectationRecord.basisColumn 64 ⟨54,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix16) i j=
        ExpectationRecord.basisColumn 64 ⟨54,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair1_action0 :
    E.vec (output certificate left_through_rightPair1 0)=
      ExactMatrix.mul (full certificate .left) (E.vec (state certificate left_through_rightPair1 0)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨54,by decide +kernel⟩ : Fin 64)
    p4812_left_through_rightPair1_basis0
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .left i ⟨54,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix18) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair1_state0_checked :
    (stateTasks certificate .leftThroughRight left_through_rightPair1 0).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_left_through_rightPair1_action0
  · decide +kernel

private theorem p4812_left_through_rightPair1_basis1 :
    E.vec (state certificate left_through_rightPair1 1)=
      ExpectationRecord.basisColumn 64 ⟨63,by decide +kernel⟩ := by
  change E.vec (E.view 8 8 matrix17)=
    ExpectationRecord.basisColumn 64 ⟨63,by decide +kernel⟩
  have h : ∀ (i : Fin 64) (j : Fin 1),
      E.vec (E.view 8 8 matrix17) i j=
        ExpectationRecord.basisColumn 64 ⟨63,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair1_action1 :
    E.vec (output certificate left_through_rightPair1 1)=
      ExactMatrix.mul (full certificate .left) (E.vec (state certificate left_through_rightPair1 1)) := by
  symm
  apply p4812_basis_action _ _ _ (⟨63,by decide +kernel⟩ : Fin 64)
    p4812_left_through_rightPair1_basis1
  have h : ∀ (i : Fin 64) (j : Fin 1),
      full certificate .left i ⟨63,by decide +kernel⟩=
        E.vec (E.view 8 8 matrix19) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem p4812_left_through_rightPair1_state1_checked :
    (stateTasks certificate .leftThroughRight left_through_rightPair1 1).all
      ExpectationRecord.Equation.check=true := by
  simp only [stateTasks,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4812_equation_checked_of_exact p4812_left_through_rightPair1_action1
  · decide +kernel

private theorem p4812_left_through_rightPair1_kernel :
    ExactMatrix.mul (full certificate .right)
      (E.vec (difference (state certificate left_through_rightPair1 0) (state certificate left_through_rightPair1 1)))=
      (fun _ _ => ExactScalar.zero) := by
  apply p4812_basis_kernel _ _ _
    (⟨54,by decide +kernel⟩ : Fin 64) (⟨63,by decide +kernel⟩ : Fin 64)
    p4812_left_through_rightPair1_basis0 p4812_left_through_rightPair1_basis1
  have h : ∀ (i : Fin 64),
      full certificate .right i ⟨54,by decide +kernel⟩=
        full certificate .right i ⟨63,by decide +kernel⟩ := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (fun _ => h i))



theorem decoded : decode? raw=some certificate := by decide +kernel
theorem structural_checked : Structural certificate := by decide +kernel

/- P4807 SPARSE SOURCE ONLY. Insert after Original.structural_checked
INSTEAD OF Insertion.lean; Replacement.lean stays unchanged.
The semantic suffix beginning at private theorem formula is byte-for-byte
identical to the initial draft. Finite checks below contain NO matrix product.
Each P9 observation column is identified as zero or one basisColumn. -/
namespace P4807

private def selectedBasis (n : ℕ) : Option (Fin n) → ExactMatrix n 1
  | none => fun _ _ => ExactScalar.zero
  | some r => ExpectationRecord.basisColumn n r

private def selectedColumn {m n : ℕ} (A : ExactMatrix m n) :
    Option (Fin n) → ExactMatrix m 1
  | none => fun _ _ => ExactScalar.zero
  | some r => fun i _ => A i r

private theorem mul_selected {m n : ℕ} (A : ExactMatrix m n) (s : Option (Fin n)) :
    ExactMatrix.mul A (selectedBasis n s)=selectedColumn A s := by
  cases s with
  | none =>
    apply ExpectationRecord.exact_eq_of_value
    ext i j
    rw [ExactMatrix.value_mul]
    simp only [ExactMatrix.value,selectedBasis,selectedColumn,
      ExactScalar.value_zero,Matrix.mul_apply,mul_zero,Finset.sum_const_zero]
  | some r =>
    exact ExpectationRecord.exact_mul_basisColumn A r

/- Literal source column-to-row tables. These contain only candidate indexes;
the bounded checks below prove every original Q entry matches its candidate.
No property of U, UQ, a channel, projection or target is stored as a premise. -/
private def selection : (k : E.Name) → Fin 64 →
    Option (Fin (ExpectationRecord.coarseCount certificate.sectors k))
  | .pinching,j =>
    ([
      some 0,some 1,some 2,some 3,none,none,none,none,
      some 4,some 5,some 6,some 7,none,none,none,none,
      some 8,some 9,some 10,some 11,none,none,none,none,
      some 12,some 13,some 14,some 15,none,none,none,none,
      none,none,none,none,some 16,some 17,none,none,
      none,none,none,none,some 18,some 19,none,none,
      none,none,none,none,none,none,some 20,some 21,
      none,none,none,none,none,none,some 22,some 23
    ] : List (Option (Fin 24))).getD j.val none
  | .center,j =>
    ([
      some 0,none,none,none,none,none,none,none,
      none,some 0,none,none,none,none,none,none,
      none,none,some 0,none,none,none,none,none,
      none,none,none,some 0,none,none,none,none,
      none,none,none,none,some 1,none,none,none,
      none,none,none,none,none,some 1,none,none,
      none,none,none,none,none,none,some 2,none,
      none,none,none,none,none,none,none,some 2
    ] : List (Option (Fin 3))).getD j.val none
  | .left,j =>
    ([
      some 0,none,some 1,none,none,none,none,none,
      none,some 0,none,some 1,none,none,none,none,
      some 2,none,some 3,none,none,none,none,none,
      none,some 2,none,some 3,none,none,none,none,
      none,none,none,none,some 4,none,none,none,
      none,none,none,none,none,some 4,none,none,
      none,none,none,none,none,none,some 5,some 6,
      none,none,none,none,none,none,some 7,some 8
    ] : List (Option (Fin 9))).getD j.val none
  | .right,j =>
    ([
      some 0,some 1,none,none,none,none,none,none,
      some 2,some 3,none,none,none,none,none,none,
      none,none,some 0,some 1,none,none,none,none,
      none,none,some 2,some 3,none,none,none,none,
      none,none,none,none,some 4,some 5,none,none,
      none,none,none,none,some 6,some 7,none,none,
      none,none,none,none,none,none,some 8,none,
      none,none,none,none,none,none,none,some 8
    ] : List (Option (Fin 9))).getD j.val none

private def ColumnCheck (k : E.Name) (j : Fin 64) : Prop :=
  (∀ r : Fin (ExpectationRecord.coarseCount certificate.sectors k),
    ExpectationRecord.Q ExpectationRecord.Original.certificate k r j=
      selectedBasis _ (selection k j) r 0) ∧
  ∀ i : Fin 64,
    full certificate k i j=intended certificate.sectors k i j ∧
    full certificate k i j=
      selectedColumn (ExpectationRecord.U ExpectationRecord.Original.certificate k)
        (selection k j) i 0

private instance (k : E.Name) (j : Fin 64) : Decidable (ColumnCheck k j) := by
  unfold ColumnCheck
  infer_instance

/- At most64 simple P10 entries plus c simple P9-Q entries per decision.
No24/9/3/64-inner multiplication or scalarSum appears in ColumnCheck. -/
private theorem pinching_column_00 : ColumnCheck .pinching (0 : Fin 64) := by decide +kernel
private theorem pinching_column_01 : ColumnCheck .pinching (1 : Fin 64) := by decide +kernel
private theorem pinching_column_02 : ColumnCheck .pinching (2 : Fin 64) := by decide +kernel
private theorem pinching_column_03 : ColumnCheck .pinching (3 : Fin 64) := by decide +kernel
private theorem pinching_column_04 : ColumnCheck .pinching (4 : Fin 64) := by decide +kernel
private theorem pinching_column_05 : ColumnCheck .pinching (5 : Fin 64) := by decide +kernel
private theorem pinching_column_06 : ColumnCheck .pinching (6 : Fin 64) := by decide +kernel
private theorem pinching_column_07 : ColumnCheck .pinching (7 : Fin 64) := by decide +kernel
private theorem pinching_column_08 : ColumnCheck .pinching (8 : Fin 64) := by decide +kernel
private theorem pinching_column_09 : ColumnCheck .pinching (9 : Fin 64) := by decide +kernel
private theorem pinching_column_10 : ColumnCheck .pinching (10 : Fin 64) := by decide +kernel
private theorem pinching_column_11 : ColumnCheck .pinching (11 : Fin 64) := by decide +kernel
private theorem pinching_column_12 : ColumnCheck .pinching (12 : Fin 64) := by decide +kernel
private theorem pinching_column_13 : ColumnCheck .pinching (13 : Fin 64) := by decide +kernel
private theorem pinching_column_14 : ColumnCheck .pinching (14 : Fin 64) := by decide +kernel
private theorem pinching_column_15 : ColumnCheck .pinching (15 : Fin 64) := by decide +kernel
private theorem pinching_column_16 : ColumnCheck .pinching (16 : Fin 64) := by decide +kernel
private theorem pinching_column_17 : ColumnCheck .pinching (17 : Fin 64) := by decide +kernel
private theorem pinching_column_18 : ColumnCheck .pinching (18 : Fin 64) := by decide +kernel
private theorem pinching_column_19 : ColumnCheck .pinching (19 : Fin 64) := by decide +kernel
private theorem pinching_column_20 : ColumnCheck .pinching (20 : Fin 64) := by decide +kernel
private theorem pinching_column_21 : ColumnCheck .pinching (21 : Fin 64) := by decide +kernel
private theorem pinching_column_22 : ColumnCheck .pinching (22 : Fin 64) := by decide +kernel
private theorem pinching_column_23 : ColumnCheck .pinching (23 : Fin 64) := by decide +kernel
private theorem pinching_column_24 : ColumnCheck .pinching (24 : Fin 64) := by decide +kernel
private theorem pinching_column_25 : ColumnCheck .pinching (25 : Fin 64) := by decide +kernel
private theorem pinching_column_26 : ColumnCheck .pinching (26 : Fin 64) := by decide +kernel
private theorem pinching_column_27 : ColumnCheck .pinching (27 : Fin 64) := by decide +kernel
private theorem pinching_column_28 : ColumnCheck .pinching (28 : Fin 64) := by decide +kernel
private theorem pinching_column_29 : ColumnCheck .pinching (29 : Fin 64) := by decide +kernel
private theorem pinching_column_30 : ColumnCheck .pinching (30 : Fin 64) := by decide +kernel
private theorem pinching_column_31 : ColumnCheck .pinching (31 : Fin 64) := by decide +kernel
private theorem pinching_column_32 : ColumnCheck .pinching (32 : Fin 64) := by decide +kernel
private theorem pinching_column_33 : ColumnCheck .pinching (33 : Fin 64) := by decide +kernel
private theorem pinching_column_34 : ColumnCheck .pinching (34 : Fin 64) := by decide +kernel
private theorem pinching_column_35 : ColumnCheck .pinching (35 : Fin 64) := by decide +kernel
private theorem pinching_column_36 : ColumnCheck .pinching (36 : Fin 64) := by decide +kernel
private theorem pinching_column_37 : ColumnCheck .pinching (37 : Fin 64) := by decide +kernel
private theorem pinching_column_38 : ColumnCheck .pinching (38 : Fin 64) := by decide +kernel
private theorem pinching_column_39 : ColumnCheck .pinching (39 : Fin 64) := by decide +kernel
private theorem pinching_column_40 : ColumnCheck .pinching (40 : Fin 64) := by decide +kernel
private theorem pinching_column_41 : ColumnCheck .pinching (41 : Fin 64) := by decide +kernel
private theorem pinching_column_42 : ColumnCheck .pinching (42 : Fin 64) := by decide +kernel
private theorem pinching_column_43 : ColumnCheck .pinching (43 : Fin 64) := by decide +kernel
private theorem pinching_column_44 : ColumnCheck .pinching (44 : Fin 64) := by decide +kernel
private theorem pinching_column_45 : ColumnCheck .pinching (45 : Fin 64) := by decide +kernel
private theorem pinching_column_46 : ColumnCheck .pinching (46 : Fin 64) := by decide +kernel
private theorem pinching_column_47 : ColumnCheck .pinching (47 : Fin 64) := by decide +kernel
private theorem pinching_column_48 : ColumnCheck .pinching (48 : Fin 64) := by decide +kernel
private theorem pinching_column_49 : ColumnCheck .pinching (49 : Fin 64) := by decide +kernel
private theorem pinching_column_50 : ColumnCheck .pinching (50 : Fin 64) := by decide +kernel
private theorem pinching_column_51 : ColumnCheck .pinching (51 : Fin 64) := by decide +kernel
private theorem pinching_column_52 : ColumnCheck .pinching (52 : Fin 64) := by decide +kernel
private theorem pinching_column_53 : ColumnCheck .pinching (53 : Fin 64) := by decide +kernel
private theorem pinching_column_54 : ColumnCheck .pinching (54 : Fin 64) := by decide +kernel
private theorem pinching_column_55 : ColumnCheck .pinching (55 : Fin 64) := by decide +kernel
private theorem pinching_column_56 : ColumnCheck .pinching (56 : Fin 64) := by decide +kernel
private theorem pinching_column_57 : ColumnCheck .pinching (57 : Fin 64) := by decide +kernel
private theorem pinching_column_58 : ColumnCheck .pinching (58 : Fin 64) := by decide +kernel
private theorem pinching_column_59 : ColumnCheck .pinching (59 : Fin 64) := by decide +kernel
private theorem pinching_column_60 : ColumnCheck .pinching (60 : Fin 64) := by decide +kernel
private theorem pinching_column_61 : ColumnCheck .pinching (61 : Fin 64) := by decide +kernel
private theorem pinching_column_62 : ColumnCheck .pinching (62 : Fin 64) := by decide +kernel
private theorem pinching_column_63 : ColumnCheck .pinching (63 : Fin 64) := by decide +kernel
private theorem center_column_00 : ColumnCheck .center (0 : Fin 64) := by decide +kernel
private theorem center_column_01 : ColumnCheck .center (1 : Fin 64) := by decide +kernel
private theorem center_column_02 : ColumnCheck .center (2 : Fin 64) := by decide +kernel
private theorem center_column_03 : ColumnCheck .center (3 : Fin 64) := by decide +kernel
private theorem center_column_04 : ColumnCheck .center (4 : Fin 64) := by decide +kernel
private theorem center_column_05 : ColumnCheck .center (5 : Fin 64) := by decide +kernel
private theorem center_column_06 : ColumnCheck .center (6 : Fin 64) := by decide +kernel
private theorem center_column_07 : ColumnCheck .center (7 : Fin 64) := by decide +kernel
private theorem center_column_08 : ColumnCheck .center (8 : Fin 64) := by decide +kernel
private theorem center_column_09 : ColumnCheck .center (9 : Fin 64) := by decide +kernel
private theorem center_column_10 : ColumnCheck .center (10 : Fin 64) := by decide +kernel
private theorem center_column_11 : ColumnCheck .center (11 : Fin 64) := by decide +kernel
private theorem center_column_12 : ColumnCheck .center (12 : Fin 64) := by decide +kernel
private theorem center_column_13 : ColumnCheck .center (13 : Fin 64) := by decide +kernel
private theorem center_column_14 : ColumnCheck .center (14 : Fin 64) := by decide +kernel
private theorem center_column_15 : ColumnCheck .center (15 : Fin 64) := by decide +kernel
private theorem center_column_16 : ColumnCheck .center (16 : Fin 64) := by decide +kernel
private theorem center_column_17 : ColumnCheck .center (17 : Fin 64) := by decide +kernel
private theorem center_column_18 : ColumnCheck .center (18 : Fin 64) := by decide +kernel
private theorem center_column_19 : ColumnCheck .center (19 : Fin 64) := by decide +kernel
private theorem center_column_20 : ColumnCheck .center (20 : Fin 64) := by decide +kernel
private theorem center_column_21 : ColumnCheck .center (21 : Fin 64) := by decide +kernel
private theorem center_column_22 : ColumnCheck .center (22 : Fin 64) := by decide +kernel
private theorem center_column_23 : ColumnCheck .center (23 : Fin 64) := by decide +kernel
private theorem center_column_24 : ColumnCheck .center (24 : Fin 64) := by decide +kernel
private theorem center_column_25 : ColumnCheck .center (25 : Fin 64) := by decide +kernel
private theorem center_column_26 : ColumnCheck .center (26 : Fin 64) := by decide +kernel
private theorem center_column_27 : ColumnCheck .center (27 : Fin 64) := by decide +kernel
private theorem center_column_28 : ColumnCheck .center (28 : Fin 64) := by decide +kernel
private theorem center_column_29 : ColumnCheck .center (29 : Fin 64) := by decide +kernel
private theorem center_column_30 : ColumnCheck .center (30 : Fin 64) := by decide +kernel
private theorem center_column_31 : ColumnCheck .center (31 : Fin 64) := by decide +kernel
private theorem center_column_32 : ColumnCheck .center (32 : Fin 64) := by decide +kernel
private theorem center_column_33 : ColumnCheck .center (33 : Fin 64) := by decide +kernel
private theorem center_column_34 : ColumnCheck .center (34 : Fin 64) := by decide +kernel
private theorem center_column_35 : ColumnCheck .center (35 : Fin 64) := by decide +kernel
private theorem center_column_36 : ColumnCheck .center (36 : Fin 64) := by decide +kernel
private theorem center_column_37 : ColumnCheck .center (37 : Fin 64) := by decide +kernel
private theorem center_column_38 : ColumnCheck .center (38 : Fin 64) := by decide +kernel
private theorem center_column_39 : ColumnCheck .center (39 : Fin 64) := by decide +kernel
private theorem center_column_40 : ColumnCheck .center (40 : Fin 64) := by decide +kernel
private theorem center_column_41 : ColumnCheck .center (41 : Fin 64) := by decide +kernel
private theorem center_column_42 : ColumnCheck .center (42 : Fin 64) := by decide +kernel
private theorem center_column_43 : ColumnCheck .center (43 : Fin 64) := by decide +kernel
private theorem center_column_44 : ColumnCheck .center (44 : Fin 64) := by decide +kernel
private theorem center_column_45 : ColumnCheck .center (45 : Fin 64) := by decide +kernel
private theorem center_column_46 : ColumnCheck .center (46 : Fin 64) := by decide +kernel
private theorem center_column_47 : ColumnCheck .center (47 : Fin 64) := by decide +kernel
private theorem center_column_48 : ColumnCheck .center (48 : Fin 64) := by decide +kernel
private theorem center_column_49 : ColumnCheck .center (49 : Fin 64) := by decide +kernel
private theorem center_column_50 : ColumnCheck .center (50 : Fin 64) := by decide +kernel
private theorem center_column_51 : ColumnCheck .center (51 : Fin 64) := by decide +kernel
private theorem center_column_52 : ColumnCheck .center (52 : Fin 64) := by decide +kernel
private theorem center_column_53 : ColumnCheck .center (53 : Fin 64) := by decide +kernel
private theorem center_column_54 : ColumnCheck .center (54 : Fin 64) := by decide +kernel
private theorem center_column_55 : ColumnCheck .center (55 : Fin 64) := by decide +kernel
private theorem center_column_56 : ColumnCheck .center (56 : Fin 64) := by decide +kernel
private theorem center_column_57 : ColumnCheck .center (57 : Fin 64) := by decide +kernel
private theorem center_column_58 : ColumnCheck .center (58 : Fin 64) := by decide +kernel
private theorem center_column_59 : ColumnCheck .center (59 : Fin 64) := by decide +kernel
private theorem center_column_60 : ColumnCheck .center (60 : Fin 64) := by decide +kernel
private theorem center_column_61 : ColumnCheck .center (61 : Fin 64) := by decide +kernel
private theorem center_column_62 : ColumnCheck .center (62 : Fin 64) := by decide +kernel
private theorem center_column_63 : ColumnCheck .center (63 : Fin 64) := by decide +kernel
private theorem left_column_00 : ColumnCheck .left (0 : Fin 64) := by decide +kernel
private theorem left_column_01 : ColumnCheck .left (1 : Fin 64) := by decide +kernel
private theorem left_column_02 : ColumnCheck .left (2 : Fin 64) := by decide +kernel
private theorem left_column_03 : ColumnCheck .left (3 : Fin 64) := by decide +kernel
private theorem left_column_04 : ColumnCheck .left (4 : Fin 64) := by decide +kernel
private theorem left_column_05 : ColumnCheck .left (5 : Fin 64) := by decide +kernel
private theorem left_column_06 : ColumnCheck .left (6 : Fin 64) := by decide +kernel
private theorem left_column_07 : ColumnCheck .left (7 : Fin 64) := by decide +kernel
private theorem left_column_08 : ColumnCheck .left (8 : Fin 64) := by decide +kernel
private theorem left_column_09 : ColumnCheck .left (9 : Fin 64) := by decide +kernel
private theorem left_column_10 : ColumnCheck .left (10 : Fin 64) := by decide +kernel
private theorem left_column_11 : ColumnCheck .left (11 : Fin 64) := by decide +kernel
private theorem left_column_12 : ColumnCheck .left (12 : Fin 64) := by decide +kernel
private theorem left_column_13 : ColumnCheck .left (13 : Fin 64) := by decide +kernel
private theorem left_column_14 : ColumnCheck .left (14 : Fin 64) := by decide +kernel
private theorem left_column_15 : ColumnCheck .left (15 : Fin 64) := by decide +kernel
private theorem left_column_16 : ColumnCheck .left (16 : Fin 64) := by decide +kernel
private theorem left_column_17 : ColumnCheck .left (17 : Fin 64) := by decide +kernel
private theorem left_column_18 : ColumnCheck .left (18 : Fin 64) := by decide +kernel
private theorem left_column_19 : ColumnCheck .left (19 : Fin 64) := by decide +kernel
private theorem left_column_20 : ColumnCheck .left (20 : Fin 64) := by decide +kernel
private theorem left_column_21 : ColumnCheck .left (21 : Fin 64) := by decide +kernel
private theorem left_column_22 : ColumnCheck .left (22 : Fin 64) := by decide +kernel
private theorem left_column_23 : ColumnCheck .left (23 : Fin 64) := by decide +kernel
private theorem left_column_24 : ColumnCheck .left (24 : Fin 64) := by decide +kernel
private theorem left_column_25 : ColumnCheck .left (25 : Fin 64) := by decide +kernel
private theorem left_column_26 : ColumnCheck .left (26 : Fin 64) := by decide +kernel
private theorem left_column_27 : ColumnCheck .left (27 : Fin 64) := by decide +kernel
private theorem left_column_28 : ColumnCheck .left (28 : Fin 64) := by decide +kernel
private theorem left_column_29 : ColumnCheck .left (29 : Fin 64) := by decide +kernel
private theorem left_column_30 : ColumnCheck .left (30 : Fin 64) := by decide +kernel
private theorem left_column_31 : ColumnCheck .left (31 : Fin 64) := by decide +kernel
private theorem left_column_32 : ColumnCheck .left (32 : Fin 64) := by decide +kernel
private theorem left_column_33 : ColumnCheck .left (33 : Fin 64) := by decide +kernel
private theorem left_column_34 : ColumnCheck .left (34 : Fin 64) := by decide +kernel
private theorem left_column_35 : ColumnCheck .left (35 : Fin 64) := by decide +kernel
private theorem left_column_36 : ColumnCheck .left (36 : Fin 64) := by decide +kernel
private theorem left_column_37 : ColumnCheck .left (37 : Fin 64) := by decide +kernel
private theorem left_column_38 : ColumnCheck .left (38 : Fin 64) := by decide +kernel
private theorem left_column_39 : ColumnCheck .left (39 : Fin 64) := by decide +kernel
private theorem left_column_40 : ColumnCheck .left (40 : Fin 64) := by decide +kernel
private theorem left_column_41 : ColumnCheck .left (41 : Fin 64) := by decide +kernel
private theorem left_column_42 : ColumnCheck .left (42 : Fin 64) := by decide +kernel
private theorem left_column_43 : ColumnCheck .left (43 : Fin 64) := by decide +kernel
private theorem left_column_44 : ColumnCheck .left (44 : Fin 64) := by decide +kernel
private theorem left_column_45 : ColumnCheck .left (45 : Fin 64) := by decide +kernel
private theorem left_column_46 : ColumnCheck .left (46 : Fin 64) := by decide +kernel
private theorem left_column_47 : ColumnCheck .left (47 : Fin 64) := by decide +kernel
private theorem left_column_48 : ColumnCheck .left (48 : Fin 64) := by decide +kernel
private theorem left_column_49 : ColumnCheck .left (49 : Fin 64) := by decide +kernel
private theorem left_column_50 : ColumnCheck .left (50 : Fin 64) := by decide +kernel
private theorem left_column_51 : ColumnCheck .left (51 : Fin 64) := by decide +kernel
private theorem left_column_52 : ColumnCheck .left (52 : Fin 64) := by decide +kernel
private theorem left_column_53 : ColumnCheck .left (53 : Fin 64) := by decide +kernel
private theorem left_column_54 : ColumnCheck .left (54 : Fin 64) := by decide +kernel
private theorem left_column_55 : ColumnCheck .left (55 : Fin 64) := by decide +kernel
private theorem left_column_56 : ColumnCheck .left (56 : Fin 64) := by decide +kernel
private theorem left_column_57 : ColumnCheck .left (57 : Fin 64) := by decide +kernel
private theorem left_column_58 : ColumnCheck .left (58 : Fin 64) := by decide +kernel
private theorem left_column_59 : ColumnCheck .left (59 : Fin 64) := by decide +kernel
private theorem left_column_60 : ColumnCheck .left (60 : Fin 64) := by decide +kernel
private theorem left_column_61 : ColumnCheck .left (61 : Fin 64) := by decide +kernel
private theorem left_column_62 : ColumnCheck .left (62 : Fin 64) := by decide +kernel
private theorem left_column_63 : ColumnCheck .left (63 : Fin 64) := by decide +kernel
private theorem right_column_00 : ColumnCheck .right (0 : Fin 64) := by decide +kernel
private theorem right_column_01 : ColumnCheck .right (1 : Fin 64) := by decide +kernel
private theorem right_column_02 : ColumnCheck .right (2 : Fin 64) := by decide +kernel
private theorem right_column_03 : ColumnCheck .right (3 : Fin 64) := by decide +kernel
private theorem right_column_04 : ColumnCheck .right (4 : Fin 64) := by decide +kernel
private theorem right_column_05 : ColumnCheck .right (5 : Fin 64) := by decide +kernel
private theorem right_column_06 : ColumnCheck .right (6 : Fin 64) := by decide +kernel
private theorem right_column_07 : ColumnCheck .right (7 : Fin 64) := by decide +kernel
private theorem right_column_08 : ColumnCheck .right (8 : Fin 64) := by decide +kernel
private theorem right_column_09 : ColumnCheck .right (9 : Fin 64) := by decide +kernel
private theorem right_column_10 : ColumnCheck .right (10 : Fin 64) := by decide +kernel
private theorem right_column_11 : ColumnCheck .right (11 : Fin 64) := by decide +kernel
private theorem right_column_12 : ColumnCheck .right (12 : Fin 64) := by decide +kernel
private theorem right_column_13 : ColumnCheck .right (13 : Fin 64) := by decide +kernel
private theorem right_column_14 : ColumnCheck .right (14 : Fin 64) := by decide +kernel
private theorem right_column_15 : ColumnCheck .right (15 : Fin 64) := by decide +kernel
private theorem right_column_16 : ColumnCheck .right (16 : Fin 64) := by decide +kernel
private theorem right_column_17 : ColumnCheck .right (17 : Fin 64) := by decide +kernel
private theorem right_column_18 : ColumnCheck .right (18 : Fin 64) := by decide +kernel
private theorem right_column_19 : ColumnCheck .right (19 : Fin 64) := by decide +kernel
private theorem right_column_20 : ColumnCheck .right (20 : Fin 64) := by decide +kernel
private theorem right_column_21 : ColumnCheck .right (21 : Fin 64) := by decide +kernel
private theorem right_column_22 : ColumnCheck .right (22 : Fin 64) := by decide +kernel
private theorem right_column_23 : ColumnCheck .right (23 : Fin 64) := by decide +kernel
private theorem right_column_24 : ColumnCheck .right (24 : Fin 64) := by decide +kernel
private theorem right_column_25 : ColumnCheck .right (25 : Fin 64) := by decide +kernel
private theorem right_column_26 : ColumnCheck .right (26 : Fin 64) := by decide +kernel
private theorem right_column_27 : ColumnCheck .right (27 : Fin 64) := by decide +kernel
private theorem right_column_28 : ColumnCheck .right (28 : Fin 64) := by decide +kernel
private theorem right_column_29 : ColumnCheck .right (29 : Fin 64) := by decide +kernel
private theorem right_column_30 : ColumnCheck .right (30 : Fin 64) := by decide +kernel
private theorem right_column_31 : ColumnCheck .right (31 : Fin 64) := by decide +kernel
private theorem right_column_32 : ColumnCheck .right (32 : Fin 64) := by decide +kernel
private theorem right_column_33 : ColumnCheck .right (33 : Fin 64) := by decide +kernel
private theorem right_column_34 : ColumnCheck .right (34 : Fin 64) := by decide +kernel
private theorem right_column_35 : ColumnCheck .right (35 : Fin 64) := by decide +kernel
private theorem right_column_36 : ColumnCheck .right (36 : Fin 64) := by decide +kernel
private theorem right_column_37 : ColumnCheck .right (37 : Fin 64) := by decide +kernel
private theorem right_column_38 : ColumnCheck .right (38 : Fin 64) := by decide +kernel
private theorem right_column_39 : ColumnCheck .right (39 : Fin 64) := by decide +kernel
private theorem right_column_40 : ColumnCheck .right (40 : Fin 64) := by decide +kernel
private theorem right_column_41 : ColumnCheck .right (41 : Fin 64) := by decide +kernel
private theorem right_column_42 : ColumnCheck .right (42 : Fin 64) := by decide +kernel
private theorem right_column_43 : ColumnCheck .right (43 : Fin 64) := by decide +kernel
private theorem right_column_44 : ColumnCheck .right (44 : Fin 64) := by decide +kernel
private theorem right_column_45 : ColumnCheck .right (45 : Fin 64) := by decide +kernel
private theorem right_column_46 : ColumnCheck .right (46 : Fin 64) := by decide +kernel
private theorem right_column_47 : ColumnCheck .right (47 : Fin 64) := by decide +kernel
private theorem right_column_48 : ColumnCheck .right (48 : Fin 64) := by decide +kernel
private theorem right_column_49 : ColumnCheck .right (49 : Fin 64) := by decide +kernel
private theorem right_column_50 : ColumnCheck .right (50 : Fin 64) := by decide +kernel
private theorem right_column_51 : ColumnCheck .right (51 : Fin 64) := by decide +kernel
private theorem right_column_52 : ColumnCheck .right (52 : Fin 64) := by decide +kernel
private theorem right_column_53 : ColumnCheck .right (53 : Fin 64) := by decide +kernel
private theorem right_column_54 : ColumnCheck .right (54 : Fin 64) := by decide +kernel
private theorem right_column_55 : ColumnCheck .right (55 : Fin 64) := by decide +kernel
private theorem right_column_56 : ColumnCheck .right (56 : Fin 64) := by decide +kernel
private theorem right_column_57 : ColumnCheck .right (57 : Fin 64) := by decide +kernel
private theorem right_column_58 : ColumnCheck .right (58 : Fin 64) := by decide +kernel
private theorem right_column_59 : ColumnCheck .right (59 : Fin 64) := by decide +kernel
private theorem right_column_60 : ColumnCheck .right (60 : Fin 64) := by decide +kernel
private theorem right_column_61 : ColumnCheck .right (61 : Fin 64) := by decide +kernel
private theorem right_column_62 : ColumnCheck .right (62 : Fin 64) := by decide +kernel
private theorem right_column_63 : ColumnCheck .right (63 : Fin 64) := by decide +kernel

private theorem column_checks (k : E.Name) : ∀ j : Fin 64,ColumnCheck k j := by
  cases k
  · intro j
    fin_cases j
    · exact pinching_column_00
    · exact pinching_column_01
    · exact pinching_column_02
    · exact pinching_column_03
    · exact pinching_column_04
    · exact pinching_column_05
    · exact pinching_column_06
    · exact pinching_column_07
    · exact pinching_column_08
    · exact pinching_column_09
    · exact pinching_column_10
    · exact pinching_column_11
    · exact pinching_column_12
    · exact pinching_column_13
    · exact pinching_column_14
    · exact pinching_column_15
    · exact pinching_column_16
    · exact pinching_column_17
    · exact pinching_column_18
    · exact pinching_column_19
    · exact pinching_column_20
    · exact pinching_column_21
    · exact pinching_column_22
    · exact pinching_column_23
    · exact pinching_column_24
    · exact pinching_column_25
    · exact pinching_column_26
    · exact pinching_column_27
    · exact pinching_column_28
    · exact pinching_column_29
    · exact pinching_column_30
    · exact pinching_column_31
    · exact pinching_column_32
    · exact pinching_column_33
    · exact pinching_column_34
    · exact pinching_column_35
    · exact pinching_column_36
    · exact pinching_column_37
    · exact pinching_column_38
    · exact pinching_column_39
    · exact pinching_column_40
    · exact pinching_column_41
    · exact pinching_column_42
    · exact pinching_column_43
    · exact pinching_column_44
    · exact pinching_column_45
    · exact pinching_column_46
    · exact pinching_column_47
    · exact pinching_column_48
    · exact pinching_column_49
    · exact pinching_column_50
    · exact pinching_column_51
    · exact pinching_column_52
    · exact pinching_column_53
    · exact pinching_column_54
    · exact pinching_column_55
    · exact pinching_column_56
    · exact pinching_column_57
    · exact pinching_column_58
    · exact pinching_column_59
    · exact pinching_column_60
    · exact pinching_column_61
    · exact pinching_column_62
    · exact pinching_column_63
  · intro j
    fin_cases j
    · exact center_column_00
    · exact center_column_01
    · exact center_column_02
    · exact center_column_03
    · exact center_column_04
    · exact center_column_05
    · exact center_column_06
    · exact center_column_07
    · exact center_column_08
    · exact center_column_09
    · exact center_column_10
    · exact center_column_11
    · exact center_column_12
    · exact center_column_13
    · exact center_column_14
    · exact center_column_15
    · exact center_column_16
    · exact center_column_17
    · exact center_column_18
    · exact center_column_19
    · exact center_column_20
    · exact center_column_21
    · exact center_column_22
    · exact center_column_23
    · exact center_column_24
    · exact center_column_25
    · exact center_column_26
    · exact center_column_27
    · exact center_column_28
    · exact center_column_29
    · exact center_column_30
    · exact center_column_31
    · exact center_column_32
    · exact center_column_33
    · exact center_column_34
    · exact center_column_35
    · exact center_column_36
    · exact center_column_37
    · exact center_column_38
    · exact center_column_39
    · exact center_column_40
    · exact center_column_41
    · exact center_column_42
    · exact center_column_43
    · exact center_column_44
    · exact center_column_45
    · exact center_column_46
    · exact center_column_47
    · exact center_column_48
    · exact center_column_49
    · exact center_column_50
    · exact center_column_51
    · exact center_column_52
    · exact center_column_53
    · exact center_column_54
    · exact center_column_55
    · exact center_column_56
    · exact center_column_57
    · exact center_column_58
    · exact center_column_59
    · exact center_column_60
    · exact center_column_61
    · exact center_column_62
    · exact center_column_63
  · intro j
    fin_cases j
    · exact left_column_00
    · exact left_column_01
    · exact left_column_02
    · exact left_column_03
    · exact left_column_04
    · exact left_column_05
    · exact left_column_06
    · exact left_column_07
    · exact left_column_08
    · exact left_column_09
    · exact left_column_10
    · exact left_column_11
    · exact left_column_12
    · exact left_column_13
    · exact left_column_14
    · exact left_column_15
    · exact left_column_16
    · exact left_column_17
    · exact left_column_18
    · exact left_column_19
    · exact left_column_20
    · exact left_column_21
    · exact left_column_22
    · exact left_column_23
    · exact left_column_24
    · exact left_column_25
    · exact left_column_26
    · exact left_column_27
    · exact left_column_28
    · exact left_column_29
    · exact left_column_30
    · exact left_column_31
    · exact left_column_32
    · exact left_column_33
    · exact left_column_34
    · exact left_column_35
    · exact left_column_36
    · exact left_column_37
    · exact left_column_38
    · exact left_column_39
    · exact left_column_40
    · exact left_column_41
    · exact left_column_42
    · exact left_column_43
    · exact left_column_44
    · exact left_column_45
    · exact left_column_46
    · exact left_column_47
    · exact left_column_48
    · exact left_column_49
    · exact left_column_50
    · exact left_column_51
    · exact left_column_52
    · exact left_column_53
    · exact left_column_54
    · exact left_column_55
    · exact left_column_56
    · exact left_column_57
    · exact left_column_58
    · exact left_column_59
    · exact left_column_60
    · exact left_column_61
    · exact left_column_62
    · exact left_column_63
  · intro j
    fin_cases j
    · exact right_column_00
    · exact right_column_01
    · exact right_column_02
    · exact right_column_03
    · exact right_column_04
    · exact right_column_05
    · exact right_column_06
    · exact right_column_07
    · exact right_column_08
    · exact right_column_09
    · exact right_column_10
    · exact right_column_11
    · exact right_column_12
    · exact right_column_13
    · exact right_column_14
    · exact right_column_15
    · exact right_column_16
    · exact right_column_17
    · exact right_column_18
    · exact right_column_19
    · exact right_column_20
    · exact right_column_21
    · exact right_column_22
    · exact right_column_23
    · exact right_column_24
    · exact right_column_25
    · exact right_column_26
    · exact right_column_27
    · exact right_column_28
    · exact right_column_29
    · exact right_column_30
    · exact right_column_31
    · exact right_column_32
    · exact right_column_33
    · exact right_column_34
    · exact right_column_35
    · exact right_column_36
    · exact right_column_37
    · exact right_column_38
    · exact right_column_39
    · exact right_column_40
    · exact right_column_41
    · exact right_column_42
    · exact right_column_43
    · exact right_column_44
    · exact right_column_45
    · exact right_column_46
    · exact right_column_47
    · exact right_column_48
    · exact right_column_49
    · exact right_column_50
    · exact right_column_51
    · exact right_column_52
    · exact right_column_53
    · exact right_column_54
    · exact right_column_55
    · exact right_column_56
    · exact right_column_57
    · exact right_column_58
    · exact right_column_59
    · exact right_column_60
    · exact right_column_61
    · exact right_column_62
    · exact right_column_63

private theorem q_column (k : E.Name) (j : Fin 64) :
    (fun r (_ : Fin 1) => ExpectationRecord.Q ExpectationRecord.Original.certificate k r j)=
      selectedBasis _ (selection k j) := by
  funext r t
  have ht : t=0 := Subsingleton.elim _ _
  subst t
  exact (column_checks k j).1 r

private theorem source_column (k : E.Name) (i j : Fin 64) :
    ExpectationRecord.full ExpectationRecord.Original.certificate k i j=
      selectedColumn (ExpectationRecord.U ExpectationRecord.Original.certificate k)
        (selection k j) i 0 := by
  have he := congrArg
    (fun C => ExactMatrix.mul (ExpectationRecord.U ExpectationRecord.Original.certificate k) C)
    (q_column k j)
  have hf := he.trans
    (mul_selected (ExpectationRecord.U ExpectationRecord.Original.certificate k) (selection k j))
  exact congrArg (fun C => C i (0 : Fin 1)) hf

private theorem entries (k : E.Name) : ∀ i j,
    full certificate k i j=intended certificate.sectors k i j ∧
    full certificate k i j=ExpectationRecord.full ExpectationRecord.Original.certificate k i j := by
  intro i j
  exact ⟨((column_checks k j).2 i).1,
    ((column_checks k j).2 i).2.trans (source_column k i j).symm⟩

private theorem formula (k : E.Name) :
    (full certificate k).value=(intended certificate.sectors k).value :=
  ExpectationRecord.exact_value_of_entries (fun i j => (entries k i j).1)

private theorem same (k : E.Name) :
    (full certificate k).value=
      (ExpectationRecord.full ExpectationRecord.Original.certificate k).value :=
  ExpectationRecord.exact_value_of_entries (fun i j => (entries k i j).2)

private theorem projection (k : E.Name) :
    (full certificate k).value*(full certificate k).value=(full certificate k).value := by
  simp only [same k]
  apply ExpectationRecord.superoperator_injective
  funext M
  simpa only [ExpectationRecord.physical,E.vector_unvector,Matrix.mulVec_mulVec] using
    ExpectationRecord.Original.correct.idempotent k M

noncomputable def native : E.Name →
    CMatrix (N.Coordinate certificate.sectors) (N.Coordinate certificate.sectors) →
    CMatrix (N.Coordinate certificate.sectors) (N.Coordinate certificate.sectors)
  | .pinching => pinching Sigma.fst
  | .center => SectorExpectations.center (ExpectationRecord.SourceSection.Fiber certificate.sectors)
  | .left => Expectations.left (N.A certificate.sectors) (N.B certificate.sectors)
  | .right => Expectations.right (N.A certificate.sectors) (N.B certificate.sectors)

private theorem source_native (k : E.Name)
    (M : CMatrix (N.Coordinate certificate.sectors) (N.Coordinate certificate.sectors)) :
    ExpectationRecord.SourceSection.nativeLift certificate.sectors k
      (ExpectationRecord.SourceSection.nativeObserve certificate.sectors k M)=native k M := by
  cases k
  · change SectorExpectations.lift _
      (NormalFormRecord.nativeBlockEquiv certificate.sectors
        ((NormalFormRecord.nativeBlockEquiv certificate.sectors).symm
          (SectorExpectations.observe _ M)))=pinching Sigma.fst M
    rw [AlgEquiv.apply_symm_apply,SectorExpectations.lift_observe]
  · rfl
  · rfl
  · rfl

private theorem physical_native (k : E.Name)
    (M : CMatrix (N.Coordinate certificate.sectors) (N.Coordinate certificate.sectors)) :
    physical certificate k (N.flatten certificate.sectors M)=
      N.flatten certificate.sectors (native k M) := by
  unfold physical
  rw [same k]
  exact (ExpectationRecord.SourceSection.parsed_full_action
    ExpectationRecord.Original.certificate k
    (ExpectationRecord.Original.original_observation k)
    (ExpectationRecord.Original.original_lift k) M).trans
      (congrArg (N.flatten certificate.sectors) (source_native k M))

private theorem composition_of_native (k l m : E.Name)
    (h : ∀ M,native k (native l M)=native m M) :
    (full certificate k).value*(full certificate l).value=(full certificate m).value := by
  apply ExpectationRecord.superoperator_injective
  funext M
  let P := (N.flatten certificate.sectors).symm M
  have hP : N.flatten certificate.sectors P=M :=
    (N.flatten certificate.sectors).apply_symm_apply M
  have he : physical certificate k (physical certificate l (N.flatten certificate.sectors P))=
      physical certificate m (N.flatten certificate.sectors P) := by
    rw [physical_native l P,physical_native k (native l P),physical_native m P,h P]
  rw [hP] at he
  simpa only [physical,E.vector_unvector,Matrix.mulVec_mulVec] using he

private theorem left_right :
    (full certificate .left).value*(full certificate .right).value=(full certificate .center).value := by
  apply composition_of_native .left .right .center
  intro M
  exact Expectations.left_right (N.A certificate.sectors) (N.B certificate.sectors) M

private theorem right_left :
    (full certificate .right).value*(full certificate .left).value=(full certificate .center).value := by
  apply composition_of_native .right .left .center
  intro M
  exact Expectations.right_left (N.A certificate.sectors) (N.B certificate.sectors) M

private theorem left_pinching :
    (full certificate .left).value*(full certificate .pinching).value=(full certificate .left).value := by
  apply composition_of_native .left .pinching .left
  intro M
  exact Expectations.left_pinching (N.A certificate.sectors) (N.B certificate.sectors) M

private theorem right_pinching :
    (full certificate .right).value*(full certificate .pinching).value=(full certificate .right).value := by
  apply composition_of_native .right .pinching .right
  intro M
  exact Expectations.right_pinching (N.A certificate.sectors) (N.B certificate.sectors) M

private theorem center_left :
    (full certificate .center).value*(full certificate .left).value=(full certificate .center).value := by
  calc
    _ = ((full certificate .right).value*(full certificate .left).value)*
        (full certificate .left).value :=
      congrArg (fun T => T*(full certificate .left).value) right_left.symm
    _ = (full certificate .right).value*
        ((full certificate .left).value*(full certificate .left).value) := Matrix.mul_assoc _ _ _
    _ = (full certificate .right).value*(full certificate .left).value := by rw [projection .left]
    _ = _ := right_left

private theorem left_center :
    (full certificate .left).value*(full certificate .center).value=(full certificate .center).value := by
  calc
    _ = (full certificate .left).value*
        ((full certificate .left).value*(full certificate .right).value) :=
      congrArg (fun T => (full certificate .left).value*T) left_right.symm
    _ = ((full certificate .left).value*(full certificate .left).value)*
        (full certificate .right).value := (Matrix.mul_assoc _ _ _).symm
    _ = (full certificate .left).value*(full certificate .right).value := by rw [projection .left]
    _ = _ := left_right

private theorem center_right :
    (full certificate .center).value*(full certificate .right).value=(full certificate .center).value := by
  calc
    _ = ((full certificate .left).value*(full certificate .right).value)*
        (full certificate .right).value :=
      congrArg (fun T => T*(full certificate .right).value) left_right.symm
    _ = (full certificate .left).value*
        ((full certificate .right).value*(full certificate .right).value) := Matrix.mul_assoc _ _ _
    _ = (full certificate .left).value*(full certificate .right).value := by rw [projection .right]
    _ = _ := left_right

private theorem right_center :
    (full certificate .right).value*(full certificate .center).value=(full certificate .center).value := by
  calc
    _ = (full certificate .right).value*
        ((full certificate .right).value*(full certificate .left).value) :=
      congrArg (fun T => (full certificate .right).value*T) right_left.symm
    _ = ((full certificate .right).value*(full certificate .right).value)*
        (full certificate .left).value := (Matrix.mul_assoc _ _ _).symm
    _ = (full certificate .right).value*(full certificate .left).value := by rw [projection .right]
    _ = _ := right_left

private theorem mul_check (k l m : E.Name)
    (h : (full certificate k).value*(full certificate l).value=(full certificate m).value) :
    ExpectationRecord.Equation.check
      (E.equation (ExactMatrix.mul (full certificate k) (full certificate l)) (full certificate m))=true := by
  apply (E.equation_iff _).mpr
  change (ExactMatrix.mul (full certificate k) (full certificate l)).value=(full certificate m).value
  rw [ExactMatrix.value_mul]
  exact h

theorem map_checked (k : E.Name) :
    (mapTasks certificate k).all ExpectationRecord.Equation.check=true := by
  apply List.all_eq_true.mpr
  intro e he
  simp only [mapTasks,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact (E.equation_iff _).mpr (formula k)
  · exact mul_check k k k (projection k)

theorem compositions_checked :
    (compositionTasks certificate).all ExpectationRecord.Equation.check=true := by
  apply List.all_eq_true.mpr
  intro e he
  simp only [compositionTasks,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    List.nil_append,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_check .left .right .center left_right
  · exact mul_check .right .left .center right_left
  · exact mul_check .left .pinching .left left_pinching
  · exact mul_check .center .left .center center_left
  · exact mul_check .left .center .center left_center
  · exact mul_check .right .pinching .right right_pinching
  · exact mul_check .center .right .center center_right
  · exact mul_check .right .center .center right_center

end P4807

theorem pinching_checked : (mapTasks certificate .pinching).all ExpectationRecord.Equation.check=true := P4807.map_checked .pinching
theorem center_checked : (mapTasks certificate .center).all ExpectationRecord.Equation.check=true := P4807.map_checked .center
theorem left_checked : (mapTasks certificate .left).all ExpectationRecord.Equation.check=true := P4807.map_checked .left
theorem right_checked : (mapTasks certificate .right).all ExpectationRecord.Equation.check=true := P4807.map_checked .right
theorem compositions_checked : (compositionTasks certificate).all ExpectationRecord.Equation.check=true := P4807.compositions_checked
theorem right_through_leftPair0_checked : (pairTasks certificate .rightThroughLeft right_through_leftPair0).all ExpectationRecord.Equation.check=true := by
  apply p4812_pair_assembly _ _ _
    p4812_right_through_leftPair0_state0_checked p4812_right_through_leftPair0_state1_checked
  · exact p4812_equation_checked_of_exact p4812_right_through_leftPair0_kernel
  · decide +kernel

theorem right_through_leftPair1_checked : (pairTasks certificate .rightThroughLeft right_through_leftPair1).all ExpectationRecord.Equation.check=true := by
  apply p4812_pair_assembly _ _ _
    p4812_right_through_leftPair1_state0_checked p4812_right_through_leftPair1_state1_checked
  · exact p4812_equation_checked_of_exact p4812_right_through_leftPair1_kernel
  · decide +kernel

theorem left_through_rightPair0_checked : (pairTasks certificate .leftThroughRight left_through_rightPair0).all ExpectationRecord.Equation.check=true := by
  apply p4812_pair_assembly _ _ _
    p4812_left_through_rightPair0_state0_checked p4812_left_through_rightPair0_state1_checked
  · exact p4812_equation_checked_of_exact p4812_left_through_rightPair0_kernel
  · decide +kernel

theorem left_through_rightPair1_checked : (pairTasks certificate .leftThroughRight left_through_rightPair1).all ExpectationRecord.Equation.check=true := by
  apply p4812_pair_assembly _ _ _
    p4812_left_through_rightPair1_state0_checked p4812_left_through_rightPair1_state1_checked
  · exact p4812_equation_checked_of_exact p4812_left_through_rightPair1_kernel
  · decide +kernel

theorem signs_checked : ∀ dir : Direction,∀ p∈certificate.splits.get dir,OutputSigns certificate p := by decide +kernel

theorem recoveries_checked (dir : Direction) :
    (recoveryTasks certificate dir).all ExpectationRecord.Equation.check=true := by
  cases dir <;> decide +kernel

theorem checked : check certificate=true := by
  apply check_of_components certificate structural_checked
  · intro k
    cases k with
    | pinching => exact pinching_checked
    | center => exact center_checked
    | left => exact left_checked
    | right => exact right_checked
  · exact compositions_checked
  · intro dir p hp
    cases dir with
    | rightThroughLeft =>
      change p∈[right_through_leftPair0,right_through_leftPair1] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact right_through_leftPair0_checked
      · exact right_through_leftPair1_checked
    | leftThroughRight =>
      change p∈[left_through_rightPair0,left_through_rightPair1] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact left_through_rightPair0_checked
      · exact left_through_rightPair1_checked
  · exact recoveries_checked
  · exact signs_checked

theorem accepted : accepts raw=true := by simpa only [accepts,decoded] using checked
theorem denotes : Denotes raw certificate := decode_sound decoded
theorem correct : Correct certificate := check_sound checked

theorem actual_dimensions : certificate.sectors=[(2,2),(1,2),(2,1)] ∧
    certificate.carrier=8 ∧ N.dimension certificate.sectors=8 := by decide +kernel

theorem actual_complete_lists :
    (certificate.splits.get .rightThroughLeft).map Pair.sector=[0,1] ∧
    (certificate.splits.get .leftThroughRight).map Pair.sector=[0,2] ∧
    expected certificate.sectors .rightThroughLeft=[0,1] ∧
    expected certificate.sectors .leftThroughRight=[0,2] := by decide +kernel

theorem actual_gaps :
    right_through_leftPair0.gapSquared=1 ∧ right_through_leftPair1.gapSquared=2 ∧
    left_through_rightPair0.gapSquared=1 ∧ left_through_rightPair1.gapSquared=2 := by decide +kernel

theorem actual_intersection :
    LinearMap.range (full certificate .left).value.mulVecLin ⊓
      LinearMap.range (full certificate .right).value.mulVecLin=
        LinearMap.range (full certificate .center).value.mulVecLin := correct.range_intersection

theorem actual_intersection_dimension : Module.finrank ℂ
    ↥(LinearMap.range (full certificate .left).value.mulVecLin ⊓
      LinearMap.range (full certificate .right).value.mulVecLin)=3 := correct.range_intersection_dimension

theorem actual_source_rank_arithmetic :
    (full certificate .left).value.rank+(full certificate .right).value.rank-
      (Matrix.fromCols (full certificate .left).value (full certificate .right).value).rank=3 ∧
    (full certificate .center).value.rank=3 := correct.source_rank_arithmetic

theorem actual_source_rowJoin_arithmetic :
    (full certificate .left).value.rank+(full certificate .right).value.rank-
      (rowJoin (full certificate .left).value (full certificate .right).value).rank=3 :=
  correct.source_rowJoin_arithmetic

theorem actual_siblings :
    ¬Hierarchy.Factors (densityReadout certificate .left) (densityReadout certificate .right) ∧
    ¬Hierarchy.Factors (densityReadout certificate .right) (densityReadout certificate .left) := by
  apply correct.siblings_iff.mpr
  decide +kernel

/-- Both FULL actual lists are returned, with every input/output density,
purity, exact stored matrix, equal same readout and distinct target readout. -/
theorem actual_all_pairs (dir : Direction) (p : Pair) (hp : p∈certificate.splits.get dir) :
    physical certificate dir.same (correct.inputDensity dir p hp 0).matrix=
      physical certificate dir.same (correct.inputDensity dir p hp 1).matrix ∧
    physical certificate dir.different (correct.inputDensity dir p hp 0).matrix≠
      physical certificate dir.different (correct.inputDensity dir p hp 1).matrix ∧
    (∀ t : Fin 2,(correct.inputDensity dir p hp t).matrix.conjTranspose=(correct.inputDensity dir p hp t).matrix ∧
      (correct.inputDensity dir p hp t).matrix*(correct.inputDensity dir p hp t).matrix=(correct.inputDensity dir p hp t).matrix) ∧
    (∀ t : Fin 2,(correct.outputDensity dir p hp t).matrix=
      physical certificate dir.different (correct.inputDensity dir p hp t).matrix) :=
  correct.lawful_split dir p hp

theorem actual_all_gaps (dir : Direction) (p : Pair) (hp : p∈certificate.splits.get dir) :
    Matrix.trace (((output certificate p 0).value-(output certificate p 1).value).conjTranspose*
      ((output certificate p 0).value-(output certificate p 1).value))=(p.gapSquared : ℂ) ∧
    p.gapSquared=2/(dir.denominator (certificate.sectors.getD p.sector (0,0)) : ℚ) ∧ 0<p.gapSquared :=
  correct.gap dir p hp

theorem actual_summary : certificate.sectors.length=3 ∧
    N.dimension certificate.sectors*N.dimension certificate.sectors=64 ∧
    (certificate.splits.get .rightThroughLeft).length=2 ∧
    (certificate.splits.get .leftThroughRight).length=2 ∧
    (∃ a : Fin certificate.sectors.length,2≤(certificate.sectors.get a).1 ∧ 2≤(certificate.sectors.get a).2) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact ⟨⟨0,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

theorem actual_all_matrix_units (k : E.Name) (p q i j : Fin 8) :
    physical certificate k (Matrix.single i j 1) p q=
      (intended certificate.sectors k).value (finProdFinEquiv (p,q)) (finProdFinEquiv (i,j)) :=
  correct.all_matrix_units k p q i j

theorem actual_common_factor {Y : Type*} (F : CMatrix (Fin 8) (Fin 8) → Y) :
    Hierarchy.Factors (physical certificate .center) F ↔
      Hierarchy.Factors (physical certificate .left) F ∧ Hierarchy.Factors (physical certificate .right) F :=
  correct.center_meet F

end SixBirdsQGGR.Certificate.HierarchyRecord.Original

/- Constructed tiny data instances exercise BOTH total scalar-factor branches.
They are independent manual constants, not outputs of a scientific generator. -/
namespace SixBirdsQGGR.Certificate.HierarchyRecord.Controls
open scoped BigOperators Matrix ComplexOrder

def id4 : SparseData := ⟨4,4,[⟨0,0,⟨1,0,0,0⟩⟩,⟨1,1,⟨1,0,0,0⟩⟩,
  ⟨2,2,⟨1,0,0,0⟩⟩,⟨3,3,⟨1,0,0,0⟩⟩]⟩
def center2 : SparseData := ⟨4,4,[⟨0,0,⟨1/2,0,0,0⟩⟩,⟨0,3,⟨1/2,0,0,0⟩⟩,
  ⟨3,0,⟨1/2,0,0,0⟩⟩,⟨3,3,⟨1/2,0,0,0⟩⟩]⟩
def e0 : SparseData := ⟨2,2,[⟨0,0,⟨1,0,0,0⟩⟩]⟩
def e1 : SparseData := ⟨2,2,[⟨1,1,⟨1,0,0,0⟩⟩]⟩
def pair2 : Pair := ⟨0,[e0,e1],[e0,e1],2⟩
def scalarRight : Data := ⟨1,[(2,1)],2,⟨id4,center2,id4,center2⟩,⟨[],[pair2]⟩⟩
def scalarLeft : Data := ⟨1,[(1,2)],2,⟨id4,center2,center2,id4⟩,⟨[pair2],[]⟩⟩
def id1 : SparseData := ⟨1,1,[⟨0,0,⟨1,0,0,0⟩⟩]⟩
def scalarBoth : Data := ⟨1,[(1,1)],1,⟨id1,id1,id1,id1⟩,⟨[],[]⟩⟩

theorem scalarRight_checked : check scalarRight=true := by decide +kernel
theorem scalarLeft_checked : check scalarLeft=true := by decide +kernel
theorem scalarBoth_checked : check scalarBoth=true := by decide +kernel

theorem right_through_left_total (M : CMatrix (Fin 2) (Fin 2)) :
    physical scalarRight .right (physical scalarRight .left M)=physical scalarRight .right M := by
  exact (check_sound scalarRight_checked).scalar_recovery_total .rightThroughLeft
    (by intro a; fin_cases a; rfl) M

theorem left_through_right_total (M : CMatrix (Fin 2) (Fin 2)) :
    physical scalarLeft .left (physical scalarLeft .right M)=physical scalarLeft .left M := by
  exact (check_sound scalarLeft_checked).scalar_recovery_total .leftThroughRight
    (by intro a; fin_cases a; rfl) M

theorem scalar_both_total (dir : Direction) (M : CMatrix (Fin 1) (Fin 1)) :
    physical scalarBoth dir.different (physical scalarBoth dir.same M)=physical scalarBoth dir.different M := by
  exact (check_sound scalarBoth_checked).scalar_recovery_total dir
    (by intro a; fin_cases a; cases dir <;> rfl) M

/-- The asymmetric scalar cases retain the one surviving lawful split family. -/
theorem scalarRight_direction_classification :
    Hierarchy.Factors (densityReadout scalarRight .left) (densityReadout scalarRight .right) ∧
    ¬Hierarchy.Factors (densityReadout scalarRight .right) (densityReadout scalarRight .left) := by
  constructor
  · exact ((check_sound scalarRight_checked).nonfactorization_scalar_iff .rightThroughLeft).mpr
      (by intro a; fin_cases a; rfl)
  · exact ((check_sound scalarRight_checked).nonfactorization_iff .leftThroughRight).mpr (by decide +kernel)

theorem scalarLeft_direction_classification :
    ¬Hierarchy.Factors (densityReadout scalarLeft .left) (densityReadout scalarLeft .right) ∧
    Hierarchy.Factors (densityReadout scalarLeft .right) (densityReadout scalarLeft .left) := by
  constructor
  · exact ((check_sound scalarLeft_checked).nonfactorization_iff .rightThroughLeft).mpr (by decide +kernel)
  · exact ((check_sound scalarLeft_checked).nonfactorization_scalar_iff .leftThroughRight).mpr
      (by intro a; fin_cases a; rfl)

def wrongVersion : Data := { scalarBoth with version := 2 }
def missingPair : Data := { scalarLeft with splits := ⟨[],[]⟩ }
def duplicatePair : Data := { scalarLeft with splits := ⟨[pair2,pair2],[]⟩ }
def falseGap : Data := { scalarLeft with splits := ⟨[{pair2 with gapSquared := 1}],[]⟩ }
def falseStatePair : Pair := {pair2 with states := [e0,e0]}

theorem rejects_wrong_version : check wrongVersion=false := by decide +kernel
theorem rejects_missing_pair : check missingPair=false := by decide +kernel
theorem rejects_duplicate_pair : check duplicatePair=false := by decide +kernel
theorem rejects_false_gap : check falseGap=false := by decide +kernel
theorem rejects_false_canonical_state :
    (pairTasks scalarLeft .rightThroughLeft falseStatePair).all ExpectationRecord.Equation.check=false := by decide +kernel

end SixBirdsQGGR.Certificate.HierarchyRecord.Controls
