import SixBirdsQGGR.Certificates.StrictnessRecords
import SixBirdsQGGR.OperatorAlgebra.Expectations

/- P4767 SOURCE ONLY. Exact AST semantics; byte/Python bridges are separate.
This genuine StrictnessRecords consumer uses its accepted full-JSON normalizer
for the schema-version equality aliases. No record contains proof data.
Weight strings use the accepted Fraction text grammar. Numeric JSON weights
are exact decimal rationals here, not CPython binary64 Fraction semantics. -/
namespace SixBirdsQGGR.Certificate.ExpectationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
namespace N
export NormalFormRecord (Sector A B Coordinate coordinates dimension coordinateEquiv
  coordinateEquiv_apply coordinates_source_order dimension_source sourceCoordinates
  flatten flatten_entry flatten_adjoint Key key? KeyDenotes key_sound key_complete
  index? IndexDenotes index_iff get_complete array_complete)
end N
namespace R
export Recovery (HasField field field_iff get? get_sound array? array_sound bind_some_iff)
end R

inductive Name where | pinching | center | left | right
  deriving DecidableEq, Repr, Fintype

def Name.text : Name → String
  | .pinching => "pinching" | .center => "center" | .left => "left" | .right => "right"
def names : List Name := [.pinching,.center,.left,.right]

structure Four (α : Type) where
  pinching : α
  center : α
  left : α
  right : α
  deriving DecidableEq, Repr

def Four.get {α : Type} (x : Four α) : Name → α
  | .pinching => x.pinching | .center => x.center | .left => x.left | .right => x.right

structure Operator where
  key : N.Key
  weight : ℚ
  matrix : SparseData
  deriving DecidableEq, Repr
structure Channel where
  operators : List Operator
  observation : SparseData
  lift : SparseData
  deriving DecidableEq, Repr
structure Reached where
  readout : SparseData
  lift : SparseData
  deriving DecidableEq, Repr
structure Data where
  version : ℕ
  sectors : List (ℕ × ℕ)
  carrier : ℕ
  density : SparseData
  channels : Four Channel
  reached : Four Reached
  witness : Option SparseData
  deriving DecidableEq, Repr

/-- Independent field and array relations. Neither mentions a decoder. -/
def FieldDenotes {α : Type} (P : Json → α → Prop) (j : Json) (k : String) (a : α) : Prop :=
  ∃ v,R.HasField j k v ∧ P v a
def ArrayDenotes {α : Type} (P : Json → α → Prop) (j : Json) (as : List α) : Prop :=
  ∃ xs,j=.arr xs ∧ List.Forall₂ P xs.toList as

theorem field_iff {α : Type} (f : Json → Option α) (P : Json → α → Prop)
    (hf : ∀ j a,f j=some a ↔ P j a) (j : Json) (k : String) (a : α) :
    R.get? j k f=some a ↔ FieldDenotes P j k a := by
  constructor
  · intro h; obtain ⟨v,hv,hp⟩ := R.get_sound h; exact ⟨v,hv,(hf _ _).mp hp⟩
  · rintro ⟨v,hv,hp⟩; exact N.get_complete ⟨v,hv,(hf _ _).mpr hp⟩
theorem array_iff {α : Type} (f : Json → Option α) (P : Json → α → Prop)
    (hf : ∀ j a,f j=some a ↔ P j a) (j : Json) (as : List α) :
    R.array? f j=some as ↔ ArrayDenotes P j as := by
  constructor
  · intro h; obtain ⟨xs,hx,hs⟩ := R.array_sound h
    exact ⟨xs,hx,hs.imp (fun j a h => (hf j a).mp h)⟩
  · rintro ⟨xs,hx,hs⟩
    exact N.array_complete ⟨xs,hx,hs.imp (fun j a h => (hf j a).mpr h)⟩

def rational? : Json → Option ℚ
  | .str text => RationalText.parseText text
  | .num n => some ((n.mantissa : ℚ)/(10 : ℚ)^n.exponent)
  | .bool b => some (if b then 1 else 0)
  | _ => none

def RationalDenotes (j : Json) (q : ℚ) : Prop :=
  (∃ t,j=.str t ∧ RationalText.Denotes t q) ∨
  (∃ n,j=.num n ∧ q=(n.mantissa : ℚ)/(10 : ℚ)^n.exponent) ∨
  (∃ b,j=.bool b ∧ q=if b then 1 else 0)

theorem rational_iff (j : Json) (q : ℚ) : rational? j=some q ↔ RationalDenotes j q := by
  cases j with
  | str t => simp [rational?,RationalDenotes,RationalText.parseText_eq_some_iff]
  | num n => simp [rational?,RationalDenotes,eq_comm]
  | bool b => simp [rational?,RationalDenotes,eq_comm]
  | _ => simp [rational?,RationalDenotes]

def optionalMatrix? : Json → Option (Option SparseData)
  | .null => some none
  | j => some <$> matrix? j

def OptionalMatrixDenotes (j : Json) (m : Option SparseData) : Prop :=
  match m with | none => j=.null | some M => MatrixDenotes j M

theorem matrix_null_impossible (M : SparseData) : ¬MatrixDenotes Json.null M := by
  intro h
  have hh := (matrix_iff Json.null M).mpr h
  change none=some M at hh
  cases hh

theorem optionalMatrix_iff (j : Json) (m : Option SparseData) :
    optionalMatrix? j=some m ↔ OptionalMatrixDenotes j m := by
  cases m with
  | none => cases j <;> simp [optionalMatrix?,OptionalMatrixDenotes]
  | some M =>
    cases j <;> simp [optionalMatrix?,OptionalMatrixDenotes,matrix_iff,matrix_null_impossible]

def operator? (j : Json) : Option Operator := do
  let key ← N.key? j
  let weight ← R.get? j "weight" (rational?)
  let matrix ← R.get? j "matrix" (matrix?)
  some ⟨key,weight,matrix⟩

def OperatorDenotes (j : Json) (d : Operator) : Prop :=
  N.KeyDenotes j d.key ∧
  FieldDenotes (RationalDenotes) j "weight" d.weight ∧
  FieldDenotes (MatrixDenotes) j "matrix" d.matrix

theorem operator_iff (j : Json) (d : Operator) : operator? j=some d ↔ OperatorDenotes j d := by
  cases d with
  | mk key weight matrix =>
    simp only [operator?,bind,pure,R.bind_some_iff,Option.some.injEq,OperatorDenotes]
    constructor
    · rintro ⟨key,h_key,weight,h_weight,matrix,h_matrix,he⟩
      cases he
      exact ⟨(N.key_sound h_key),(field_iff (rational?) (RationalDenotes) (by intro j a; exact rational_iff j a) j "weight" weight).mp h_weight,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "matrix" matrix).mp h_matrix⟩
    · rintro ⟨h_key,h_weight,h_matrix⟩
      exact ⟨key,N.key_complete h_key,weight,(field_iff (rational?) (RationalDenotes) (by intro j a; exact rational_iff j a) j "weight" weight).mpr h_weight,matrix,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "matrix" matrix).mpr h_matrix,rfl⟩

def channel? (j : Json) : Option Channel := do
  let operators ← R.get? j "operators" (R.array? operator?)
  let observation ← R.get? j "observation" (matrix?)
  let lift ← R.get? j "lift" (matrix?)
  some ⟨operators,observation,lift⟩

def ChannelDenotes (j : Json) (d : Channel) : Prop :=
  FieldDenotes (ArrayDenotes OperatorDenotes) j "operators" d.operators ∧
  FieldDenotes (MatrixDenotes) j "observation" d.observation ∧
  FieldDenotes (MatrixDenotes) j "lift" d.lift

theorem channel_iff (j : Json) (d : Channel) : channel? j=some d ↔ ChannelDenotes j d := by
  cases d with
  | mk operators observation lift =>
    simp only [channel?,bind,pure,R.bind_some_iff,Option.some.injEq,ChannelDenotes]
    constructor
    · rintro ⟨operators,h_operators,observation,h_observation,lift,h_lift,he⟩
      cases he
      exact ⟨(field_iff (R.array? operator?) (ArrayDenotes OperatorDenotes) (by intro j a; exact array_iff operator? OperatorDenotes operator_iff j a) j "operators" operators).mp h_operators,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "observation" observation).mp h_observation,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "lift" lift).mp h_lift⟩
    · rintro ⟨h_operators,h_observation,h_lift⟩
      exact ⟨operators,(field_iff (R.array? operator?) (ArrayDenotes OperatorDenotes) (by intro j a; exact array_iff operator? OperatorDenotes operator_iff j a) j "operators" operators).mpr h_operators,observation,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "observation" observation).mpr h_observation,lift,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "lift" lift).mpr h_lift,rfl⟩

def reached? (j : Json) : Option Reached := do
  let readout ← R.get? j "readout" (matrix?)
  let lift ← R.get? j "lift" (matrix?)
  some ⟨readout,lift⟩

def ReachedDenotes (j : Json) (d : Reached) : Prop :=
  FieldDenotes (MatrixDenotes) j "readout" d.readout ∧
  FieldDenotes (MatrixDenotes) j "lift" d.lift

theorem reached_iff (j : Json) (d : Reached) : reached? j=some d ↔ ReachedDenotes j d := by
  cases d with
  | mk readout lift =>
    simp only [reached?,bind,pure,R.bind_some_iff,Option.some.injEq,ReachedDenotes]
    constructor
    · rintro ⟨readout,h_readout,lift,h_lift,he⟩
      cases he
      exact ⟨(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "readout" readout).mp h_readout,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "lift" lift).mp h_lift⟩
    · rintro ⟨h_readout,h_lift⟩
      exact ⟨readout,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "readout" readout).mpr h_readout,lift,(field_iff (matrix?) (MatrixDenotes) (by intro j a; exact matrix_iff j a) j "lift" lift).mpr h_lift,rfl⟩

def FourEnvelope (j : Json) : Prop :=
  match j with | .obj fs => fs.keys.Perm ["pinching","center","left","right"] | _ => False
instance (j : Json) : Decidable (FourEnvelope j) := by
  cases j <;> simp only [FourEnvelope] <;> infer_instance

def four? {α : Type} (f : Json → Option α) (j : Json) : Option (Four α) :=
  if FourEnvelope j then do
    let p ← R.get? j "pinching" f
    let c ← R.get? j "center" f
    let l ← R.get? j "left" f
    let r ← R.get? j "right" f
    some ⟨p,c,l,r⟩
  else none

def FourDenotes {α : Type} (P : Json → α → Prop) (j : Json) (d : Four α) : Prop :=
  FourEnvelope j ∧ ∀ k,FieldDenotes P j k.text (d.get k)

theorem four_iff {α : Type} (f : Json → Option α) (P : Json → α → Prop)
    (hf : ∀ j a,f j=some a ↔ P j a) (j : Json) (d : Four α) :
    four? f j=some d ↔ FourDenotes P j d := by
  cases d with
  | mk p c l r =>
    by_cases he : FourEnvelope j
    · simp only [four?,if_pos he,bind,pure,R.bind_some_iff,Option.some.injEq]
      constructor
      · rintro ⟨p,hp,c,hc,l,hl,r,hr,h⟩
        cases h
        refine ⟨he,?_⟩
        intro k; cases k
        · exact (field_iff f P hf _ _ _).mp hp
        · exact (field_iff f P hf _ _ _).mp hc
        · exact (field_iff f P hf _ _ _).mp hl
        · exact (field_iff f P hf _ _ _).mp hr
      · intro h
        exact ⟨p,(field_iff f P hf _ _ _).mpr (h.2 .pinching),
          c,(field_iff f P hf _ _ _).mpr (h.2 .center),
          l,(field_iff f P hf _ _ _).mpr (h.2 .left),
          r,(field_iff f P hf _ _ _).mpr (h.2 .right),rfl⟩
    · simp [four?,he,FourDenotes]

def decode? (j : Json) : Option Data := do
  let version ← R.get? j "schema_version" (StrictnessRecord.version?)
  let sectors ← R.get? j "sector_dimensions" (R.array? shape?)
  let carrier ← R.get? j "carrier" (natural?)
  let density ← R.get? j "density" (matrix?)
  let channels ← R.get? j "channels" (four? channel?)
  let reached ← R.get? j "reached" (four? reached?)
  let witness ← R.get? j "pinching_center_density_witness" (optionalMatrix?)
  some ⟨version,sectors,carrier,density,channels,reached,witness⟩

def Denotes (j : Json) (d : Data) : Prop :=
  FieldDenotes (StrictnessRecord.VersionDenotes) j "schema_version" d.version ∧
  FieldDenotes (ArrayDenotes ShapeDenotes) j "sector_dimensions" d.sectors ∧
  FieldDenotes ((fun j n => j=.num ⟨.ofNat n,0⟩)) j "carrier" d.carrier ∧
  FieldDenotes (MatrixDenotes) j "density" d.density ∧
  FieldDenotes (FourDenotes ChannelDenotes) j "channels" d.channels ∧
  FieldDenotes (FourDenotes ReachedDenotes) j "reached" d.reached ∧
  FieldDenotes (OptionalMatrixDenotes) j "pinching_center_density_witness" d.witness

theorem decode_iff (j : Json) (d : Data) : decode? j=some d ↔ Denotes j d := by
  cases d with
  | mk version sectors carrier density channels reached witness =>
    simp only [decode?,bind,pure,R.bind_some_iff,Option.some.injEq,Denotes]
    constructor
    · rintro ⟨version,h_version,sectors,h_sectors,carrier,h_carrier,density,h_density,channels,h_channels,reached,h_reached,witness,h_witness,he⟩
      cases he
      exact ⟨(field_iff (StrictnessRecord.version?) (StrictnessRecord.VersionDenotes) StrictnessRecord.version_iff j "schema_version" version).mp h_version,(field_iff (R.array? shape?) (ArrayDenotes ShapeDenotes) (array_iff shape? ShapeDenotes shape_iff) j "sector_dimensions" sectors).mp h_sectors,(field_iff (natural?) ((fun j n => j=.num ⟨.ofNat n,0⟩)) natural_iff j "carrier" carrier).mp h_carrier,(field_iff (matrix?) (MatrixDenotes) matrix_iff j "density" density).mp h_density,(field_iff (four? channel?) (FourDenotes ChannelDenotes) (four_iff channel? ChannelDenotes channel_iff) j "channels" channels).mp h_channels,(field_iff (four? reached?) (FourDenotes ReachedDenotes) (four_iff reached? ReachedDenotes reached_iff) j "reached" reached).mp h_reached,(field_iff (optionalMatrix?) (OptionalMatrixDenotes) optionalMatrix_iff j "pinching_center_density_witness" witness).mp h_witness⟩
    · rintro ⟨h_version,h_sectors,h_carrier,h_density,h_channels,h_reached,h_witness⟩
      exact ⟨version,(field_iff (StrictnessRecord.version?) (StrictnessRecord.VersionDenotes) StrictnessRecord.version_iff j "schema_version" version).mpr h_version,sectors,(field_iff (R.array? shape?) (ArrayDenotes ShapeDenotes) (array_iff shape? ShapeDenotes shape_iff) j "sector_dimensions" sectors).mpr h_sectors,carrier,(field_iff (natural?) ((fun j n => j=.num ⟨.ofNat n,0⟩)) natural_iff j "carrier" carrier).mpr h_carrier,density,(field_iff (matrix?) (MatrixDenotes) matrix_iff j "density" density).mpr h_density,channels,(field_iff (four? channel?) (FourDenotes ChannelDenotes) (four_iff channel? ChannelDenotes channel_iff) j "channels" channels).mpr h_channels,reached,(field_iff (four? reached?) (FourDenotes ReachedDenotes) (four_iff reached? ReachedDenotes reached_iff) j "reached" reached).mpr h_reached,witness,(field_iff (optionalMatrix?) (OptionalMatrixDenotes) optionalMatrix_iff j "pinching_center_density_witness" witness).mpr h_witness,rfl⟩

theorem decode_sound {j : Json} {d : Data} (h : decode? j=some d) : Denotes j d :=
  (decode_iff j d).mp h
theorem decode_complete {j : Json} {d : Data} (h : Denotes j d) : decode? j=some d :=
  (decode_iff j d).mpr h

end SixBirdsQGGR.Certificate.ExpectationRecord

/- Append after frozen ExpectationSchema.lean in the same logical owner. -/
namespace SixBirdsQGGR.Certificate.ExpectationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder

abbrev view (m n : ℕ) (M : SparseData) : ExactMatrix m n :=
  fun i j => entryLookup M.entries i.val j.val

def rat (q : ℚ) : ExactScalar := ⟨q,0,0,0⟩
def scale {m n : ℕ} (q : ℚ) (M : ExactMatrix m n) : ExactMatrix m n :=
  fun i j => ExactScalar.mul (rat q) (M i j)
def add {m n : ℕ} (M K : ExactMatrix m n) : ExactMatrix m n :=
  fun i j => ExactScalar.add (M i j) (K i j)
def sumMatrices {m n : ℕ} (Ms : List (ExactMatrix m n)) : ExactMatrix m n :=
  fun i j => scalarSum (Ms.map (fun M => M i j))

def vec {n : ℕ} (M : ExactMatrix n n) : ExactMatrix (n*n) 1 := fun i _ =>
  M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def unvec {n : ℕ} (v : ExactMatrix (n*n) 1) : ExactMatrix n n := fun i j =>
  v (finProdFinEquiv (i,j)) 0

def traceRow (n : ℕ) : ExactMatrix 1 (n*n) := fun _ k =>
  if (finProdFinEquiv.symm k).1=(finProdFinEquiv.symm k).2 then ExactScalar.one else ExactScalar.zero

def traceMatrix {n : ℕ} (M : ExactMatrix n n) : ExactMatrix 1 1 :=
  ExactMatrix.mul (traceRow n) (vec M)

def countDimension (k : Name) (da db : ℕ) : ℕ :=
  match k with | .pinching => 1 | .center => da*db | .left => db | .right => da

def readoutDimension (k : Name) (da db : ℕ) : ℕ :=
  match k with | .pinching => da*db | .center => 1 | .left => da | .right => db

def keys (ds : List (ℕ × ℕ)) (f : ℕ → ℕ → ℕ) : List N.Key :=
  (List.range ds.length).flatMap fun a =>
    (List.range (f (ds.getD a (0,0)).1 (ds.getD a (0,0)).2)).flatMap fun i =>
      (List.range (f (ds.getD a (0,0)).1 (ds.getD a (0,0)).2)).map fun j => ⟨a,i,j⟩

def krausKeys (ds : List (ℕ × ℕ)) (k : Name) := keys ds (countDimension k)
def coarseKeys (ds : List (ℕ × ℕ)) (k : Name) := keys ds (readoutDimension k)
def coarseCount (ds : List (ℕ × ℕ)) (k : Name) := (coarseKeys ds k).length

def weight (ds : List (ℕ × ℕ)) (k : Name) (a : ℕ) : ℚ :=
  1/(countDimension k (ds.getD a (0,0)).1 (ds.getD a (0,0)).2 : ℚ)

def operatorPredicate (ds : List (ℕ × ℕ)) (k : Name) (r : N.Key)
    (p q : N.Coordinate ds) : Prop :=
  p.1.val=r.sector ∧ q.1.val=r.sector ∧
  match k with
  | .pinching => p.2.1.val=q.2.1.val ∧ p.2.2.val=q.2.2.val
  | .center => p.2.1.val*(ds.getD r.sector (0,0)).2+p.2.2.val=r.row ∧
      q.2.1.val*(ds.getD r.sector (0,0)).2+q.2.2.val=r.column
  | .left => p.2.1.val=q.2.1.val ∧ p.2.2.val=r.row ∧ q.2.2.val=r.column
  | .right => p.2.1.val=r.row ∧ q.2.1.val=r.column ∧ p.2.2.val=q.2.2.val
instance (ds : List (ℕ × ℕ)) (k : Name) (r : N.Key) (p q : N.Coordinate ds) :
    Decidable (operatorPredicate ds k r p q) := by
  cases k <;> unfold operatorPredicate <;> infer_instance

def intendedOperator (ds : List (ℕ × ℕ)) (k : Name) (r : N.Key) :
    ExactMatrix (N.dimension ds) (N.dimension ds) := fun i j =>
  if operatorPredicate ds k r ((N.coordinates ds).get i) ((N.coordinates ds).get j)
  then ExactScalar.one else ExactScalar.zero

/-- Both readout directions use the source's row-major matrix flattening. -/
def readoutPredicate (ds : List (ℕ × ℕ)) (k : Name) (r : N.Key)
    (p q : N.Coordinate ds) : Prop :=
  p.1.val=r.sector ∧ q.1.val=r.sector ∧
  match k with
  | .pinching => p.2.1.val*(ds.getD r.sector (0,0)).2+p.2.2.val=r.row ∧
      q.2.1.val*(ds.getD r.sector (0,0)).2+q.2.2.val=r.column
  | .center => p.2.1.val=q.2.1.val ∧ p.2.2.val=q.2.2.val
  | .left => p.2.1.val=r.row ∧ q.2.1.val=r.column ∧ p.2.2.val=q.2.2.val
  | .right => p.2.2.val=r.row ∧ q.2.2.val=r.column ∧ p.2.1.val=q.2.1.val
instance (ds : List (ℕ × ℕ)) (k : Name) (r : N.Key) (p q : N.Coordinate ds) :
    Decidable (readoutPredicate ds k r p q) := by
  cases k <;> unfold readoutPredicate <;> infer_instance

def intendedObservation (ds : List (ℕ × ℕ)) (k : Name) :
    ExactMatrix (coarseCount ds k) (N.dimension ds*N.dimension ds) := fun r flat =>
  if readoutPredicate ds k ((coarseKeys ds k).get r)
    ((N.coordinates ds).get (finProdFinEquiv.symm flat).1)
    ((N.coordinates ds).get (finProdFinEquiv.symm flat).2)
  then ExactScalar.one else ExactScalar.zero

def intendedLift (ds : List (ℕ × ℕ)) (k : Name) :
    ExactMatrix (N.dimension ds*N.dimension ds) (coarseCount ds k) := fun flat r =>
  ExactScalar.mul (rat (weight ds k ((coarseKeys ds k).get r).sector))
    (intendedObservation ds k r flat)

/-- The original input vector, including all three imaginary quadratures. -/
def inputVector (n : ℕ) : ExactMatrix n 1 := fun i _ =>
  ⟨(i.val+1 : ℕ),0,((i.val%3 : ℕ) : ℚ)-1,0⟩
def inputNorm (n : ℕ) : ℚ :=
  ((List.range n).map (fun i => ((i+1 : ℕ) : ℚ)^2+(((i%3 : ℕ) : ℚ)-1)^2)).sum

def intendedDensity (n : ℕ) : ExactMatrix n n :=
  scale (1/inputNorm n) (ExactMatrix.mul (inputVector n) (ExactMatrix.adjoint (inputVector n)))

def Q (d : Data) (k : Name) :=
  view (coarseCount d.sectors k) (N.dimension d.sectors*N.dimension d.sectors) (d.channels.get k).observation

def U (d : Data) (k : Name) :=
  view (N.dimension d.sectors*N.dimension d.sectors) (coarseCount d.sectors k) (d.channels.get k).lift

def full (d : Data) (k : Name) := ExactMatrix.mul (U d k) (Q d k)
def rho (d : Data) := view (N.dimension d.sectors) (N.dimension d.sectors) d.density

def op (n : ℕ) (r : Operator) := view n n r.matrix

def weightedMap (n : ℕ) (rs : List Operator) (M : ExactMatrix n n) : ExactMatrix n n :=
  sumMatrices (rs.map fun r => scale r.weight
    (ExactMatrix.mul (ExactMatrix.mul (op n r) M) (ExactMatrix.adjoint (op n r))))

def weightedComplete (n : ℕ) (rs : List Operator) (unital : Bool) : ExactMatrix n n :=
  sumMatrices (rs.map fun r => scale r.weight
    (if unital then ExactMatrix.mul (op n r) (ExactMatrix.adjoint (op n r))
    else ExactMatrix.mul (ExactMatrix.adjoint (op n r)) (op n r)))

/-- Source Choi vectorization: op.reshape(n*n,1), NOT column vectorization. -/
def choi (n : ℕ) (rs : List Operator) : ExactMatrix (n*n) (n*n) :=
  sumMatrices (rs.map fun r => scale r.weight
    (ExactMatrix.mul (vec (op n r)) (ExactMatrix.adjoint (vec (op n r)))))

/-- Choi[p*n+i,r*n+j] is the (p,r) entry of E(E_ij). -/
def reshuffle {n : ℕ} (C : ExactMatrix (n*n) (n*n)) : ExactMatrix (n*n) (n*n) :=
  fun out inp => C
    (finProdFinEquiv ((finProdFinEquiv.symm out).1,(finProdFinEquiv.symm inp).1))
    (finProdFinEquiv ((finProdFinEquiv.symm out).2,(finProdFinEquiv.symm inp).2))

def readout (d : Data) (k : Name) := view (coarseCount d.sectors k) 1 (d.reached.get k).readout
def reachedLift (d : Data) (k : Name) :=
  view (N.dimension d.sectors) (N.dimension d.sectors) (d.reached.get k).lift

def mixed (n : ℕ) : ExactMatrix n n := scale (1/(n : ℚ)) (ExactMatrix.identity n)

def outputGram (n : ℕ) (rs : List Operator) : ExactMatrix n n :=
  sumMatrices (rs.map fun r =>
    let v := ExactMatrix.mul (op n r) (inputVector n)
    scale (r.weight/inputNorm n) (ExactMatrix.mul v (ExactMatrix.adjoint v)))

/-- The source's first nonscalar sector and its first source coordinate. -/
def firstNonscalar (ds : List (ℕ × ℕ)) : Option ℕ :=
  (List.range ds.length).find? (fun a => decide (1<(ds.getD a (0,0)).1*(ds.getD a (0,0)).2))
def firstPosition (ds : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  (N.sourceCoordinates ds).findIdx (fun c => c.1=a)
def densityWitness (ds : List (ℕ × ℕ)) (a : ℕ) : ExactMatrix (N.dimension ds) (N.dimension ds) :=
  fun i j => if i.val=firstPosition ds a ∧ j.val=firstPosition ds a then ExactScalar.one else ExactScalar.zero

def Header (d : Data) : Prop :=
  d.version=1 ∧ d.sectors≠[] ∧ (∀ s∈d.sectors,0<s.1 ∧ 0<s.2) ∧
  d.carrier=N.dimension d.sectors ∧ 0<N.dimension d.sectors ∧
  d.density.rows=N.dimension d.sectors ∧ d.density.columns=N.dimension d.sectors ∧
  0 < inputNorm (N.dimension d.sectors)
instance (d : Data) : Decidable (Header d) := by unfold Header; infer_instance

def FamilyShape (d : Data) (k : Name) : Prop :=
  (((d.channels.get k).operators.map Operator.key).Perm (krausKeys d.sectors k)) ∧
  (((d.channels.get k).operators.map Operator.key).Nodup) ∧
  (∀ r∈(d.channels.get k).operators,
    0<r.weight ∧ r.weight=weight d.sectors k r.key.sector ∧
    r.matrix.rows=N.dimension d.sectors ∧ r.matrix.columns=N.dimension d.sectors) ∧
  (d.channels.get k).observation.rows=coarseCount d.sectors k ∧
  (d.channels.get k).observation.columns=N.dimension d.sectors*N.dimension d.sectors ∧
  (d.channels.get k).lift.rows=N.dimension d.sectors*N.dimension d.sectors ∧
  (d.channels.get k).lift.columns=coarseCount d.sectors k ∧
  (d.reached.get k).readout.rows=coarseCount d.sectors k ∧
  (d.reached.get k).readout.columns=1 ∧
  (d.reached.get k).lift.rows=N.dimension d.sectors ∧
  (d.reached.get k).lift.columns=N.dimension d.sectors
instance (d : Data) (k : Name) : Decidable (FamilyShape d k) := by
  unfold FamilyShape; infer_instance

/-- An internally generated finite equation, never a certificate input. -/
structure Equation where
  rows : ℕ
  columns : ℕ
  lhs : ExactMatrix rows columns
  rhs : ExactMatrix rows columns

def equation {m n : ℕ} (A B : ExactMatrix m n) : Equation := ⟨m,n,A,B⟩
def Equation.check (e : Equation) : Bool := ExactMatrix.equal? e.lhs e.rhs
noncomputable def Equation.Holds (e : Equation) : Prop := e.lhs.value=e.rhs.value

theorem equation_iff (e : Equation) : e.check=true ↔ e.Holds := ExactMatrix.equal_iff _ _

def operatorTasks (d : Data) (k : Name) : List Equation :=
  (d.channels.get k).operators.map fun r =>
    equation (op (N.dimension d.sectors) r) (intendedOperator d.sectors k r.key)

/-- Materialize every entry once; the returned carrier and entries are unchanged. -/
def cacheMatrixValues {m n : ℕ} (A : ExactMatrix m n) : Vector ExactScalar (m*n) :=
  Vector.ofFn fun r => A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

def cacheMatrixFromValues {m n : ℕ} (table : Vector ExactScalar (m*n)) : ExactMatrix m n :=
  fun i j => table[(finProdFinEquiv (i,j)).val]'(finProdFinEquiv (i,j)).isLt

theorem cacheMatrix_eq {m n : ℕ} (A : ExactMatrix m n) :
    cacheMatrixFromValues (cacheMatrixValues A)=A := by
  funext i j
  simp only [cacheMatrixFromValues,cacheMatrixValues,Vector.getElem_ofFn]
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2=A i j
  rw [Equiv.symm_apply_apply]

def channelTasks (d : Data) (k : Name) : List Equation :=
  let n := N.dimension d.sectors
  let c := coarseCount d.sectors k
  let rs := (d.channels.get k).operators
  let entries := cacheMatrixValues (full d k)
  let p := cacheMatrixFromValues entries
  [equation (Q d k) (intendedObservation d.sectors k),
   equation (U d k) (intendedLift d.sectors k),
   equation (ExactMatrix.mul (Q d k) (U d k)) (ExactMatrix.identity c),
   equation (weightedComplete n rs false) (ExactMatrix.identity n),
   equation (weightedComplete n rs true) (ExactMatrix.identity n),
   equation (ExactMatrix.mul p p) p,
   equation (ExactMatrix.mul (traceRow n) p) (traceRow n),
   equation p (reshuffle (choi n rs)),
   equation (readout d k) (ExactMatrix.mul (Q d k) (vec (rho d))),
   equation (vec (reachedLift d k)) (ExactMatrix.mul (U d k) (readout d k)),
   equation (reachedLift d k) (outputGram n rs),
   equation (traceMatrix (reachedLift d k)) (ExactMatrix.identity 1),
   equation (ExactMatrix.mul (Q d k) (vec (reachedLift d k))) (readout d k),
   equation (ExactMatrix.mul p (vec (mixed n))) (vec (mixed n))]
def uncachedChannelTasks (d : Data) (k : Name) : List Equation :=
  let n := N.dimension d.sectors
  let c := coarseCount d.sectors k
  let rs := (d.channels.get k).operators
  [equation (Q d k) (intendedObservation d.sectors k),
   equation (U d k) (intendedLift d.sectors k),
   equation (ExactMatrix.mul (Q d k) (U d k)) (ExactMatrix.identity c),
   equation (weightedComplete n rs false) (ExactMatrix.identity n),
   equation (weightedComplete n rs true) (ExactMatrix.identity n),
   equation (ExactMatrix.mul (full d k) (full d k)) (full d k),
   equation (ExactMatrix.mul (traceRow n) (full d k)) (traceRow n),
   equation (full d k) (reshuffle (choi n rs)),
   equation (readout d k) (ExactMatrix.mul (Q d k) (vec (rho d))),
   equation (vec (reachedLift d k)) (ExactMatrix.mul (U d k) (readout d k)),
   equation (reachedLift d k) (outputGram n rs),
   equation (traceMatrix (reachedLift d k)) (ExactMatrix.identity 1),
   equation (ExactMatrix.mul (Q d k) (vec (reachedLift d k))) (readout d k),
   equation (ExactMatrix.mul (full d k) (vec (mixed n))) (vec (mixed n))]

/-- Exact functional/list equality for EVERY Data and all four families.
This proves preservation of the original checker equations, without new premises. -/
theorem channelTasks_cache_preserves (d : Data) (k : Name) :
    channelTasks d k=uncachedChannelTasks d k := by
  simp only [channelTasks,uncachedChannelTasks,cacheMatrix_eq]


def tasks (d : Data) : List Equation :=
  equation (rho d) (intendedDensity (N.dimension d.sectors)) ::
    names.flatMap (fun k => operatorTasks d k ++ channelTasks d k)

def ScalarSectors (d : Data) : Prop := ∀ s∈d.sectors,s.1*s.2=1
instance (d : Data) : Decidable (ScalarSectors d) := by unfold ScalarSectors; infer_instance

def WitnessTests (d : Data) : Prop :=
  ((∀ i j,full d .pinching i j=full d .center i j) ↔ ScalarSectors d) ∧
  match firstNonscalar d.sectors,d.witness with
  | none,none => ScalarSectors d
  | some a,some W =>
      W.rows=N.dimension d.sectors ∧ W.columns=N.dimension d.sectors ∧
      (∀ i j,view _ _ W i j=densityWitness d.sectors a i j) ∧
      (∀ i j,ExactMatrix.mul (full d .pinching) (vec (view _ _ W)) i j=vec (view _ _ W) i j) ∧
      ¬ (∀ i j,ExactMatrix.mul (full d .center) (vec (view _ _ W)) i j=vec (view _ _ W) i j)
  | _,_ => False
instance (d : Data) : Decidable (WitnessTests d) := by
  unfold WitnessTests
  cases firstNonscalar d.sectors <;> cases d.witness <;> infer_instance

def check (d : Data) : Bool := decide (Header d) &&
  (names.all (fun k => decide (FamilyShape d k))) &&
  ((tasks d).all Equation.check) && decide (WitnessTests d)
def accepts (j : Json) : Bool := match decode? j with | none => false | some d => check d

noncomputable def Correct (d : Data) : Prop := Header d ∧
  (∀ k,FamilyShape d k) ∧ (∀ e∈tasks d,e.Holds) ∧ WitnessTests d

theorem check_iff (d : Data) : check d=true ↔ Correct d := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hh,hf⟩,ht⟩,hw⟩
    refine ⟨hh,?_,fun e he => (equation_iff e).mp (ht e he),hw⟩
    intro k
    exact hf k (by cases k <;> simp [names])
  · rintro ⟨hh,hf,ht,hw⟩
    exact ⟨⟨⟨hh,fun k _ => hf k⟩,fun e he => (equation_iff e).mpr (ht e he)⟩,hw⟩

theorem check_sound {d : Data} (h : check d=true) : Correct d := (check_iff d).mp h
/-- Universal represented-matrix completeness. No square root representation,
rank assertion, law proof, or Kraus witness is supplied in certificate data. -/
theorem check_complete {d : Data} (h : Correct d) : check d=true := (check_iff d).mpr h

theorem accepts_iff (j : Json) : accepts j=true ↔ ∃ d,Denotes j d ∧ Correct d := by
  cases hd : decode? j with
  | none =>
    simp only [accepts,hd,Bool.false_eq_true,false_iff]
    rintro ⟨d,h,_⟩
    have := decode_complete h
    rw [hd] at this
    cases this
  | some d =>
    constructor
    · intro h
      exact ⟨d,decode_sound hd,check_sound (by simpa only [accepts,hd] using h)⟩
    · rintro ⟨e,he,hc⟩
      have hde := (decode_complete he).symm.trans hd
      cases Option.some.inj hde
      simpa only [accepts,hd] using check_complete hc

theorem Correct.channel_equations {d : Data} (h : Correct d) (k : Name)
    (e : Equation) (he : e∈channelTasks d k) : e.Holds := by
  apply h.2.2.1 e
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨k,by cases k <;> simp [names],List.mem_append_right _ he⟩

theorem Correct.operator_equations {d : Data} (h : Correct d) (k : Name)
    (r : Operator) (hr : r∈(d.channels.get k).operators) :
    (op (N.dimension d.sectors) r).value=(intendedOperator d.sectors k r.key).value := by
  apply h.2.2.1 (equation _ _)
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨k,by cases k <;> simp [names],List.mem_append_left _
    (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩

end SixBirdsQGGR.Certificate.ExpectationRecord

/- Append after ExpectationChecks.lean. All analytic objects are outputs,
not certificate fields. Square roots exist only in the native semantics. -/
namespace SixBirdsQGGR.Certificate.ExpectationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
noncomputable section

theorem rat_value (q : ℚ) : (rat q).value=(q : ℂ) := by simp [rat,ExactScalar.value]
theorem scale_value {m n : ℕ} (q : ℚ) (M : ExactMatrix m n) :
    (scale q M).value=(q : ℂ) • M.value := by
  ext i j
  exact (ExactScalar.value_mul _ _).trans (by rw [rat_value]; rfl)
theorem list_sum_matrix_entry {m n : ℕ}
    (Ms : List (CMatrix (Fin m) (Fin n))) (i : Fin m) (j : Fin n) :
    Ms.sum i j=(Ms.map (fun M => M i j)).sum := by
  induction Ms with
  | nil => rfl
  | cons M Ms ih => simp only [List.sum_cons,List.map_cons,Matrix.add_apply,ih]

theorem sum_map_get {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → β) :
    (xs.map f).sum=∑ i : Fin xs.length,f (xs.get i) := by
  have hh := congrArg (fun ys : List α => (ys.map f).sum) (List.ofFn_get xs)
  simpa only [List.map_ofFn,List.sum_ofFn] using hh.symm

theorem sumMatrices_value {m n : ℕ} (Ms : List (ExactMatrix m n)) :
    (sumMatrices Ms).value=(Ms.map ExactMatrix.value).sum := by
  ext i j
  change (scalarSum (Ms.map (fun M => M i j))).value=_
  rw [scalarSum_value,list_sum_matrix_entry]
  simp only [List.map_map,Function.comp_def]
  rfl

def vector {n : ℕ} (M : CMatrix (Fin n) (Fin n)) : Fin (n*n) → ℂ := fun k =>
  M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def unvector {n : ℕ} (v : Fin (n*n) → ℂ) : CMatrix (Fin n) (Fin n) := fun i j =>
  v (finProdFinEquiv (i,j))

theorem unvector_vector {n : ℕ} (M : CMatrix (Fin n) (Fin n)) : unvector (vector M)=M := by
  ext i j
  simp only [unvector,vector,Equiv.symm_apply_apply]
theorem vector_unvector {n : ℕ} (v : Fin (n*n) → ℂ) : vector (unvector v)=v := by
  funext k
  simp only [unvector,vector,Prod.mk.eta,Equiv.apply_symm_apply]
theorem vector_injective {n : ℕ} : Function.Injective (@vector n) := by
  intro A B h
  exact (unvector_vector A).symm.trans ((congrArg unvector h).trans (unvector_vector B))

/-- Explicit source flattening formula (first matrix index most significant). -/
theorem vector_row_major {n : ℕ} (M : CMatrix (Fin n) (Fin n)) (i j : Fin n) :
    vector M (finProdFinEquiv (i,j))=M i j := by
  simp only [vector,Equiv.symm_apply_apply]
theorem vector_index {n : ℕ} (i j : Fin n) :
    (finProdFinEquiv (i,j)).val=i.val*n+j.val := by
  change j.val+n*i.val=i.val*n+j.val
  ac_rfl

theorem vec_value_entry {n : ℕ} (M : ExactMatrix n n) (i : Fin (n*n)) :
    (vec M).value i 0=vector M.value i := rfl

theorem mul_vec_value {n : ℕ} (A : ExactMatrix (n*n) (n*n)) (M : ExactMatrix n n)
    (i : Fin (n*n)) : (ExactMatrix.mul A (vec M)).value i 0=(A.value *ᵥ vector M.value) i := by
  rw [ExactMatrix.value_mul]
  rfl

theorem projection_eq_iff {n : ℕ} (A : ExactMatrix (n*n) (n*n)) (M : ExactMatrix n n) :
    unvector (A.value *ᵥ vector M.value)=M.value ↔
      ∀ i j,ExactMatrix.mul A (vec M) i j=vec M i j := by
  constructor
  · intro he i j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    apply ExactScalar.value_injective
    have hv := congrArg vector he
    have hh := congrFun hv i
    change (ExactMatrix.mul A (vec M)).value i 0=(vec M).value i 0
    rw [mul_vec_value,vec_value_entry]
    simpa only [vector_unvector] using hh
  · intro he
    apply vector_injective
    funext i
    rw [vector_unvector]
    exact (mul_vec_value A M i).symm.trans (congrArg ExactScalar.value (he i 0))

def physical (d : Data) (k : Name) (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :=
  unvector ((full d k).value *ᵥ vector M)

def weightedNative (n : ℕ) (rs : List Operator) (M : CMatrix (Fin n) (Fin n)) :=
  (rs.map (fun r => (r.weight : ℂ) • ((op n r).value*M*(op n r).valueᴴ))).sum

def weightedOperators (n : ℕ) (rs : List Operator) (a : Fin rs.length) : CMatrix (Fin n) (Fin n) :=
  ((Real.sqrt ((rs.get a).weight : ℝ) : ℂ)) • (op n (rs.get a)).value

/-- Generic weighted factorization; sqrt(weight) is not in exact input data. -/
theorem real_sqrt_norm (q : ℚ) (hq : 0≤q) :
    star ((Real.sqrt (q : ℝ) : ℂ))*((Real.sqrt (q : ℝ) : ℂ))=(q : ℂ) := by
  have hs : (Real.sqrt (q : ℝ))^2=(q : ℝ) := Real.sq_sqrt (by exact_mod_cast hq)
  simpa only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,
    Complex.ofReal_pow,Complex.ofReal_ratCast] using congrArg Complex.ofReal hs

theorem scaled_sandwich {n : ℕ} (q : ℚ) (hq : 0≤q)
    (K M : CMatrix (Fin n) (Fin n)) :
    (((Real.sqrt (q : ℝ) : ℂ)) • K)*M*(((Real.sqrt (q : ℝ) : ℂ)) • K)ᴴ=
      (q : ℂ) • (K*M*Kᴴ) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,real_sqrt_norm q hq]

theorem weightedNative_kraus (n : ℕ) (rs : List Operator)
    (hw : ∀ r∈rs,0≤r.weight) (M : CMatrix (Fin n) (Fin n)) :
    weightedNative n rs M=krausMap (weightedOperators n rs) M := by
  rw [weightedNative,sum_map_get]
  change (∑ a : Fin rs.length,((rs.get a).weight : ℂ) •
    ((op n (rs.get a)).value*M*(op n (rs.get a)).valueᴴ))=
      ∑ a : Fin rs.length,weightedOperators n rs a*M*(weightedOperators n rs a)ᴴ
  apply Finset.sum_congr rfl
  intro a _
  exact (scaled_sandwich _ (hw _ (List.get_mem rs a)) _ _).symm

theorem weightedMap_value (n : ℕ) (rs : List Operator) (M : ExactMatrix n n) :
    (weightedMap n rs M).value=weightedNative n rs M.value := by
  rw [weightedMap,sumMatrices_value]
  simp only [List.map_map,Function.comp_def,scale_value,ExactMatrix.value_mul,
    ExactMatrix.value_adjoint,weightedNative]

theorem weightedComplete_value (n : ℕ) (rs : List Operator) (b : Bool) :
    (weightedComplete n rs b).value=
      (rs.map (fun r => (r.weight : ℂ) •
        (if b then (op n r).value*(op n r).valueᴴ else (op n r).valueᴴ*(op n r).value))).sum := by
  cases b <;>
    simp only [weightedComplete,Bool.false_eq_true,ite_false,ite_true,sumMatrices_value,
      List.map_map,Function.comp_def,scale_value,ExactMatrix.value_mul,ExactMatrix.value_adjoint]

theorem weightedOperators_complete (n : ℕ) (rs : List Operator)
    (hw : ∀ r∈rs,0≤r.weight)
    (hc : (weightedComplete n rs false).value=1) :
    ∑ a,(weightedOperators n rs a)ᴴ*weightedOperators n rs a=1 := by
  rw [weightedComplete_value,sum_map_get] at hc
  simp only [Bool.false_eq_true,ite_false] at hc
  calc
    _ = ∑ a : Fin rs.length,((rs.get a).weight : ℂ) •
        ((op n (rs.get a)).valueᴴ*(op n (rs.get a)).value) := by
      apply Finset.sum_congr rfl
      intro a _
      change (((Real.sqrt ((rs.get a).weight : ℝ) : ℂ)) • (op n (rs.get a)).value)ᴴ*
          (((Real.sqrt ((rs.get a).weight : ℝ) : ℂ)) • (op n (rs.get a)).value)=_
      rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        real_sqrt_norm _ (hw _ (List.get_mem rs a))]
    _ = 1 := hc

/-- Accepted Foundation.KrausAmplification supplies the all-ancilla return. -/
theorem weightedNative_completely_positive (n : ℕ) (rs : List Operator)
    (hw : ∀ r∈rs,0≤r.weight) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (Fin n × κ) (Fin n × κ)) (hM : M.PosSemidef) :
    (matrixAmplification (weightedNative n rs) M).PosSemidef := by
  have he : weightedNative n rs=krausMap (weightedOperators n rs) :=
    funext (weightedNative_kraus n rs hw)
  rw [he]
  exact matrixAmplification_kraus_positive _ M hM

/-- Choi/operation correspondence for BOTH directions of every matrix unit. -/
theorem reshuffle_choi_entry (n : ℕ) (rs : List Operator) (p r i j : Fin n) :
    (reshuffle (choi n rs)).value (finProdFinEquiv (p,r)) (finProdFinEquiv (i,j))=
      (rs.map fun a => (a.weight : ℂ)*(op n a).value p i*star ((op n a).value r j)).sum := by
  have hr : (reshuffle (choi n rs)).value (finProdFinEquiv (p,r)) (finProdFinEquiv (i,j))=
      (choi n rs).value (finProdFinEquiv (p,i)) (finProdFinEquiv (r,j)) := by
    simp only [ExactMatrix.value,reshuffle,Equiv.symm_apply_apply]
  rw [hr]
  rw [choi,sumMatrices_value,list_sum_matrix_entry]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [scale_value,ExactMatrix.value_mul,ExactMatrix.value_adjoint]
  simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique]
  have hz : (default : Fin 1)=0 := Subsingleton.elim _ _
  simp only [hz,vec_value_entry,vector_row_major,smul_eq_mul] <;> ring

theorem reshuffle_choi_action (n : ℕ) (rs : List Operator)
    (M : CMatrix (Fin n) (Fin n)) :
    unvector ((reshuffle (choi n rs)).value *ᵥ vector M)=weightedNative n rs M := by
  ext p r
  change (∑ u : Fin (n*n), (reshuffle (choi n rs)).value (finProdFinEquiv (p,r)) u*vector M u)=_
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type,reshuffle_choi_entry,vector_row_major]
  rw [weightedNative,list_sum_matrix_entry]
  simp only [List.map_map,Function.comp_def,Matrix.smul_apply]
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    rw [ih]
    congr 1
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,smul_eq_mul,
      Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- No implicit Choi transpose convention is admitted. -/
theorem Correct.physical_kraus {d : Data} (h : Correct d) (k : Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d k M=weightedNative (N.dimension d.sectors) (d.channels.get k).operators M := by
  have he := h.channel_equations k (equation (full d k) (reshuffle (choi _ _)))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  change (full d k).value=(reshuffle (choi _ _)).value at he
  rw [physical,he,reshuffle_choi_action]

theorem Correct.completely_positive {d : Data} (h : Correct d) (k : Name)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (Fin (N.dimension d.sectors) × κ) (Fin (N.dimension d.sectors) × κ))
    (hM : M.PosSemidef) : (matrixAmplification (physical d k) M).PosSemidef := by
  have he : physical d k=weightedNative _ (d.channels.get k).operators := funext (h.physical_kraus k)
  rw [he]
  exact weightedNative_completely_positive _ _
    (fun r hr => le_of_lt ((h.2.1 k).2.2.1 r hr).1) M hM

def Correct.channel {d : Data} (h : Correct d) (k : Name) :
    KrausChannel (Fin (N.dimension d.sectors)) :=
  KrausChannel.ofFamily (weightedOperators _ (d.channels.get k).operators)
    (weightedOperators_complete _ _
      (fun r hr => le_of_lt ((h.2.1 k).2.2.1 r hr).1)
      (by
        have he := h.channel_equations k
          (equation (weightedComplete _ _ false) (ExactMatrix.identity _))
          (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
        exact he.trans (ExactMatrix.value_identity _)))

theorem Correct.channel_formula {d : Data} (h : Correct d) (k : Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    krausMap (h.channel k).operator M=physical d k M := by
  rw [Correct.channel,KrausChannel.ofFamily_krausMap,← weightedNative_kraus]
  · exact (h.physical_kraus k M).symm
  · intro r hr; exact le_of_lt ((h.2.1 k).2.2.1 r hr).1

theorem Correct.trace_preserving {d : Data} (h : Correct d) (k : Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    Matrix.trace (physical d k M)=Matrix.trace M := by
  rw [← h.channel_formula k M]
  exact trace_krausMap _ (h.channel k).complete M

theorem Correct.section {d : Data} (h : Correct d) (k : Name) :
    (Q d k).value*(U d k).value=1 := by
  have he := h.channel_equations k
    (equation (ExactMatrix.mul (Q d k) (U d k)) (ExactMatrix.identity _))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  exact (ExactMatrix.value_mul _ _).symm.trans (he.trans (ExactMatrix.value_identity _))

theorem Correct.idempotent {d : Data} (h : Correct d) (k : Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d k (physical d k M)=physical d k M := by
  apply vector_injective
  simp only [physical,vector_unvector,Matrix.mulVec_mulVec]
  have he := h.channel_equations k
    (equation (ExactMatrix.mul (full d k) (full d k)) (full d k))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  change (ExactMatrix.mul (full d k) (full d k)).value=(full d k).value at he
  rw [← ExactMatrix.value_mul,he]

/-- Exact fixed range on the original Fin(sum da*db) carrier. -/
theorem Correct.fixed_iff {d : Data} (h : Correct d) (k : Name)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d k M=M ↔ ∃ v,vector M=(U d k).value *ᵥ v := by
  constructor
  · intro he
    refine ⟨(Q d k).value *ᵥ vector M,?_⟩
    have hv := congrArg vector he
    simpa only [physical,vector_unvector,full,ExactMatrix.value_mul,Matrix.mulVec_mulVec] using hv.symm
  · rintro ⟨v,hv⟩
    apply vector_injective
    simp only [physical,vector_unvector,full,ExactMatrix.value_mul]
    rw [hv]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc,h.section k,Matrix.mul_one]

theorem Correct.lift_injective {d : Data} (h : Correct d) (k : Name) :
    Function.Injective ((U d k).value.mulVec) := by
  intro x y hxy
  have he := congrArg ((Q d k).value.mulVec) hxy
  simpa only [Matrix.mulVec_mulVec,h.section k,Matrix.one_mulVec] using he

/-- Range/rank is derived from the actual section, not a supplied rank field. -/
theorem Correct.lift_rank {d : Data} (h : Correct d) (k : Name) :
    Module.finrank ℂ (LinearMap.range ((U d k).value.mulVecLin))=coarseCount d.sectors k := by
  rw [LinearMap.finrank_range_of_inj (h.lift_injective k)]
  simp

theorem Correct.projection_range {d : Data} (h : Correct d) (k : Name) :
    LinearMap.range ((full d k).value.mulVecLin)=LinearMap.range ((U d k).value.mulVecLin) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨(Q d k).value *ᵥ v,?_⟩
    change (U d k).value *ᵥ ((Q d k).value *ᵥ v)=(full d k).value *ᵥ v
    rw [Matrix.mulVec_mulVec,full,ExactMatrix.value_mul]
  · rintro ⟨v,rfl⟩
    refine ⟨(U d k).value *ᵥ v,?_⟩
    change (full d k).value *ᵥ ((U d k).value *ᵥ v)=(U d k).value *ᵥ v
    rw [full,ExactMatrix.value_mul,Matrix.mulVec_mulVec,Matrix.mul_assoc,h.section k,Matrix.mul_one]

theorem Correct.projection_rank {d : Data} (h : Correct d) (k : Name) :
    Module.finrank ℂ (LinearMap.range ((full d k).value.mulVecLin))=coarseCount d.sectors k := by
  rw [h.projection_range k,h.lift_rank k]

theorem Correct.pinching_eq_center_iff {d : Data} (h : Correct d) :
    (full d .pinching).value=(full d .center).value ↔ ScalarSectors d := by
  constructor
  · intro he
    apply h.2.2.2.1.mp
    intro i j
    exact ExactScalar.value_injective (congrFun (congrFun he i) j)
  · intro hs
    ext i j
    exact congrArg ExactScalar.value (h.2.2.2.1.mpr hs i j)

theorem Correct.reached_section {d : Data} (h : Correct d) (k : Name) :
    (Q d k).value * (vec (reachedLift d k)).value=(readout d k).value := by
  have he := h.channel_equations k
    (equation (ExactMatrix.mul (Q d k) (vec (reachedLift d k))) (readout d k))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  exact (ExactMatrix.value_mul _ _).symm.trans he

theorem Correct.maximally_mixed {d : Data} (h : Correct d) (k : Name) :
    physical d k (mixed (N.dimension d.sectors)).value=(mixed (N.dimension d.sectors)).value := by
  have he := h.channel_equations k
    (equation (ExactMatrix.mul (full d k) (vec (mixed _))) (vec (mixed _)))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  change (ExactMatrix.mul (full d k) (vec (mixed (N.dimension d.sectors)))).value=
    (vec (mixed (N.dimension d.sectors))).value at he
  apply (projection_eq_iff (full d k) (mixed (N.dimension d.sectors))).mpr
  intro i j
  exact ExactScalar.value_injective (congrFun (congrFun he i) j)

end
end SixBirdsQGGR.Certificate.ExpectationRecord

/- Append after ExpectationNative.lean. Source-only analytic density returns. -/
namespace SixBirdsQGGR.Certificate.ExpectationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
noncomputable section

theorem list_range_sum (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc,Fin.val_last] using congrArg (fun x => x+f n) ih

theorem inputVector_norm (n : ℕ) :
    Matrix.trace ((inputVector n).value*(inputVector n).valueᴴ)=(inputNorm n : ℂ) := by
  have he (i : Fin n) :
      (inputVector n).value i 0*star ((inputVector n).value i 0)=
      (((i.val+1 : ℕ) : ℚ)^2+(((i.val%3 : ℕ) : ℚ)-1)^2 : ℚ) := by
    rw [Complex.star_def,Complex.mul_conj]
    norm_num [Complex.normSq_apply,inputVector,ExactMatrix.value,ExactScalar.value]
    push_cast
    ring
  change (∑ i : Fin n,∑ j : Fin 1,(inputVector n).value i j*
    star ((inputVector n).value i j))=(inputNorm n : ℂ)
  simp only [Fintype.sum_unique]
  have hz : (default : Fin 1)=0 := Subsingleton.elim _ _
  simp only [hz,he]
  rw [inputNorm,Rat.cast_list_sum,List.map_map,list_range_sum]
  rfl

theorem intendedDensity_positive (n : ℕ) (hn : 0 < inputNorm n) :
    (intendedDensity n).value.PosSemidef := by
  rw [intendedDensity,scale_value,ExactMatrix.value_mul,ExactMatrix.value_adjoint]
  apply (Matrix.posSemidef_self_mul_conjTranspose _).smul
  have hq : (0 : ℚ)≤1/inputNorm n := le_of_lt (one_div_pos.mpr hn)
  apply Complex.nonneg_iff.mpr
  constructor
  · exact_mod_cast hq
  · norm_num

theorem intendedDensity_trace (n : ℕ) (hn : 0 < inputNorm n) :
    Matrix.trace (intendedDensity n).value=1 := by
  rw [intendedDensity,scale_value,ExactMatrix.value_mul,ExactMatrix.value_adjoint,
    Matrix.trace_smul,inputVector_norm]
  change ((1/inputNorm n : ℚ) : ℂ)*(inputNorm n : ℂ)=1
  rw [← Rat.cast_mul,one_div_mul_cancel (ne_of_gt hn),Rat.cast_one]

theorem Correct.input_return {d : Data} (h : Correct d) :
    (rho d).value=(intendedDensity (N.dimension d.sectors)).value := by
  exact h.2.2.1 _ (List.mem_cons_self)

def Correct.inputDensity {d : Data} (h : Correct d) : Density (Fin (N.dimension d.sectors)) where
  matrix := (rho d).value
  positive := by rw [h.input_return]; exact intendedDensity_positive _ h.1.2.2.2.2.2.2.2
  trace_one := by rw [h.input_return]; exact intendedDensity_trace _ h.1.2.2.2.2.2.2.2

theorem Correct.density_output {d : Data} (h : Correct d) (k : Name) :
    (reachedLift d k).value=physical d k (rho d).value := by
  have hr := h.channel_equations k
    (equation (readout d k) (ExactMatrix.mul (Q d k) (vec (rho d))))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  have hu := h.channel_equations k
    (equation (vec (reachedLift d k)) (ExactMatrix.mul (U d k) (readout d k)))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  change (readout d k).value=(ExactMatrix.mul (Q d k) (vec (rho d))).value at hr
  change (vec (reachedLift d k)).value=(ExactMatrix.mul (U d k) (readout d k)).value at hu
  rw [ExactMatrix.value_mul] at hr hu
  have hu' := hu.trans (congrArg (fun A => (U d k).value*A) hr)
  have he : (vec (reachedLift d k)).value=(ExactMatrix.mul (full d k) (vec (rho d))).value := by
    simpa only [full,ExactMatrix.value_mul,Matrix.mul_assoc] using hu'
  apply vector_injective
  funext i
  rw [physical,vector_unvector]
  rw [← vec_value_entry (reachedLift d k) i,← mul_vec_value]
  exact congrFun (congrFun he i) 0

theorem Correct.output_lawful {d : Data} (h : Correct d) (k : Name) :
    (reachedLift d k).value.PosSemidef ∧ Matrix.trace (reachedLift d k).value=1 := by
  have he : (reachedLift d k).value=((h.channel k).apply h.inputDensity).matrix := by
    rw [h.density_output k,← h.channel_formula k]
    rfl
  rw [he]
  exact ⟨((h.channel k).apply h.inputDensity).positive,
    ((h.channel k).apply h.inputDensity).trace_one⟩

def Correct.outputDensity {d : Data} (h : Correct d) (k : Name) : Density (Fin (N.dimension d.sectors)) where
  matrix := (reachedLift d k).value
  positive := (h.output_lawful k).1
  trace_one := (h.output_lawful k).2

/-- The exact certificate explicitly supplies the weighted output Gram sum. -/
theorem Correct.output_gram {d : Data} (h : Correct d) (k : Name) :
    (reachedLift d k).value=(outputGram (N.dimension d.sectors) (d.channels.get k).operators).value :=
  h.channel_equations k (equation (reachedLift d k) (outputGram _ _))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)

theorem Correct.choi_positive {d : Data} (h : Correct d) (k : Name) :
    (choi (N.dimension d.sectors) (d.channels.get k).operators).value.PosSemidef := by
  rw [choi,sumMatrices_value,List.map_map]
  have hs : ∀ rs : List Operator,(∀ r∈rs,0≤r.weight) →
      ((rs.map fun r =>
        (scale r.weight (ExactMatrix.mul (vec (op (N.dimension d.sectors) r))
          (ExactMatrix.adjoint (vec (op (N.dimension d.sectors) r))))).value).sum).PosSemidef := by
    intro rs hw
    induction rs with
    | nil => exact Matrix.PosSemidef.zero
    | cons r rs ih =>
      rw [List.map_cons,List.sum_cons,scale_value,ExactMatrix.value_mul,ExactMatrix.value_adjoint]
      apply Matrix.PosSemidef.add
      · apply (Matrix.posSemidef_self_mul_conjTranspose _).smul
        apply Complex.nonneg_iff.mpr
        constructor
        · exact_mod_cast hw r (List.mem_cons_self)
        · norm_num
      · exact ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
  exact hs _ (fun r hr => le_of_lt ((h.2.1 k).2.2.1 r hr).1)

theorem Correct.unital {d : Data} (h : Correct d) (k : Name) :
    physical d k (1 : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)))=1 := by
  rw [h.physical_kraus]
  have he := h.channel_equations k
    (equation (weightedComplete _ _ true) (ExactMatrix.identity _))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  change (weightedComplete (N.dimension d.sectors) (d.channels.get k).operators true).value=
    (ExactMatrix.identity (N.dimension d.sectors)).value at he
  rw [weightedComplete_value,ExactMatrix.value_identity] at he
  simpa only [weightedNative,Matrix.mul_one,ite_true] using he

/-- Native density readout/lift section, with the originally supplied readout. -/
theorem Correct.output_fixed {d : Data} (h : Correct d) (k : Name) :
    physical d k (reachedLift d k).value=(reachedLift d k).value := by
  rw [h.density_output k,h.idempotent k]

/-- Every reached output is in the actual native channel range. -/
theorem Correct.output_in_density_range {d : Data} (h : Correct d) (k : Name) :
    h.outputDensity k ∈ Set.range (h.channel k).apply := by
  refine ⟨h.inputDensity,?_⟩
  apply density_eq_of_matrix_eq
  change krausMap (h.channel k).operator (rho d).value=(reachedLift d k).value
  rw [h.channel_formula k,h.density_output k]

/-- All lawful inputs have a lawful output, with the same fixed-range criterion. -/
theorem Correct.native_density_range {d : Data} (h : Correct d) (k : Name) :
    Set.range (h.channel k).apply={ρ : Density (Fin (N.dimension d.sectors)) |
      ∃ v,vector ρ.matrix=(U d k).value *ᵥ v} :=
  density_channel_range (h.channel k) (physical d k) (h.channel_formula k) (h.idempotent k)
    _ (h.fixed_iff k)

/-- A diagonal singleton is an actual trace-one PSD density whenever its
source position is in range. This is not a Hermitian-only separation claim. -/
def basisDensity (n : ℕ) (p : Fin n) : Density (Fin n) where
  matrix := Matrix.single p p 1
  positive := by
    have he : (Matrix.single p p 1 : CMatrix (Fin n) (Fin n))=
        Matrix.diagonal (fun i => if i=p then (1 : ℂ) else 0) := by
      ext i j
      by_cases hi : i=p
      · subst i
        by_cases hj : j=p
        · subst j; simp [Matrix.single_apply,Matrix.diagonal_apply]
        · have hpj : p≠j := Ne.symm hj
          simp [Matrix.single_apply,Matrix.diagonal_apply,hj,hpj]
      · have hpi : p≠i := Ne.symm hi
        simp [Matrix.single_apply,Matrix.diagonal_apply,hi,hpi]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun i => by split_ifs <;> norm_num)
  trace_one := by simp

/-- The actual nonfix test forces the source's chosen position to be in the
carrier; the proof does not assume a witness-density field. -/
theorem Correct.witness_position {d : Data} (h : Correct d) {a : ℕ} {W : SparseData}
    (ha : firstNonscalar d.sectors=some a) (hw : d.witness=some W) :
    firstPosition d.sectors a<N.dimension d.sectors := by
  have ht := h.2.2.2.2
  rw [ha,hw] at ht
  obtain ⟨_,_,he,_,hn⟩ := ht
  by_contra hp
  have hz : ∀ i j,view (N.dimension d.sectors) (N.dimension d.sectors) W i j=ExactScalar.zero := by
    intro i j
    rw [he]
    have hi : i.val≠firstPosition d.sectors a := by omega
    simp only [densityWitness,hi,false_and,if_false]
  apply hn
  intro i j
  apply ExactScalar.value_injective
  have hv : (vec (view (N.dimension d.sectors) (N.dimension d.sectors) W)).value=0 := by
    ext x y; simp only [ExactMatrix.value,vec,hz,ExactScalar.value_zero,Matrix.zero_apply]
  have hh := congrArg (fun M : CMatrix (Fin (N.dimension d.sectors*N.dimension d.sectors)) (Fin 1) => M i j)
    (show (ExactMatrix.mul (full d .center) (vec (view _ _ W))).value=(vec (view _ _ W)).value by
      rw [ExactMatrix.value_mul,hv,Matrix.mul_zero])
  exact hh

def Correct.separationDensity {d : Data} (h : Correct d) {a : ℕ} {W : SparseData}
    (ha : firstNonscalar d.sectors=some a) (hw : d.witness=some W) :
    Density (Fin (N.dimension d.sectors)) :=
  basisDensity _ ⟨firstPosition d.sectors a,h.witness_position ha hw⟩

theorem Correct.witness_density {d : Data} (h : Correct d) {a : ℕ} {W : SparseData}
    (ha : firstNonscalar d.sectors=some a) (hw : d.witness=some W) :
    (view (N.dimension d.sectors) (N.dimension d.sectors) W).value=
      (h.separationDensity ha hw).matrix := by
  have ht := h.2.2.2.2
  rw [ha,hw] at ht
  ext i j
  change (view _ _ W i j).value=Matrix.single _ _ 1 i j
  rw [ht.2.2.1 i j]
  simp only [densityWitness,Matrix.single_apply,Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem Correct.witness_separates {d : Data} (h : Correct d) {a : ℕ} {W : SparseData}
    (ha : firstNonscalar d.sectors=some a) (hw : d.witness=some W) :
    physical d .pinching (h.separationDensity ha hw).matrix=(h.separationDensity ha hw).matrix ∧
    physical d .center (h.separationDensity ha hw).matrix≠(h.separationDensity ha hw).matrix := by
  have ht := h.2.2.2.2
  rw [ha,hw] at ht
  rw [← h.witness_density ha hw]
  have translate (k : Name) :
      physical d k (view (N.dimension d.sectors) (N.dimension d.sectors) W).value=
        (view (N.dimension d.sectors) (N.dimension d.sectors) W).value ↔
      ∀ i j,ExactMatrix.mul (full d k) (vec (view _ _ W)) i j=vec (view _ _ W) i j := by
    exact projection_eq_iff (full d k) (view _ _ W)
  exact ⟨(translate .pinching).mpr ht.2.2.2.1,fun he => ht.2.2.2.2 ((translate .center).mp he)⟩

end
end SixBirdsQGGR.Certificate.ExpectationRecord

/- Append after ExpectationDensities.lean, before ExpectationReturns.lean.
Positive-dimension coverage: redundant runtime checks do not restrict the
source's positive finite factor family. No fixed P9 dimension is used here. -/
namespace SixBirdsQGGR.Certificate.ExpectationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder

theorem inputNorm_nonnegative (n : ℕ) : 0 ≤ inputNorm n := by
  unfold inputNorm
  apply List.sum_nonneg
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem inputNorm_succ (n : ℕ) :
    inputNorm (n+1)=inputNorm n+((n+1 : ℕ) : ℚ)^2+(((n%3 : ℕ) : ℚ)-1)^2 := by
  simp only [inputNorm,List.range_succ,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton]
  ring

theorem inputNorm_positive {n : ℕ} (hn : 0<n) : 0 < inputNorm n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [inputNorm_succ]
  have hs := inputNorm_nonnegative m
  have hp : (0 : ℚ)<((m+1 : ℕ) : ℚ)^2 := by positivity
  have hi : (0 : ℚ)≤(((m%3 : ℕ) : ℚ)-1)^2 := sq_nonneg _
  linarith

theorem dimension_positive {ds : List (ℕ × ℕ)} (hne : ds≠[])
    (hd : ∀ s∈ds,0<s.1 ∧ 0<s.2) : 0<N.dimension ds := by
  have hlen : 0<ds.length := List.length_pos_iff.mpr hne
  let a : N.Sector ds := ⟨0,hlen⟩
  have hs : ds.get a∈ds := List.get_mem ds a
  let p : N.Coordinate ds := ⟨a,(⟨0,(hd _ hs).1⟩,⟨0,(hd _ hs).2⟩)⟩
  have hp := NormalFormRecord.mem_coordinates ds p
  change 0<(N.coordinates ds).length
  apply List.length_pos_iff.mpr
  intro he
  rw [he] at hp
  cases hp

/-- The source header, with exactly the original finite positive dimensions. -/
def SourceHeader (d : Data) : Prop :=
  d.version=1 ∧ d.sectors≠[] ∧ (∀ s∈d.sectors,0<s.1 ∧ 0<s.2) ∧
  d.carrier=N.dimension d.sectors ∧
  d.density.rows=N.dimension d.sectors ∧ d.density.columns=N.dimension d.sectors

/-- Full-family dimensions, not a small fixed toy. Extra positivity checks are
proved redundant for every positive finite factor list. -/
theorem header_source_iff (d : Data) : Header d ↔ SourceHeader d := by
  constructor
  · rintro ⟨hv,hn,hd,hc,_,hr,hk,_⟩
    exact ⟨hv,hn,hd,hc,hr,hk⟩
  · rintro ⟨hv,hn,hd,hc,hr,hk⟩
    have hp := dimension_positive hn hd
    exact ⟨hv,hn,hd,hc,hp,hr,hk,inputNorm_positive hp⟩

end SixBirdsQGGR.Certificate.ExpectationRecord

/- Append after ExpectationDensities.lean and before OriginalExpectations.lean. -/
namespace SixBirdsQGGR.Certificate.ExpectationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
noncomputable section

theorem reshuffle_involutive {n : ℕ} (C : ExactMatrix (n*n) (n*n)) :
    reshuffle (reshuffle C)=C := by
  funext i j
  simp only [reshuffle,Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]

theorem Correct.choi_from_full {d : Data} (h : Correct d) (k : Name) :
    (choi (N.dimension d.sectors) (d.channels.get k).operators).value=
      (reshuffle (full d k)).value := by
  have he := h.channel_equations k (equation (full d k) (reshuffle (choi _ _)))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  change (full d k).value=
    (reshuffle (choi (N.dimension d.sectors) (d.channels.get k).operators)).value at he
  have hx : full d k=reshuffle (choi (N.dimension d.sectors) (d.channels.get k).operators) := by
    funext i j
    exact ExactScalar.value_injective (congrFun (congrFun he i) j)
  rw [hx,reshuffle_involutive]

theorem superoperator_injective {n : ℕ} (A B : CMatrix (Fin (n*n)) (Fin (n*n)))
    (h : (fun M : CMatrix (Fin n) (Fin n) => unvector (A *ᵥ vector M))=
      (fun M : CMatrix (Fin n) (Fin n) => unvector (B *ᵥ vector M))) : A=B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have he := congrFun h (unvector v)
  have hv := congrArg vector he
  simpa only [vector_unvector,Matrix.toLin'_apply] using hv

theorem Correct.native_pinching_eq_center_iff {d : Data} (h : Correct d) :
    physical d .pinching=physical d .center ↔ ScalarSectors d := by
  constructor
  · intro he
    apply (h.pinching_eq_center_iff).mp
    exact superoperator_injective _ _ he
  · intro hs
    have he := (h.pinching_eq_center_iff).mpr hs
    funext M
    exact congrArg unvector (congrArg (fun A => A *ᵥ vector M) he)

theorem Correct.fixed_range {d : Data} (h : Correct d) (k : Name) :
    Set.range (physical d k)={M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)) |
      ∃ v,vector M=(U d k).value *ᵥ v} := by
  rw [range_eq_fixed _ (h.idempotent k)]
  ext M
  exact h.fixed_iff k M

theorem Correct.readout_formula {d : Data} (h : Correct d) (k : Name) :
    (Q d k).value=(intendedObservation d.sectors k).value :=
  h.channel_equations k (equation (Q d k) (intendedObservation _ _))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)

theorem Correct.lift_formula {d : Data} (h : Correct d) (k : Name) :
    (U d k).value=(intendedLift d.sectors k).value :=
  h.channel_equations k (equation (U d k) (intendedLift _ _))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)

/-- The actual source finite fixed ranges, with their full mathematical lift
formula and no assumed image dimension. Combined with readoutPredicate these
are: arbitrary sector blocks; sector scalar identities; X_a⊗I_b/db; I_a/da⊗Y_b. -/
theorem Correct.source_fixed_range {d : Data} (h : Correct d) (k : Name) :
    Set.range (physical d k)={M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)) |
      ∃ v,vector M=(intendedLift d.sectors k).value *ᵥ v} := by
  rw [h.fixed_range k,h.lift_formula k]

theorem Correct.matrix_unit {d : Data} (h : Correct d) (k : Name)
    (p r i j : Fin (N.dimension d.sectors)) :
    physical d k (Matrix.single i j 1) p r=
      (choi (N.dimension d.sectors) (d.channels.get k).operators).value
        (finProdFinEquiv (p,i)) (finProdFinEquiv (r,j)) := by
  have he := h.channel_equations k (equation (full d k) (reshuffle (choi _ _)))
    (by simp only [channelTasks,cacheMatrix_eq,List.mem_cons]; tauto)
  change (full d k).value=
    (reshuffle (choi (N.dimension d.sectors) (d.channels.get k).operators)).value at he
  change (∑ t : Fin (N.dimension d.sectors*N.dimension d.sectors),
    (full d k).value (finProdFinEquiv (p,r)) t*vector (Matrix.single i j 1) t)=_
  rw [he,← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type,vector_row_major,Matrix.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    reshuffle,ExactMatrix.value,Equiv.symm_apply_apply]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- All original finite mathematical returns in one acceptance implication.
This is the certificate's scientific scope, not byte/interpreter equivalence. -/
theorem accepts_native {j : Json} (h : accepts j=true) :
    ∃ d,Denotes j d ∧ Correct d ∧
      (∀ k,Matrix.trace (physical d k (rho d).value)=1) ∧
      (∀ k,(reachedLift d k).value.PosSemidef ∧ Matrix.trace (reachedLift d k).value=1) ∧
      (∀ k,Module.finrank ℂ (LinearMap.range ((full d k).value.mulVecLin))=coarseCount d.sectors k) ∧
      (physical d .pinching=physical d .center ↔ ScalarSectors d) := by
  obtain ⟨d,hd,hc⟩ := (accepts_iff j).mp h
  exact ⟨d,hd,hc,fun k => (hc.trace_preserving k _).trans hc.inputDensity.trace_one,
    hc.output_lawful,hc.projection_rank,hc.native_pinching_eq_center_iff⟩

end
end SixBirdsQGGR.Certificate.ExpectationRecord

/- Append after ExpectationDensities.lean. COMPLETE ORIGINAL P9 AST/data.
No generator import; exact original string spellings and all63 matrix leaves. -/
/- SOURCE ONLY. Insert before `namespace ...Original` (before original line 1271).
The generic checker and all its statements remain untouched. These independent
algebraic lemmas discharge redundant equations from simpler finite premises.
-/
namespace SixBirdsQGGR.Certificate.ExpectationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
noncomputable section

theorem exact_value_of_entries {m n : ℕ} {A B : ExactMatrix m n}
    (h : ∀ i j,A i j=B i j) : A.value=B.value := by
  ext i j
  exact congrArg ExactScalar.value (h i j)

theorem exact_eq_of_value {m n : ℕ} {A B : ExactMatrix m n}
    (h : A.value=B.value) : A=B := by
  funext i j
  exact ExactScalar.value_injective (congrFun (congrFun h i) j)

theorem exact_mul_assoc {m n k l : ℕ}
    (A : ExactMatrix m n) (B : ExactMatrix n k) (C : ExactMatrix k l) :
    ExactMatrix.mul (ExactMatrix.mul A B) C=ExactMatrix.mul A (ExactMatrix.mul B C) := by
  apply exact_eq_of_value
  simp only [ExactMatrix.value_mul,Matrix.mul_assoc]

theorem traceRow_value_entry (n : ℕ) (i : Fin 1) (k : Fin (n*n)) :
    (traceRow n).value i k=
      if (finProdFinEquiv.symm k).1=(finProdFinEquiv.symm k).2 then (1 : ℂ) else 0 := by
  by_cases h : (finProdFinEquiv.symm k).1=(finProdFinEquiv.symm k).2 <;>
    simp only [ExactMatrix.value,traceRow,h,if_true,if_false,
      ExactScalar.value_one,ExactScalar.value_zero]

theorem traceRow_action (n : ℕ) (v : Fin (n*n) → ℂ) (i : Fin 1) :
    ((traceRow n).value *ᵥ v) i=Matrix.trace (unvector v) := by
  simp only [Matrix.mulVec,dotProduct,traceRow_value_entry]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp [Fintype.sum_prod_type,unvector,Matrix.trace]

theorem traceMatrix_value {n : ℕ} (M : ExactMatrix n n) :
    (traceMatrix M).value=fun _ _ => Matrix.trace M.value := by
  ext i j
  have hj : j=0 := Subsingleton.elim _ _
  subst j
  rw [traceMatrix,ExactMatrix.value_mul]
  change ((traceRow n).value *ᵥ vector M.value) i=Matrix.trace M.value
  rw [traceRow_action,unvector_vector]

theorem weightedNative_smul (n : ℕ) (rs : List Operator) (z : ℂ)
    (M : CMatrix (Fin n) (Fin n)) :
    weightedNative n rs (z • M)=z • weightedNative n rs M := by
  unfold weightedNative
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm (r.weight : ℂ) z,ih,smul_add]

theorem weightedNative_trace (n : ℕ) (rs : List Operator)
    (hw : ∀ r∈rs,0 ≤ r.weight)
    (htp : (weightedComplete n rs false).value=1)
    (M : CMatrix (Fin n) (Fin n)) :
    Matrix.trace (weightedNative n rs M)=Matrix.trace M := by
  rw [weightedNative_kraus n rs hw]
  exact trace_krausMap _ (weightedOperators_complete n rs hw htp) M

theorem weightedNative_one (n : ℕ) (rs : List Operator)
    (hu : (weightedComplete n rs true).value=1) :
    weightedNative n rs (1 : CMatrix (Fin n) (Fin n))=1 := by
  rw [weightedComplete_value] at hu
  simpa only [weightedNative,Matrix.mul_one,ite_true] using hu

theorem outputGram_value (n : ℕ) (rs : List Operator) :
    (outputGram n rs).value=weightedNative n rs (intendedDensity n).value := by
  rw [outputGram,sumMatrices_value,weightedNative]
  simp only [List.map_map,Function.comp_def,intendedDensity,scale_value,
    ExactMatrix.value_mul,ExactMatrix.value_adjoint]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,Rat.cast_div,Rat.cast_one,
    div_eq_mul_inv,one_mul,Matrix.mul_assoc,Rat.cast_mul,Rat.cast_inv]

/- None of the following hypotheses assumes idempotence, a trace-row law,
output Gram equality, output normalization, reached section, mixed fixation,
or rank. The supplied equations are elementary finite certificates, and the
weights remain ordinary data, never proofs stored in the input record. -/
theorem semantic_channel_equations (d : Data) (k : Name)
    (hq : (Q d k).value=(intendedObservation d.sectors k).value)
    (hu : (U d k).value=(intendedLift d.sectors k).value)
    (hs : (Q d k).value*(U d k).value=1)
    (htp : (weightedComplete (N.dimension d.sectors) (d.channels.get k).operators false).value=1)
    (hunital : (weightedComplete (N.dimension d.sectors) (d.channels.get k).operators true).value=1)
    (hc : (full d k).value=(reshuffle (choi (N.dimension d.sectors) (d.channels.get k).operators)).value)
    (hr : (readout d k).value=(Q d k).value*(vec (rho d)).value)
    (hl : (vec (reachedLift d k)).value=(U d k).value*(readout d k).value)
    (hin : (rho d).value=(intendedDensity (N.dimension d.sectors)).value)
    (hnorm : 0 < inputNorm (N.dimension d.sectors))
    (hw : ∀ r∈(d.channels.get k).operators,0 ≤ r.weight) :
    (channelTasks d k).all Equation.check=true := by
  have hf : (full d k).value=(U d k).value*(Q d k).value := ExactMatrix.value_mul _ _
  have ha (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
      physical d k M=weightedNative _ (d.channels.get k).operators M := by
    unfold physical
    rw [hc]
    exact reshuffle_choi_action _ _ M
  have hpure : (vec (reachedLift d k)).value=(full d k).value*(vec (rho d)).value := by
    rw [hl,hr,hf,Matrix.mul_assoc]
  have hout : (reachedLift d k).value=physical d k (rho d).value := by
    apply vector_injective
    funext i
    rw [physical,vector_unvector]
    rw [← vec_value_entry (reachedLift d k) i,← mul_vec_value,ExactMatrix.value_mul]
    exact congrFun (congrFun hpure i) 0
  have htrace (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
      Matrix.trace (physical d k M)=Matrix.trace M := by
    rw [ha]
    exact weightedNative_trace _ _ hw htp M
  have hinputtrace : Matrix.trace (rho d).value=1 := by
    rw [hin]
    exact intendedDensity_trace _ hnorm
  have houtputtrace : Matrix.trace (reachedLift d k).value=1 := by
    rw [hout,htrace,hinputtrace]
  have hidem : (ExactMatrix.mul (full d k) (full d k)).value=(full d k).value := by
    rw [ExactMatrix.value_mul,hf]
    calc
      ((U d k).value*(Q d k).value)*((U d k).value*(Q d k).value) =
          (U d k).value*((Q d k).value*(U d k).value)*(Q d k).value := by
            simp only [Matrix.mul_assoc]
      _ = (U d k).value*(Q d k).value := by rw [hs,Matrix.mul_one]
  have htracerow : (ExactMatrix.mul (traceRow (N.dimension d.sectors)) (full d k)).value=
      (traceRow (N.dimension d.sectors)).value := by
    rw [ExactMatrix.value_mul]
    apply Matrix.mulVec_injective
    funext v i
    rw [← Matrix.mulVec_mulVec,traceRow_action,traceRow_action]
    have hh := htrace (unvector v)
    simpa only [physical,vector_unvector] using hh
  have hgram : (reachedLift d k).value=(outputGram _ (d.channels.get k).operators).value := by
    rw [hout,ha,hin,outputGram_value]
  have hreachedsection : (ExactMatrix.mul (Q d k) (vec (reachedLift d k))).value=(readout d k).value := by
    rw [ExactMatrix.value_mul,hl,← Matrix.mul_assoc,hs,Matrix.one_mul]
  have hphysicalmixed : physical d k (mixed (N.dimension d.sectors)).value=
      (mixed (N.dimension d.sectors)).value := by
    rw [ha,mixed,scale_value,ExactMatrix.value_identity,weightedNative_smul,
      weightedNative_one _ _ hunital]
  have hmixed : (ExactMatrix.mul (full d k) (vec (mixed (N.dimension d.sectors)))).value=
      (vec (mixed (N.dimension d.sectors))).value :=
    exact_value_of_entries ((projection_eq_iff _ _).mp hphysicalmixed)
  have htraceoutput : (traceMatrix (reachedLift d k)).value=(ExactMatrix.identity 1).value := by
    rw [traceMatrix_value,houtputtrace,ExactMatrix.value_identity]
    funext i j
    rw [Matrix.one_apply,if_pos (Subsingleton.elim i j)]
  apply List.all_eq_true.mpr
  intro e he
  apply (equation_iff e).mpr
  simp only [channelTasks,cacheMatrix_eq,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hq
  · exact hu
  · simpa only [Equation.Holds,equation,ExactMatrix.value_mul,ExactMatrix.value_identity] using hs
  · exact htp.trans (ExactMatrix.value_identity _).symm
  · exact hunital.trans (ExactMatrix.value_identity _).symm
  · exact hidem
  · exact htracerow
  · exact hc
  · simpa only [Equation.Holds,equation,ExactMatrix.value_mul] using hr
  · simpa only [Equation.Holds,equation,ExactMatrix.value_mul] using hl
  · exact hgram
  · exact htraceoutput
  · exact hreachedsection
  · exact hmixed

end
end SixBirdsQGGR.Certificate.ExpectationRecord


/- P4776 second, distinct construction. SOURCE ONLY. Append after the generic
ExpectationRecord API in Expectation009, before Original. No frozen file edit.
No checker, certificate, target declaration or resource setting is changed.
-/
namespace SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open scoped Classical

abbrev D (ds : List (ℕ × ℕ)) (k : Name) (a : N.Sector ds) :=
  Fin (readoutDimension k (ds.get a).1 (ds.get a).2)
instance (ds : List (ℕ × ℕ)) (a : N.Sector ds) : OfNat (D ds .center a) 0 :=
  ⟨⟨0,Nat.zero_lt_one⟩⟩
instance (ds : List (ℕ × ℕ)) (a : N.Sector ds) : Subsingleton (D ds .center a) := by
  change Subsingleton (Fin 1)
  infer_instance

abbrev Coarse (ds : List (ℕ × ℕ)) (k : Name) := Σ a : N.Sector ds, D ds k a × D ds k a
abbrev Domain (ds : List (ℕ × ℕ)) (k : Name) := ∀ a : N.Sector ds, CMatrix (D ds k a) (D ds k a)
abbrev Fiber (ds : List (ℕ × ℕ)) (a : N.Sector ds) := N.A ds a × N.B ds a

def indices (ds : List (ℕ × ℕ)) (k : Name) : List (Coarse ds k) :=
  (List.finRange ds.length).sigma fun a =>
    (List.finRange (readoutDimension k (ds.get a).1 (ds.get a).2)).product
      (List.finRange (readoutDimension k (ds.get a).1 (ds.get a).2))
def key {ds : List (ℕ × ℕ)} {k : Name} (u : Coarse ds k) : N.Key :=
  ⟨u.1.val,u.2.1.val,u.2.2.val⟩

theorem indices_nodup (ds : List (ℕ × ℕ)) (k : Name) : (indices ds k).Nodup :=
  (List.nodup_finRange _).sigma fun _ => (List.nodup_finRange _).product (List.nodup_finRange _)
theorem mem_indices (ds : List (ℕ × ℕ)) (k : Name) (u : Coarse ds k) : u∈indices ds k := by
  rcases u with ⟨a,i,j⟩
  exact List.mem_sigma.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩

/-- Literal source order: sector, then row, then column. This is stronger
than a matching cardinality or an arbitrary permutation of coarse outputs. -/
theorem indices_source_order (ds : List (ℕ × ℕ)) (k : Name) :
    (indices ds k).map key=coarseKeys ds k := by
  change ((List.finRange ds.length).flatMap (fun a =>
    ((List.finRange (readoutDimension k (ds.get a).1 (ds.get a).2)).flatMap (fun i =>
      (List.finRange (readoutDimension k (ds.get a).1 (ds.get a).2)).map (fun j => (i,j)))).map
      (Sigma.mk a))).map key=_
  simp only [List.map_flatMap,List.map_map]
  change (List.finRange ds.length).flatMap (fun a =>
    (List.finRange (readoutDimension k (ds.get a).1 (ds.get a).2)).flatMap fun i =>
      (List.finRange (readoutDimension k (ds.get a).1 (ds.get a).2)).map
        (fun j => (⟨a.val,i.val,j.val⟩ : N.Key)))=_
  unfold coarseKeys keys
  rw [← List.map_coe_finRange_eq_range (n := ds.length),List.flatMap_map]
  congr 1
  funext a
  have hg : ds.getD a.val (0,0)=ds.get a := by simp [List.getD_eq_getElem?_getD]
  rw [hg]
  rw [← List.map_coe_finRange_eq_range (n := readoutDimension k (ds.get a).1 (ds.get a).2)]
  simp only [List.flatMap_map,List.map_map,Function.comp_def]

theorem indices_length (ds : List (ℕ × ℕ)) (k : Name) : (indices ds k).length=coarseCount ds k := by
  rw [← List.length_map (f := key),indices_source_order]
  rfl

def coarseEquiv (ds : List (ℕ × ℕ)) (k : Name) : Fin (coarseCount ds k) ≃ Coarse ds k :=
  (finCongr (indices_length ds k).symm).trans
    (List.Nodup.getEquivOfForallMemList (indices ds k) (indices_nodup ds k) (mem_indices ds k))

theorem coarseEquiv_key (ds : List (ℕ × ℕ)) (k : Name) (r : Fin (coarseCount ds k)) :
    key (coarseEquiv ds k r)=(coarseKeys ds k).get r := by
  change key ((indices ds k).get ⟨r.val,?_⟩)=(coarseKeys ds k).get r
  have hbound : r.val < ((indices ds k).map key).length := by
    rw [indices_source_order]
    exact r.isLt
  calc
    key ((indices ds k).get ⟨r.val,_⟩) = ((indices ds k).map key)[r.val]'hbound := by
      simpa only [List.get_eq_getElem] using
        (List.getElem_map key (l := indices ds k) (i := r.val) (h := hbound)).symm
    _ = (coarseKeys ds k).get r := by simp only [indices_source_order,List.get_eq_getElem]

def encode (ds : List (ℕ × ℕ)) (k : Name) (O : Domain ds k) : Fin (coarseCount ds k) → ℂ :=
  fun r => O (coarseEquiv ds k r).1 (coarseEquiv ds k r).2.1 (coarseEquiv ds k r).2.2
def unit {ds : List (ℕ × ℕ)} {k : Name} (u : Coarse ds k) : Domain ds k :=
  Pi.single u.1 (Matrix.single u.2.1 u.2.2 1)

theorem unit_entry {ds : List (ℕ × ℕ)} {k : Name} (u v : Coarse ds k) :
    unit u v.1 v.2.1 v.2.2=(Pi.single u (1 : ℂ) : Coarse ds k → ℂ) v := by
  rcases u with ⟨a,i,j⟩
  rcases v with ⟨b,x,y⟩
  by_cases h : b=a
  · subst b
    simp [unit,Pi.single_apply,Matrix.single_apply,Sigma.mk.inj_iff,Prod.ext_iff,
      and_left_comm,and_assoc,eq_comm]
  · have hs : (⟨b,(x,y)⟩ : Coarse ds k)≠⟨a,(i,j)⟩ := fun he => h (congrArg Sigma.fst he)
    simp [unit,Pi.single_eq_of_ne h,Pi.single_eq_of_ne hs]

theorem encode_unit (ds : List (ℕ × ℕ)) (k : Name) (r : Fin (coarseCount ds k)) :
    encode ds k (unit (coarseEquiv ds k r))=Pi.single r 1 := by
  funext s
  rw [encode,unit_entry]
  by_cases h : s=r
  · subst s
    simp
  · have hh : coarseEquiv ds k s≠coarseEquiv ds k r := fun he => h ((coarseEquiv ds k).injective he)
    simp [Pi.single_eq_of_ne h,Pi.single_eq_of_ne hh]

def nativeObserve (ds : List (ℕ × ℕ)) : (k : Name) →
    CMatrix (N.Coordinate ds) (N.Coordinate ds) → Domain ds k
  | .pinching,M => (NormalFormRecord.nativeBlockEquiv ds).symm
      (SectorExpectations.observe (Fiber ds) M)
  | .center,M => fun a _ _ => SectorExpectations.weights (Fiber ds) M a
  | .left,M => WedgeReadouts.leftMarginal (N.A ds) (N.B ds) M
  | .right,M => WedgeReadouts.rightMarginal (N.A ds) (N.B ds) M

def nativeLift (ds : List (ℕ × ℕ)) : (k : Name) → Domain ds k →
    CMatrix (N.Coordinate ds) (N.Coordinate ds)
  | .pinching,O => SectorExpectations.lift (Fiber ds) (NormalFormRecord.nativeBlockEquiv ds O)
  | .center,O => SectorExpectations.centerLift (Fiber ds) (fun a => O a 0 0)
  | .left,O => Expectations.leftLift (N.A ds) (N.B ds) O
  | .right,O => Expectations.rightLift (N.A ds) (N.B ds) O

/-- Accepted T1.EXPECT native sections, with their actual factor nonemptiness
constructed from the original dimension hypotheses. No section is an input. -/
theorem native_section (ds : List (ℕ × ℕ))
    (hpos : ∀ s∈ds,0 < s.1 ∧ 0 < s.2) (k : Name) (O : Domain ds k) :
    nativeObserve ds k (nativeLift ds k O)=O := by
  letI : ∀ a,Nonempty (N.A ds a) := fun a => ⟨⟨0,(hpos _ (List.get_mem ds a)).1⟩⟩
  letI : ∀ a,Nonempty (N.B ds a) := fun a => ⟨⟨0,(hpos _ (List.get_mem ds a)).2⟩⟩
  cases k
  · change (NormalFormRecord.nativeBlockEquiv ds).symm
      (SectorExpectations.observe (Fiber ds)
        (SectorExpectations.lift (Fiber ds) (NormalFormRecord.nativeBlockEquiv ds O)))=O
    rw [SectorExpectations.block_section,AlgEquiv.symm_apply_apply]
  · funext a i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    change SectorExpectations.weights (Fiber ds)
      (SectorExpectations.centerLift (Fiber ds) (fun a => O a 0 0)) a=O a 0 0
    rw [SectorExpectations.center_section]
  · exact Expectations.left_section (N.A ds) (N.B ds) O
  · exact Expectations.right_section (N.A ds) (N.B ds) O

/-- A symbolic support-sum lemma. It evaluates only genuine graph support,
without executing any ambient dense sum. -/
theorem sum_graph {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (f g : β → ι) (hf : Function.Injective f) (M : CMatrix ι ι) :
    (∑ p,∑ q,if ∃ b,p=f b ∧ q=g b then M p q else 0)=∑ b,M (f b) (g b) := by
  have hterm (p q : ι) : (if ∃ b,p=f b ∧ q=g b then M p q else 0)=
      ∑ b : β,if p=f b ∧ q=g b then M p q else 0 := by
    by_cases he : ∃ b,p=f b ∧ q=g b
    · obtain ⟨b,hp,hq⟩ := he
      rw [if_pos ⟨b,hp,hq⟩]
      symm
      calc
        (∑ c : β,if p=f c ∧ q=g c then M p q else 0) =
            (if p=f b ∧ q=g b then M p q else 0) := by
          apply Finset.sum_eq_single b
          · intro c _ hcb
            have hn : ¬ (p=f c ∧ q=g c) := by
              intro hc
              exact hcb (hf (hc.1.symm.trans hp))
            simp only [if_neg hn]
          · simp
        _ = M p q := if_pos ⟨hp,hq⟩
    · rw [if_neg he]
      symm
      apply Finset.sum_eq_zero
      intro b _
      exact if_neg (fun h => he ⟨b,h⟩)
  simp_rw [hterm]
  calc
    (∑ p,∑ q,∑ b : β,if p=f b ∧ q=g b then M p q else 0) =
        ∑ p,∑ b : β,∑ q,if p=f b ∧ q=g b then M p q else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
    _ = ∑ b : β,∑ p,∑ q,if p=f b ∧ q=g b then M p q else 0 := Finset.sum_comm
    _ = ∑ b : β,M (f b) (g b) := by simp [ite_and]

end
end SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection

/- SOURCE ONLY. Append after SourceSectionIndex.lean in the same owner. -/
namespace SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open scoped Classical

theorem product_index (ds : List (ℕ × ℕ)) (a : N.Sector ds) (s : Fiber ds a) :
    (finProdFinEquiv s).val=s.1.val*(ds.get a).2+s.2.val := by
  rw [Recovery.physical_flat_val,Nat.mul_comm]

theorem predicate_pinching (ds : List (ℕ × ℕ)) (a : N.Sector ds)
    (i j : D ds .pinching a) (p q : N.Coordinate ds) :
    readoutPredicate ds .pinching (key ⟨a,(i,j)⟩) p q ↔
      p=⟨a,finProdFinEquiv.symm i⟩ ∧ q=⟨a,finProdFinEquiv.symm j⟩ := by
  have hd : ds.getD a.val (0,0)=ds.get a := by simp [List.getD_eq_getElem?_getD]
  constructor
  · rcases p with ⟨g,x,y⟩
    rcases q with ⟨h,v,w⟩
    rintro ⟨hg,hh,hx,hv⟩
    have hga : g=a := Fin.ext hg
    have hha : h=a := Fin.ext hh
    subst g
    subst h
    have hxi : finProdFinEquiv (x,y)=i := by
      apply Fin.ext
      simpa only [key,hd,product_index] using hx
    have hvj : finProdFinEquiv (v,w)=j := by
      apply Fin.ext
      simpa only [key,hd,product_index] using hv
    have hx' : (x,y)=finProdFinEquiv.symm i := (finProdFinEquiv.eq_symm_apply).mpr hxi
    have hv' : (v,w)=finProdFinEquiv.symm j := (finProdFinEquiv.eq_symm_apply).mpr hvj
    exact ⟨congrArg (Sigma.mk a) hx',congrArg (Sigma.mk a) hv'⟩
  · rintro ⟨rfl,rfl⟩
    change a.val=a.val ∧ a.val=a.val ∧
      (finProdFinEquiv.symm i : Fiber ds a).1.val*(ds.getD a.val (0,0)).2+
        (finProdFinEquiv.symm i : Fiber ds a).2.val=i.val ∧
      (finProdFinEquiv.symm j : Fiber ds a).1.val*(ds.getD a.val (0,0)).2+
        (finProdFinEquiv.symm j : Fiber ds a).2.val=j.val
    rw [hd]
    exact ⟨rfl,rfl,
      by simpa only [product_index] using congrArg Fin.val (finProdFinEquiv.apply_symm_apply i),
      by simpa only [product_index] using congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)⟩

theorem predicate_center (ds : List (ℕ × ℕ)) (a : N.Sector ds)
    (i j : D ds .center a) (p q : N.Coordinate ds) :
    readoutPredicate ds .center (key ⟨a,(i,j)⟩) p q ↔ p.1=a ∧ p=q := by
  constructor
  · rcases p with ⟨g,x,y⟩
    rcases q with ⟨h,v,w⟩
    rintro ⟨hg,hh,hx,hy⟩
    have hga : g=a := Fin.ext hg
    have hha : h=a := Fin.ext hh
    subst g
    subst h
    have hxv : x=v := Fin.ext hx
    have hyw : y=w := Fin.ext hy
    subst v
    subst w
    exact ⟨rfl,rfl⟩
  · rintro ⟨hp,rfl⟩
    rcases p with ⟨g,x,y⟩
    change g=a at hp
    subst g
    simp [readoutPredicate,key]

theorem predicate_left (ds : List (ℕ × ℕ)) (a : N.Sector ds)
    (i j : D ds .left a) (p q : N.Coordinate ds) :
    readoutPredicate ds .left (key ⟨a,(i,j)⟩) p q ↔
      ∃ b : N.B ds a,p=⟨a,(i,b)⟩ ∧ q=⟨a,(j,b)⟩ := by
  constructor
  · rcases p with ⟨g,x,y⟩
    rcases q with ⟨h,v,w⟩
    rintro ⟨hg,hh,hx,hv,hyw⟩
    have hga : g=a := Fin.ext hg
    have hha : h=a := Fin.ext hh
    subst g
    subst h
    have hxi : x=i := Fin.ext hx
    have hvj : v=j := Fin.ext hv
    have hyw' : y=w := Fin.ext hyw
    subst x
    subst v
    subst w
    exact ⟨y,rfl,rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    simp [readoutPredicate,key]

theorem predicate_right (ds : List (ℕ × ℕ)) (a : N.Sector ds)
    (i j : D ds .right a) (p q : N.Coordinate ds) :
    readoutPredicate ds .right (key ⟨a,(i,j)⟩) p q ↔
      ∃ b : N.A ds a,p=⟨a,(b,i)⟩ ∧ q=⟨a,(b,j)⟩ := by
  constructor
  · rcases p with ⟨g,x,y⟩
    rcases q with ⟨h,v,w⟩
    rintro ⟨hg,hh,hyi,hwj,hxv⟩
    have hga : g=a := Fin.ext hg
    have hha : h=a := Fin.ext hh
    subst g
    subst h
    have hyi' : y=i := Fin.ext hyi
    have hwj' : w=j := Fin.ext hwj
    have hxv' : x=v := Fin.ext hxv
    subst y
    subst w
    subst v
    exact ⟨x,rfl,rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    simp [readoutPredicate,key]

/-- The source readout has precisely these supports: one pair, one sector's
diagonal, or one complementary factor. This theorem is for arbitrary COMPLEX
matrices; it is neither a density-only nor an exact-rational surrogate. -/
theorem readout_support_sum (ds : List (ℕ × ℕ)) (k : Name) (u : Coarse ds k)
    (M : CMatrix (N.Coordinate ds) (N.Coordinate ds)) :
    (∑ p,∑ q,if readoutPredicate ds k (key u) p q then M p q else 0)=
      nativeObserve ds k M u.1 u.2.1 u.2.2 := by
  rcases u with ⟨a,i,j⟩
  cases k
  · simp_rw [predicate_pinching]
    change (∑ p,∑ q,if p=⟨a,finProdFinEquiv.symm i⟩ ∧ q=⟨a,finProdFinEquiv.symm j⟩
      then M p q else 0)=M ⟨a,finProdFinEquiv.symm i⟩ ⟨a,finProdFinEquiv.symm j⟩
    simp [ite_and]
  · simp_rw [predicate_center]
    simp [ite_and,Fintype.sum_sigma,nativeObserve,SectorExpectations.weights,
      SectorExpectations.observe,Matrix.trace]
    calc
      _ = ∑ b : Fiber ds a,if a=a then M ⟨a,b⟩ ⟨a,b⟩ else 0 := by
        apply Finset.sum_eq_single a
        · intro b _ hba
          simp only [if_neg hba,Finset.sum_const_zero]
        · simp
      _ = _ := by simp only [ite_true]
  · simp_rw [predicate_left]
    have hf : Function.Injective (fun b : N.B ds a => (⟨a,(i,b)⟩ : N.Coordinate ds)) := by
      intro b c h
      have hh : (i,b)=(i,c) := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
      exact congrArg Prod.snd hh
    have hs := sum_graph (fun b : N.B ds a => (⟨a,(i,b)⟩ : N.Coordinate ds))
      (fun b => ⟨a,(j,b)⟩) hf M
    change _=∑ b : N.B ds a,M ⟨a,(i,b)⟩ ⟨a,(j,b)⟩
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases ht : ∃ b : N.B ds a,p=⟨a,(i,b)⟩ ∧ q=⟨a,(j,b)⟩
    · simp only [if_pos ht]
    · simp only [if_neg ht]
  · simp_rw [predicate_right]
    have hf : Function.Injective (fun b : N.A ds a => (⟨a,(b,i)⟩ : N.Coordinate ds)) := by
      intro b c h
      have hh : (b,i)=(c,i) := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
      exact congrArg Prod.fst hh
    have hs := sum_graph (fun b : N.A ds a => (⟨a,(b,i)⟩ : N.Coordinate ds))
      (fun b => ⟨a,(b,j)⟩) hf M
    change _=∑ b : N.A ds a,M ⟨a,(b,i)⟩ ⟨a,(b,j)⟩
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases ht : ∃ b : N.A ds a,p=⟨a,(b,i)⟩ ∧ q=⟨a,(b,j)⟩
    · simp only [if_pos ht]
    · simp only [if_neg ht]

def pairEquiv (ds : List (ℕ × ℕ)) :
    Fin (N.dimension ds*N.dimension ds) ≃ N.Coordinate ds × N.Coordinate ds :=
  finProdFinEquiv.symm.trans ((N.coordinateEquiv ds).prodCongr (N.coordinateEquiv ds))

theorem source_pair_sum (ds : List (ℕ × ℕ)) (f : N.Coordinate ds → N.Coordinate ds → ℂ) :
    (∑ flat : Fin (N.dimension ds*N.dimension ds),
      f ((N.coordinates ds).get (finProdFinEquiv.symm flat).1)
        ((N.coordinates ds).get (finProdFinEquiv.symm flat).2))=∑ p,∑ q,f p q := by
  simpa only [pairEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
    N.coordinateEquiv_apply,Fintype.sum_prod_type] using
      (pairEquiv ds).sum_comp (fun pq => f pq.1 pq.2)

theorem observation_value_entry (ds : List (ℕ × ℕ)) (k : Name)
    (r : Fin (coarseCount ds k)) (flat : Fin (N.dimension ds*N.dimension ds)) :
    (intendedObservation ds k).value r flat=
      if readoutPredicate ds k (key (coarseEquiv ds k r))
        ((N.coordinates ds).get (finProdFinEquiv.symm flat).1)
        ((N.coordinates ds).get (finProdFinEquiv.symm flat).2) then (1 : ℂ) else 0 := by
  rw [coarseEquiv_key]
  change (if readoutPredicate ds k ((coarseKeys ds k).get r)
    ((N.coordinates ds).get (finProdFinEquiv.symm flat).1)
    ((N.coordinates ds).get (finProdFinEquiv.symm flat).2) then ExactScalar.one else ExactScalar.zero).value=_
  split_ifs <;> simp only [ExactScalar.value_one,ExactScalar.value_zero]

/-- Exact direction needed for Q*rho: original source flattening, then the
literal ordered coarse encoding of the accepted native observation. -/
theorem observation_flatten (ds : List (ℕ × ℕ)) (k : Name)
    (M : CMatrix (N.Coordinate ds) (N.Coordinate ds)) :
    (intendedObservation ds k).value *ᵥ vector (N.flatten ds M)=encode ds k (nativeObserve ds k M) := by
  funext r
  change (∑ flat,(intendedObservation ds k).value r flat*vector (N.flatten ds M) flat)=_
  simp only [observation_value_entry,vector,N.flatten_entry,N.coordinateEquiv_apply,
    ite_mul,one_mul,zero_mul]
  rw [source_pair_sum ds (fun p q =>
    if readoutPredicate ds k (key (coarseEquiv ds k r)) p q then M p q else 0)]
  exact readout_support_sum ds k (coarseEquiv ds k r) M

theorem observation_action (ds : List (ℕ × ℕ)) (k : Name)
    (M : CMatrix (Fin (N.dimension ds)) (Fin (N.dimension ds))) :
    (intendedObservation ds k).value *ᵥ vector M=
      encode ds k (nativeObserve ds k ((N.flatten ds).symm M)) := by
  simpa only [AlgEquiv.apply_symm_apply] using observation_flatten ds k ((N.flatten ds).symm M)

/-- Consumer form: once the actual parsed Q has its checked entry convention,
there is no dense dot product left to evaluate on the actual input density. -/
theorem parsed_observation_action (d : Data) (k : Name)
    (hq : (Q d k).value=(intendedObservation d.sectors k).value)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    (Q d k).value *ᵥ vector M=
      encode d.sectors k (nativeObserve d.sectors k ((N.flatten d.sectors).symm M)) := by
  rw [hq]
  exact observation_action _ _ M

end
end SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection

/- SOURCE ONLY. Append after SourceObservationAction.lean in the same owner.
The actual section/readout consumers below need only already-proved entry
conventions. No section, trace, rank or target theorem is assumed in data.
-/
namespace SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open scoped Classical

def kernel {ds : List (ℕ × ℕ)} {k : Name} (u : Coarse ds k) :
    CMatrix (N.Coordinate ds) (N.Coordinate ds) :=
  fun p q => if readoutPredicate ds k (key u) p q then 1 else 0

theorem weight_pinching (ds : List (ℕ × ℕ)) (a : N.Sector ds) : weight ds .pinching a.val=1 := by
  simp [weight,countDimension]
theorem weight_left (ds : List (ℕ × ℕ)) (a : N.Sector ds) :
    (weight ds .left a.val : ℂ)=(Fintype.card (N.B ds a) : ℂ)⁻¹ := by
  have hd : ds.getD a.val (0,0)=ds.get a := by simp [List.getD_eq_getElem?_getD]
  simp [weight,countDimension,hd,N.B]
theorem weight_right (ds : List (ℕ × ℕ)) (a : N.Sector ds) :
    (weight ds .right a.val : ℂ)=(Fintype.card (N.A ds a) : ℂ)⁻¹ := by
  have hd : ds.getD a.val (0,0)=ds.get a := by simp [List.getD_eq_getElem?_getD]
  simp [weight,countDimension,hd,N.A]
theorem weight_center (ds : List (ℕ × ℕ)) (a : N.Sector ds) :
    (weight ds .center a.val : ℂ)=(Fintype.card (Fiber ds a) : ℂ)⁻¹ := by
  have hd : ds.getD a.val (0,0)=ds.get a := by simp [List.getD_eq_getElem?_getD]
  simp [weight,countDimension,hd,Fiber,N.A,N.B,Fintype.card_prod]

theorem scale_unit (ds : List (ℕ × ℕ)) (k : Name) (c : N.Sector ds → ℂ) (u : Coarse ds k) :
    (fun a => c a • unit u a)=c u.1 • unit u := by
  funext a
  by_cases ha : a=u.1
  · subst a
    rfl
  · have hz : unit u a=0 := by simp only [unit,Pi.single_eq_of_ne ha]
    simp only [Pi.smul_apply,hz,smul_zero]

theorem kernel_center (ds : List (ℕ × ℕ)) (u : Coarse ds .center) :
    kernel u=Matrix.diagonal (fun p : N.Coordinate ds => if p.1=u.1 then (1 : ℂ) else 0) := by
  rcases u with ⟨a,i,j⟩
  ext p q
  change (if readoutPredicate ds .center (key ⟨a,(i,j)⟩) p q then (1 : ℂ) else 0)=_
  simp only [predicate_center]
  by_cases hpq : p=q
  · subst q
    rw [Matrix.diagonal_apply_eq]
    simp
  · rw [Matrix.diagonal_apply_ne _ hpq]
    simp only [hpq,and_false,if_false]

/-- Identification of an individual source lift column with the actual
accepted native lift of its coarse matrix unit. It is proved symbolically,
not by evaluating any ambient matrix multiplication. -/
theorem nativeLift_unit_kernel (ds : List (ℕ × ℕ)) (k : Name) (u : Coarse ds k) :
    nativeLift ds k (unit u)=(weight ds k u.1.val : ℂ) • kernel u := by
  cases k
  · change NormalFormRecord.coordinateHom ds .native (NormalFormRecord.tupleUnit u)=_
    rw [weight_pinching,Rat.cast_one,one_smul]
    exact (NormalFormRecord.formula_native ds u).symm
  · rcases u with ⟨a,i,j⟩
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    rw [kernel_center,nativeLift,SectorExpectations.centerLift_diagonal]
    ext p q
    simp only [Matrix.smul_apply,smul_eq_mul]
    by_cases hpq : p=q
    · subst q
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
      have hentry : unit (⟨a,(0,0)⟩ : Coarse ds .center) p.1 0 0=
          if p.1=a then (1 : ℂ) else 0 := by
        by_cases hpa : p.1=a
        · subst a
          simp [unit,Matrix.single_apply]
        · simp only [unit,Pi.single_eq_of_ne hpa,Matrix.zero_apply,if_neg hpa]
      rw [hentry]
      by_cases hpa : p.1=a
      · rw [if_pos hpa,hpa,weight_center]
        simp
      · simp [hpa]
    · rw [Matrix.diagonal_apply_ne _ hpq,Matrix.diagonal_apply_ne _ hpq,mul_zero]
  · calc
      nativeLift ds .left (unit u) =
          (Fintype.card (N.B ds u.1) : ℂ)⁻¹ •
            NormalFormRecord.coordinateHom ds .left (NormalFormRecord.tupleUnit u) := by
        change NormalForm.leftHom (N.A ds) (N.B ds)
          (fun a => (Fintype.card (N.B ds a) : ℂ)⁻¹ • unit u a)=_
        rw [scale_unit,map_smul]
        rfl
      _ = (weight ds .left u.1.val : ℂ) • kernel u := by
        rw [← weight_left,← NormalFormRecord.formula_left ds u]
        rfl
  · calc
      nativeLift ds .right (unit u) =
          (Fintype.card (N.A ds u.1) : ℂ)⁻¹ •
            NormalFormRecord.coordinateHom ds .right (NormalFormRecord.tupleUnit u) := by
        change NormalForm.rightHom (N.A ds) (N.B ds)
          (fun a => (Fintype.card (N.A ds a) : ℂ)⁻¹ • unit u a)=_
        rw [scale_unit,map_smul]
        rfl
      _ = (weight ds .right u.1.val : ℂ) • kernel u := by
        rw [← weight_right,← NormalFormRecord.formula_right ds u]
        rfl

theorem lift_value_entry (ds : List (ℕ × ℕ)) (k : Name)
    (flat : Fin (N.dimension ds*N.dimension ds)) (r : Fin (coarseCount ds k)) :
    (intendedLift ds k).value flat r=
      (weight ds k (coarseEquiv ds k r).1.val : ℂ)*(intendedObservation ds k).value r flat := by
  change (ExactScalar.mul (rat (weight ds k ((coarseKeys ds k).get r).sector))
    (intendedObservation ds k r flat)).value=_
  rw [ExactScalar.value_mul,rat_value,← coarseEquiv_key]
  rfl

theorem intendedLift_column (ds : List (ℕ × ℕ)) (k : Name) (r : Fin (coarseCount ds k)) :
    (fun flat => (intendedLift ds k).value flat r)=
      vector (N.flatten ds (nativeLift ds k (unit (coarseEquiv ds k r)))) := by
  funext flat
  rw [lift_value_entry,observation_value_entry]
  change _=(N.flatten ds (nativeLift ds k (unit (coarseEquiv ds k r))))
    (finProdFinEquiv.symm flat).1 (finProdFinEquiv.symm flat).2
  rw [N.flatten_entry,nativeLift_unit_kernel]
  rfl

/-- The missing generic canonical source section. No dense finite evaluation,
section input field, oracle, axiom or assumed rank. In particular it applies
to EVERY nonempty list with positive factors, including the original P9.
The proof also admits the vacuous empty list; no stronger hypothesis is used.
-/
theorem intended_section (ds : List (ℕ × ℕ))
    (hpos : ∀ s∈ds,0 < s.1 ∧ 0 < s.2) (k : Name) :
    (intendedObservation ds k).value*(intendedLift ds k).value=1 := by
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,Matrix.mulVec_single_one]
  change (intendedObservation ds k).value *ᵥ (fun flat => (intendedLift ds k).value flat r)=Pi.single r 1
  rw [intendedLift_column,observation_flatten,native_section ds hpos,encode_unit]

/-- Return to the ORIGINAL parsed matrices once their entry conventions are
proved. The conclusion is exactly the premise required by SemanticLaws;
it does not evaluate Q*U or alter the generic checker. -/
theorem parsed_section (d : Data)
    (hpos : ∀ s∈d.sectors,0 < s.1 ∧ 0 < s.2) (k : Name)
    (hq : (Q d k).value=(intendedObservation d.sectors k).value)
    (hu : (U d k).value=(intendedLift d.sectors k).value) :
    (Q d k).value*(U d k).value=1 := by
  rw [hq,hu]
  exact intended_section d.sectors hpos k

end
end SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection

/- SOURCE ONLY. Additional linear extension of the delivered column adapter;
append after SourceLiftSection.lean. Needed only by the native Kraus/Choi return.
-/
namespace SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open scoped Classical

def coarseLinearEquiv (ds : List (ℕ × ℕ)) (k : Name) :
    (Fin (coarseCount ds k) → ℂ) ≃ₗ[ℂ] Domain ds k where
  toFun v a i j := v ((coarseEquiv ds k).symm ⟨a,(i,j)⟩)
  invFun := encode ds k
  left_inv v := by funext r; exact congrArg v ((coarseEquiv ds k).symm_apply_apply r)
  right_inv O := by
    funext a i j
    change O (coarseEquiv ds k ((coarseEquiv ds k).symm ⟨a,(i,j)⟩)).1
      (coarseEquiv ds k ((coarseEquiv ds k).symm ⟨a,(i,j)⟩)).2.1
      (coarseEquiv ds k ((coarseEquiv ds k).symm ⟨a,(i,j)⟩)).2.2=O a i j
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coarseLinearEquiv_encode (ds : List (ℕ × ℕ)) (k : Name) (O : Domain ds k) :
    coarseLinearEquiv ds k (encode ds k O)=O := (coarseLinearEquiv ds k).apply_symm_apply O

theorem coarseLinearEquiv_single (ds : List (ℕ × ℕ)) (k : Name) (r : Fin (coarseCount ds k)) :
    coarseLinearEquiv ds k (Pi.single r 1)=unit (coarseEquiv ds k r) := by
  apply (coarseLinearEquiv ds k).symm.injective
  change encode ds k (coarseLinearEquiv ds k (Pi.single r 1))=
    encode ds k (unit (coarseEquiv ds k r))
  rw [encode_unit]
  exact (coarseLinearEquiv ds k).left_inv _

def vectorLinear (n : ℕ) : CMatrix (Fin n) (Fin n) →ₗ[ℂ] (Fin (n*n) → ℂ) where
  toFun := vector
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nativeLiftLinear (ds : List (ℕ × ℕ)) (k : Name) :
    Domain ds k →ₗ[ℂ] CMatrix (N.Coordinate ds) (N.Coordinate ds) where
  toFun := nativeLift ds k
  map_add' O P := by
    cases k
    · change NormalForm.nativeHom (N.A ds) (N.B ds) (NormalFormRecord.nativeBlockEquiv ds (O+P))=_
      rw [map_add,map_add]
      rfl
    · change NormalForm.nativeHom (N.A ds) (N.B ds) (fun a => ((O+P) a 0 0/(Fintype.card (Fiber ds a) : ℂ)) • (1 : CMatrix (Fiber ds a) (Fiber ds a)))=
        NormalForm.nativeHom (N.A ds) (N.B ds) (fun a => (O a 0 0/(Fintype.card (Fiber ds a) : ℂ)) • (1 : CMatrix (Fiber ds a) (Fiber ds a)))+
        NormalForm.nativeHom (N.A ds) (N.B ds) (fun a => (P a 0 0/(Fintype.card (Fiber ds a) : ℂ)) • (1 : CMatrix (Fiber ds a) (Fiber ds a)))
      rw [← map_add]
      congr 1
      funext a
      simp only [Pi.add_apply,Matrix.add_apply,add_div,add_smul]
    · change NormalForm.leftHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.B ds a) : ℂ)⁻¹ • (O+P) a)=
        NormalForm.leftHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.B ds a) : ℂ)⁻¹ • O a)+
        NormalForm.leftHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.B ds a) : ℂ)⁻¹ • P a)
      rw [← map_add]
      congr 1
      funext a
      exact smul_add _ _ _
    · change NormalForm.rightHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.A ds a) : ℂ)⁻¹ • (O+P) a)=
        NormalForm.rightHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.A ds a) : ℂ)⁻¹ • O a)+
        NormalForm.rightHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.A ds a) : ℂ)⁻¹ • P a)
      rw [← map_add]
      congr 1
      funext a
      exact smul_add _ _ _
  map_smul' z O := by
    cases k
    · change NormalForm.nativeHom (N.A ds) (N.B ds) (NormalFormRecord.nativeBlockEquiv ds (z • O))=_
      rw [map_smul,map_smul]
      rfl
    · change NormalForm.nativeHom (N.A ds) (N.B ds) (fun a => ((z • O) a 0 0/(Fintype.card (Fiber ds a) : ℂ)) • (1 : CMatrix (Fiber ds a) (Fiber ds a)))=
        z • (NormalForm.nativeHom (N.A ds) (N.B ds) (fun a => (O a 0 0/(Fintype.card (Fiber ds a) : ℂ)) • (1 : CMatrix (Fiber ds a) (Fiber ds a))))
      rw [← map_smul]
      congr 1
      funext a
      simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_smul,mul_div_assoc]
    · change NormalForm.leftHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.B ds a) : ℂ)⁻¹ • (z • O) a)=
        z • (NormalForm.leftHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.B ds a) : ℂ)⁻¹ • O a))
      rw [← map_smul]
      congr 1
      funext a
      simpa only [Pi.smul_apply] using
        (smul_comm ((Fintype.card (N.B ds a) : ℂ)⁻¹) z (O a))
    · change NormalForm.rightHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.A ds a) : ℂ)⁻¹ • (z • O) a)=
        z • (NormalForm.rightHom (N.A ds) (N.B ds) (fun a => (Fintype.card (N.A ds a) : ℂ)⁻¹ • O a))
      rw [← map_smul]
      congr 1
      funext a
      simpa only [Pi.smul_apply] using
        (smul_comm ((Fintype.card (N.A ds a) : ℂ)⁻¹) z (O a))

theorem lift_action (ds : List (ℕ × ℕ)) (k : Name) (v : Fin (coarseCount ds k) → ℂ) :
    unvector ((intendedLift ds k).value *ᵥ v)=
      N.flatten ds (nativeLift ds k (coarseLinearEquiv ds k v)) := by
  let L := (vectorLinear (N.dimension ds)).comp ((N.flatten ds).toLinearMap.comp
    ((nativeLiftLinear ds k).comp (coarseLinearEquiv ds k).toLinearMap))
  have hL : Matrix.toLin' (intendedLift ds k).value=L := by
    apply (Pi.basisFun ℂ (Fin (coarseCount ds k))).ext
    intro r
    simp only [Pi.basisFun_apply]
    change (intendedLift ds k).value *ᵥ Pi.single r 1=
      vector (N.flatten ds (nativeLift ds k (coarseLinearEquiv ds k (Pi.single r 1))))
    rw [Matrix.mulVec_single_one,coarseLinearEquiv_single]
    exact intendedLift_column ds k r
  have hh := LinearMap.congr_fun hL v
  change (intendedLift ds k).value *ᵥ v=
    vector (N.flatten ds (nativeLift ds k (coarseLinearEquiv ds k v))) at hh
  rw [hh,unvector_vector]

theorem parsed_full_action (d : Data) (k : Name)
    (hq : (Q d k).value=(intendedObservation d.sectors k).value)
    (hu : (U d k).value=(intendedLift d.sectors k).value)
    (M : CMatrix (N.Coordinate d.sectors) (N.Coordinate d.sectors)) :
    physical d k (N.flatten d.sectors M)=
      N.flatten d.sectors (nativeLift d.sectors k (nativeObserve d.sectors k M)) := by
  unfold physical full
  rw [ExactMatrix.value_mul,hq,hu,← Matrix.mulVec_mulVec,observation_flatten,
    lift_action,coarseLinearEquiv_encode]

end
end SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection

/- SOURCE ONLY. Append after SourceLiftAction.lean. Exact return to the whole
original Choi equation, using existing checked operator entries/FamilyShape.
No computed Choi entry, desired Choi equality, rank, or native channel law is
supplied as a data field or theorem premise.
-/
namespace SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection
open scoped BigOperators Matrix Kronecker ComplexOrder
noncomputable section
open scoped Classical

abbrev dual : Name → Name | .pinching => .center | .center => .pinching | .left => .right | .right => .left
theorem dual_keys (ds : List (ℕ × ℕ)) (k : Name) : coarseKeys ds (dual k)=krausKeys ds k := by
  cases k <;> rfl

def NativeIndex (ds : List (ℕ × ℕ)) : Name → Type
  | .pinching => Σ a : N.Sector ds, Unit
  | .center => Σ a : N.Sector ds, Fiber ds a × Fiber ds a
  | .left => Σ a : N.Sector ds, N.B ds a × N.B ds a
  | .right => Σ a : N.Sector ds, N.A ds a × N.A ds a

instance (ds : List (ℕ × ℕ)) (k : Name) : Fintype (NativeIndex ds k) := by
  cases k <;> unfold NativeIndex <;> infer_instance
instance (ds : List (ℕ × ℕ)) (k : Name) : DecidableEq (NativeIndex ds k) := by
  cases k <;> unfold NativeIndex <;> infer_instance

def krausIndexEquiv (ds : List (ℕ × ℕ)) : (k : Name) → Coarse ds (dual k) ≃ NativeIndex ds k
  | .pinching => {
      toFun := fun u => ⟨u.1,()⟩
      invFun := fun u => ⟨u.1,(0,0)⟩
      left_inv := by
        rintro ⟨a,i,j⟩
        have hi : i=0 := Subsingleton.elim _ _
        have hj : j=0 := Subsingleton.elim _ _
        subst i
        subst j
        rfl
      right_inv := by rintro ⟨a,u⟩; cases u; rfl }
  | .center => Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm
  | .left => Equiv.refl _
  | .right => Equiv.refl _

def nativeOperators (ds : List (ℕ × ℕ)) : (k : Name) → NativeIndex ds k →
    CMatrix (N.Coordinate ds) (N.Coordinate ds)
  | .pinching => SectorExpectations.pinchingOperators (Fiber ds)
  | .center => SectorExpectations.centerOperators (Fiber ds)
  | .left => Expectations.leftOperators (N.A ds) (N.B ds)
  | .right => Expectations.rightOperators (N.A ds) (N.B ds)
def canonicalOperators (ds : List (ℕ × ℕ)) (k : Name) (u : Coarse ds (dual k)) :=
  nativeOperators ds k (krausIndexEquiv ds k u)

theorem nativeOperators_formula (ds : List (ℕ × ℕ)) (k : Name)
    (M : CMatrix (N.Coordinate ds) (N.Coordinate ds)) :
    krausMap (nativeOperators ds k) M=nativeLift ds k (nativeObserve ds k M) := by
  cases k
  · rw [nativeOperators,SectorExpectations.pinchingOperators_formula]
    change pinching Sigma.fst M=SectorExpectations.lift (Fiber ds)
      (NormalFormRecord.nativeBlockEquiv ds ((NormalFormRecord.nativeBlockEquiv ds).symm
        (SectorExpectations.observe (Fiber ds) M)))
    rw [AlgEquiv.apply_symm_apply,SectorExpectations.lift_observe]
  · exact SectorExpectations.centerOperators_formula (Fiber ds) M
  · exact Expectations.leftOperators_formula (N.A ds) (N.B ds) M
  · exact Expectations.rightOperators_formula (N.A ds) (N.B ds) M

theorem canonicalOperators_formula (ds : List (ℕ × ℕ)) (k : Name)
    (M : CMatrix (N.Coordinate ds) (N.Coordinate ds)) :
    krausMap (canonicalOperators ds k) M=nativeLift ds k (nativeObserve ds k M) := by
  have hs := (krausIndexEquiv ds k).sum_comp
    (fun u => nativeOperators ds k u*M*(nativeOperators ds k u)ᴴ)
  change (∑ u : Coarse ds (dual k),
    nativeOperators ds k (krausIndexEquiv ds k u)*M*(nativeOperators ds k (krausIndexEquiv ds k u))ᴴ)=_
  rw [hs]
  exact nativeOperators_formula ds k M

theorem weight_nonnegative (ds : List (ℕ × ℕ)) (k : Name) (a : ℕ) : 0 ≤ weight ds k a := by
  unfold weight
  positivity

theorem sqrt_weight_coefficient (ds : List (ℕ × ℕ)) (k : Name) (a : N.Sector ds) :
    (Real.sqrt (weight ds k a.val : ℝ) : ℂ)=
      MatrixUnitChannels.coefficient (countDimension k (ds.get a).1 (ds.get a).2) := by
  have hd : ds.getD a.val (0,0)=ds.get a := by simp [List.getD_eq_getElem?_getD]
  simp only [weight,hd,MatrixUnitChannels.coefficient,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]

theorem embed_smul (ds : List (ℕ × ℕ)) (a : N.Sector ds) (z : ℂ)
    (M : CMatrix (Fiber ds a) (Fiber ds a)) :
    SectorExpectations.embed (Fiber ds) a (z • M)=z • SectorExpectations.embed (Fiber ds) a M := by
  simp only [SectorExpectations.embed,Matrix.mul_smul,Matrix.smul_mul]

theorem operator_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) (p : ι × ι) :
    MatrixUnitChannels.operator z p=z • MatrixUnitChannels.operator 1 p := by
  rw [MatrixUnitChannels.operator,MatrixUnitChannels.operator,Matrix.smul_single]
  simp

theorem discardRight_scale {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (z : ℂ) (p : κ × κ) :
    MatrixUnitChannels.discardRight (ι := ι) z p=z • MatrixUnitChannels.discardRight 1 p := by
  rw [MatrixUnitChannels.discardRight,MatrixUnitChannels.discardRight,operator_scale,Matrix.kronecker_smul]
theorem discardLeft_scale {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (z : ℂ) (p : ι × ι) :
    MatrixUnitChannels.discardLeft (κ := κ) z p=z • MatrixUnitChannels.discardLeft 1 p := by
  rw [MatrixUnitChannels.discardLeft,MatrixUnitChannels.discardLeft,operator_scale,Matrix.smul_kronecker]

theorem kernel_center_embed (ds : List (ℕ × ℕ)) (u : Coarse ds .center) :
    kernel u=SectorExpectations.embed (Fiber ds) u.1 (1 : CMatrix (Fiber ds u.1) (Fiber ds u.1)) := by
  rw [kernel_center,SectorExpectations.embed_eq_lift_single]
  ext ⟨b,s⟩ ⟨c,t⟩
  by_cases hbc : b=c
  · subst c
    rw [SectorExpectations.lift,Matrix.blockDiagonal'_apply_eq]
    by_cases hba : b=u.1
    · subst b
      simp [Matrix.diagonal_apply,Matrix.one_apply,Sigma.mk.inj_iff]
    · simp [Matrix.diagonal_apply,Pi.single_eq_of_ne hba,hba,Sigma.mk.inj_iff]
  · rw [SectorExpectations.lift,Matrix.blockDiagonal'_apply_ne _ _ _ hbc]
    have hne : (⟨b,s⟩ : N.Coordinate ds)≠⟨c,t⟩ := fun h => hbc (congrArg Sigma.fst h)
    exact Matrix.diagonal_apply_ne _ hne

theorem nativeBlock_unit (ds : List (ℕ × ℕ)) (u : Coarse ds .pinching) :
    NormalFormRecord.nativeBlockEquiv ds (NormalFormRecord.tupleUnit u)=
      Pi.single u.1 (Matrix.single (finProdFinEquiv.symm u.2.1) (finProdFinEquiv.symm u.2.2) 1) := by
  rcases u with ⟨a,i,j⟩
  funext b
  by_cases hba : b=a
  · subst b
    ext s t
    rw [NormalFormRecord.nativeBlockEquiv_apply]
    simp [NormalFormRecord.tupleUnit,Matrix.single_apply,Equiv.apply_eq_iff_eq_symm_apply,
      Equiv.eq_symm_apply,and_left_comm,and_assoc,eq_comm]
    have hi : s=finProdFinEquiv.symm i ↔ i=finProdFinEquiv s :=
      finProdFinEquiv.eq_symm_apply.trans eq_comm
    have hj : t=finProdFinEquiv.symm j ↔ j=finProdFinEquiv t :=
      finProdFinEquiv.eq_symm_apply.trans eq_comm
    change (if s=finProdFinEquiv.symm i ∧ t=finProdFinEquiv.symm j then (1 : ℂ) else 0)=
      if i=finProdFinEquiv s ∧ j=finProdFinEquiv t then 1 else 0
    by_cases hc : s=finProdFinEquiv.symm i ∧ t=finProdFinEquiv.symm j
    · have hc' : i=finProdFinEquiv s ∧ j=finProdFinEquiv t := ⟨hi.mp hc.1,hj.mp hc.2⟩
      simp only [if_pos hc,if_pos hc']
    · have hc' : ¬(i=finProdFinEquiv s ∧ j=finProdFinEquiv t) :=
        fun hh => hc ⟨hi.mpr hh.1,hj.mpr hh.2⟩
      simp only [if_neg hc,if_neg hc']
  · ext s t
    rw [NormalFormRecord.nativeBlockEquiv_apply]
    simp [NormalFormRecord.tupleUnit,Pi.single_eq_of_ne hba]

theorem kernel_pinching_embed (ds : List (ℕ × ℕ)) (u : Coarse ds .pinching) :
    kernel u=SectorExpectations.embed (Fiber ds) u.1
      (MatrixUnitChannels.operator 1 (finProdFinEquiv.symm u.2.1,finProdFinEquiv.symm u.2.2)) := by
  change NormalFormRecord.formula ds .native (NormalFormRecord.natKey (ds := ds) (side := .native) u)=_
  rw [NormalFormRecord.formula_native,SectorExpectations.embed_eq_lift_single]
  change SectorExpectations.lift (Fiber ds) (NormalFormRecord.nativeBlockEquiv ds (NormalFormRecord.tupleUnit u))=_
  rw [nativeBlock_unit]
  rfl

theorem kernel_left_embed (ds : List (ℕ × ℕ)) (u : Coarse ds .left) :
    kernel u=SectorExpectations.embed (Fiber ds) u.1
      (MatrixUnitChannels.discardLeft (κ := N.B ds u.1) 1 (u.2.1,u.2.2)) := by
  change NormalFormRecord.formula ds .left (NormalFormRecord.natKey (ds := ds) (side := .left) u)=_
  rw [NormalFormRecord.formula_left,SectorExpectations.embed_eq_lift_single]
  change Matrix.blockDiagonal' (fun a => NormalFormRecord.tupleUnit (ds := ds) (side := .left) u a ⊗ₖ (1 : CMatrix (N.B ds a) (N.B ds a)))=
    Matrix.blockDiagonal' (Pi.single u.1 (MatrixUnitChannels.discardLeft (κ := N.B ds u.1) 1 (u.2.1,u.2.2)) :
      ∀ a, CMatrix (Fiber ds a) (Fiber ds a))
  congr 1
  funext a
  by_cases ha : a=u.1
  · subst a
    simp only [NormalFormRecord.tupleUnit,Pi.single_eq_same,MatrixUnitChannels.discardLeft,MatrixUnitChannels.operator]
  · simp [NormalFormRecord.tupleUnit,Pi.single_eq_of_ne ha,Matrix.zero_kronecker]

theorem kernel_right_embed (ds : List (ℕ × ℕ)) (u : Coarse ds .right) :
    kernel u=SectorExpectations.embed (Fiber ds) u.1
      (MatrixUnitChannels.discardRight (ι := N.A ds u.1) 1 (u.2.1,u.2.2)) := by
  change NormalFormRecord.formula ds .right (NormalFormRecord.natKey (ds := ds) (side := .right) u)=_
  rw [NormalFormRecord.formula_right,SectorExpectations.embed_eq_lift_single]
  change Matrix.blockDiagonal' (fun a => (1 : CMatrix (N.A ds a) (N.A ds a)) ⊗ₖ NormalFormRecord.tupleUnit (ds := ds) (side := .right) u a)=
    Matrix.blockDiagonal' (Pi.single u.1 (MatrixUnitChannels.discardRight (ι := N.A ds u.1) 1 (u.2.1,u.2.2)) :
      ∀ a, CMatrix (Fiber ds a) (Fiber ds a))
  congr 1
  funext a
  by_cases ha : a=u.1
  · subst a
    simp only [NormalFormRecord.tupleUnit,Pi.single_eq_same,MatrixUnitChannels.discardRight,MatrixUnitChannels.operator]
  · simp [NormalFormRecord.tupleUnit,Pi.single_eq_of_ne ha,Matrix.kronecker_zero]

/-- This is an equality of the actual accepted native Kraus operators after
the explicit source-key index equivalence, not an assumed channel law. -/
theorem canonicalOperators_factor (ds : List (ℕ × ℕ)) (k : Name) (u : Coarse ds (dual k)) :
    canonicalOperators ds k u=(Real.sqrt (weight ds k u.1.val : ℝ) : ℂ) • kernel u := by
  cases k
  · change SectorExpectations.embed (Fiber ds) u.1 (1 : CMatrix (Fiber ds u.1) (Fiber ds u.1))=_
    rw [weight_pinching]
    simp only [Rat.cast_one,Real.sqrt_one,Complex.ofReal_one,one_smul]
    exact (kernel_center_embed ds u).symm
  · change SectorExpectations.embed (Fiber ds) u.1
      (MatrixUnitChannels.operator (MatrixUnitChannels.coefficient (Fintype.card (Fiber ds u.1)))
        (finProdFinEquiv.symm u.2.1,finProdFinEquiv.symm u.2.2))=_
    rw [operator_scale,embed_smul,← kernel_pinching_embed,sqrt_weight_coefficient]
    simp only [countDimension,Fiber,N.A,N.B,Fintype.card_prod,Fintype.card_fin]
  · change SectorExpectations.embed (Fiber ds) u.1
      (MatrixUnitChannels.discardRight (MatrixUnitChannels.coefficient (Fintype.card (N.B ds u.1))) (u.2.1,u.2.2))=_
    rw [discardRight_scale,embed_smul,← kernel_right_embed,sqrt_weight_coefficient]
    simp only [countDimension,N.B,Fintype.card_fin]
  · change SectorExpectations.embed (Fiber ds) u.1
      (MatrixUnitChannels.discardLeft (MatrixUnitChannels.coefficient (Fintype.card (N.A ds u.1))) (u.2.1,u.2.2))=_
    rw [discardLeft_scale,embed_smul,← kernel_left_embed,sqrt_weight_coefficient]
    simp only [countDimension,N.A,Fintype.card_fin]

theorem intendedOperator_kernel (ds : List (ℕ × ℕ)) (k : Name) (u : Coarse ds (dual k)) :
    (intendedOperator ds k (key u)).value=N.flatten ds (kernel u) := by
  ext i j
  rw [N.flatten_entry,N.coordinateEquiv_apply,N.coordinateEquiv_apply]
  have hp (p q : N.Coordinate ds) : operatorPredicate ds k (key u) p q ↔
      readoutPredicate ds (dual k) (key u) p q := by
    cases k <;> simp only [operatorPredicate,readoutPredicate,dual] <;> tauto
  change (if operatorPredicate ds k (key u) ((N.coordinates ds).get i) ((N.coordinates ds).get j)
    then ExactScalar.one else ExactScalar.zero).value=_
  simp only [hp]
  unfold kernel
  split_ifs <;> simp only [ExactScalar.value_one,ExactScalar.value_zero]

theorem indices_sum (ds : List (ℕ × ℕ)) (k : Name) (f : Coarse ds k → CMatrix (Fin (N.dimension ds)) (Fin (N.dimension ds))) :
    ((indices ds k).map f).sum=∑ u,f u := by
  rw [sum_map_get]
  exact (List.Nodup.getEquivOfForallMemList (indices ds k) (indices_nodup ds k) (mem_indices ds k)).sum_comp f

theorem family_sum (d : Data) (k : Name) (hf : FamilyShape d k)
    (hops : ∀ r∈(d.channels.get k).operators,
      (op (N.dimension d.sectors) r).value=(intendedOperator d.sectors k r.key).value)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    weightedNative _ (d.channels.get k).operators M=
      ∑ u : Coarse d.sectors (dual k),(weight d.sectors k u.1.val : ℂ) •
        ((intendedOperator d.sectors k (key u)).value*M*(intendedOperator d.sectors k (key u)).valueᴴ) := by
  let F : N.Key → CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)) := fun key =>
    (weight d.sectors k key.sector : ℂ) •
      ((intendedOperator d.sectors k key).value*M*(intendedOperator d.sectors k key).valueᴴ)
  have hm : ((d.channels.get k).operators.map fun r =>
      (r.weight : ℂ) • ((op _ r).value*M*(op _ r).valueᴴ))=
      (((d.channels.get k).operators.map Operator.key).map F) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    rw [hops r hr,((hf.2.2.1 r hr).2.1)]
    rfl
  unfold weightedNative
  rw [hm,(hf.1.map F).sum_eq,← dual_keys,← indices_source_order,List.map_map]
  exact indices_sum d.sectors (dual k) (fun u => F (key u))

theorem rational_sandwich {ι : Type*} [Fintype ι] (q : ℚ) (hq : 0 ≤ q)
    (K M : CMatrix ι ι) :
    (((Real.sqrt (q : ℝ) : ℂ)) • K)*M*(((Real.sqrt (q : ℝ) : ℂ)) • K)ᴴ=
      (q : ℂ) • (K*M*Kᴴ) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,real_sqrt_norm q hq]

/-- Whole-family transport uses the accepted source operator-entry and key
permutation proofs. It performs no finite Choi or dense matrix computation. -/
theorem weightedNative_source (d : Data) (k : Name) (hf : FamilyShape d k)
    (hops : ∀ r∈(d.channels.get k).operators,
      (op (N.dimension d.sectors) r).value=(intendedOperator d.sectors k r.key).value)
    (M : CMatrix (N.Coordinate d.sectors) (N.Coordinate d.sectors)) :
    weightedNative _ (d.channels.get k).operators (N.flatten d.sectors M)=
      N.flatten d.sectors (nativeLift d.sectors k (nativeObserve d.sectors k M)) := by
  rw [family_sum d k hf hops]
  rw [← canonicalOperators_formula]
  unfold krausMap
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [intendedOperator_kernel,canonicalOperators_factor,
    rational_sandwich _ (weight_nonnegative _ _ _),map_smul,map_mul,map_mul,N.flatten_adjoint]

theorem physical_weightedNative (d : Data) (k : Name) (hf : FamilyShape d k)
    (hops : ∀ r∈(d.channels.get k).operators,
      (op (N.dimension d.sectors) r).value=(intendedOperator d.sectors k r.key).value)
    (hq : (Q d k).value=(intendedObservation d.sectors k).value)
    (hu : (U d k).value=(intendedLift d.sectors k).value)
    (M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors))) :
    physical d k M=weightedNative _ (d.channels.get k).operators M := by
  let Mnative := (N.flatten d.sectors).symm M
  have hN : N.flatten d.sectors Mnative=M := (N.flatten d.sectors).apply_symm_apply M
  calc
    physical d k M=physical d k (N.flatten d.sectors Mnative) := congrArg (physical d k) hN.symm
    _ = N.flatten d.sectors (nativeLift d.sectors k (nativeObserve d.sectors k Mnative)) := parsed_full_action d k hq hu Mnative
    _ = weightedNative _ (d.channels.get k).operators (N.flatten d.sectors Mnative) := (weightedNative_source d k hf hops Mnative).symm
    _ = weightedNative _ (d.channels.get k).operators M := congrArg (weightedNative _ (d.channels.get k).operators) hN

/-- Exact full Choi equality required by original channelTasks. Neither it
nor an equivalent action equality is a premise. The only scientific premises
are the separately proved original shape/operator/Q/U entry conventions. -/
theorem full_choi_from_source (d : Data) (k : Name) (hf : FamilyShape d k)
    (hops : ∀ r∈(d.channels.get k).operators,
      (op (N.dimension d.sectors) r).value=(intendedOperator d.sectors k r.key).value)
    (hq : (Q d k).value=(intendedObservation d.sectors k).value)
    (hu : (U d k).value=(intendedLift d.sectors k).value) :
    (full d k).value=(reshuffle (choi (N.dimension d.sectors) (d.channels.get k).operators)).value := by
  apply superoperator_injective
  funext M
  rw [reshuffle_choi_action]
  exact physical_weightedNative d k hf hops hq hu M

end
end SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection

/- P4781 SOURCE ONLY: insert after P4776 SourceObservationAction (and, if
desired, SourceLiftSection), before Original in the ExpectationRecord owner.
No imports: this is an insertion fragment, not a separate Lean module.

The executable definitions below are OUTSIDE a noncomputable section and do
not open Classical.  Their only searches are decidable finite list idxOf.
Native complex semantics and the comparison proofs are separate.
-/
namespace SixBirdsQGGR.Certificate.ExpectationRecord.SupportReadout
open scoped BigOperators Matrix ComplexOrder

/-- The actual forward list getter, avoiding the classical DecidableEq used
when SourceSection.coarseEquiv was elaborated. -/
def coarseAt (ds : List (ℕ × ℕ)) (k : Name) (r : Fin (coarseCount ds k)) :
    SourceSection.Coarse ds k :=
  (SourceSection.indices ds k).get
    ⟨r.val,by simpa only [SourceSection.indices_length] using r.isLt⟩

theorem coarseAt_eq (ds : List (ℕ × ℕ)) (k : Name) (r : Fin (coarseCount ds k)) :
    coarseAt ds k r=SourceSection.coarseEquiv ds k r := by
  rfl

theorem coarseAt_source_order (ds : List (ℕ × ℕ)) (k : Name)
    (r : Fin (coarseCount ds k)) :
    SourceSection.key (coarseAt ds k r)=(coarseKeys ds k).get r := by
  rw [coarseAt_eq]
  exact SourceSection.coarseEquiv_key ds k r

/-- Constructive inverse to the ordered coordinate list. All proof arguments
are erased; the computation uses structural equality of finite coordinates.
In particular there is no runtime choice or search through complex numbers. -/
def coordinateIndex (ds : List (ℕ × ℕ)) (p : N.Coordinate ds) : Fin (N.dimension ds) :=
  ⟨(N.coordinates ds).idxOf p,
    List.idxOf_lt_length_iff.mpr (NormalFormRecord.mem_coordinates ds p)⟩

theorem coordinateIndex_get (ds : List (ℕ × ℕ)) (p : N.Coordinate ds) :
    (N.coordinates ds).get (coordinateIndex ds p)=p := by
  exact List.idxOf_get _

theorem coordinateIndex_apply (ds : List (ℕ × ℕ)) (p : N.Coordinate ds) :
    N.coordinateEquiv ds (coordinateIndex ds p)=p := by
  rw [N.coordinateEquiv_apply,coordinateIndex_get]

theorem coordinateIndex_eq (ds : List (ℕ × ℕ)) (p : N.Coordinate ds) :
    coordinateIndex ds p=(N.coordinateEquiv ds).symm p := by
  apply (N.coordinateEquiv ds).injective
  rw [coordinateIndex_apply,Equiv.apply_symm_apply]

/-- The exact original row-major matrix entry at source coordinates. -/
def entry (ds : List (ℕ × ℕ)) (M : ExactMatrix (N.dimension ds) (N.dimension ds))
    (p q : N.Coordinate ds) : ExactScalar :=
  M (coordinateIndex ds p) (coordinateIndex ds q)

/-- Small support in every family: one entry; a sector diagonal; one right
factor; one left factor. No ambient N² sum, dense product or normalization
appears. These are weighted unnormalized source readouts. -/
def evaluate (ds : List (ℕ × ℕ))
    (M : ExactMatrix (N.dimension ds) (N.dimension ds)) :
    (k : Name) → SourceSection.Coarse ds k → ExactScalar
  | .pinching,⟨a,(i,j)⟩ =>
      entry ds M ⟨a,finProdFinEquiv.symm i⟩ ⟨a,finProdFinEquiv.symm j⟩
  | .center,⟨a,(_,_)⟩ => scalarSum (List.ofFn (fun x : N.A ds a =>
      scalarSum (List.ofFn (fun y : N.B ds a => entry ds M ⟨a,(x,y)⟩ ⟨a,(x,y)⟩))))
  | .left,⟨a,(i,j)⟩ => scalarSum (List.ofFn (fun y : N.B ds a =>
      entry ds M ⟨a,(i,y)⟩ ⟨a,(j,y)⟩))
  | .right,⟨a,(i,j)⟩ => scalarSum (List.ofFn (fun x : N.A ds a =>
      entry ds M ⟨a,(x,i)⟩ ⟨a,(x,j)⟩))

/-- Total exact-field evaluator, in exactly the original coarse source order. -/
def matrix (ds : List (ℕ × ℕ)) (k : Name)
    (M : ExactMatrix (N.dimension ds) (N.dimension ds)) :
    ExactMatrix (coarseCount ds k) 1 :=
  fun r _ => evaluate ds M k (coarseAt ds k r)

theorem sum_ofFn_value {n : ℕ} (f : Fin n → ExactScalar) :
    (scalarSum (List.ofFn f)).value=∑ i,(f i).value := by
  rw [scalarSum_value,List.map_ofFn,List.sum_ofFn]
  rfl

/- From here on only theorem statements/proofs mention noncomputable native
complex semantics. The executable evaluator above retains all four rational
coefficients (1,√2,i,i√2); no real/rational surrogate is introduced. -/
theorem entry_value (ds : List (ℕ × ℕ))
    (M : ExactMatrix (N.dimension ds) (N.dimension ds)) (p q : N.Coordinate ds) :
    (entry ds M p q).value=((N.flatten ds).symm M.value) p q := by
  have h := congrArg (fun K => K (coordinateIndex ds p) (coordinateIndex ds q))
    ((N.flatten ds).apply_symm_apply M.value)
  change (N.flatten ds ((N.flatten ds).symm M.value)) (coordinateIndex ds p) (coordinateIndex ds q)=
    M.value (coordinateIndex ds p) (coordinateIndex ds q) at h
  rw [N.flatten_entry,coordinateIndex_apply,coordinateIndex_apply] at h
  exact h.symm

/-- Each evaluated coefficient is the ACTUAL native observation coefficient
of the same source input. Valid for all finite factor lists (so in particular
all nonempty positive ones), every family and every exact-field input matrix.
There is no law/proof field in the data and no density-only restriction. -/
theorem evaluate_value (ds : List (ℕ × ℕ))
    (M : ExactMatrix (N.dimension ds) (N.dimension ds))
    (k : Name) (u : SourceSection.Coarse ds k) :
    (evaluate ds M k u).value=
      SourceSection.nativeObserve ds k ((N.flatten ds).symm M.value) u.1 u.2.1 u.2.2 := by
  rcases u with ⟨a,i,j⟩
  cases k
  · change (entry ds M ⟨a,finProdFinEquiv.symm i⟩ ⟨a,finProdFinEquiv.symm j⟩).value=_
    rw [entry_value]
    rfl
  · simp only [evaluate,sum_ofFn_value]
    simp_rw [entry_value]
    simp only [SourceSection.nativeObserve,SectorExpectations.weights,
      SectorExpectations.observe,Matrix.trace,Matrix.submatrix_apply,
      SourceSection.Fiber,Fintype.sum_prod_type]
    rfl
  · simp only [evaluate,sum_ofFn_value]
    simp_rw [entry_value]
    rfl
  · simp only [evaluate,sum_ofFn_value]
    simp_rw [entry_value]
    rfl

theorem matrix_value_entry (ds : List (ℕ × ℕ)) (k : Name)
    (M : ExactMatrix (N.dimension ds) (N.dimension ds))
    (r : Fin (coarseCount ds k)) :
    (matrix ds k M).value r 0=
      SourceSection.encode ds k
        (SourceSection.nativeObserve ds k ((N.flatten ds).symm M.value)) r := by
  change (evaluate ds M k (coarseAt ds k r)).value=_
  rw [evaluate_value,coarseAt_eq]
  rfl

/-- Algebraic bridge, using the arbitrary-complex source observation law.
The proof never executes the dense observation product. -/
theorem matrix_action (ds : List (ℕ × ℕ)) (k : Name)
    (M : ExactMatrix (N.dimension ds) (N.dimension ds)) :
    (matrix ds k M).value=(intendedObservation ds k).value*(vec M).value := by
  ext r c
  have hc : c=0 := Subsingleton.elim _ _
  subst c
  calc
    (matrix ds k M).value r 0 = SourceSection.encode ds k
        (SourceSection.nativeObserve ds k ((N.flatten ds).symm M.value)) r :=
      matrix_value_entry ds k M r
    _ = ((intendedObservation ds k).value *ᵥ vector M.value) r :=
      (congrFun (SourceSection.observation_action ds k M.value) r).symm
    _ = ((intendedObservation ds k).value*(vec M).value) r 0 := rfl

theorem parsed_action (d : Data) (k : Name)
    (hq : (Q d k).value=(intendedObservation d.sectors k).value)
    (M : ExactMatrix (N.dimension d.sectors) (N.dimension d.sectors)) :
    (matrix d.sectors k M).value=(Q d k).value*(vec M).value := by
  rw [hq]
  exact matrix_action d.sectors k M

end SixBirdsQGGR.Certificate.ExpectationRecord.SupportReadout


namespace SixBirdsQGGR.Certificate.ExpectationRecord
open scoped BigOperators Matrix ComplexOrder

/-- An exact column with a single unit entry, with no dense sum to evaluate. -/
def basisColumn (n : ℕ) (r : Fin n) : ExactMatrix n 1 :=
  fun i _ => if i=r then ExactScalar.one else ExactScalar.zero

theorem basisColumn_value (n : ℕ) (r : Fin n) (j : Fin 1) :
    (fun i => (basisColumn n r).value i j)=Pi.single r (1 : ℂ) := by
  funext i
  by_cases h : i=r
  · subst i
    simp [basisColumn,ExactMatrix.value]
  · simp only [basisColumn,ExactMatrix.value,h,if_false,ExactScalar.value_zero,Pi.single_eq_of_ne h]

/-- Multiplication by an exact unit column returns the selected column. -/
theorem exact_mul_basisColumn {m n : ℕ} (A : ExactMatrix m n) (r : Fin n) :
    ExactMatrix.mul A (basisColumn n r)=(fun i _ => A i r) := by
  apply exact_eq_of_value
  rw [ExactMatrix.value_mul]
  ext i j
  change (A.value *ᵥ (fun t => (basisColumn n r).value t j)) i=(A i r).value
  rw [basisColumn_value,Matrix.mulVec_single_one]
  rfl

end SixBirdsQGGR.Certificate.ExpectationRecord


/- P4785 SOURCE ONLY / UNCOMPILED.
Insertion fragment: after SourceNativeKraus, before Original in the same owner.
No imports, resource settings, executable searches, or external axioms.

Bool convention: false = sum weight * K†K; true = sum weight * KK†.
The weights remain exactly 1, 1/(da*db), 1/db, 1/da for the four
ordinary-trace maps. No normalization of the trace is introduced.
-/
namespace SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open scoped Classical

/-- Identity fixation is derived from the accepted native projection proofs.
Factor nonemptiness is constructed from the positive finite dimensions. -/
theorem nativeExpectation_one (ds : List (ℕ × ℕ))
    (hpos : ∀ s∈ds,0 < s.1 ∧ 0 < s.2) (k : Name) :
    nativeLift ds k (nativeObserve ds k
      (1 : CMatrix (N.Coordinate ds) (N.Coordinate ds)))=1 := by
  letI : ∀ a,Nonempty (N.A ds a) := fun a =>
    ⟨⟨0,(hpos _ (List.get_mem ds a)).1⟩⟩
  letI : ∀ a,Nonempty (N.B ds a) := fun a =>
    ⟨⟨0,(hpos _ (List.get_mem ds a)).2⟩⟩
  cases k
  · change SectorExpectations.lift (Fiber ds)
      (NormalFormRecord.nativeBlockEquiv ds
        ((NormalFormRecord.nativeBlockEquiv ds).symm
          (SectorExpectations.observe (Fiber ds)
            (1 : CMatrix (N.Coordinate ds) (N.Coordinate ds)))))=1
    rw [AlgEquiv.apply_symm_apply,SectorExpectations.lift_observe]
    exact (SectorExpectations.pinching_fixed_iff (Fiber ds) 1).mpr
      (Subalgebra.one_mem _)
  · change SectorExpectations.center (Fiber ds) 1=1
    exact (SectorExpectations.center_fixed_iff (Fiber ds) 1).mpr
      (Subalgebra.one_mem _)
  · change Expectations.left (N.A ds) (N.B ds) 1=1
    simpa only [map_one] using
      Expectations.left_fixed_hom (N.A ds) (N.B ds)
        (1 : ∀ a,CMatrix (N.A ds a) (N.A ds a))
  · change Expectations.right (N.A ds) (N.B ds) 1=1
    simpa only [map_one] using
      Expectations.right_fixed_hom (N.A ds) (N.B ds)
        (1 : ∀ a,CMatrix (N.B ds a) (N.B ds a))

/-- False is the accepted native TP law. True follows from the actual native
Kraus formula and the identity fixed point just derived. -/
theorem nativeOperators_complete (ds : List (ℕ × ℕ))
    (hpos : ∀ s∈ds,0 < s.1 ∧ 0 < s.2) (k : Name) (b : Bool) :
    (∑ r : NativeIndex ds k,
      if b then nativeOperators ds k r*(nativeOperators ds k r)ᴴ
      else (nativeOperators ds k r)ᴴ*nativeOperators ds k r)=1 := by
  letI : ∀ a,Nonempty (N.A ds a) := fun a =>
    ⟨⟨0,(hpos _ (List.get_mem ds a)).1⟩⟩
  letI : ∀ a,Nonempty (N.B ds a) := fun a =>
    ⟨⟨0,(hpos _ (List.get_mem ds a)).2⟩⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    cases k
    · exact SectorExpectations.pinchingOperators_complete (Fiber ds)
    · exact SectorExpectations.centerOperators_complete (Fiber ds)
    · exact Expectations.leftOperators_complete (N.A ds) (N.B ds)
    · exact Expectations.rightOperators_complete (N.A ds) (N.B ds)
  | true =>
    simpa only [krausMap,Matrix.mul_one,ite_true] using
      (nativeOperators_formula ds k 1).trans (nativeExpectation_one ds hpos k)

/-- Reindex the native completeness law to the source's ordered key type. -/
theorem canonicalOperators_complete (ds : List (ℕ × ℕ))
    (hpos : ∀ s∈ds,0 < s.1 ∧ 0 < s.2) (k : Name) (b : Bool) :
    (∑ u : Coarse ds (dual k),
      if b then canonicalOperators ds k u*(canonicalOperators ds k u)ᴴ
      else (canonicalOperators ds k u)ᴴ*canonicalOperators ds k u)=1 := by
  calc
    _ = ∑ r : NativeIndex ds k,
        if b then nativeOperators ds k r*(nativeOperators ds k r)ᴴ
        else (nativeOperators ds k r)ᴴ*nativeOperators ds k r :=
      (krausIndexEquiv ds k).sum_comp (fun r =>
        if b then nativeOperators ds k r*(nativeOperators ds k r)ᴴ
        else (nativeOperators ds k r)ᴴ*nativeOperators ds k r)
    _ = 1 := nativeOperators_complete ds hpos k b

/-- Exact rational weights equal squared native coefficients in BOTH orders.
The square root is proof-side native algebra; it is absent from input data. -/
theorem rational_complete_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℚ) (hq : 0 ≤ q) (K : CMatrix ι ι) (b : Bool) :
    (if b then
      ((Real.sqrt (q : ℝ) : ℂ) • K)*((Real.sqrt (q : ℝ) : ℂ) • K)ᴴ
    else ((Real.sqrt (q : ℝ) : ℂ) • K)ᴴ*((Real.sqrt (q : ℝ) : ℂ) • K))=
      (q : ℂ) • (if b then K*Kᴴ else Kᴴ*K) := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,real_sqrt_norm q hq]
  | true =>
    simpa only [ite_true,Matrix.mul_one] using
      rational_sandwich q hq K (1 : CMatrix ι ι)

/-- Source shape, exact ordinary-trace weights and operator entries determine
the whole completeness sum. No TP or unital equation is an input. -/
theorem weightedComplete_family (d : Data) (k : Name) (hf : FamilyShape d k)
    (hops : ∀ r∈(d.channels.get k).operators,
      (op (N.dimension d.sectors) r).value=(intendedOperator d.sectors k r.key).value)
    (b : Bool) :
    (weightedComplete (N.dimension d.sectors) (d.channels.get k).operators b).value=
      ∑ u : Coarse d.sectors (dual k),(weight d.sectors k u.1.val : ℂ) •
        (if b then
          (intendedOperator d.sectors k (key u)).value*
            (intendedOperator d.sectors k (key u)).valueᴴ
        else (intendedOperator d.sectors k (key u)).valueᴴ*
          (intendedOperator d.sectors k (key u)).value) := by
  let F : N.Key → CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)) :=
    fun key => (weight d.sectors k key.sector : ℂ) •
      (if b then (intendedOperator d.sectors k key).value*
          (intendedOperator d.sectors k key).valueᴴ
      else (intendedOperator d.sectors k key).valueᴴ*
        (intendedOperator d.sectors k key).value)
  have hm : ((d.channels.get k).operators.map fun r => (r.weight : ℂ) •
      (if b then (op _ r).value*(op _ r).valueᴴ else (op _ r).valueᴴ*(op _ r).value))=
      (((d.channels.get k).operators.map Operator.key).map F) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    rw [hops r hr,((hf.2.2.1 r hr).2.1)]
    rfl
  rw [weightedComplete_value,hm,(hf.1.map F).sum_eq,← dual_keys,
    ← indices_source_order,List.map_map]
  exact indices_sum d.sectors (dual k) (fun u => F (key u))

/-- The genuine source/native completeness bridge, uniformly in all four
maps and both Bool choices, for every positive finite tensor-sector list.
No Q/U, section, Choi, channel, rank, check, or correctness law is assumed. -/
theorem weightedComplete_from_source (d : Data) (k : Name) (hf : FamilyShape d k)
    (hops : ∀ r∈(d.channels.get k).operators,
      (op (N.dimension d.sectors) r).value=(intendedOperator d.sectors k r.key).value)
    (hpos : ∀ s∈d.sectors,0 < s.1 ∧ 0 < s.2) (b : Bool) :
    (weightedComplete (N.dimension d.sectors) (d.channels.get k).operators b).value=1 := by
  rw [weightedComplete_family d k hf hops b]
  calc
    _ = ∑ u : Coarse d.sectors (dual k),N.flatten d.sectors
        (if b then canonicalOperators d.sectors k u*(canonicalOperators d.sectors k u)ᴴ
        else (canonicalOperators d.sectors k u)ᴴ*canonicalOperators d.sectors k u) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [canonicalOperators_factor]
      rw [rational_complete_pair _ (weight_nonnegative _ _ _) _ b,map_smul]
      simp only [intendedOperator_kernel]
      cases b <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,map_mul,N.flatten_adjoint]
    _ = N.flatten d.sectors (∑ u : Coarse d.sectors (dual k),
        if b then canonicalOperators d.sectors k u*(canonicalOperators d.sectors k u)ᴴ
        else (canonicalOperators d.sectors k u)ᴴ*canonicalOperators d.sectors k u) := by
      rw [map_sum]
    _ = 1 := by
      rw [canonicalOperators_complete d.sectors hpos k b,map_one]

end
end SixBirdsQGGR.Certificate.ExpectationRecord.SourceSection

namespace SixBirdsQGGR.Certificate.ExpectationRecord.Original
open Lean
open scoped BigOperators Matrix ComplexOrder

def matrix0 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩, ⟨2,2,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix0 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix0 : matrix? rawMatrix0=some matrix0 := by decide +kernel

def matrix1 : SparseData := ⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩, ⟨5,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix1 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix1 : matrix? rawMatrix1=some matrix1 := by decide +kernel

def matrix2 : SparseData := ⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩, ⟨7,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix2 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix2 : matrix? rawMatrix2=some matrix2 := by decide +kernel

def matrix3 : SparseData := ⟨24,64,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩, ⟨2,2,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩, ⟨4,8,⟨1,0,0,0⟩⟩, ⟨5,9,⟨1,0,0,0⟩⟩, ⟨6,10,⟨1,0,0,0⟩⟩, ⟨7,11,⟨1,0,0,0⟩⟩, ⟨8,16,⟨1,0,0,0⟩⟩, ⟨9,17,⟨1,0,0,0⟩⟩, ⟨10,18,⟨1,0,0,0⟩⟩, ⟨11,19,⟨1,0,0,0⟩⟩, ⟨12,24,⟨1,0,0,0⟩⟩, ⟨13,25,⟨1,0,0,0⟩⟩, ⟨14,26,⟨1,0,0,0⟩⟩, ⟨15,27,⟨1,0,0,0⟩⟩, ⟨16,36,⟨1,0,0,0⟩⟩, ⟨17,37,⟨1,0,0,0⟩⟩, ⟨18,44,⟨1,0,0,0⟩⟩, ⟨19,45,⟨1,0,0,0⟩⟩, ⟨20,54,⟨1,0,0,0⟩⟩, ⟨21,55,⟨1,0,0,0⟩⟩, ⟨22,62,⟨1,0,0,0⟩⟩, ⟨23,63,⟨1,0,0,0⟩⟩]⟩
def rawMatrix3 : Json := Json.mkObj [("shape", .arr #[.num ⟨24,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨8,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨9,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨10,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨11,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨16,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨17,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨10,0⟩, .num ⟨18,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨11,0⟩, .num ⟨19,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨12,0⟩, .num ⟨24,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨13,0⟩, .num ⟨25,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨14,0⟩, .num ⟨26,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨15,0⟩, .num ⟨27,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨16,0⟩, .num ⟨36,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨17,0⟩, .num ⟨37,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨44,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨19,0⟩, .num ⟨45,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨20,0⟩, .num ⟨54,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨21,0⟩, .num ⟨55,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨22,0⟩, .num ⟨62,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨23,0⟩, .num ⟨63,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix3 : matrix? rawMatrix3=some matrix3 := by decide +kernel

def matrix4 : SparseData := ⟨64,24,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩, ⟨2,2,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩, ⟨8,4,⟨1,0,0,0⟩⟩, ⟨9,5,⟨1,0,0,0⟩⟩, ⟨10,6,⟨1,0,0,0⟩⟩, ⟨11,7,⟨1,0,0,0⟩⟩, ⟨16,8,⟨1,0,0,0⟩⟩, ⟨17,9,⟨1,0,0,0⟩⟩, ⟨18,10,⟨1,0,0,0⟩⟩, ⟨19,11,⟨1,0,0,0⟩⟩, ⟨24,12,⟨1,0,0,0⟩⟩, ⟨25,13,⟨1,0,0,0⟩⟩, ⟨26,14,⟨1,0,0,0⟩⟩, ⟨27,15,⟨1,0,0,0⟩⟩, ⟨36,16,⟨1,0,0,0⟩⟩, ⟨37,17,⟨1,0,0,0⟩⟩, ⟨44,18,⟨1,0,0,0⟩⟩, ⟨45,19,⟨1,0,0,0⟩⟩, ⟨54,20,⟨1,0,0,0⟩⟩, ⟨55,21,⟨1,0,0,0⟩⟩, ⟨62,22,⟨1,0,0,0⟩⟩, ⟨63,23,⟨1,0,0,0⟩⟩]⟩
def rawMatrix4 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨24,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨10,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨11,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨16,0⟩, .num ⟨8,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨17,0⟩, .num ⟨9,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨10,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨19,0⟩, .num ⟨11,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨24,0⟩, .num ⟨12,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨25,0⟩, .num ⟨13,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨26,0⟩, .num ⟨14,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨15,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨16,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨37,0⟩, .num ⟨17,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨44,0⟩, .num ⟨18,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨19,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨20,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨55,0⟩, .num ⟨21,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨62,0⟩, .num ⟨22,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨23,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix4 : matrix? rawMatrix4=some matrix4 := by decide +kernel

def matrix5 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩]⟩
def rawMatrix5 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix5 : matrix? rawMatrix5=some matrix5 := by decide +kernel

def matrix6 : SparseData := ⟨8,8,[⟨0,1,⟨1,0,0,0⟩⟩]⟩
def rawMatrix6 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix6 : matrix? rawMatrix6=some matrix6 := by decide +kernel

def matrix7 : SparseData := ⟨8,8,[⟨0,2,⟨1,0,0,0⟩⟩]⟩
def rawMatrix7 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix7 : matrix? rawMatrix7=some matrix7 := by decide +kernel

def matrix8 : SparseData := ⟨8,8,[⟨0,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix8 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix8 : matrix? rawMatrix8=some matrix8 := by decide +kernel

def matrix9 : SparseData := ⟨8,8,[⟨1,0,⟨1,0,0,0⟩⟩]⟩
def rawMatrix9 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix9 : matrix? rawMatrix9=some matrix9 := by decide +kernel

def matrix10 : SparseData := ⟨8,8,[⟨1,1,⟨1,0,0,0⟩⟩]⟩
def rawMatrix10 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix10 : matrix? rawMatrix10=some matrix10 := by decide +kernel

def matrix11 : SparseData := ⟨8,8,[⟨1,2,⟨1,0,0,0⟩⟩]⟩
def rawMatrix11 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix11 : matrix? rawMatrix11=some matrix11 := by decide +kernel

def matrix12 : SparseData := ⟨8,8,[⟨1,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix12 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix12 : matrix? rawMatrix12=some matrix12 := by decide +kernel

def matrix13 : SparseData := ⟨8,8,[⟨2,0,⟨1,0,0,0⟩⟩]⟩
def rawMatrix13 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix13 : matrix? rawMatrix13=some matrix13 := by decide +kernel

def matrix14 : SparseData := ⟨8,8,[⟨2,1,⟨1,0,0,0⟩⟩]⟩
def rawMatrix14 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix14 : matrix? rawMatrix14=some matrix14 := by decide +kernel

def matrix15 : SparseData := ⟨8,8,[⟨2,2,⟨1,0,0,0⟩⟩]⟩
def rawMatrix15 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix15 : matrix? rawMatrix15=some matrix15 := by decide +kernel

def matrix16 : SparseData := ⟨8,8,[⟨2,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix16 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix16 : matrix? rawMatrix16=some matrix16 := by decide +kernel

def matrix17 : SparseData := ⟨8,8,[⟨3,0,⟨1,0,0,0⟩⟩]⟩
def rawMatrix17 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix17 : matrix? rawMatrix17=some matrix17 := by decide +kernel

def matrix18 : SparseData := ⟨8,8,[⟨3,1,⟨1,0,0,0⟩⟩]⟩
def rawMatrix18 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨3,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix18 : matrix? rawMatrix18=some matrix18 := by decide +kernel

def matrix19 : SparseData := ⟨8,8,[⟨3,2,⟨1,0,0,0⟩⟩]⟩
def rawMatrix19 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨3,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix19 : matrix? rawMatrix19=some matrix19 := by decide +kernel

def matrix20 : SparseData := ⟨8,8,[⟨3,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix20 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix20 : matrix? rawMatrix20=some matrix20 := by decide +kernel

def matrix21 : SparseData := ⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩]⟩
def rawMatrix21 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix21 : matrix? rawMatrix21=some matrix21 := by decide +kernel

def matrix22 : SparseData := ⟨8,8,[⟨4,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix22 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix22 : matrix? rawMatrix22=some matrix22 := by decide +kernel

def matrix23 : SparseData := ⟨8,8,[⟨5,4,⟨1,0,0,0⟩⟩]⟩
def rawMatrix23 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨5,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix23 : matrix? rawMatrix23=some matrix23 := by decide +kernel

def matrix24 : SparseData := ⟨8,8,[⟨5,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix24 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix24 : matrix? rawMatrix24=some matrix24 := by decide +kernel

def matrix25 : SparseData := ⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩]⟩
def rawMatrix25 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix25 : matrix? rawMatrix25=some matrix25 := by decide +kernel

def matrix26 : SparseData := ⟨8,8,[⟨6,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix26 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix26 : matrix? rawMatrix26=some matrix26 := by decide +kernel

def matrix27 : SparseData := ⟨8,8,[⟨7,6,⟨1,0,0,0⟩⟩]⟩
def rawMatrix27 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨7,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix27 : matrix? rawMatrix27=some matrix27 := by decide +kernel

def matrix28 : SparseData := ⟨8,8,[⟨7,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix28 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix28 : matrix? rawMatrix28=some matrix28 := by decide +kernel

def matrix29 : SparseData := ⟨3,64,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨0,9,⟨1,0,0,0⟩⟩, ⟨0,18,⟨1,0,0,0⟩⟩, ⟨0,27,⟨1,0,0,0⟩⟩, ⟨1,36,⟨1,0,0,0⟩⟩, ⟨1,45,⟨1,0,0,0⟩⟩, ⟨2,54,⟨1,0,0,0⟩⟩, ⟨2,63,⟨1,0,0,0⟩⟩]⟩
def rawMatrix29 : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨9,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨18,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨27,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨36,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨45,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨54,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨63,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix29 : matrix? rawMatrix29=some matrix29 := by decide +kernel

def matrix30 : SparseData := ⟨64,3,[⟨0,0,⟨(1/4),0,0,0⟩⟩, ⟨9,0,⟨(1/4),0,0,0⟩⟩, ⟨18,0,⟨(1/4),0,0,0⟩⟩, ⟨27,0,⟨(1/4),0,0,0⟩⟩, ⟨36,1,⟨(1/2),0,0,0⟩⟩, ⟨45,1,⟨(1/2),0,0,0⟩⟩, ⟨54,2,⟨(1/2),0,0,0⟩⟩, ⟨63,2,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix30 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨0,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix30 : matrix? rawMatrix30=some matrix30 := by decide +kernel

def matrix31 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨2,2,⟨1,0,0,0⟩⟩]⟩
def rawMatrix31 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix31 : matrix? rawMatrix31=some matrix31 := by decide +kernel

def matrix32 : SparseData := ⟨8,8,[⟨0,1,⟨1,0,0,0⟩⟩, ⟨2,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix32 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix32 : matrix? rawMatrix32=some matrix32 := by decide +kernel

def matrix33 : SparseData := ⟨8,8,[⟨1,0,⟨1,0,0,0⟩⟩, ⟨3,2,⟨1,0,0,0⟩⟩]⟩
def rawMatrix33 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix33 : matrix? rawMatrix33=some matrix33 := by decide +kernel

def matrix34 : SparseData := ⟨8,8,[⟨1,1,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix34 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix34 : matrix? rawMatrix34=some matrix34 := by decide +kernel

def matrix35 : SparseData := ⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩]⟩
def rawMatrix35 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix35 : matrix? rawMatrix35=some matrix35 := by decide +kernel

def matrix36 : SparseData := ⟨8,8,[⟨4,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix36 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix36 : matrix? rawMatrix36=some matrix36 := by decide +kernel

def matrix37 : SparseData := ⟨8,8,[⟨5,4,⟨1,0,0,0⟩⟩]⟩
def rawMatrix37 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨5,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix37 : matrix? rawMatrix37=some matrix37 := by decide +kernel

def matrix38 : SparseData := ⟨8,8,[⟨5,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix38 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix38 : matrix? rawMatrix38=some matrix38 := by decide +kernel

def matrix39 : SparseData := ⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩, ⟨7,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix39 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix39 : matrix? rawMatrix39=some matrix39 := by decide +kernel

def matrix40 : SparseData := ⟨9,64,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨0,9,⟨1,0,0,0⟩⟩, ⟨1,2,⟨1,0,0,0⟩⟩, ⟨1,11,⟨1,0,0,0⟩⟩, ⟨2,16,⟨1,0,0,0⟩⟩, ⟨2,25,⟨1,0,0,0⟩⟩, ⟨3,18,⟨1,0,0,0⟩⟩, ⟨3,27,⟨1,0,0,0⟩⟩, ⟨4,36,⟨1,0,0,0⟩⟩, ⟨4,45,⟨1,0,0,0⟩⟩, ⟨5,54,⟨1,0,0,0⟩⟩, ⟨6,55,⟨1,0,0,0⟩⟩, ⟨7,62,⟨1,0,0,0⟩⟩, ⟨8,63,⟨1,0,0,0⟩⟩]⟩
def rawMatrix40 : Json := Json.mkObj [("shape", .arr #[.num ⟨9,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨9,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨11,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨16,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨25,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨18,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨27,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨36,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨45,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨54,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨55,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨62,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨63,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix40 : matrix? rawMatrix40=some matrix40 := by decide +kernel

def matrix41 : SparseData := ⟨64,9,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨2,1,⟨(1/2),0,0,0⟩⟩, ⟨9,0,⟨(1/2),0,0,0⟩⟩, ⟨11,1,⟨(1/2),0,0,0⟩⟩, ⟨16,2,⟨(1/2),0,0,0⟩⟩, ⟨18,3,⟨(1/2),0,0,0⟩⟩, ⟨25,2,⟨(1/2),0,0,0⟩⟩, ⟨27,3,⟨(1/2),0,0,0⟩⟩, ⟨36,4,⟨(1/2),0,0,0⟩⟩, ⟨45,4,⟨(1/2),0,0,0⟩⟩, ⟨54,5,⟨1,0,0,0⟩⟩, ⟨55,6,⟨1,0,0,0⟩⟩, ⟨62,7,⟨1,0,0,0⟩⟩, ⟨63,8,⟨1,0,0,0⟩⟩]⟩
def rawMatrix41 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨9,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨11,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨16,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨25,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨4,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨4,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨55,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨62,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨8,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix41 : matrix? rawMatrix41=some matrix41 := by decide +kernel

def matrix42 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩]⟩
def rawMatrix42 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix42 : matrix? rawMatrix42=some matrix42 := by decide +kernel

def matrix43 : SparseData := ⟨8,8,[⟨0,2,⟨1,0,0,0⟩⟩, ⟨1,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix43 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix43 : matrix? rawMatrix43=some matrix43 := by decide +kernel

def matrix44 : SparseData := ⟨8,8,[⟨2,0,⟨1,0,0,0⟩⟩, ⟨3,1,⟨1,0,0,0⟩⟩]⟩
def rawMatrix44 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix44 : matrix? rawMatrix44=some matrix44 := by decide +kernel

def matrix45 : SparseData := ⟨8,8,[⟨2,2,⟨1,0,0,0⟩⟩, ⟨3,3,⟨1,0,0,0⟩⟩]⟩
def rawMatrix45 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix45 : matrix? rawMatrix45=some matrix45 := by decide +kernel

def matrix46 : SparseData := ⟨8,8,[⟨4,4,⟨1,0,0,0⟩⟩, ⟨5,5,⟨1,0,0,0⟩⟩]⟩
def rawMatrix46 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix46 : matrix? rawMatrix46=some matrix46 := by decide +kernel

def matrix47 : SparseData := ⟨8,8,[⟨6,6,⟨1,0,0,0⟩⟩]⟩
def rawMatrix47 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix47 : matrix? rawMatrix47=some matrix47 := by decide +kernel

def matrix48 : SparseData := ⟨8,8,[⟨6,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix48 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨6,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix48 : matrix? rawMatrix48=some matrix48 := by decide +kernel

def matrix49 : SparseData := ⟨8,8,[⟨7,6,⟨1,0,0,0⟩⟩]⟩
def rawMatrix49 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨7,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix49 : matrix? rawMatrix49=some matrix49 := by decide +kernel

def matrix50 : SparseData := ⟨8,8,[⟨7,7,⟨1,0,0,0⟩⟩]⟩
def rawMatrix50 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix50 : matrix? rawMatrix50=some matrix50 := by decide +kernel

def matrix51 : SparseData := ⟨9,64,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨0,18,⟨1,0,0,0⟩⟩, ⟨1,1,⟨1,0,0,0⟩⟩, ⟨1,19,⟨1,0,0,0⟩⟩, ⟨2,8,⟨1,0,0,0⟩⟩, ⟨2,26,⟨1,0,0,0⟩⟩, ⟨3,9,⟨1,0,0,0⟩⟩, ⟨3,27,⟨1,0,0,0⟩⟩, ⟨4,36,⟨1,0,0,0⟩⟩, ⟨5,37,⟨1,0,0,0⟩⟩, ⟨6,44,⟨1,0,0,0⟩⟩, ⟨7,45,⟨1,0,0,0⟩⟩, ⟨8,54,⟨1,0,0,0⟩⟩, ⟨8,63,⟨1,0,0,0⟩⟩]⟩
def rawMatrix51 : Json := Json.mkObj [("shape", .arr #[.num ⟨9,0⟩, .num ⟨64,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨18,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨19,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨8,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨26,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨9,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨27,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨36,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨37,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨44,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨45,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨54,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨63,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix51 : matrix? rawMatrix51=some matrix51 := by decide +kernel

def matrix52 : SparseData := ⟨64,9,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨1,1,⟨(1/2),0,0,0⟩⟩, ⟨8,2,⟨(1/2),0,0,0⟩⟩, ⟨9,3,⟨(1/2),0,0,0⟩⟩, ⟨18,0,⟨(1/2),0,0,0⟩⟩, ⟨19,1,⟨(1/2),0,0,0⟩⟩, ⟨26,2,⟨(1/2),0,0,0⟩⟩, ⟨27,3,⟨(1/2),0,0,0⟩⟩, ⟨36,4,⟨1,0,0,0⟩⟩, ⟨37,5,⟨1,0,0,0⟩⟩, ⟨44,6,⟨1,0,0,0⟩⟩, ⟨45,7,⟨1,0,0,0⟩⟩, ⟨54,8,⟨(1/2),0,0,0⟩⟩, ⟨63,8,⟨(1/2),0,0,0⟩⟩]⟩
def rawMatrix52 : Json := Json.mkObj [("shape", .arr #[.num ⟨64,0⟩, .num ⟨9,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨19,0⟩, .num ⟨1,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨26,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨27,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨36,0⟩, .num ⟨4,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨37,0⟩, .num ⟨5,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨44,0⟩, .num ⟨6,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨45,0⟩, .num ⟨7,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨54,0⟩, .num ⟨8,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨63,0⟩, .num ⟨8,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix52 : matrix? rawMatrix52=some matrix52 := by decide +kernel

def matrix53 : SparseData := ⟨8,8,[⟨0,0,⟨(2/209),0,0,0⟩⟩, ⟨0,1,⟨(2/209),0,(-2/209),0⟩⟩, ⟨0,2,⟨(2/209),0,(-4/209),0⟩⟩, ⟨0,3,⟨(5/209),0,(-3/209),0⟩⟩, ⟨0,4,⟨(5/209),0,(-5/209),0⟩⟩, ⟨0,5,⟨(5/209),0,(-7/209),0⟩⟩, ⟨0,6,⟨(8/209),0,(-6/209),0⟩⟩, ⟨0,7,⟨(8/209),0,(-8/209),0⟩⟩, ⟨1,0,⟨(2/209),0,(2/209),0⟩⟩, ⟨1,1,⟨(4/209),0,0,0⟩⟩, ⟨1,2,⟨(6/209),0,(-2/209),0⟩⟩, ⟨1,3,⟨(8/209),0,(2/209),0⟩⟩, ⟨1,4,⟨(10/209),0,0,0⟩⟩, ⟨1,5,⟨(12/209),0,(-2/209),0⟩⟩, ⟨1,6,⟨(14/209),0,(2/209),0⟩⟩, ⟨1,7,⟨(16/209),0,0,0⟩⟩, ⟨2,0,⟨(2/209),0,(4/209),0⟩⟩, ⟨2,1,⟨(6/209),0,(2/209),0⟩⟩, ⟨2,2,⟨(10/209),0,0,0⟩⟩, ⟨2,3,⟨(1/19),0,(7/209),0⟩⟩, ⟨2,4,⟨(15/209),0,(5/209),0⟩⟩, ⟨2,5,⟨(1/11),0,(3/209),0⟩⟩, ⟨2,6,⟨(20/209),0,(10/209),0⟩⟩, ⟨2,7,⟨(24/209),0,(8/209),0⟩⟩, ⟨3,0,⟨(5/209),0,(3/209),0⟩⟩, ⟨3,1,⟨(8/209),0,(-2/209),0⟩⟩, ⟨3,2,⟨(1/19),0,(-7/209),0⟩⟩, ⟨3,3,⟨(17/209),0,0,0⟩⟩, ⟨3,4,⟨(20/209),0,(-5/209),0⟩⟩, ⟨3,5,⟨(23/209),0,(-10/209),0⟩⟩, ⟨3,6,⟨(29/209),0,(-3/209),0⟩⟩, ⟨3,7,⟨(32/209),0,(-8/209),0⟩⟩, ⟨4,0,⟨(5/209),0,(5/209),0⟩⟩, ⟨4,1,⟨(10/209),0,0,0⟩⟩, ⟨4,2,⟨(15/209),0,(-5/209),0⟩⟩, ⟨4,3,⟨(20/209),0,(5/209),0⟩⟩, ⟨4,4,⟨(25/209),0,0,0⟩⟩, ⟨4,5,⟨(30/209),0,(-5/209),0⟩⟩, ⟨4,6,⟨(35/209),0,(5/209),0⟩⟩, ⟨4,7,⟨(40/209),0,0,0⟩⟩, ⟨5,0,⟨(5/209),0,(7/209),0⟩⟩, ⟨5,1,⟨(12/209),0,(2/209),0⟩⟩, ⟨5,2,⟨(1/11),0,(-3/209),0⟩⟩, ⟨5,3,⟨(23/209),0,(10/209),0⟩⟩, ⟨5,4,⟨(30/209),0,(5/209),0⟩⟩, ⟨5,5,⟨(37/209),0,0,0⟩⟩, ⟨5,6,⟨(41/209),0,(13/209),0⟩⟩, ⟨5,7,⟨(48/209),0,(8/209),0⟩⟩, ⟨6,0,⟨(8/209),0,(6/209),0⟩⟩, ⟨6,1,⟨(14/209),0,(-2/209),0⟩⟩, ⟨6,2,⟨(20/209),0,(-10/209),0⟩⟩, ⟨6,3,⟨(29/209),0,(3/209),0⟩⟩, ⟨6,4,⟨(35/209),0,(-5/209),0⟩⟩, ⟨6,5,⟨(41/209),0,(-13/209),0⟩⟩, ⟨6,6,⟨(50/209),0,0,0⟩⟩, ⟨6,7,⟨(56/209),0,(-8/209),0⟩⟩, ⟨7,0,⟨(8/209),0,(8/209),0⟩⟩, ⟨7,1,⟨(16/209),0,0,0⟩⟩, ⟨7,2,⟨(24/209),0,(-8/209),0⟩⟩, ⟨7,3,⟨(32/209),0,(8/209),0⟩⟩, ⟨7,4,⟨(40/209),0,0,0⟩⟩, ⟨7,5,⟨(48/209),0,(-8/209),0⟩⟩, ⟨7,6,⟨(56/209),0,(8/209),0⟩⟩, ⟨7,7,⟨(64/209),0,0,0⟩⟩]⟩
def rawMatrix53 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨1,0⟩, .arr #[.str "2/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "2/209", .str "0", .str "-4/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "5/209", .str "0", .str "-3/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨4,0⟩, .arr #[.str "5/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨5,0⟩, .arr #[.str "5/209", .str "0", .str "-7/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨6,0⟩, .arr #[.str "8/209", .str "0", .str "-6/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨7,0⟩, .arr #[.str "8/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "4/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩, .arr #[.str "6/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨3,0⟩, .arr #[.str "8/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨4,0⟩, .arr #[.str "10/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨5,0⟩, .arr #[.str "12/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨6,0⟩, .arr #[.str "14/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨7,0⟩, .arr #[.str "16/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "4/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩, .arr #[.str "6/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "10/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨3,0⟩, .arr #[.str "1/19", .str "0", .str "7/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨4,0⟩, .arr #[.str "15/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨5,0⟩, .arr #[.str "1/11", .str "0", .str "3/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨6,0⟩, .arr #[.str "20/209", .str "0", .str "10/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨7,0⟩, .arr #[.str "24/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "5/209", .str "0", .str "3/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨1,0⟩, .arr #[.str "8/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨2,0⟩, .arr #[.str "1/19", .str "0", .str "-7/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "17/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨4,0⟩, .arr #[.str "20/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨5,0⟩, .arr #[.str "23/209", .str "0", .str "-10/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨6,0⟩, .arr #[.str "29/209", .str "0", .str "-3/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨7,0⟩, .arr #[.str "32/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨0,0⟩, .arr #[.str "5/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨1,0⟩, .arr #[.str "10/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨2,0⟩, .arr #[.str "15/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨3,0⟩, .arr #[.str "20/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "25/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨5,0⟩, .arr #[.str "30/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨6,0⟩, .arr #[.str "35/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨7,0⟩, .arr #[.str "40/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨0,0⟩, .arr #[.str "5/209", .str "0", .str "7/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨1,0⟩, .arr #[.str "12/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨2,0⟩, .arr #[.str "1/11", .str "0", .str "-3/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨3,0⟩, .arr #[.str "23/209", .str "0", .str "10/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨4,0⟩, .arr #[.str "30/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "37/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨6,0⟩, .arr #[.str "41/209", .str "0", .str "13/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨7,0⟩, .arr #[.str "48/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨0,0⟩, .arr #[.str "8/209", .str "0", .str "6/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨1,0⟩, .arr #[.str "14/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨2,0⟩, .arr #[.str "20/209", .str "0", .str "-10/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨3,0⟩, .arr #[.str "29/209", .str "0", .str "3/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨4,0⟩, .arr #[.str "35/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨5,0⟩, .arr #[.str "41/209", .str "0", .str "-13/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "50/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨7,0⟩, .arr #[.str "56/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨0,0⟩, .arr #[.str "8/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨1,0⟩, .arr #[.str "16/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨2,0⟩, .arr #[.str "24/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨3,0⟩, .arr #[.str "32/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨4,0⟩, .arr #[.str "40/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨5,0⟩, .arr #[.str "48/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨6,0⟩, .arr #[.str "56/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "64/209", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix53 : matrix? rawMatrix53=some matrix53 := by decide +kernel

def matrix54 : SparseData := ⟨24,1,[⟨0,0,⟨(2/209),0,0,0⟩⟩, ⟨1,0,⟨(2/209),0,(-2/209),0⟩⟩, ⟨2,0,⟨(2/209),0,(-4/209),0⟩⟩, ⟨3,0,⟨(5/209),0,(-3/209),0⟩⟩, ⟨4,0,⟨(2/209),0,(2/209),0⟩⟩, ⟨5,0,⟨(4/209),0,0,0⟩⟩, ⟨6,0,⟨(6/209),0,(-2/209),0⟩⟩, ⟨7,0,⟨(8/209),0,(2/209),0⟩⟩, ⟨8,0,⟨(2/209),0,(4/209),0⟩⟩, ⟨9,0,⟨(6/209),0,(2/209),0⟩⟩, ⟨10,0,⟨(10/209),0,0,0⟩⟩, ⟨11,0,⟨(1/19),0,(7/209),0⟩⟩, ⟨12,0,⟨(5/209),0,(3/209),0⟩⟩, ⟨13,0,⟨(8/209),0,(-2/209),0⟩⟩, ⟨14,0,⟨(1/19),0,(-7/209),0⟩⟩, ⟨15,0,⟨(17/209),0,0,0⟩⟩, ⟨16,0,⟨(25/209),0,0,0⟩⟩, ⟨17,0,⟨(30/209),0,(-5/209),0⟩⟩, ⟨18,0,⟨(30/209),0,(5/209),0⟩⟩, ⟨19,0,⟨(37/209),0,0,0⟩⟩, ⟨20,0,⟨(50/209),0,0,0⟩⟩, ⟨21,0,⟨(56/209),0,(-8/209),0⟩⟩, ⟨22,0,⟨(56/209),0,(8/209),0⟩⟩, ⟨23,0,⟨(64/209),0,0,0⟩⟩]⟩
def rawMatrix54 : Json := Json.mkObj [("shape", .arr #[.num ⟨24,0⟩, .num ⟨1,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "-4/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "5/209", .str "0", .str "-3/209", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨0,0⟩, .arr #[.str "4/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨0,0⟩, .arr #[.str "6/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨0,0⟩, .arr #[.str "8/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "4/209", .str "0"]], .arr #[.num ⟨9,0⟩, .num ⟨0,0⟩, .arr #[.str "6/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨10,0⟩, .num ⟨0,0⟩, .arr #[.str "10/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨11,0⟩, .num ⟨0,0⟩, .arr #[.str "1/19", .str "0", .str "7/209", .str "0"]], .arr #[.num ⟨12,0⟩, .num ⟨0,0⟩, .arr #[.str "5/209", .str "0", .str "3/209", .str "0"]], .arr #[.num ⟨13,0⟩, .num ⟨0,0⟩, .arr #[.str "8/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨14,0⟩, .num ⟨0,0⟩, .arr #[.str "1/19", .str "0", .str "-7/209", .str "0"]], .arr #[.num ⟨15,0⟩, .num ⟨0,0⟩, .arr #[.str "17/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨16,0⟩, .num ⟨0,0⟩, .arr #[.str "25/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨17,0⟩, .num ⟨0,0⟩, .arr #[.str "30/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨18,0⟩, .num ⟨0,0⟩, .arr #[.str "30/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨19,0⟩, .num ⟨0,0⟩, .arr #[.str "37/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨20,0⟩, .num ⟨0,0⟩, .arr #[.str "50/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨21,0⟩, .num ⟨0,0⟩, .arr #[.str "56/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨22,0⟩, .num ⟨0,0⟩, .arr #[.str "56/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨23,0⟩, .num ⟨0,0⟩, .arr #[.str "64/209", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix54 : matrix? rawMatrix54=some matrix54 := by decide +kernel

def matrix55 : SparseData := ⟨8,8,[⟨0,0,⟨(2/209),0,0,0⟩⟩, ⟨0,1,⟨(2/209),0,(-2/209),0⟩⟩, ⟨0,2,⟨(2/209),0,(-4/209),0⟩⟩, ⟨0,3,⟨(5/209),0,(-3/209),0⟩⟩, ⟨1,0,⟨(2/209),0,(2/209),0⟩⟩, ⟨1,1,⟨(4/209),0,0,0⟩⟩, ⟨1,2,⟨(6/209),0,(-2/209),0⟩⟩, ⟨1,3,⟨(8/209),0,(2/209),0⟩⟩, ⟨2,0,⟨(2/209),0,(4/209),0⟩⟩, ⟨2,1,⟨(6/209),0,(2/209),0⟩⟩, ⟨2,2,⟨(10/209),0,0,0⟩⟩, ⟨2,3,⟨(1/19),0,(7/209),0⟩⟩, ⟨3,0,⟨(5/209),0,(3/209),0⟩⟩, ⟨3,1,⟨(8/209),0,(-2/209),0⟩⟩, ⟨3,2,⟨(1/19),0,(-7/209),0⟩⟩, ⟨3,3,⟨(17/209),0,0,0⟩⟩, ⟨4,4,⟨(25/209),0,0,0⟩⟩, ⟨4,5,⟨(30/209),0,(-5/209),0⟩⟩, ⟨5,4,⟨(30/209),0,(5/209),0⟩⟩, ⟨5,5,⟨(37/209),0,0,0⟩⟩, ⟨6,6,⟨(50/209),0,0,0⟩⟩, ⟨6,7,⟨(56/209),0,(-8/209),0⟩⟩, ⟨7,6,⟨(56/209),0,(8/209),0⟩⟩, ⟨7,7,⟨(64/209),0,0,0⟩⟩]⟩
def rawMatrix55 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨1,0⟩, .arr #[.str "2/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "2/209", .str "0", .str "-4/209", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "5/209", .str "0", .str "-3/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "4/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩, .arr #[.str "6/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨3,0⟩, .arr #[.str "8/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "2/209", .str "0", .str "4/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩, .arr #[.str "6/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "10/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨3,0⟩, .arr #[.str "1/19", .str "0", .str "7/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "5/209", .str "0", .str "3/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨1,0⟩, .arr #[.str "8/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨2,0⟩, .arr #[.str "1/19", .str "0", .str "-7/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "17/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "25/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨5,0⟩, .arr #[.str "30/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨4,0⟩, .arr #[.str "30/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "37/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "50/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨7,0⟩, .arr #[.str "56/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨6,0⟩, .arr #[.str "56/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "64/209", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix55 : matrix? rawMatrix55=some matrix55 := by decide +kernel

def matrix56 : SparseData := ⟨3,1,[⟨0,0,⟨(3/19),0,0,0⟩⟩, ⟨1,0,⟨(62/209),0,0,0⟩⟩, ⟨2,0,⟨(6/11),0,0,0⟩⟩]⟩
def rawMatrix56 : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨1,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "3/19", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "62/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "6/11", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix56 : matrix? rawMatrix56=some matrix56 := by decide +kernel

def matrix57 : SparseData := ⟨8,8,[⟨0,0,⟨(3/76),0,0,0⟩⟩, ⟨1,1,⟨(3/76),0,0,0⟩⟩, ⟨2,2,⟨(3/76),0,0,0⟩⟩, ⟨3,3,⟨(3/76),0,0,0⟩⟩, ⟨4,4,⟨(31/209),0,0,0⟩⟩, ⟨5,5,⟨(31/209),0,0,0⟩⟩, ⟨6,6,⟨(3/11),0,0,0⟩⟩, ⟨7,7,⟨(3/11),0,0,0⟩⟩]⟩
def rawMatrix57 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "3/76", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "3/76", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "3/76", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "3/76", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "31/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "31/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "3/11", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "3/11", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix57 : matrix? rawMatrix57=some matrix57 := by decide +kernel

def matrix58 : SparseData := ⟨9,1,[⟨0,0,⟨(6/209),0,0,0⟩⟩, ⟨1,0,⟨(10/209),0,(-2/209),0⟩⟩, ⟨2,0,⟨(10/209),0,(2/209),0⟩⟩, ⟨3,0,⟨(27/209),0,0,0⟩⟩, ⟨4,0,⟨(62/209),0,0,0⟩⟩, ⟨5,0,⟨(50/209),0,0,0⟩⟩, ⟨6,0,⟨(56/209),0,(-8/209),0⟩⟩, ⟨7,0,⟨(56/209),0,(8/209),0⟩⟩, ⟨8,0,⟨(64/209),0,0,0⟩⟩]⟩
def rawMatrix58 : Json := Json.mkObj [("shape", .arr #[.num ⟨9,0⟩, .num ⟨1,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "6/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "10/209", .str "0", .str "-2/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "10/209", .str "0", .str "2/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "27/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨0,0⟩, .arr #[.str "62/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨0,0⟩, .arr #[.str "50/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨0,0⟩, .arr #[.str "56/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨0,0⟩, .arr #[.str "56/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨0,0⟩, .arr #[.str "64/209", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix58 : matrix? rawMatrix58=some matrix58 := by decide +kernel

def matrix59 : SparseData := ⟨8,8,[⟨0,0,⟨(3/209),0,0,0⟩⟩, ⟨0,2,⟨(5/209),0,(-1/209),0⟩⟩, ⟨1,1,⟨(3/209),0,0,0⟩⟩, ⟨1,3,⟨(5/209),0,(-1/209),0⟩⟩, ⟨2,0,⟨(5/209),0,(1/209),0⟩⟩, ⟨2,2,⟨(27/418),0,0,0⟩⟩, ⟨3,1,⟨(5/209),0,(1/209),0⟩⟩, ⟨3,3,⟨(27/418),0,0,0⟩⟩, ⟨4,4,⟨(31/209),0,0,0⟩⟩, ⟨5,5,⟨(31/209),0,0,0⟩⟩, ⟨6,6,⟨(50/209),0,0,0⟩⟩, ⟨6,7,⟨(56/209),0,(-8/209),0⟩⟩, ⟨7,6,⟨(56/209),0,(8/209),0⟩⟩, ⟨7,7,⟨(64/209),0,0,0⟩⟩]⟩
def rawMatrix59 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "3/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "5/209", .str "0", .str "-1/209", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "3/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨3,0⟩, .arr #[.str "5/209", .str "0", .str "-1/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "5/209", .str "0", .str "1/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "27/418", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨1,0⟩, .arr #[.str "5/209", .str "0", .str "1/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "27/418", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "31/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "31/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "50/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨7,0⟩, .arr #[.str "56/209", .str "0", .str "-8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨6,0⟩, .arr #[.str "56/209", .str "0", .str "8/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "64/209", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix59 : matrix? rawMatrix59=some matrix59 := by decide +kernel

def matrix60 : SparseData := ⟨9,1,[⟨0,0,⟨(12/209),0,0,0⟩⟩, ⟨1,0,⟨(13/209),0,(5/209),0⟩⟩, ⟨2,0,⟨(13/209),0,(-5/209),0⟩⟩, ⟨3,0,⟨(21/209),0,0,0⟩⟩, ⟨4,0,⟨(25/209),0,0,0⟩⟩, ⟨5,0,⟨(30/209),0,(-5/209),0⟩⟩, ⟨6,0,⟨(30/209),0,(5/209),0⟩⟩, ⟨7,0,⟨(37/209),0,0,0⟩⟩, ⟨8,0,⟨(6/11),0,0,0⟩⟩]⟩
def rawMatrix60 : Json := Json.mkObj [("shape", .arr #[.num ⟨9,0⟩, .num ⟨1,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "12/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "13/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "13/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "21/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨0,0⟩, .arr #[.str "25/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨0,0⟩, .arr #[.str "30/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨0,0⟩, .arr #[.str "30/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨0,0⟩, .arr #[.str "37/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨8,0⟩, .num ⟨0,0⟩, .arr #[.str "6/11", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix60 : matrix? rawMatrix60=some matrix60 := by decide +kernel

def matrix61 : SparseData := ⟨8,8,[⟨0,0,⟨(6/209),0,0,0⟩⟩, ⟨0,1,⟨(13/418),0,(5/418),0⟩⟩, ⟨1,0,⟨(13/418),0,(-5/418),0⟩⟩, ⟨1,1,⟨(21/418),0,0,0⟩⟩, ⟨2,2,⟨(6/209),0,0,0⟩⟩, ⟨2,3,⟨(13/418),0,(5/418),0⟩⟩, ⟨3,2,⟨(13/418),0,(-5/418),0⟩⟩, ⟨3,3,⟨(21/418),0,0,0⟩⟩, ⟨4,4,⟨(25/209),0,0,0⟩⟩, ⟨4,5,⟨(30/209),0,(-5/209),0⟩⟩, ⟨5,4,⟨(30/209),0,(5/209),0⟩⟩, ⟨5,5,⟨(37/209),0,0,0⟩⟩, ⟨6,6,⟨(3/11),0,0,0⟩⟩, ⟨7,7,⟨(3/11),0,0,0⟩⟩]⟩
def rawMatrix61 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "6/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨1,0⟩, .arr #[.str "13/418", .str "0", .str "5/418", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "13/418", .str "0", .str "-5/418", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "21/418", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "6/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨3,0⟩, .arr #[.str "13/418", .str "0", .str "5/418", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨2,0⟩, .arr #[.str "13/418", .str "0", .str "-5/418", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "21/418", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "25/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨5,0⟩, .arr #[.str "30/209", .str "0", .str "-5/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨4,0⟩, .arr #[.str "30/209", .str "0", .str "5/209", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "37/209", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "3/11", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "3/11", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix61 : matrix? rawMatrix61=some matrix61 := by decide +kernel

def matrix62 : SparseData := ⟨8,8,[⟨0,0,⟨1,0,0,0⟩⟩]⟩
def rawMatrix62 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_matrix62 : matrix? rawMatrix62=some matrix62 := by decide +kernel

def pinchingOperator0 : Operator := ⟨⟨0,0,0⟩,1,matrix0⟩
def pinchingOperator1 : Operator := ⟨⟨1,0,0⟩,1,matrix1⟩
def pinchingOperator2 : Operator := ⟨⟨2,0,0⟩,1,matrix2⟩
def pinchingChannel : Channel := ⟨[pinchingOperator0,pinchingOperator1,pinchingOperator2],matrix3,matrix4⟩
def pinchingReached : Reached := ⟨matrix54,matrix55⟩
def centerOperator0 : Operator := ⟨⟨0,0,0⟩,(1/4),matrix5⟩
def centerOperator1 : Operator := ⟨⟨0,0,1⟩,(1/4),matrix6⟩
def centerOperator2 : Operator := ⟨⟨0,0,2⟩,(1/4),matrix7⟩
def centerOperator3 : Operator := ⟨⟨0,0,3⟩,(1/4),matrix8⟩
def centerOperator4 : Operator := ⟨⟨0,1,0⟩,(1/4),matrix9⟩
def centerOperator5 : Operator := ⟨⟨0,1,1⟩,(1/4),matrix10⟩
def centerOperator6 : Operator := ⟨⟨0,1,2⟩,(1/4),matrix11⟩
def centerOperator7 : Operator := ⟨⟨0,1,3⟩,(1/4),matrix12⟩
def centerOperator8 : Operator := ⟨⟨0,2,0⟩,(1/4),matrix13⟩
def centerOperator9 : Operator := ⟨⟨0,2,1⟩,(1/4),matrix14⟩
def centerOperator10 : Operator := ⟨⟨0,2,2⟩,(1/4),matrix15⟩
def centerOperator11 : Operator := ⟨⟨0,2,3⟩,(1/4),matrix16⟩
def centerOperator12 : Operator := ⟨⟨0,3,0⟩,(1/4),matrix17⟩
def centerOperator13 : Operator := ⟨⟨0,3,1⟩,(1/4),matrix18⟩
def centerOperator14 : Operator := ⟨⟨0,3,2⟩,(1/4),matrix19⟩
def centerOperator15 : Operator := ⟨⟨0,3,3⟩,(1/4),matrix20⟩
def centerOperator16 : Operator := ⟨⟨1,0,0⟩,(1/2),matrix21⟩
def centerOperator17 : Operator := ⟨⟨1,0,1⟩,(1/2),matrix22⟩
def centerOperator18 : Operator := ⟨⟨1,1,0⟩,(1/2),matrix23⟩
def centerOperator19 : Operator := ⟨⟨1,1,1⟩,(1/2),matrix24⟩
def centerOperator20 : Operator := ⟨⟨2,0,0⟩,(1/2),matrix25⟩
def centerOperator21 : Operator := ⟨⟨2,0,1⟩,(1/2),matrix26⟩
def centerOperator22 : Operator := ⟨⟨2,1,0⟩,(1/2),matrix27⟩
def centerOperator23 : Operator := ⟨⟨2,1,1⟩,(1/2),matrix28⟩
def centerChannel : Channel := ⟨[centerOperator0,centerOperator1,centerOperator2,centerOperator3,centerOperator4,centerOperator5,centerOperator6,centerOperator7,centerOperator8,centerOperator9,centerOperator10,centerOperator11,centerOperator12,centerOperator13,centerOperator14,centerOperator15,centerOperator16,centerOperator17,centerOperator18,centerOperator19,centerOperator20,centerOperator21,centerOperator22,centerOperator23],matrix29,matrix30⟩
def centerReached : Reached := ⟨matrix56,matrix57⟩
def leftOperator0 : Operator := ⟨⟨0,0,0⟩,(1/2),matrix31⟩
def leftOperator1 : Operator := ⟨⟨0,0,1⟩,(1/2),matrix32⟩
def leftOperator2 : Operator := ⟨⟨0,1,0⟩,(1/2),matrix33⟩
def leftOperator3 : Operator := ⟨⟨0,1,1⟩,(1/2),matrix34⟩
def leftOperator4 : Operator := ⟨⟨1,0,0⟩,(1/2),matrix35⟩
def leftOperator5 : Operator := ⟨⟨1,0,1⟩,(1/2),matrix36⟩
def leftOperator6 : Operator := ⟨⟨1,1,0⟩,(1/2),matrix37⟩
def leftOperator7 : Operator := ⟨⟨1,1,1⟩,(1/2),matrix38⟩
def leftOperator8 : Operator := ⟨⟨2,0,0⟩,1,matrix39⟩
def leftChannel : Channel := ⟨[leftOperator0,leftOperator1,leftOperator2,leftOperator3,leftOperator4,leftOperator5,leftOperator6,leftOperator7,leftOperator8],matrix40,matrix41⟩
def leftReached : Reached := ⟨matrix58,matrix59⟩
def rightOperator0 : Operator := ⟨⟨0,0,0⟩,(1/2),matrix42⟩
def rightOperator1 : Operator := ⟨⟨0,0,1⟩,(1/2),matrix43⟩
def rightOperator2 : Operator := ⟨⟨0,1,0⟩,(1/2),matrix44⟩
def rightOperator3 : Operator := ⟨⟨0,1,1⟩,(1/2),matrix45⟩
def rightOperator4 : Operator := ⟨⟨1,0,0⟩,1,matrix46⟩
def rightOperator5 : Operator := ⟨⟨2,0,0⟩,(1/2),matrix47⟩
def rightOperator6 : Operator := ⟨⟨2,0,1⟩,(1/2),matrix48⟩
def rightOperator7 : Operator := ⟨⟨2,1,0⟩,(1/2),matrix49⟩
def rightOperator8 : Operator := ⟨⟨2,1,1⟩,(1/2),matrix50⟩
def rightChannel : Channel := ⟨[rightOperator0,rightOperator1,rightOperator2,rightOperator3,rightOperator4,rightOperator5,rightOperator6,rightOperator7,rightOperator8],matrix51,matrix52⟩
def rightReached : Reached := ⟨matrix60,matrix61⟩

def certificate : Data := ⟨1,[(2,2),(1,2),(2,1)],8,matrix53,⟨pinchingChannel,centerChannel,leftChannel,rightChannel⟩,⟨pinchingReached,centerReached,leftReached,rightReached⟩,some matrix62⟩
def raw : Json := Json.mkObj [("schema_version", .num ⟨1,0⟩), ("sector_dimensions", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨2,0⟩], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩]]), ("carrier", .num ⟨8,0⟩), ("channels", Json.mkObj [("pinching", Json.mkObj [("operators", .arr #[Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1"), ("matrix", rawMatrix0)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1"), ("matrix", rawMatrix1)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1"), ("matrix", rawMatrix2)]]), ("observation", rawMatrix3), ("lift", rawMatrix4)]), ("center", Json.mkObj [("operators", .arr #[Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix5)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix6)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨2,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix7)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨3,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix8)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix9)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix10)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨2,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix11)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨3,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix12)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨2,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix13)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨2,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix14)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨2,0⟩), ("column", .num ⟨2,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix15)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨2,0⟩), ("column", .num ⟨3,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix16)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨3,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix17)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨3,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix18)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨3,0⟩), ("column", .num ⟨2,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix19)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨3,0⟩), ("column", .num ⟨3,0⟩), ("weight", .str "1/4"), ("matrix", rawMatrix20)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix21)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix22)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix23)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix24)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix25)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix26)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix27)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix28)]]), ("observation", rawMatrix29), ("lift", rawMatrix30)]), ("left", Json.mkObj [("operators", .arr #[Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix31)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix32)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix33)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix34)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix35)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix36)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix37)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix38)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1"), ("matrix", rawMatrix39)]]), ("observation", rawMatrix40), ("lift", rawMatrix41)]), ("right", Json.mkObj [("operators", .arr #[Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix42)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix43)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix44)], Json.mkObj [("sector", .num ⟨0,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix45)], Json.mkObj [("sector", .num ⟨1,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1"), ("matrix", rawMatrix46)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix47)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨0,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix48)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨0,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix49)], Json.mkObj [("sector", .num ⟨2,0⟩), ("row", .num ⟨1,0⟩), ("column", .num ⟨1,0⟩), ("weight", .str "1/2"), ("matrix", rawMatrix50)]]), ("observation", rawMatrix51), ("lift", rawMatrix52)])]), ("density", rawMatrix53), ("reached", Json.mkObj [("pinching", Json.mkObj [("readout", rawMatrix54), ("lift", rawMatrix55)]), ("center", Json.mkObj [("readout", rawMatrix56), ("lift", rawMatrix57)]), ("left", Json.mkObj [("readout", rawMatrix58), ("lift", rawMatrix59)]), ("right", Json.mkObj [("readout", rawMatrix60), ("lift", rawMatrix61)])]), ("pinching_center_density_witness", rawMatrix62)]

theorem original_dimension_nonzero : N.dimension certificate.sectors≠0 := by decide +kernel
instance : NeZero (N.dimension certificate.sectors) := ⟨original_dimension_nonzero⟩

theorem decoded : decode? raw=some certificate := by decide +kernel
theorem header_checked : Header certificate := by decide +kernel

theorem pinching_shape : FamilyShape certificate .pinching := by decide +kernel

theorem center_shape : FamilyShape certificate .center := by decide +kernel

theorem left_shape : FamilyShape certificate .left := by decide +kernel

theorem right_shape : FamilyShape certificate .right := by decide +kernel

theorem input_checked : Equation.check (equation (rho certificate) (intendedDensity 8))=true := by decide +kernel

/- SOURCE ONLY. Inside Original, retain original header_checked, the four shape
theorems, and input_checked. Replace original lines 1587..1605 with the proofs
below, keeping those six retained declarations ahead of these helpers.
The old accepted/correct/actual_* declarations then follow verbatim.

Finite checking is split by output ROW. No row contains a full*full product,
outputGram, traceMatrix output, or maximally-mixed dense action.
-/

theorem original_operator_value (k : Name) (r : Operator)
    (hr : r∈(certificate.channels.get k).operators) :
    (op (N.dimension certificate.sectors) r).value=(intendedOperator certificate.sectors k r.key).value := by
  cases k
  · simp only [certificate,Four.get,pinchingChannel,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals
      apply exact_value_of_entries
      intro i
      fin_cases i <;> decide +kernel
  · simp only [certificate,Four.get,centerChannel,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      apply exact_value_of_entries
      intro i
      fin_cases i <;> decide +kernel
  · simp only [certificate,Four.get,leftChannel,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      apply exact_value_of_entries
      intro i
      fin_cases i <;> decide +kernel
  · simp only [certificate,Four.get,rightChannel,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      apply exact_value_of_entries
      intro i
      fin_cases i <;> decide +kernel

theorem original_operators (k : Name) : (operatorTasks certificate k).all Equation.check=true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact (equation_iff _).mpr (original_operator_value k r hr)

theorem pinching_operators : (operatorTasks certificate .pinching).all Equation.check=true := original_operators .pinching
theorem center_operators : (operatorTasks certificate .center).all Equation.check=true := original_operators .center
theorem left_operators : (operatorTasks certificate .left).all Equation.check=true := original_operators .left
theorem right_operators : (operatorTasks certificate .right).all Equation.check=true := original_operators .right

private theorem p9_lift_pinching :
    ∀ (i : Fin 64) (j : Fin 24),(U certificate .pinching) i j=(intendedLift certificate.sectors .pinching) i j := by decide +kernel

private theorem p9_reached_pinching :
    ∀ (i : Fin 64) (j : Fin 1),(vec (reachedLift certificate .pinching)) i j=(ExactMatrix.mul (U certificate .pinching) (readout certificate .pinching)) i j := by decide +kernel

private theorem p9_lift_center :
    ∀ (i : Fin 64) (j : Fin 3),(U certificate .center) i j=(intendedLift certificate.sectors .center) i j := by decide +kernel

private theorem p9_reached_center :
    ∀ (i : Fin 64) (j : Fin 1),(vec (reachedLift certificate .center)) i j=(ExactMatrix.mul (U certificate .center) (readout certificate .center)) i j := by decide +kernel

private theorem p9_lift_left :
    ∀ (i : Fin 64) (j : Fin 9),(U certificate .left) i j=(intendedLift certificate.sectors .left) i j := by decide +kernel

private theorem p9_reached_left :
    ∀ (i : Fin 64) (j : Fin 1),(vec (reachedLift certificate .left)) i j=(ExactMatrix.mul (U certificate .left) (readout certificate .left)) i j := by decide +kernel

private theorem p9_lift_right :
    ∀ (i : Fin 64) (j : Fin 9),(U certificate .right) i j=(intendedLift certificate.sectors .right) i j := by decide +kernel

private theorem p9_reached_right :
    ∀ (i : Fin 64) (j : Fin 1),(vec (reachedLift certificate .right)) i j=(ExactMatrix.mul (U certificate .right) (readout certificate .right)) i j := by decide +kernel

theorem original_observation (k : Name) :
    (Q certificate k).value=(intendedObservation certificate.sectors k).value := by
  apply exact_value_of_entries
  cases k <;> intro i <;> fin_cases i <;> decide +kernel

theorem original_lift (k : Name) :
    (U certificate k).value=(intendedLift certificate.sectors k).value := by
  apply exact_value_of_entries
  cases k
  · exact p9_lift_pinching
  · exact p9_lift_center
  · exact p9_lift_left
  · exact p9_lift_right

theorem original_shape (k : Name) : FamilyShape certificate k := by
  cases k
  · exact pinching_shape
  · exact center_shape
  · exact left_shape
  · exact right_shape

theorem original_section (k : Name) : (Q certificate k).value*(U certificate k).value=1 := by
  exact SourceSection.parsed_section certificate header_checked.2.2.1 k
    (original_observation k) (original_lift k)

theorem original_complete (k : Name) (b : Bool) :
    (weightedComplete (N.dimension certificate.sectors) (certificate.channels.get k).operators b).value=1 := by
  exact SourceSection.weightedComplete_from_source certificate k (original_shape k)
    (original_operator_value k) header_checked.2.2.1 b

theorem original_choi (k : Name) : (full certificate k).value=
    (reshuffle (choi (N.dimension certificate.sectors) (certificate.channels.get k).operators)).value := by
  exact SourceSection.full_choi_from_source certificate k (original_shape k)
    (original_operator_value k) (original_observation k) (original_lift k)

open scoped BigOperators Matrix ComplexOrder

/- Each fin_cases branch is a separate closed exact check of ONE original
readout row. Supports are at most 1,4,2,2 entries respectively. Neither a dense
dot product nor a reduced carrier/input is used. The readout and density still
come from the parsed original sparse matrices54/56/58/60 and53. -/
private theorem p9_support_pinching :
    ∀ (i : Fin 24) (j : Fin 1),
      (readout certificate .pinching) i j=
        SupportReadout.matrix certificate.sectors .pinching (rho certificate) i j := by
  intro i
  fin_cases i <;> decide +kernel

private theorem p9_support_center :
    ∀ (i : Fin 3) (j : Fin 1),
      (readout certificate .center) i j=
        SupportReadout.matrix certificate.sectors .center (rho certificate) i j := by
  intro i
  fin_cases i <;> decide +kernel

private theorem p9_support_left :
    ∀ (i : Fin 9) (j : Fin 1),
      (readout certificate .left) i j=
        SupportReadout.matrix certificate.sectors .left (rho certificate) i j := by
  intro i
  fin_cases i <;> decide +kernel

private theorem p9_support_right :
    ∀ (i : Fin 9) (j : Fin 1),
      (readout certificate .right) i j=
        SupportReadout.matrix certificate.sectors .right (rho certificate) i j := by
  intro i
  fin_cases i <;> decide +kernel

theorem original_support_readout (k : Name) :
    (readout certificate k).value=
      (SupportReadout.matrix certificate.sectors k (rho certificate)).value := by
  apply exact_value_of_entries
  cases k
  · exact p9_support_pinching
  · exact p9_support_center
  · exact p9_support_left
  · exact p9_support_right

/-- Requested original P9 readout return, for EVERY original row and all four
families. The only finite evaluations above use the exact native supports;
the 64-inner observation product is reached by a proved symbolic identity. -/
theorem original_readout (k : Name) :
    (readout certificate k).value=(Q certificate k).value*(vec (rho certificate)).value := by
  exact (original_support_readout k).trans
    (SupportReadout.parsed_action certificate k (original_observation k) (rho certificate))

/- Preserve the FOUR original private theorem targets as well. These are now
consequences of the proved semantic equality, with no dense finite decision.
They must be moved from their original earlier sites to here, after the return;
do not retain both copies, or keep the old dense decide proof bodies. -/
private theorem p9_readout_pinching :
    ∀ (i : Fin 24) (j : Fin 1),(readout certificate .pinching) i j=(ExactMatrix.mul (Q certificate .pinching) (vec (rho certificate))) i j := by
  intro i j
  apply ExactScalar.value_injective
  change (readout certificate .pinching).value i j=
    (ExactMatrix.mul (Q certificate .pinching) (vec (rho certificate))).value i j
  rw [ExactMatrix.value_mul]
  exact congrFun (congrFun (original_readout .pinching) i) j

private theorem p9_readout_center :
    ∀ (i : Fin 3) (j : Fin 1),(readout certificate .center) i j=(ExactMatrix.mul (Q certificate .center) (vec (rho certificate))) i j := by
  intro i j
  apply ExactScalar.value_injective
  change (readout certificate .center).value i j=
    (ExactMatrix.mul (Q certificate .center) (vec (rho certificate))).value i j
  rw [ExactMatrix.value_mul]
  exact congrFun (congrFun (original_readout .center) i) j

private theorem p9_readout_left :
    ∀ (i : Fin 9) (j : Fin 1),(readout certificate .left) i j=(ExactMatrix.mul (Q certificate .left) (vec (rho certificate))) i j := by
  intro i j
  apply ExactScalar.value_injective
  change (readout certificate .left).value i j=
    (ExactMatrix.mul (Q certificate .left) (vec (rho certificate))).value i j
  rw [ExactMatrix.value_mul]
  exact congrFun (congrFun (original_readout .left) i) j

private theorem p9_readout_right :
    ∀ (i : Fin 9) (j : Fin 1),(readout certificate .right) i j=(ExactMatrix.mul (Q certificate .right) (vec (rho certificate))) i j := by
  intro i j
  apply ExactScalar.value_injective
  change (readout certificate .right).value i j=
    (ExactMatrix.mul (Q certificate .right) (vec (rho certificate))).value i j
  rw [ExactMatrix.value_mul]
  exact congrFun (congrFun (original_readout .right) i) j


theorem original_reached_lift (k : Name) :
    (vec (reachedLift certificate k)).value=(U certificate k).value*(readout certificate k).value := by
  rw [← ExactMatrix.value_mul]
  apply exact_value_of_entries
  cases k
  · exact p9_reached_pinching
  · exact p9_reached_center
  · exact p9_reached_left
  · exact p9_reached_right

theorem original_equations (k : Name) : (channelTasks certificate k).all Equation.check=true := by
  apply semantic_channel_equations certificate k (original_observation k) (original_lift k)
    (original_section k) (original_complete k false) (original_complete k true)
    (original_choi k) (original_readout k) (original_reached_lift k)
    ((equation_iff _).mp input_checked) header_checked.2.2.2.2.2.2.2
  intro r hr
  exact le_of_lt ((original_shape k).2.2.1 r hr).1

theorem pinching_equations : (channelTasks certificate .pinching).all Equation.check=true := original_equations .pinching
theorem center_equations : (channelTasks certificate .center).all Equation.check=true := original_equations .center
theorem left_equations : (channelTasks certificate .left).all Equation.check=true := original_equations .left
theorem right_equations : (channelTasks certificate .right).all Equation.check=true := original_equations .right

/- The witness is the ORIGINAL matrix62, not a new density. The pinching
action is factored through its one nonzero coarse coordinate before doing
finite arithmetic; the nonfixation test needs just output coordinate 0. -/
def witnessPinchingReadout : ExactMatrix (coarseCount certificate.sectors .pinching) 1 :=
  fun i _ => if i.val=0 then ExactScalar.one else ExactScalar.zero

private theorem witness_matrix_basis :
    vec (view 8 8 matrix62)=basisColumn 64 ⟨0,by decide +kernel⟩ := by
  have h : ∀ (i : Fin 64) (j : Fin 1),
      vec (view 8 8 matrix62) i j=basisColumn 64 ⟨0,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

private theorem witness_readout_basis :
    witnessPinchingReadout=basisColumn 24 ⟨0,by decide +kernel⟩ := by
  have h : ∀ (i : Fin 24) (j : Fin 1),
      witnessPinchingReadout i j=basisColumn 24 ⟨0,by decide +kernel⟩ i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

theorem witnessPinchingObserved :
    ExactMatrix.mul (Q certificate .pinching) (vec (view 8 8 matrix62))=witnessPinchingReadout := by
  rw [witness_matrix_basis]
  change ExactMatrix.mul (Q certificate .pinching : ExactMatrix 24 64)
    (basisColumn 64 ⟨0,by decide +kernel⟩)=witnessPinchingReadout
  refine (exact_mul_basisColumn (m := 24) (n := 64) (Q certificate .pinching)
    (⟨0,by decide +kernel⟩ : Fin 64)).trans ?_
  have h : ∀ (i : Fin 24) (j : Fin 1),
      Q certificate .pinching i ⟨0,by decide +kernel⟩=witnessPinchingReadout i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

theorem witnessPinchingLifted :
    ExactMatrix.mul (U certificate .pinching) witnessPinchingReadout=vec (view 8 8 matrix62) := by
  rw [witness_readout_basis]
  change ExactMatrix.mul (U certificate .pinching : ExactMatrix 64 24)
    (basisColumn 24 ⟨0,by decide +kernel⟩)=vec (view 8 8 matrix62)
  refine (exact_mul_basisColumn (m := 64) (n := 24) (U certificate .pinching)
    (⟨0,by decide +kernel⟩ : Fin 24)).trans ?_
  have h : ∀ (i : Fin 64) (j : Fin 1),
      U certificate .pinching i ⟨0,by decide +kernel⟩=vec (view 8 8 matrix62) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext (fun i => funext (h i))

theorem witness_pinching :
    ∀ i j,ExactMatrix.mul (full certificate .pinching) (vec (view 8 8 matrix62)) i j=
      vec (view 8 8 matrix62) i j := by
  have hh : ExactMatrix.mul (full certificate .pinching) (vec (view 8 8 matrix62))=
      vec (view 8 8 matrix62) := by
    rw [full,exact_mul_assoc,witnessPinchingObserved,witnessPinchingLifted]
  exact fun i j => congrFun (congrFun hh i) j

theorem witness_checked : WitnessTests certificate := by
  constructor
  · constructor
    · intro h
      have hn : full certificate .pinching 0 0≠full certificate .center 0 0 := by decide +kernel
      exact False.elim (hn (h 0 0))
    · intro h
      have hh := h (2,2) (by simp [certificate])
      norm_num at hh
  · change matrix62.rows=8 ∧ matrix62.columns=8 ∧
      (∀ i j,view 8 8 matrix62 i j=densityWitness certificate.sectors 0 i j) ∧
      (∀ i j,ExactMatrix.mul (full certificate .pinching) (vec (view 8 8 matrix62)) i j=
        vec (view 8 8 matrix62) i j) ∧
      ¬ (∀ i j,ExactMatrix.mul (full certificate .center) (vec (view 8 8 matrix62)) i j=
        vec (view 8 8 matrix62) i j)
    refine ⟨rfl,rfl,?_,witness_pinching,?_⟩
    · intro i
      fin_cases i <;> decide +kernel
    · intro h
      have hh := h 0 0
      have hc : ExactMatrix.mul (full certificate .center) (vec (view 8 8 matrix62))=
          (fun (i : Fin 64) (_ : Fin 1) => full certificate .center i ⟨0,by decide +kernel⟩) := by
        rw [witness_matrix_basis]
        change ExactMatrix.mul (full certificate .center : ExactMatrix 64 64)
          (basisColumn 64 ⟨0,by decide +kernel⟩)=_
        exact exact_mul_basisColumn (full certificate .center) (⟨0,by decide +kernel⟩ : Fin 64)
      rw [hc] at hh
      have hn : full certificate .center 0 ⟨0,by decide +kernel⟩≠
          vec (view 8 8 matrix62) 0 0 := by decide +kernel
      exact hn hh

theorem checked : check certificate=true := by
  simp only [check,header_checked,decide_true,Bool.true_and,names,List.all_cons,List.all_nil,
    pinching_shape,center_shape,left_shape,right_shape,decide_true,tasks,List.all_cons,
    input_checked,List.all_flatMap,List.all_append,pinching_operators,center_operators,
    left_operators,right_operators,pinching_equations,center_equations,left_equations,
    right_equations,witness_checked,Bool.and_true]
  exact input_checked

theorem accepted : accepts raw=true := by simpa only [accepts,decoded] using checked
theorem denotes : Denotes raw certificate := decode_sound decoded
theorem correct : Correct certificate := check_sound checked
theorem actual_carrier : certificate.carrier=8 ∧ N.dimension certificate.sectors=8 := by decide +kernel
theorem actual_ranges : coarseCount certificate.sectors .pinching=24 ∧
    coarseCount certificate.sectors .center=3 ∧ coarseCount certificate.sectors .left=9 ∧
    coarseCount certificate.sectors .right=9 := by decide +kernel
theorem actual_density : (rho certificate).value.PosSemidef ∧ Matrix.trace (rho certificate).value=1 :=
  ⟨correct.inputDensity.positive,correct.inputDensity.trace_one⟩
theorem actual_outputs (k : Name) : (reachedLift certificate k).value.PosSemidef ∧
    Matrix.trace (reachedLift certificate k).value=1 := correct.output_lawful k
theorem actual_tp (k : Name) (M : CMatrix (Fin (N.dimension certificate.sectors)) (Fin (N.dimension certificate.sectors))) :
    Matrix.trace (physical certificate k M)=Matrix.trace M := correct.trace_preserving k M
theorem actual_unital (k : Name) : physical certificate k (1 : CMatrix (Fin (N.dimension certificate.sectors)) (Fin (N.dimension certificate.sectors)))=1 := correct.unital k
theorem actual_cp (k : Name) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (Fin (N.dimension certificate.sectors) × κ) (Fin (N.dimension certificate.sectors) × κ))
    (hM : M.PosSemidef) : (matrixAmplification (physical certificate k) M).PosSemidef :=
  correct.completely_positive k M hM
theorem actual_ranks (k : Name) : Module.finrank ℂ
    (LinearMap.range ((full certificate k).value.mulVecLin))=coarseCount certificate.sectors k :=
  correct.projection_rank k
theorem actual_separation : ∃ ρ : Density (Fin (N.dimension certificate.sectors)),
    physical certificate .pinching ρ.matrix=ρ.matrix ∧ physical certificate .center ρ.matrix≠ρ.matrix := by
  have ha : firstNonscalar certificate.sectors=some 0 := by decide +kernel
  have hw : certificate.witness=some matrix62 := rfl
  exact ⟨correct.separationDensity ha hw,correct.witness_separates ha hw⟩

end SixBirdsQGGR.Certificate.ExpectationRecord.Original
