import SixBirdsQGGR.ProofTools.CompositionalBytes
import SixBirdsQGGR.Certificates.ExpectationRecords
import SixBirdsQGGR.Entropy.SupportedVariation
import SixBirdsQGGR.Entropy.BoundaryControl
import SixBirdsQGGR.Entropy.DiagonalCalculus
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Lean
import Lean.Util.CollectAxioms
import Lean.Data.Json.Basic


set_option autoImplicit false

/-! P4854 SOURCE ONLY. No Lean invocation was made by its author.

The input is structured Lean Json. All nine original sparse matrix fields,
including both controls, are retained. The finite guard admits the canonical
two-log expression and rational entry norms used by all three original cases.
It does not assert equivalence to arbitrary SymPy simplification, JSON bytes,
CPython Fraction, floating point, or Python execution.

`Data` has no proof fields. `Tests` contains only independently decidable finite
data equalities/inequalities. In particular neither positivity, a derivative,
a characteristic polynomial identity, nor CFC semantics is a test premise.
-/
namespace SixBirdsQGGR.Certificate.EntropyVariationRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
namespace E
export ExpectationRecord (FieldDenotes ArrayDenotes field_iff array_iff rational?
  RationalDenotes rational_iff view rat)
end E
namespace R
export Recovery (HasField get? array? bind_some_iff)
end R

inductive Family where | noncommuting | flat | commuting
  deriving DecidableEq, Repr
def Family.text : Family → String
  | .noncommuting => "noncommuting" | .flat => "flat" | .commuting => "commuting"
def family? : Json → Option Family
  | .str "noncommuting" => some .noncommuting
  | .str "flat" => some .flat
  | .str "commuting" => some .commuting
  | _ => none
theorem family_iff (j : Json) (f : Family) : family? j=some f ↔ j=.str f.text := by
  cases f <;> cases j <;> simp [family?,Family.text] <;> split <;> simp_all

def string? : Json → Option String | .str s => some s | _ => none
theorem string_iff (j : Json) (s : String) : string? j=some s ↔ j=.str s := by
  cases j <;> simp [string?]

structure LogExpression where
  constant : ℚ
  logs : List (ℚ × ℚ)
  deriving DecidableEq, Repr
structure Unnormalized where
  tangent : SparseData
  correction : ℚ
  deriving DecidableEq, Repr
structure Boundary where
  reference : SparseData
  tangent : SparseData
  rightDerivative : String
  supportedPairing : ℚ
  deriving DecidableEq, Repr
structure Data where
  version : ℕ
  family : Family
  reference : SparseData
  tangent : SparseData
  supportIsometry : SparseData
  supportProjector : SparseData
  radius : ℚ
  lower : List ℚ
  weights : List ℚ
  ambientReference : SparseData
  ambientTangent : SparseData
  entropyDerivative : LogExpression
  relativeDerivative : ℚ
  unnormalized : Unnormalized
  boundary : Boundary
  deriving DecidableEq, Repr

def pair? (j : Json) : Option (ℚ × ℚ) := do
  let qs ← R.array? E.rational? j
  match qs with | [a,b] => some (a,b) | _ => none
def PairDenotes (j : Json) (p : ℚ × ℚ) : Prop :=
  E.ArrayDenotes E.RationalDenotes j [p.1,p.2]
theorem pair_iff (j : Json) (p : ℚ × ℚ) : pair? j=some p ↔ PairDenotes j p := by
  rw [PairDenotes,← E.array_iff E.rational? E.RationalDenotes E.rational_iff]
  unfold pair?
  cases h : R.array? E.rational? j with
  | none => simp
  | some xs =>
    cases xs with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simp
      | cons b xs => cases xs <;> simp [Prod.ext_iff]

def log? (j : Json) : Option LogExpression := do
  let c ← R.get? j "constant" E.rational?
  let ls ← R.get? j "logs" (R.array? pair?)
  some ⟨c,ls⟩
def LogDenotes (j : Json) (d : LogExpression) : Prop :=
  E.FieldDenotes E.RationalDenotes j "constant" d.constant ∧
  E.FieldDenotes (E.ArrayDenotes PairDenotes) j "logs" d.logs
theorem log_iff (j : Json) (d : LogExpression) : log? j=some d ↔ LogDenotes j d := by
  cases d with
  | mk c ls =>
    simp only [log?,bind,pure,R.bind_some_iff,Option.some.injEq,LogDenotes]
    constructor
    · rintro ⟨c,hc,ls,hls,h⟩; cases h
      exact ⟨(E.field_iff _ _ E.rational_iff _ _ _).mp hc,
        (E.field_iff _ _ (E.array_iff pair? PairDenotes pair_iff) _ _ _).mp hls⟩
    · rintro ⟨hc,hls⟩
      exact ⟨c,(E.field_iff _ _ E.rational_iff _ _ _).mpr hc,
        ls,(E.field_iff _ _ (E.array_iff pair? PairDenotes pair_iff) _ _ _).mpr hls,rfl⟩

def unnormalized? (j : Json) : Option Unnormalized := do
  let J ← R.get? j "tangent" matrix?
  let c ← R.get? j "missing_trace_correction" E.rational?
  some ⟨J,c⟩
def UnnormalizedDenotes (j : Json) (d : Unnormalized) : Prop :=
  E.FieldDenotes MatrixDenotes j "tangent" d.tangent ∧
  E.FieldDenotes E.RationalDenotes j "missing_trace_correction" d.correction
theorem unnormalized_iff (j : Json) (d : Unnormalized) :
    unnormalized? j=some d ↔ UnnormalizedDenotes j d := by
  cases d with
  | mk J c =>
    simp only [unnormalized?,bind,pure,R.bind_some_iff,Option.some.injEq,UnnormalizedDenotes]
    constructor
    · rintro ⟨J,hJ,c,hc,h⟩; cases h
      exact ⟨(E.field_iff _ _ matrix_iff _ _ _).mp hJ,
        (E.field_iff _ _ E.rational_iff _ _ _).mp hc⟩
    · rintro ⟨hJ,hc⟩
      exact ⟨J,(E.field_iff _ _ matrix_iff _ _ _).mpr hJ,
        c,(E.field_iff _ _ E.rational_iff _ _ _).mpr hc,rfl⟩

def boundary? (j : Json) : Option Boundary := do
  let C ← R.get? j "reference" matrix?
  let K ← R.get? j "tangent" matrix?
  let s ← R.get? j "right_entropy_derivative" string?
  let q ← R.get? j "supported_pairing" E.rational?
  some ⟨C,K,s,q⟩
def BoundaryDenotes (j : Json) (d : Boundary) : Prop :=
  E.FieldDenotes MatrixDenotes j "reference" d.reference ∧
  E.FieldDenotes MatrixDenotes j "tangent" d.tangent ∧
  E.FieldDenotes (fun j s => j=.str s) j "right_entropy_derivative" d.rightDerivative ∧
  E.FieldDenotes E.RationalDenotes j "supported_pairing" d.supportedPairing
theorem boundary_iff (j : Json) (d : Boundary) : boundary? j=some d ↔ BoundaryDenotes j d := by
  cases d with
  | mk C K s q =>
    simp only [boundary?,bind,pure,R.bind_some_iff,Option.some.injEq,BoundaryDenotes]
    constructor
    · rintro ⟨C,hC,K,hK,s,hs,q,hq,h⟩; cases h
      exact ⟨(E.field_iff _ _ matrix_iff _ _ _).mp hC,
        (E.field_iff _ _ matrix_iff _ _ _).mp hK,
        (E.field_iff _ _ string_iff _ _ _).mp hs,
        (E.field_iff _ _ E.rational_iff _ _ _).mp hq⟩
    · rintro ⟨hC,hK,hs,hq⟩
      exact ⟨C,(E.field_iff _ _ matrix_iff _ _ _).mpr hC,
        K,(E.field_iff _ _ matrix_iff _ _ _).mpr hK,
        s,(E.field_iff _ _ string_iff _ _ _).mpr hs,
        q,(E.field_iff _ _ E.rational_iff _ _ _).mpr hq,rfl⟩

def decode? (j : Json) : Option Data := do
  let v ← R.get? j "schema_version" StrictnessRecord.version?
  let f ← R.get? j "family" family?
  let A ← R.get? j "reference" matrix?
  let H ← R.get? j "tangent" matrix?
  let V ← R.get? j "support_isometry" matrix?
  let P ← R.get? j "support_projector" matrix?
  let r ← R.get? j "radius" E.rational?
  let lo ← R.get? j "diagonal_dominance_lower" (R.array? E.rational?)
  let p ← R.get? j "reference_weights" (R.array? E.rational?)
  let AA ← R.get? j "ambient_reference" matrix?
  let HH ← R.get? j "ambient_tangent" matrix?
  let S ← R.get? j "entropy_derivative" log?
  let D ← R.get? j "relative_entropy_derivative" E.rational?
  let J ← R.get? j "unnormalized_control" unnormalized?
  let C ← R.get? j "changing_support_control" boundary?
  some ⟨v,f,A,H,V,P,r,lo,p,AA,HH,S,D,J,C⟩

def Denotes (j : Json) (d : Data) : Prop :=
  E.FieldDenotes StrictnessRecord.VersionDenotes j "schema_version" d.version ∧
  E.FieldDenotes (fun j f => j=.str f.text) j "family" d.family ∧
  E.FieldDenotes MatrixDenotes j "reference" d.reference ∧
  E.FieldDenotes MatrixDenotes j "tangent" d.tangent ∧
  E.FieldDenotes MatrixDenotes j "support_isometry" d.supportIsometry ∧
  E.FieldDenotes MatrixDenotes j "support_projector" d.supportProjector ∧
  E.FieldDenotes E.RationalDenotes j "radius" d.radius ∧
  E.FieldDenotes (E.ArrayDenotes E.RationalDenotes) j "diagonal_dominance_lower" d.lower ∧
  E.FieldDenotes (E.ArrayDenotes E.RationalDenotes) j "reference_weights" d.weights ∧
  E.FieldDenotes MatrixDenotes j "ambient_reference" d.ambientReference ∧
  E.FieldDenotes MatrixDenotes j "ambient_tangent" d.ambientTangent ∧
  E.FieldDenotes LogDenotes j "entropy_derivative" d.entropyDerivative ∧
  E.FieldDenotes E.RationalDenotes j "relative_entropy_derivative" d.relativeDerivative ∧
  E.FieldDenotes UnnormalizedDenotes j "unnormalized_control" d.unnormalized ∧
  E.FieldDenotes BoundaryDenotes j "changing_support_control" d.boundary

theorem decode_iff (j : Json) (d : Data) : decode? j=some d ↔ Denotes j d := by
  cases d with
  | mk v f A H V P r lo p AA HH S D J C =>
    constructor
    · intro hdecoded
      unfold decode? at hdecoded
      obtain ⟨v,hv,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨f,hf,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨A,hA,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨H,hH,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨V,hV,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨P,hP,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨r,hr,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨lo,hlo,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨p,hp,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨AA,hAA,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨HH,hHH,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨S,hS,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨D,hD,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨J,hJ,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      obtain ⟨C,hC,hdecoded⟩ := (R.bind_some_iff _ _ _).mp hdecoded
      have he := Option.some.inj hdecoded
      cases he
      exact ⟨(E.field_iff _ _ StrictnessRecord.version_iff _ _ _).mp hv,
        (E.field_iff _ _ family_iff _ _ _).mp hf,
        (E.field_iff _ _ matrix_iff _ _ _).mp hA,
        (E.field_iff _ _ matrix_iff _ _ _).mp hH,
        (E.field_iff _ _ matrix_iff _ _ _).mp hV,
        (E.field_iff _ _ matrix_iff _ _ _).mp hP,
        (E.field_iff _ _ E.rational_iff _ _ _).mp hr,
        (E.field_iff _ _ (E.array_iff _ _ E.rational_iff) _ _ _).mp hlo,
        (E.field_iff _ _ (E.array_iff _ _ E.rational_iff) _ _ _).mp hp,
        (E.field_iff _ _ matrix_iff _ _ _).mp hAA,
        (E.field_iff _ _ matrix_iff _ _ _).mp hHH,
        (E.field_iff _ _ log_iff _ _ _).mp hS,
        (E.field_iff _ _ E.rational_iff _ _ _).mp hD,
        (E.field_iff _ _ unnormalized_iff _ _ _).mp hJ,
        (E.field_iff _ _ boundary_iff _ _ _).mp hC⟩
    · rintro ⟨hv,hf,hA,hH,hV,hP,hr,hlo,hp,hAA,hHH,hS,hD,hJ,hC⟩
      unfold decode?
      refine (R.bind_some_iff _ _ _).mpr ⟨v,(E.field_iff _ _ StrictnessRecord.version_iff _ _ _).mpr hv,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨f,(E.field_iff _ _ family_iff _ _ _).mpr hf,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨A,(E.field_iff _ _ matrix_iff _ _ _).mpr hA,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨H,(E.field_iff _ _ matrix_iff _ _ _).mpr hH,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨V,(E.field_iff _ _ matrix_iff _ _ _).mpr hV,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨P,(E.field_iff _ _ matrix_iff _ _ _).mpr hP,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨r,(E.field_iff _ _ E.rational_iff _ _ _).mpr hr,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨lo,(E.field_iff _ _ (E.array_iff _ _ E.rational_iff) _ _ _).mpr hlo,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨p,(E.field_iff _ _ (E.array_iff _ _ E.rational_iff) _ _ _).mpr hp,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨AA,(E.field_iff _ _ matrix_iff _ _ _).mpr hAA,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨HH,(E.field_iff _ _ matrix_iff _ _ _).mpr hHH,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨S,(E.field_iff _ _ log_iff _ _ _).mpr hS,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨D,(E.field_iff _ _ E.rational_iff _ _ _).mpr hD,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨J,(E.field_iff _ _ unnormalized_iff _ _ _).mpr hJ,?_⟩
      refine (R.bind_some_iff _ _ _).mpr ⟨C,(E.field_iff _ _ boundary_iff _ _ _).mpr hC,?_⟩
      rfl

abbrev dimension (d : Data) : ℕ := d.reference.rows
abbrev A (d : Data) := E.view (dimension d) (dimension d) d.reference
abbrev H (d : Data) := E.view (dimension d) (dimension d) d.tangent
abbrev V (d : Data) := E.view (dimension d+2) (dimension d) d.supportIsometry
abbrev P (d : Data) := E.view (dimension d+2) (dimension d+2) d.supportProjector
abbrev ambientA (d : Data) := E.view (dimension d+2) (dimension d+2) d.ambientReference
abbrev ambientH (d : Data) := E.view (dimension d+2) (dimension d+2) d.ambientTangent
def weight (d : Data) (i : Fin (dimension d)) : ℚ := d.weights.getD i.val 0
def diagonal {n : ℕ} (p : Fin n → ℚ) : ExactMatrix n n :=
  fun i j => if i=j then E.rat (p i) else ExactScalar.zero
def coupling (d : Data) : ExactScalar := entryLookup d.tangent.entries 0 1
def blockTangent (n : ℕ) (u : ExactScalar) : ExactMatrix n n := fun i j =>
  if i.val=0 ∧ j.val=0 then ExactScalar.one else
  if i.val=1 ∧ j.val=1 then E.rat (-1) else
  if i.val=0 ∧ j.val=1 then u else
  if i.val=1 ∧ j.val=0 then ExactScalar.conj u else ExactScalar.zero
def magnitude (d : Data) : ℚ :=
  ((d.weights.getD 0 0-d.lower.getD 0 0)/d.radius)-1
def entryNorm (d : Data) (i j : Fin (dimension d)) : ℚ :=
  if i.val<2 ∧ j.val<2 then if i=j then 1 else magnitude d else 0
def canonicalLog (d : Data) : LogExpression :=
  ⟨0,[(-1,d.weights.getD 0 0),(1,d.weights.getD 1 0)]⟩
def encode {m n : ℕ} (W : ExactMatrix m n) (X : ExactMatrix n n) :=
  ExactMatrix.mul (ExactMatrix.mul W X) (ExactMatrix.adjoint W)

def matrices (d : Data) : List SparseData :=
  [d.reference,d.tangent,d.supportIsometry,d.supportProjector,d.ambientReference,
    d.ambientTangent,d.unnormalized.tangent,d.boundary.reference,d.boundary.tangent]
def Shapes (d : Data) : Prop :=
  d.reference.columns=dimension d ∧
  d.tangent.rows=dimension d ∧ d.tangent.columns=dimension d ∧
  d.supportIsometry.rows=dimension d+2 ∧ d.supportIsometry.columns=dimension d ∧
  d.supportProjector.rows=dimension d+2 ∧ d.supportProjector.columns=dimension d+2 ∧
  d.ambientReference.rows=dimension d+2 ∧ d.ambientReference.columns=dimension d+2 ∧
  d.ambientTangent.rows=dimension d+2 ∧ d.ambientTangent.columns=dimension d+2 ∧
  d.unnormalized.tangent.rows=dimension d ∧ d.unnormalized.tangent.columns=dimension d ∧
  d.boundary.reference.rows=2 ∧ d.boundary.reference.columns=2 ∧
  d.boundary.tangent.rows=2 ∧ d.boundary.tangent.columns=2
instance (d : Data) : Decidable (Shapes d) := by unfold Shapes; infer_instance
def FamilyTests (d : Data) : Prop :=
  match d.family with
  | .noncommuting =>
      ExactMatrix.equal? (ExactMatrix.mul (A d) (H d)) (ExactMatrix.mul (H d) (A d))=false ∧
      ∃ i j : Fin (dimension d),i≠j ∧ weight d i=weight d j
  | .flat => ∀ i j : Fin (dimension d),weight d i=weight d j
  | .commuting =>
      ExactMatrix.equal? (ExactMatrix.mul (A d) (H d)) (ExactMatrix.mul (H d) (A d))=true
instance (d : Data) : Decidable (FamilyTests d) := by
  unfold FamilyTests; split <;> infer_instance

/-- Every field is an independently decidable finite primitive. The norm-square
identities are exact coefficient equalities, not analytic assertions. -/
structure Tests (d : Data) : Prop where
  version : d.version=1
  carrier : dimension d=2 ∨ dimension d=3
  valid : ∀ M∈matrices d,M.Valid
  shapes : Shapes d
  weightsLength : d.weights.length=dimension d
  lowerLength : d.lower.length=dimension d
  weightsPositive : ∀ i : Fin (dimension d),0<weight d i
  weightsSum : ∑ i : Fin (dimension d),weight d i=1
  reference : ExactMatrix.equal? (A d) (diagonal (weight d))=true
  tangent : ExactMatrix.equal? (H d) (blockTangent (dimension d) (coupling d))=true
  isometry : ExactMatrix.isometry? (V d)=true
  projector : ExactMatrix.equal? (P d)
    (ExactMatrix.mul (V d) (ExactMatrix.adjoint (V d)))=true
  ambientReference : ExactMatrix.equal? (ambientA d) (encode (V d) (A d))=true
  ambientTangent : ExactMatrix.equal? (ambientH d) (encode (V d) (H d))=true
  radiusPositive : 0<d.radius
  radiusBound : d.radius≤1/16
  normsNonnegative : ∀ i j : Fin (dimension d),0≤entryNorm d i j
  normsSquare : ∀ i j : Fin (dimension d),
    ExactScalar.mul (H d i j) (ExactScalar.conj (H d i j))=
      E.rat ((entryNorm d i j)^2)
  lowerFormula : ∀ i : Fin (dimension d),d.lower.getD i.val 0=
    weight d i-d.radius*(∑ j : Fin (dimension d),entryNorm d i j)
  lowerPositive : ∀ i : Fin (dimension d),0<d.lower.getD i.val 0
  logarithm : d.entropyDerivative=canonicalLog d
  relativeDerivative : d.relativeDerivative=0
  unnormalized : ExactMatrix.equal? (E.view (dimension d) (dimension d) d.unnormalized.tangent)
    (ExactMatrix.identity (dimension d))=true
  correction : d.unnormalized.correction= -(dimension d : ℚ)
  boundaryReference : ExactMatrix.equal? (E.view 2 2 d.boundary.reference)
    (diagonal ![1,0])=true
  boundaryTangent : ExactMatrix.equal? (E.view 2 2 d.boundary.tangent)
    (diagonal ![-1,1])=true
  boundaryDerivative : d.boundary.rightDerivative="positive_infinity"
  boundaryPairing : d.boundary.supportedPairing=0
  family : FamilyTests d

/-- Explicit finite conjunction used only to construct the executable decision
procedure for the proposition structure. No Classical.decEq or choice. -/
def PrimitiveTests (d : Data) : Prop :=
  d.version=1 ∧ (dimension d=2 ∨ dimension d=3) ∧
  (∀ M∈matrices d,M.Valid) ∧ Shapes d ∧
  d.weights.length=dimension d ∧ d.lower.length=dimension d ∧
  (∀ i : Fin (dimension d),0<weight d i) ∧
  (∑ i : Fin (dimension d),weight d i)=1 ∧
  ExactMatrix.equal? (A d) (diagonal (weight d))=true ∧
  ExactMatrix.equal? (H d) (blockTangent (dimension d) (coupling d))=true ∧
  ExactMatrix.isometry? (V d)=true ∧
  ExactMatrix.equal? (P d) (ExactMatrix.mul (V d) (ExactMatrix.adjoint (V d)))=true ∧
  ExactMatrix.equal? (ambientA d) (encode (V d) (A d))=true ∧
  ExactMatrix.equal? (ambientH d) (encode (V d) (H d))=true ∧
  0<d.radius ∧ d.radius≤1/16 ∧
  (∀ i j : Fin (dimension d),0≤entryNorm d i j) ∧
  (∀ i j : Fin (dimension d),ExactScalar.mul (H d i j) (ExactScalar.conj (H d i j))=
    E.rat ((entryNorm d i j)^2)) ∧
  (∀ i : Fin (dimension d),d.lower.getD i.val 0=
    weight d i-d.radius*(∑ j : Fin (dimension d),entryNorm d i j)) ∧
  (∀ i : Fin (dimension d),0<d.lower.getD i.val 0) ∧
  d.entropyDerivative=canonicalLog d ∧ d.relativeDerivative=0 ∧
  ExactMatrix.equal? (E.view (dimension d) (dimension d) d.unnormalized.tangent)
    (ExactMatrix.identity (dimension d))=true ∧
  d.unnormalized.correction= -(dimension d : ℚ) ∧
  ExactMatrix.equal? (E.view 2 2 d.boundary.reference) (diagonal ![1,0])=true ∧
  ExactMatrix.equal? (E.view 2 2 d.boundary.tangent) (diagonal ![-1,1])=true ∧
  d.boundary.rightDerivative="positive_infinity" ∧ d.boundary.supportedPairing=0 ∧ FamilyTests d
instance (d : Data) : Decidable (PrimitiveTests d) := by unfold PrimitiveTests; infer_instance
theorem primitiveTests_iff (d : Data) : PrimitiveTests d ↔ Tests d := by
  constructor
  · rintro ⟨v,c,m,s,wl,ll,wp,ws,a,t,i,p,aa,hh,rp,rb,nn,ns,lf,lp,lg,rd,u,uc,br,bt,bd,bp,f⟩
    exact ⟨v,c,m,s,wl,ll,wp,ws,a,t,i,p,aa,hh,rp,rb,nn,ns,lf,lp,lg,rd,u,uc,br,bt,bd,bp,f⟩
  · intro h
    exact ⟨h.version,h.carrier,h.valid,h.shapes,h.weightsLength,h.lowerLength,
      h.weightsPositive,h.weightsSum,h.reference,h.tangent,h.isometry,h.projector,
      h.ambientReference,h.ambientTangent,h.radiusPositive,h.radiusBound,h.normsNonnegative,
      h.normsSquare,h.lowerFormula,h.lowerPositive,h.logarithm,h.relativeDerivative,
      h.unnormalized,h.correction,h.boundaryReference,h.boundaryTangent,h.boundaryDerivative,
      h.boundaryPairing,h.family⟩
instance (d : Data) : Decidable (Tests d) :=
  decidable_of_iff (PrimitiveTests d) (primitiveTests_iff d)

def check (d : Data) : Bool := decide (Tests d)
def accepts (j : Json) : Bool := match decode? j with | none => false | some d => check d
theorem check_iff (d : Data) : check d=true ↔ Tests d := by simp [check]
theorem accepts_iff (j : Json) : accepts j=true ↔ ∃ d,Denotes j d ∧ Tests d := by
  unfold accepts
  cases hd : decode? j with
  | none => simp [← decode_iff,hd]
  | some d => simp [← decode_iff,hd,check_iff]

noncomputable section
open Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator
open EntropyVariation

theorem rat_value (q : ℚ) : (E.rat q).value=(q : ℂ) := by
  simp [ExpectationRecord.rat,ExactScalar.value]
theorem diagonal_value {n : ℕ} (p : Fin n → ℚ) :
    (diagonal p).value=Matrix.diagonal (fun i => ((p i : ℝ) : ℂ)) := by
  ext i j
  by_cases hij : i=j <;> simp [ExactMatrix.value,diagonal,Matrix.diagonal_apply,hij,rat_value]
theorem encode_value {m n : ℕ} (W : ExactMatrix m n) (X : ExactMatrix n n) :
    (encode W X).value=W.value*X.value*W.valueᴴ := by
  simp only [encode,ExactMatrix.value_mul,ExactMatrix.value_adjoint]
theorem blockTangent_hermitian (n : ℕ) (u : ExactScalar) :
    (blockTangent n u).value.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,ExactMatrix.value,blockTangent]
  split_ifs <;> simp_all [ExactScalar.value_conj,rat_value] <;> omega

theorem reference_value {d : Data} (h : Tests d) :
    (A d).value=Matrix.diagonal (fun i => ((weight d i : ℝ) : ℂ)) := by
  rw [ExactMatrix.equal_sound h.reference,diagonal_value]
theorem tangent_hermitian {d : Data} (h : Tests d) : (H d).value.IsHermitian := by
  rw [ExactMatrix.equal_sound h.tangent]
  exact blockTangent_hermitian _ _
theorem reference_positive {d : Data} (h : Tests d) : (A d).value.PosDef := by
  rw [reference_value h,Matrix.posDef_diagonal_iff]
  intro i
  exact Complex.zero_lt_real.mpr (by exact_mod_cast h.weightsPositive i)
theorem reference_trace {d : Data} (h : Tests d) : Matrix.trace (A d).value=1 := by
  rw [reference_value h,Matrix.trace_diagonal,← Complex.ofReal_sum]
  have hh : (∑ i : Fin (dimension d),(weight d i : ℝ))=1 := by
    exact_mod_cast h.weightsSum
  rw [hh]; rfl
theorem tangent_trace {d : Data} (h : Tests d) : Matrix.trace (H d).value=0 := by
  rw [ExactMatrix.equal_sound h.tangent]
  rcases h.carrier with hn | hn
  · rw [hn]
    simp [Matrix.trace,Fin.sum_univ_succ,ExactMatrix.value,blockTangent,rat_value]
  · rw [hn]
    simp [Matrix.trace,Fin.sum_univ_succ,ExactMatrix.value,blockTangent,rat_value]

/-- Actual complex norm; no square-root approximation or rational surrogate. -/
theorem entry_norm {d : Data} (h : Tests d) (i j : Fin (dimension d)) :
    ‖(H d).value i j‖=(entryNorm d i j : ℝ) := by
  have he := congrArg ExactScalar.value (h.normsSquare i j)
  rw [ExactScalar.value_mul,ExactScalar.value_conj,rat_value] at he
  have hn : ‖(H d).value i j‖^2=(entryNorm d i j : ℝ)^2 := by
    change ‖(H d i j).value‖^2=(entryNorm d i j : ℝ)^2
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hh := congrArg Complex.re he
    simpa [pow_two,Complex.mul_re] using hh
  exact (sq_eq_sq₀ (norm_nonneg _) (by exact_mod_cast h.normsNonnegative i j)).mp hn

def referenceSA (d : Data) (h : Tests d) : SelfAdjointMatrix (Fin (dimension d)) :=
  ⟨(A d).value,(reference_positive h).1⟩
def tangentSA (d : Data) (h : Tests d) : SelfAdjointMatrix (Fin (dimension d)) :=
  ⟨(H d).value,tangent_hermitian h⟩
def curve (d : Data) (t : ℝ) : CMatrix (Fin (dimension d)) (Fin (dimension d)) :=
  (A d).value+t • (H d).value
def ambientCurve (d : Data) (t : ℝ) : CMatrix (Fin (dimension d+2)) (Fin (dimension d+2)) :=
  (ambientA d).value+t • (ambientH d).value
def logValue (x : LogExpression) : ℝ :=
  (x.constant : ℝ)+(x.logs.map (fun p => (p.1 : ℝ)*Real.log (p.2 : ℝ))).sum

theorem curve_selfAdjoint {d : Data} (h : Tests d) (t : ℝ) :
    curve d t=((referenceSA d h+t • tangentSA d h : SelfAdjointMatrix _) : CMatrix _ _) := rfl
theorem ambient_curve {d : Data} (h : Tests d) (t : ℝ) :
    ambientCurve d t=(V d).value*curve d t*(V d).valueᴴ := by
  simp only [ambientCurve,curve,ExactMatrix.equal_sound h.ambientReference,
    ExactMatrix.equal_sound h.ambientTangent,encode_value,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem curve_trace {d : Data} (h : Tests d) (t : ℝ) : Matrix.trace (curve d t)=1 := by
  simp [curve,reference_trace h,tangent_trace h]
theorem curve_hermitian {d : Data} (h : Tests d) (t : ℝ) : (curve d t).IsHermitian := by
  rw [curve_selfAdjoint h t]
  exact selfAdjoint_isHermitian _

/-- Gershgorin supplies positivity on the entire declared closed interval. -/
theorem hermitian_posDef_of_row_lower {n : ℕ} (M : CMatrix (Fin n) (Fin n))
    (hM : M.IsHermitian)
    (hrow : ∀ i,(∑ j ∈ Finset.univ.erase i,‖M i j‖)<(M i i).re) : M.PosDef := by
  apply hM.posDef_iff_eigenvalues_pos.mpr
  intro k
  have he : Module.End.HasEigenvalue (Matrix.toLin' M) (hM.eigenvalues k : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨?_,?_⟩
    · apply Module.End.mem_eigenspace_iff.mpr
      simpa only [RCLike.real_smul_eq_coe_smul] using hM.mulVec_eigenvectorBasis k
    · intro hz
      apply hM.eigenvectorBasis.orthonormal.ne_zero k
      exact (WithLp.ofLp_eq_zero 2).mp hz
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall,dist_eq_norm] at hi
  have hre := Complex.abs_re_le_norm ((hM.eigenvalues k : ℂ)-M i i)
  have hdiff : (M i i).re-hM.eigenvalues k≤∑ j∈Finset.univ.erase i,‖M i j‖ := by
    have hh := le_trans (neg_le_abs (((hM.eigenvalues k : ℂ)-M i i).re))
      (hre.trans hi)
    simpa using hh
  linarith [hrow i]

theorem curve_positive_interval {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) : (curve d t).PosDef := by
  apply hermitian_posDef_of_row_lower _ (curve_hermitian h t)
  intro i
  have hr : (0 : ℝ)<d.radius := by exact_mod_cast h.radiusPositive
  have hs : (∑ j∈Finset.univ.erase i,‖curve d t i j‖)=
      |t| *(∑ j∈Finset.univ.erase i,(entryNorm d i j : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i≠j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [curve,reference_value h,Matrix.diagonal_apply,hij,norm_smul,
      Real.norm_eq_abs,entry_norm h]
  have he : (curve d t i i).re=(weight d i : ℝ)+t*((H d).value i i).re := by
    simp [curve,reference_value h,Complex.real_smul]
  have hdiag : -(d.radius : ℝ)*(entryNorm d i i : ℝ)≤t*((H d).value i i).re := by
    have ha := Complex.abs_re_le_norm ((H d).value i i)
    rw [entry_norm h] at ha
    have hbound : |t*((H d).value i i).re|≤
        (d.radius : ℝ)*(entryNorm d i i : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul ht ha (abs_nonneg _) (le_of_lt hr)
    simpa only [neg_mul] using (neg_le_neg hbound).trans (neg_abs_le _)
  have hsum0 : 0≤∑ j∈Finset.univ.erase i,(entryNorm d i j : ℝ) := by
    apply Finset.sum_nonneg
    intro j _; exact_mod_cast h.normsNonnegative i j
  have htotal : (∑ j : Fin (dimension d),(entryNorm d i j : ℝ))=
      (entryNorm d i i : ℝ)+(∑ j∈Finset.univ.erase i,(entryNorm d i j : ℝ)) := by
    exact (Finset.add_sum_erase Finset.univ (fun j => (entryNorm d i j : ℝ))
      (Finset.mem_univ i)).symm
  have hlo : (0 : ℝ)<(weight d i : ℝ)-
      (d.radius : ℝ)*(∑ j : Fin (dimension d),(entryNorm d i j : ℝ)) := by
    have hh := h.lowerPositive i
    rw [h.lowerFormula i] at hh
    exact_mod_cast hh
  rw [hs,he]
  have hh := mul_le_mul_of_nonneg_right ht hsum0
  rw [htotal] at hlo
  nlinarith

theorem curve_density_interval {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) : ∃ ρ : Density (Fin (dimension d)),
      ρ.matrix=curve d t ∧ ρ.matrix.PosDef :=
  ⟨⟨curve d t,(curve_positive_interval h t ht).posSemidef,curve_trace h t⟩,
    rfl,curve_positive_interval h t ht⟩

theorem modular_log_diagonal {d : Data} (h : Tests d) :
    supportedLog (A d).value=
      Matrix.diagonal (fun i => (Real.log (weight d i : ℝ) : ℂ)) := by
  rw [reference_value h,supportedLog,cfc_real_diagonal]

theorem slope_value {d : Data} (h : Tests d) :
    (Matrix.trace ((H d).value*(-supportedLog (A d).value))).re=
      logValue d.entropyDerivative := by
  rw [h.logarithm]
  simp only [canonicalLog,logValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [modular_log_diagonal h,ExactMatrix.equal_sound h.tangent]
  simp only [weight]
  rcases h.carrier with hn | hn
  all_goals
    rw [hn]
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,ExactMatrix.value,
      blockTangent,Matrix.diagonal_apply,rat_value]
    <;> ring

/-- Native CFC return on the actual noncommuting affine matrices. -/
theorem entropy_derivative {d : Data} (h : Tests d) :
    HasDerivAt (fun (t : ℝ) => vonNeumannEntropy (curve d t))
      (logValue d.entropyDerivative) 0 := by
  have hd := affine_entropy_hasDerivAt (referenceSA d h) (tangentSA d h)
    (reference_positive h) (reference_trace h) (tangent_trace h)
  simpa only [← curve_selfAdjoint h,referenceSA,tangentSA,slope_value h] using hd

theorem relative_zero {d : Data} (h : Tests d) : relativeEntropy (curve d 0) (A d).value=0 := by
  simp [curve,relativeEntropy_self]
theorem relative_derivative {d : Data} (h : Tests d) :
    HasDerivAt (fun (t : ℝ) => relativeEntropy (curve d t) (A d).value)
      (d.relativeDerivative : ℝ) 0 := by
  have hd := relativeEntropy_hasDerivAt_zero
    (fun (t : ℝ) => referenceSA d h+t • tangentSA d h) (tangentSA d h) 0
    (affine_hasDerivAt _ _) (by simpa using reference_positive h)
    (by simpa using congrArg Complex.re (tangent_trace h))
  simpa [← curve_selfAdjoint h,h.relativeDerivative] using hd
theorem relative_remainder {d : Data} (h : Tests d) :
    (fun (t : ℝ) => relativeEntropy (curve d t) (A d).value) =o[𝓝 0] (fun (t : ℝ) => t) := by
  have hd := relative_derivative h
  rw [h.relativeDerivative] at hd
  simpa [curve,relativeEntropy_self] using hasDerivAt_iff_isLittleO.mp hd
theorem increment_identity {d : Data} (h : Tests d) (t : ℝ) :
    vonNeumannEntropy (curve d t)-vonNeumannEntropy (A d).value+
      (Matrix.trace ((curve d t-(A d).value)*supportedLog (A d).value)).re+
      relativeEntropy (curve d t) (A d).value=0 := by
  have hh := entropy_increment_identity (curve d t) (A d).value
    (curve_hermitian h t) (reference_positive h).1
  linarith

theorem isometry {d : Data} (h : Tests d) : IsEncoding (V d).value :=
  ExactMatrix.isometry_sound h.isometry
theorem projector_value {d : Data} (h : Tests d) :
    (P d).value=(V d).value*(V d).valueᴴ := by
  simpa only [ExactMatrix.value_mul,ExactMatrix.value_adjoint] using
    ExactMatrix.equal_sound h.projector
theorem projector_idempotent {d : Data} (h : Tests d) : (P d).value*(P d).value=(P d).value := by
  rw [projector_value h]
  calc
    _ = (V d).value*((V d).valueᴴ*(V d).value)*(V d).valueᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [isometry h]; simp
theorem tangent_fixed_support {d : Data} (h : Tests d) :
    (P d).value*(ambientH d).value*(P d).value=(ambientH d).value := by
  rw [projector_value h,ExactMatrix.equal_sound h.ambientTangent,encode_value]
  calc
    _ = (V d).value*((V d).valueᴴ*(V d).value)*(H d).value*
        ((V d).valueᴴ*(V d).value)*(V d).valueᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [isometry h]; simp only [Matrix.mul_one,Matrix.one_mul]
theorem ambient_entropy {d : Data} (h : Tests d) (t : ℝ) :
    vonNeumannEntropy (ambientCurve d t)=vonNeumannEntropy (curve d t) := by
  rw [ambient_curve h]
  exact vonNeumannEntropy_isometry _ (isometry h) _ (curve_hermitian h t)
theorem ambient_entropy_derivative {d : Data} (h : Tests d) :
    HasDerivAt (fun (t : ℝ) => vonNeumannEntropy (ambientCurve d t))
      (logValue d.entropyDerivative) 0 := by
  have he : (fun (t : ℝ) => vonNeumannEntropy (ambientCurve d t))=
      (fun (t : ℝ) => vonNeumannEntropy (curve d t)) := funext (ambient_entropy h)
  rw [he]; exact entropy_derivative h
theorem ambient_modular_pair {d : Data} (h : Tests d) :
    (Matrix.trace ((ambientH d).value*(-supportedLog (ambientA d).value))).re=
      logValue d.entropyDerivative := by
  rw [ExactMatrix.equal_sound h.ambientReference,ExactMatrix.equal_sound h.ambientTangent,
    encode_value,encode_value,encoded_modular_pair _ (isometry h) _ _ (reference_positive h).1]
  exact slope_value h
theorem ambient_relative {d : Data} (h : Tests d) (t : ℝ) :
    relativeEntropy (ambientCurve d t) (ambientA d).value=
      relativeEntropy (curve d t) (A d).value := by
  rw [ambient_curve h,ExactMatrix.equal_sound h.ambientReference,encode_value]
  exact relativeEntropy_isometry _ (isometry h) _ _
    (curve_hermitian h t) (reference_positive h).1
theorem ambient_relative_derivative {d : Data} (h : Tests d) :
    HasDerivAt (fun (t : ℝ) => relativeEntropy (ambientCurve d t) (ambientA d).value) 0 0 := by
  have he : (fun (t : ℝ) => relativeEntropy (ambientCurve d t) (ambientA d).value)=
      (fun (t : ℝ) => relativeEntropy (curve d t) (A d).value) := funext (ambient_relative h)
  rw [he]
  simpa [h.relativeDerivative] using relative_derivative h

theorem ambient_charpoly {d : Data} (h : Tests d) (t : ℝ) :
    (ambientCurve d t).charpoly=(Polynomial.X : Polynomial ℂ)^2*(curve d t).charpoly := by
  rw [ambient_curve h]
  have hh := Matrix.charpoly_mul_comm_of_le ((V d).value*curve d t) (V d).valueᴴ
    (show Fintype.card (Fin (dimension d))≤Fintype.card (Fin (dimension d+2)) by simp)
  have he : (V d).valueᴴ*((V d).value*curve d t)=curve d t := by
    rw [← Matrix.mul_assoc,isometry h,Matrix.one_mul]
  simpa only [Fintype.card_fin,Nat.add_sub_cancel_left,he] using hh

/-- Unnormalized control retains its actual input matrix. -/
theorem unnormalized_value {d : Data} (h : Tests d) :
    (E.view (dimension d) (dimension d) d.unnormalized.tangent).value=
      (1 : CMatrix (Fin (dimension d)) (Fin (dimension d))) := by
  simpa only [ExactMatrix.value_identity] using ExactMatrix.equal_sound h.unnormalized
def identitySA (n : ℕ) : SelfAdjointMatrix (Fin n) := ⟨1,Matrix.isHermitian_one⟩
theorem unnormalized_derivative {d : Data} (h : Tests d) :
    HasDerivAt (fun (t : ℝ) => vonNeumannEntropy ((A d).value+t •
      (E.view (dimension d) (dimension d) d.unnormalized.tangent).value))
      (-(Matrix.trace (supportedLog (A d).value)).re+(d.unnormalized.correction : ℝ)) 0 := by
  have hd := entropy_hasDerivAt (fun (t : ℝ) => referenceSA d h+t • identitySA (dimension d))
    (identitySA (dimension d)) 0 (affine_hasDerivAt _ _)
    (by simpa using reference_positive h)
  simpa [unnormalized_value h,referenceSA,identitySA,h.correction] using hd

theorem boundary_reference_value {d : Data} (h : Tests d) :
    (E.view 2 2 d.boundary.reference).value=EntropyControl.boundaryMatrix 0 := by
  rw [ExactMatrix.equal_sound h.boundaryReference,diagonal_value]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [EntropyControl.boundaryMatrix,EntropyControl.boundaryProbability]
theorem boundary_tangent_value {d : Data} (h : Tests d) :
    (E.view 2 2 d.boundary.tangent).value=EntropyControl.boundaryTangent := by
  rw [ExactMatrix.equal_sound h.boundaryTangent,diagonal_value]
  ext i j; fin_cases i <;> fin_cases j <;> simp [EntropyControl.boundaryTangent]
theorem boundary_curve_value {d : Data} (h : Tests d) (t : ℝ) :
    (E.view 2 2 d.boundary.reference).value+t • (E.view 2 2 d.boundary.tangent).value=
      EntropyControl.boundaryMatrix t := by
  rw [boundary_reference_value h,boundary_tangent_value h]
  exact (EntropyControl.boundaryMatrix_affine t).symm
theorem boundary_no_finite_derivative {d : Data} (h : Tests d) (s : ℝ) :
    ¬ HasDerivWithinAt (fun (t : ℝ) => vonNeumannEntropy
      ((E.view 2 2 d.boundary.reference).value+t • (E.view 2 2 d.boundary.tangent).value))
        s (Set.Ioi 0) 0 := by
  simp_rw [boundary_curve_value h]
  exact EntropyControl.boundaryEntropy_no_finite_right_derivative s
theorem boundary_diverges {d : Data} (h : Tests d) :
    Filter.Tendsto (deriv (fun (t : ℝ) => vonNeumannEntropy
      ((E.view 2 2 d.boundary.reference).value+t • (E.view 2 2 d.boundary.tangent).value)))
      (𝓝[>] 0) Filter.atTop := by
  simp_rw [boundary_curve_value h]
  exact EntropyControl.boundaryEntropy_deriv_tendsto_atTop
theorem boundary_pairing {d : Data} (h : Tests d) :
    (Matrix.trace ((E.view 2 2 d.boundary.tangent).value*
      (-supportedLog (E.view 2 2 d.boundary.reference).value))).re=
        (d.boundary.supportedPairing : ℝ) := by
  rw [boundary_reference_value h,boundary_tangent_value h,h.boundaryPairing]
  simpa using EntropyControl.boundary_endpoint_modular_pairing

end
end SixBirdsQGGR.Certificate.EntropyVariationRecord

/-! Complete algebraic spectral return. The repeated-reference branch retains
the source's signed t ordering, which may swap the two roots for negative t.
Neither ordering nor distinctness is required by the characteristic polynomial
or by the existing CFC entropy theorem. -/
namespace SixBirdsQGGR.Certificate.EntropyVariationRecord
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology Asymptotics EntropyVariation

def lambdaPlus (p q m t : ℝ) : ℝ :=
  if p=q then p+Real.sqrt (1+m^2)*t else
    (p+q+Real.sqrt ((p-q+2*t)^2+4*m^2*t^2))/2
def lambdaMinus (p q m t : ℝ) : ℝ :=
  if p=q then p-Real.sqrt (1+m^2)*t else
    (p+q-Real.sqrt ((p-q+2*t)^2+4*m^2*t^2))/2
def algebraicValue (p : ℕ → ℝ) (m t : ℝ) (i : ℕ) : ℝ :=
  if i=0 then lambdaPlus (p 0) (p 1) m t else
    if i=1 then lambdaMinus (p 0) (p 1) m t else p i
def spectralValue (d : Data) (t : ℝ) (i : Fin (dimension d)) : ℝ :=
  algebraicValue (fun j => (d.weights.getD j 0 : ℝ)) (magnitude d : ℝ) t i.val
def ambientSpectralValue (d : Data) (t : ℝ) (i : Fin (dimension d+2)) : ℝ :=
  if i.val<dimension d then
    algebraicValue (fun j => (d.weights.getD j 0 : ℝ)) (magnitude d : ℝ) t i.val else 0
def spectralEntropy (d : Data) (t : ℝ) : ℝ :=
  -∑ i : Fin (dimension d),spectralValue d t i*Real.log (spectralValue d t i)
def spectralRelativeEntropy (d : Data) (t : ℝ) : ℝ :=
  -spectralEntropy d t-(Matrix.trace (curve d t*supportedLog (A d).value)).re

/-- The independently verified norm gives the exact discriminant coefficient. -/
theorem coupling_square {d : Data} (h : Tests d) :
    (coupling d).value*star (coupling d).value=((magnitude d : ℝ) : ℂ)^2 := by
  have hn : 2≤dimension d := by rcases h.carrier with hh | hh <;> omega
  let i : Fin (dimension d) := ⟨0,by omega⟩
  let j : Fin (dimension d) := ⟨1,by omega⟩
  have hh := congrArg ExactScalar.value (h.normsSquare i j)
  simpa [H,E.view,ExpectationRecord.view,coupling,i,j,entryNorm,rat_value,
    ExactScalar.value_mul,ExactScalar.value_conj] using hh

theorem algebraic_pair_factor (p q m t : ℝ) (z : ℂ) :
    (z-(lambdaPlus p q m t : ℂ))*(z-(lambdaMinus p q m t : ℂ))=
      (z-((p+t : ℝ) : ℂ))*(z-((q-t : ℝ) : ℂ))-(t : ℂ)^2*(m : ℂ)^2 := by
  by_cases hp : p=q
  · have hsR : (Real.sqrt (1+m^2))^2=1+m^2 := Real.sq_sqrt (by positivity)
    have hs : (Real.sqrt (1+m^2) : ℂ)^2=(1+m^2 : ℝ) := by exact_mod_cast hsR
    simp only [lambdaPlus,lambdaMinus,if_pos hp]
    rw [← hp]
    push_cast at hs ⊢
    linear_combination -(t : ℂ)^2*hs
  · have hsR : (Real.sqrt ((p-q+2*t)^2+4*m^2*t^2))^2=
        (p-q+2*t)^2+4*m^2*t^2 := Real.sq_sqrt (by positivity)
    have hs : (Real.sqrt ((p-q+2*t)^2+4*m^2*t^2) : ℂ)^2=
        (((p-q+2*t)^2+4*m^2*t^2 : ℝ) : ℂ) := by exact_mod_cast hsR
    simp only [lambdaPlus,lambdaMinus,if_neg hp]
    push_cast at hs ⊢
    linear_combination -(1/4 : ℂ)*hs

def nativeBlock (n : ℕ) (p : ℕ → ℝ) (u : ℂ) (t : ℝ) : CMatrix (Fin n) (Fin n) :=
  fun i j => if i=j then
    ((p i.val : ℂ)+(if i.val=0 then (t : ℂ) else if i.val=1 then -(t : ℂ) else 0))
  else if i.val=0 ∧ j.val=1 then (t : ℂ)*u
  else if i.val=1 ∧ j.val=0 then (t : ℂ)*star u else 0

theorem curve_nativeBlock {d : Data} (h : Tests d) (t : ℝ) :
    curve d t=nativeBlock (dimension d) (fun j => (d.weights.getD j 0 : ℝ))
      (coupling d).value t := by
  rw [curve,reference_value h,ExactMatrix.equal_sound h.tangent]
  ext i j
  simp only [nativeBlock,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply,
    ExactMatrix.value,blockTangent,Complex.real_smul]
  split_ifs <;> simp_all [rat_value,weight,ExactScalar.value_conj] <;> omega

theorem nativeBlock_charpoly_two (p : ℕ → ℝ) (u : ℂ) (m t : ℝ)
    (hu : u*star u=(m : ℂ)^2) :
    (nativeBlock 2 p u t).charpoly=
      ∏ i : Fin 2,(Polynomial.X-Polynomial.C (algebraicValue p m t i.val : ℂ)) := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly,Matrix.det_fin_two]
  have he := algebraic_pair_factor (p 0) (p 1) m t z
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  norm_num only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.val_zero,Fin.val_succ,
    algebraicValue,mul_one]
  simp only [↓reduceIte]
  rw [he]
  simp [nativeBlock,Matrix.scalar,Matrix.diagonal_apply]
  push_cast
  change u * (starRingEnd ℂ) u = (m : ℂ)^2 at hu
  linear_combination -(t : ℂ)^2*hu

theorem nativeBlock_charpoly_three (p : ℕ → ℝ) (u : ℂ) (m t : ℝ)
    (hu : u*star u=(m : ℂ)^2) :
    (nativeBlock 3 p u t).charpoly=
      ∏ i : Fin 3,(Polynomial.X-Polynomial.C (algebraicValue p m t i.val : ℂ)) := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly,Matrix.det_fin_three]
  have he := algebraic_pair_factor (p 0) (p 1) m t z
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  norm_num only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.val_zero,Fin.val_succ,
    algebraicValue,mul_one]
  simp only [↓reduceIte]
  rw [← mul_assoc,he]
  simp [nativeBlock,Matrix.scalar,Matrix.diagonal_apply]
  push_cast
  change u * (starRingEnd ℂ) u = (m : ℂ)^2 at hu
  linear_combination -(t : ℂ)^2*(z-(p 2 : ℂ))*hu

theorem nativeBlock_charpoly (n : ℕ) (hn : n=2 ∨ n=3)
    (p : ℕ → ℝ) (u : ℂ) (m t : ℝ) (hu : u*star u=(m : ℂ)^2) :
    (nativeBlock n p u t).charpoly=
      ∏ i : Fin n,(Polynomial.X-Polynomial.C (algebraicValue p m t i.val : ℂ)) := by
  rcases hn with rfl | rfl
  · exact nativeBlock_charpoly_two p u m t hu
  · exact nativeBlock_charpoly_three p u m t hu

/-- All roots with multiplicity, including repeated and spectator roots. -/
theorem source_charpoly {d : Data} (h : Tests d) (t : ℝ) :
    (curve d t).charpoly=
      ∏ i : Fin (dimension d),(Polynomial.X-Polynomial.C (spectralValue d t i : ℂ)) := by
  rw [curve_nativeBlock h]
  exact nativeBlock_charpoly _ h.carrier _ _ _ _ (coupling_square h)

theorem ambient_charpoly_complete {d : Data} (h : Tests d) (t : ℝ) :
    (ambientCurve d t).charpoly=
      ∏ i : Fin (dimension d+2),
        (Polynomial.X-Polynomial.C (ambientSpectralValue d t i : ℂ)) := by
  rw [ambient_charpoly h,source_charpoly h]
  simp only [spectralValue,ambientSpectralValue]
  rcases h.carrier with hn | hn
  all_goals
    rw [hn]
    simp [Fin.prod_univ_succ,algebraicValue]
    ring

theorem source_roots {d : Data} (h : Tests d) (t : ℝ) :
    (curve d t).charpoly.roots=
      Multiset.map (fun i => (spectralValue d t i : ℂ)) Finset.univ.val := by
  rw [source_charpoly h,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
theorem ambient_roots {d : Data} (h : Tests d) (t : ℝ) :
    (ambientCurve d t).charpoly.roots=
      Multiset.map (fun i => (ambientSpectralValue d t i : ℂ)) Finset.univ.val := by
  rw [ambient_charpoly_complete h,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

/-- The sum in the Python certificate is proved equal to the actual CFC
entropy, rather than introduced as a substitute definition of that entropy. -/
theorem spectralEntropy_native {d : Data} (h : Tests d) (t : ℝ) :
    vonNeumannEntropy (curve d t)=spectralEntropy d t :=
  vonNeumannEntropy_of_charpoly _ (curve_hermitian h t) _ (source_charpoly h t)
theorem ambient_spectralEntropy_native {d : Data} (h : Tests d) (t : ℝ) :
    vonNeumannEntropy (ambientCurve d t)=
      -∑ i : Fin (dimension d+2),ambientSpectralValue d t i*
        Real.log (ambientSpectralValue d t i) := by
  apply vonNeumannEntropy_of_charpoly
  · rw [ambient_curve h]
    exact Matrix.isHermitian_mul_mul_conjTranspose _ (curve_hermitian h t)
  · exact ambient_charpoly_complete h t
theorem spectralEntropy_derivative {d : Data} (h : Tests d) :
    HasDerivAt (spectralEntropy d) (logValue d.entropyDerivative) 0 := by
  have he : spectralEntropy d=(fun (t : ℝ) => vonNeumannEntropy (curve d t)) :=
    funext (fun (t : ℝ) => (spectralEntropy_native h t).symm)
  rw [he]; exact entropy_derivative h
theorem spectralRelativeEntropy_native {d : Data} (h : Tests d) (t : ℝ) :
    relativeEntropy (curve d t) (A d).value=spectralRelativeEntropy d t := by
  rw [relativeEntropy_identity _ _ (curve_hermitian h t),spectralEntropy_native h]
  rfl
theorem spectralRelativeEntropy_zero {d : Data} (h : Tests d) :
    spectralRelativeEntropy d 0=0 := by
  rw [← spectralRelativeEntropy_native h]
  exact relative_zero h
theorem spectralRelativeEntropy_derivative {d : Data} (h : Tests d) :
    HasDerivAt (spectralRelativeEntropy d) (d.relativeDerivative : ℝ) 0 := by
  have he : spectralRelativeEntropy d=
      (fun (t : ℝ) => relativeEntropy (curve d t) (A d).value) :=
    funext (fun (t : ℝ) => (spectralRelativeEntropy_native h t).symm)
  rw [he]; exact relative_derivative h
theorem spectral_increment_identity {d : Data} (h : Tests d) (t : ℝ) :
    spectralEntropy d t-spectralEntropy d 0+
      (Matrix.trace ((curve d t-(A d).value)*supportedLog (A d).value)).re+
      spectralRelativeEntropy d t=0 := by
  have hh := increment_identity h t
  rw [spectralEntropy_native h,spectralRelativeEntropy_native h] at hh
  have hz := spectralEntropy_native h 0
  simp only [curve,zero_smul,add_zero] at hz
  rw [hz] at hh
  exact hh

theorem ambient_rank_interval {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) : (ambientCurve d t).rank=dimension d := by
  rw [ambient_curve h,matrix_rank_isometric_sandwich _ (isometry h),
    Matrix.rank_of_isUnit _ (curve_positive_interval h t ht).isUnit]
  simp

/-- Pointwise statement identifying every cast view with the decoded sparse
matrix, before any analytic theorem is applied. -/
theorem view_matrix_entry (M : SparseData) (m n : ℕ) (hr : M.rows=m) (hc : M.columns=n)
    (i : Fin m) (j : Fin n) :
    (E.view m n M).value i j=M.matrix
      ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ := rfl

theorem family_noncommuting {d : Data} (h : Tests d) (hf : d.family=.noncommuting) :
    (A d).value*(H d).value≠(H d).value*(A d).value ∧
      ∃ i j : Fin (dimension d),i≠j ∧ weight d i=weight d j := by
  have hh := h.family
  rw [FamilyTests,hf] at hh
  refine ⟨?_,hh.2⟩
  intro he
  have hx := ExactMatrix.equal_complete (A := ExactMatrix.mul (A d) (H d))
    (B := ExactMatrix.mul (H d) (A d)) (by simpa only [ExactMatrix.value_mul] using he)
  rw [hh.1] at hx
  contradiction
theorem family_commuting {d : Data} (h : Tests d) (hf : d.family=.commuting) :
    (A d).value*(H d).value=(H d).value*(A d).value := by
  have hh := h.family
  rw [FamilyTests,hf] at hh
  simpa only [ExactMatrix.value_mul] using ExactMatrix.equal_sound hh
theorem family_flat {d : Data} (h : Tests d) (hf : d.family=.flat) :
    ∀ i j : Fin (dimension d),weight d i=weight d j := by
  have hh := h.family
  simpa only [FamilyTests,hf] using hh

theorem flat_stationary {d : Data} (h : Tests d) (hf : d.family=.flat) :
    HasDerivAt (fun (t : ℝ) => vonNeumannEntropy (curve d t)) 0 0 := by
  have hn : 2≤dimension d := by rcases h.carrier with hh | hh <;> omega
  have he := family_flat h hf ⟨0,by omega⟩ ⟨1,by omega⟩
  have hv : logValue d.entropyDerivative=0 := by
    rw [h.logarithm]
    simp only [weight] at he
    simp only [canonicalLog,logValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [he]
    simp
  simpa only [hv] using entropy_derivative h

theorem spectralValue_positive_interval {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) (i : Fin (dimension d)) : 0<spectralValue d t i := by
  let hM := curve_hermitian h t
  have he := hM.roots_charpoly_eq_eigenvalues
  rw [source_roots h] at he
  have hm : (spectralValue d t i : ℂ)∈
      Multiset.map (fun j => (spectralValue d t j : ℂ)) Finset.univ.val := by
    exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  rw [he] at hm
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  have hr : hM.eigenvalues j=spectralValue d t i := by
    simpa only [Function.comp_apply,Complex.ofReal_re] using congrArg Complex.re hj
  rw [← hr]
  exact (curve_positive_interval h t ht).eigenvalues_pos j

theorem ambient_kernel_dimension {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) : matrixNullity (ambientCurve d t)=2 := by
  rw [matrix_nullity_eq_sub_rank,ambient_rank_interval h t ht]
  simp

theorem ambient_zero_roots_exact {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) (i : Fin (dimension d+2)) :
    ambientSpectralValue d t i=0 ↔ dimension d ≤ i.val := by
  by_cases hi : i.val<dimension d
  · have hp := spectralValue_positive_interval h t ht ⟨i.val,hi⟩
    change 0<algebraicValue (fun j => (d.weights.getD j 0 : ℝ)) (magnitude d : ℝ) t i.val at hp
    simpa only [ambientSpectralValue,if_pos hi,not_le.mpr hi,iff_false] using ne_of_gt hp
  · simp [ambientSpectralValue,hi,le_of_not_gt hi]

theorem ambient_curve_fixed_support {d : Data} (h : Tests d) (t : ℝ) :
    (P d).value*ambientCurve d t*(P d).value=ambientCurve d t := by
  rw [projector_value h,ambient_curve h]
  calc
    _ = (V d).value*((V d).valueᴴ*(V d).value)*curve d t*
        ((V d).valueᴴ*(V d).value)*(V d).valueᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [isometry h]; simp only [Matrix.mul_one,Matrix.one_mul]

theorem log_arguments_positive {d : Data} (h : Tests d) :
    ∀ pair∈d.entropyDerivative.logs,(0 : ℝ)<pair.2 := by
  have hn : 2≤dimension d := by rcases h.carrier with hh | hh <;> omega
  have hp0 := h.weightsPositive ⟨0,by omega⟩
  have hp1 := h.weightsPositive ⟨1,by omega⟩
  rw [h.logarithm]
  intro pair hp
  simp only [canonicalLog,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact_mod_cast hp0
  · exact_mod_cast hp1

theorem relative_nonnegative_interval {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) : 0≤relativeEntropy (curve d t) (A d).value := by
  let rho : Density (Fin (dimension d)) :=
    ⟨curve d t,(curve_positive_interval h t ht).posSemidef,curve_trace h t⟩
  let sigma : Density (Fin (dimension d)) :=
    ⟨(A d).value,(reference_positive h).posSemidef,reference_trace h⟩
  exact relativeEntropy_nonneg rho sigma (reference_positive h)

theorem ambient_density_interval {d : Data} (h : Tests d) (t : ℝ)
    (ht : |t|≤(d.radius : ℝ)) : ∃ ρ : Density (Fin (dimension d+2)),
      ρ.matrix=ambientCurve d t := by
  rw [ambient_curve h]
  refine ⟨⟨_,?_,?_⟩,rfl⟩
  · exact (curve_positive_interval h t ht).posSemidef.mul_mul_conjTranspose_same _
  · rw [encoding_trace _ (isometry h),curve_trace h]

theorem ambient_supported_log {d : Data} (h : Tests d) :
    supportedLog (ambientA d).value=(V d).value*
      Matrix.diagonal (fun i => (Real.log (weight d i : ℝ) : ℂ))*(V d).valueᴴ := by
  rw [ExactMatrix.equal_sound h.ambientReference,encode_value,
    supportedLog_isometry _ (isometry h) _ (reference_positive h).1,modular_log_diagonal h]

theorem ambient_relative_remainder {d : Data} (h : Tests d) :
    (fun (t : ℝ) => relativeEntropy (ambientCurve d t) (ambientA d).value) =o[𝓝 0] (fun (t : ℝ) => t) := by
  have he : (fun (t : ℝ) => relativeEntropy (ambientCurve d t) (ambientA d).value)=
      (fun (t : ℝ) => relativeEntropy (curve d t) (A d).value) := funext (ambient_relative h)
  rw [he]; exact relative_remainder h

theorem unnormalized_entropy_sum {d : Data} (h : Tests d) (t : ℝ) :
    vonNeumannEntropy ((A d).value+t •
      (E.view (dimension d) (dimension d) d.unnormalized.tangent).value)=
      -∑ i : Fin (dimension d),((weight d i : ℝ)+t)*Real.log ((weight d i : ℝ)+t) := by
  rw [unnormalized_value h,reference_value h]
  have he : Matrix.diagonal (fun i => ((weight d i : ℝ) : ℂ))+
      t • (1 : CMatrix (Fin (dimension d)) (Fin (dimension d)))=
        Matrix.diagonal (fun i => (((weight d i : ℝ)+t : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij,Complex.real_smul]
  rw [he,vonNeumannEntropy_diagonal]

theorem unnormalized_missing_trace_detected {d : Data} (h : Tests d) :
    ¬ HasDerivAt (fun (t : ℝ) => vonNeumannEntropy ((A d).value+t •
      (E.view (dimension d) (dimension d) d.unnormalized.tangent).value))
        (-(Matrix.trace (supportedLog (A d).value)).re) 0 := by
  intro hwrong
  have he := (unnormalized_derivative h).unique hwrong
  rw [h.correction] at he
  have hn : dimension d≠0 := by rcases h.carrier with hh | hh <;> omega
  have hnR : (dimension d : ℝ)≠0 := Nat.cast_ne_zero.mpr hn
  exact hnR (by push_cast at he; linarith)

theorem unnormalized_actual_pairing {d : Data} (h : Tests d) :
    (Matrix.trace ((E.view (dimension d) (dimension d) d.unnormalized.tangent).value*
      (-supportedLog (A d).value))).re= -(Matrix.trace (supportedLog (A d).value)).re := by
  rw [unnormalized_value h]
  simp

theorem unnormalized_actual_pairing_not_derivative {d : Data} (h : Tests d) :
    ¬ HasDerivAt (fun (t : ℝ) => vonNeumannEntropy ((A d).value+t •
      (E.view (dimension d) (dimension d) d.unnormalized.tangent).value))
        (Matrix.trace ((E.view (dimension d) (dimension d) d.unnormalized.tangent).value*
          (-supportedLog (A d).value))).re 0 := by
  rw [unnormalized_actual_pairing h]
  exact unnormalized_missing_trace_detected h

theorem check_sound {d : Data} (h : check d=true) : Tests d := (check_iff d).mp h
theorem check_complete {d : Data} (h : Tests d) : check d=true := (check_iff d).mpr h
theorem decode_sound {j : Lean.Json} {d : Data} (h : decode? j=some d) : Denotes j d :=
  (decode_iff j d).mp h
theorem decode_complete {j : Lean.Json} {d : Data} (h : Denotes j d) : decode? j=some d :=
  (decode_iff j d).mpr h

/-- End-to-end producer for every declared structured Json, not an assumed
target record. The additional primitive tests are retained in the result so
the precise admission restriction is visible to consumers. -/
theorem accepts_native {j : Lean.Json} (hj : accepts j=true) :
    ∃ d,Denotes j d ∧ Tests d ∧
      (∀ t : ℝ,|t|≤(d.radius : ℝ) → (curve d t).PosDef) ∧
      HasDerivAt (fun (t : ℝ) => vonNeumannEntropy (curve d t)) (logValue d.entropyDerivative) 0 ∧
      HasDerivAt (fun (t : ℝ) => vonNeumannEntropy (ambientCurve d t)) (logValue d.entropyDerivative) 0 ∧
      HasDerivAt (fun (t : ℝ) => relativeEntropy (curve d t) (A d).value) 0 0 ∧
      (∀ t : ℝ,(curve d t).charpoly=
        ∏ i : Fin (dimension d),(Polynomial.X-Polynomial.C (spectralValue d t i : ℂ))) ∧
      (∀ t : ℝ,(ambientCurve d t).charpoly=
        ∏ i : Fin (dimension d+2),
          (Polynomial.X-Polynomial.C (ambientSpectralValue d t i : ℂ))) := by
  obtain ⟨d,hd,h⟩ := (accepts_iff j).mp hj
  refine ⟨d,hd,h,(fun t ht => curve_positive_interval h t ht),entropy_derivative h,
    ambient_entropy_derivative h,?_,source_charpoly h,ambient_charpoly_complete h⟩
  simpa [h.relativeDerivative] using relative_derivative h

end
end SixBirdsQGGR.Certificate.EntropyVariationRecord

/- P4855 STATIC SOURCE TRANSCRIPTION ONLY. No Lean/axiom or byte-parser acceptance. -/
namespace SixBirdsQGGR.Certificate.EntropyVariationRecord.Original
open Lean

/- JSON path: noncommuting/reference -/
def matrix0 : SparseData := ⟨3,3,[⟨0,0,⟨((1 : ℚ)/2),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨((1 : ℚ)/4),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨((1 : ℚ)/4),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix0 : Json := Json.mkObj [("shape",.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1/2",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1/4",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1/4",.str "0",.str "0",.str "0"]]])]
theorem matrix0_decodes : matrix? rawMatrix0 = some matrix0 := by decide +kernel

/- JSON path: noncommuting/tangent -/
def matrix1 : SparseData := ⟨3,3,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,1,⟨(0 : ℚ),(0 : ℚ),((1 : ℚ)/2),(0 : ℚ)⟩⟩,⟨1,0,⟨(0 : ℚ),(0 : ℚ),((-1 : ℚ)/2),(0 : ℚ)⟩⟩,⟨1,1,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix1 : Json := Json.mkObj [("shape",.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨1,0⟩,.arr #[.str "0",.str "0",.str "1/2",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "-1/2",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]]])]
theorem matrix1_decodes : matrix? rawMatrix1 = some matrix1 := by decide +kernel

/- JSON path: noncommuting/support_isometry -/
def matrix2 : SparseData := ⟨5,3,[⟨0,0,⟨((3 : ℚ)/5),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((4 : ℚ)/5),(0 : ℚ)⟩⟩]⟩
def rawMatrix2 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "3/5",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "4/5",.str "0"]]])]
theorem matrix2_decodes : matrix? rawMatrix2 = some matrix2 := by decide +kernel

/- JSON path: noncommuting/support_projector -/
def matrix3 : SparseData := ⟨5,5,[⟨0,0,⟨((9 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,3,⟨(0 : ℚ),(0 : ℚ),((-12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨3,3,⟨((16 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix3 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨5,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "9/25",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨3,0⟩,.arr #[.str "0",.str "0",.str "-12/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "12/25",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩,.arr #[.str "16/25",.str "0",.str "0",.str "0"]]])]
theorem matrix3_decodes : matrix? rawMatrix3 = some matrix3 := by decide +kernel

/- JSON path: noncommuting/ambient_reference -/
def matrix4 : SparseData := ⟨5,5,[⟨0,0,⟨((9 : ℚ)/50),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,3,⟨(0 : ℚ),(0 : ℚ),((-6 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,1,⟨((1 : ℚ)/4),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨((1 : ℚ)/4),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((6 : ℚ)/25),(0 : ℚ)⟩⟩,⟨3,3,⟨((8 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix4 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨5,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "9/50",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨3,0⟩,.arr #[.str "0",.str "0",.str "-6/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1/4",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1/4",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "6/25",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩,.arr #[.str "8/25",.str "0",.str "0",.str "0"]]])]
theorem matrix4_decodes : matrix? rawMatrix4 = some matrix4 := by decide +kernel

/- JSON path: noncommuting/ambient_tangent -/
def matrix5 : SparseData := ⟨5,5,[⟨0,0,⟨((9 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,1,⟨(0 : ℚ),(0 : ℚ),((3 : ℚ)/10),(0 : ℚ)⟩⟩,⟨0,3,⟨(0 : ℚ),(0 : ℚ),((-12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,0,⟨(0 : ℚ),(0 : ℚ),((-3 : ℚ)/10),(0 : ℚ)⟩⟩,⟨1,1,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,3,⟨((-2 : ℚ)/5),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨3,1,⟨((-2 : ℚ)/5),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,3,⟨((16 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix5 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨5,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "9/25",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨1,0⟩,.arr #[.str "0",.str "0",.str "3/10",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨3,0⟩,.arr #[.str "0",.str "0",.str "-12/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "-3/10",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨3,0⟩,.arr #[.str "-2/5",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "12/25",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨1,0⟩,.arr #[.str "-2/5",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩,.arr #[.str "16/25",.str "0",.str "0",.str "0"]]])]
theorem matrix5_decodes : matrix? rawMatrix5 = some matrix5 := by decide +kernel

/- JSON path: noncommuting/unnormalized_control/tangent -/
def matrix6 : SparseData := ⟨3,3,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix6 : Json := Json.mkObj [("shape",.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix6_decodes : matrix? rawMatrix6 = some matrix6 := by decide +kernel

/- JSON path: noncommuting/changing_support_control/reference -/
def matrix7 : SparseData := ⟨2,2,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix7 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix7_decodes : matrix? rawMatrix7 = some matrix7 := by decide +kernel

/- JSON path: noncommuting/changing_support_control/tangent -/
def matrix8 : SparseData := ⟨2,2,[⟨0,0,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix8 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix8_decodes : matrix? rawMatrix8 = some matrix8 := by decide +kernel

/- JSON path: flat/reference -/
def matrix9 : SparseData := ⟨3,3,[⟨0,0,⟨((1 : ℚ)/3),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨((1 : ℚ)/3),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨((1 : ℚ)/3),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix9 : Json := Json.mkObj [("shape",.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1/3",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1/3",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1/3",.str "0",.str "0",.str "0"]]])]
theorem matrix9_decodes : matrix? rawMatrix9 = some matrix9 := by decide +kernel

/- JSON path: flat/tangent -/
def matrix10 : SparseData := ⟨3,3,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,1,⟨(0 : ℚ),(0 : ℚ),((1 : ℚ)/2),(0 : ℚ)⟩⟩,⟨1,0,⟨(0 : ℚ),(0 : ℚ),((-1 : ℚ)/2),(0 : ℚ)⟩⟩,⟨1,1,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix10 : Json := Json.mkObj [("shape",.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨1,0⟩,.arr #[.str "0",.str "0",.str "1/2",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "-1/2",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]]])]
theorem matrix10_decodes : matrix? rawMatrix10 = some matrix10 := by decide +kernel

/- JSON path: flat/support_isometry -/
def matrix11 : SparseData := ⟨5,3,[⟨0,0,⟨((3 : ℚ)/5),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((4 : ℚ)/5),(0 : ℚ)⟩⟩]⟩
def rawMatrix11 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "3/5",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "4/5",.str "0"]]])]
theorem matrix11_decodes : matrix? rawMatrix11 = some matrix11 := by decide +kernel

/- JSON path: flat/support_projector -/
def matrix12 : SparseData := ⟨5,5,[⟨0,0,⟨((9 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,3,⟨(0 : ℚ),(0 : ℚ),((-12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨3,3,⟨((16 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix12 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨5,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "9/25",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨3,0⟩,.arr #[.str "0",.str "0",.str "-12/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "12/25",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩,.arr #[.str "16/25",.str "0",.str "0",.str "0"]]])]
theorem matrix12_decodes : matrix? rawMatrix12 = some matrix12 := by decide +kernel

/- JSON path: flat/ambient_reference -/
def matrix13 : SparseData := ⟨5,5,[⟨0,0,⟨((3 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,3,⟨(0 : ℚ),(0 : ℚ),((-4 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,1,⟨((1 : ℚ)/3),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨((1 : ℚ)/3),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((4 : ℚ)/25),(0 : ℚ)⟩⟩,⟨3,3,⟨((16 : ℚ)/75),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix13 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨5,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "3/25",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨3,0⟩,.arr #[.str "0",.str "0",.str "-4/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1/3",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1/3",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "4/25",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩,.arr #[.str "16/75",.str "0",.str "0",.str "0"]]])]
theorem matrix13_decodes : matrix? rawMatrix13 = some matrix13 := by decide +kernel

/- JSON path: flat/ambient_tangent -/
def matrix14 : SparseData := ⟨5,5,[⟨0,0,⟨((9 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,1,⟨(0 : ℚ),(0 : ℚ),((3 : ℚ)/10),(0 : ℚ)⟩⟩,⟨0,3,⟨(0 : ℚ),(0 : ℚ),((-12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,0,⟨(0 : ℚ),(0 : ℚ),((-3 : ℚ)/10),(0 : ℚ)⟩⟩,⟨1,1,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,3,⟨((-2 : ℚ)/5),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,0,⟨(0 : ℚ),(0 : ℚ),((12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨3,1,⟨((-2 : ℚ)/5),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨3,3,⟨((16 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix14 : Json := Json.mkObj [("shape",.arr #[.num ⟨5,0⟩,.num ⟨5,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "9/25",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨1,0⟩,.arr #[.str "0",.str "0",.str "3/10",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨3,0⟩,.arr #[.str "0",.str "0",.str "-12/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "-3/10",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨3,0⟩,.arr #[.str "-2/5",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "12/25",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨1,0⟩,.arr #[.str "-2/5",.str "0",.str "0",.str "0"]],.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩,.arr #[.str "16/25",.str "0",.str "0",.str "0"]]])]
theorem matrix14_decodes : matrix? rawMatrix14 = some matrix14 := by decide +kernel

/- JSON path: flat/unnormalized_control/tangent -/
def matrix15 : SparseData := ⟨3,3,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,2,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix15 : Json := Json.mkObj [("shape",.arr #[.num ⟨3,0⟩,.num ⟨3,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix15_decodes : matrix? rawMatrix15 = some matrix15 := by decide +kernel

/- JSON path: flat/changing_support_control/reference -/
def matrix16 : SparseData := ⟨2,2,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix16 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix16_decodes : matrix? rawMatrix16 = some matrix16 := by decide +kernel

/- JSON path: flat/changing_support_control/tangent -/
def matrix17 : SparseData := ⟨2,2,[⟨0,0,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix17 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix17_decodes : matrix? rawMatrix17 = some matrix17 := by decide +kernel

/- JSON path: commuting/reference -/
def matrix18 : SparseData := ⟨2,2,[⟨0,0,⟨((3 : ℚ)/4),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨((1 : ℚ)/4),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix18 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "3/4",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1/4",.str "0",.str "0",.str "0"]]])]
theorem matrix18_decodes : matrix? rawMatrix18 = some matrix18 := by decide +kernel

/- JSON path: commuting/tangent -/
def matrix19 : SparseData := ⟨2,2,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix19 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]]])]
theorem matrix19_decodes : matrix? rawMatrix19 = some matrix19 := by decide +kernel

/- JSON path: commuting/support_isometry -/
def matrix20 : SparseData := ⟨4,2,[⟨0,0,⟨((3 : ℚ)/5),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,0,⟨(0 : ℚ),(0 : ℚ),((4 : ℚ)/5),(0 : ℚ)⟩⟩]⟩
def rawMatrix20 : Json := Json.mkObj [("shape",.arr #[.num ⟨4,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "3/5",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "4/5",.str "0"]]])]
theorem matrix20_decodes : matrix? rawMatrix20 = some matrix20 := by decide +kernel

/- JSON path: commuting/support_projector -/
def matrix21 : SparseData := ⟨4,4,[⟨0,0,⟨((9 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,2,⟨(0 : ℚ),(0 : ℚ),((-12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,0,⟨(0 : ℚ),(0 : ℚ),((12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨2,2,⟨((16 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix21 : Json := Json.mkObj [("shape",.arr #[.num ⟨4,0⟩,.num ⟨4,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "9/25",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨2,0⟩,.arr #[.str "0",.str "0",.str "-12/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "12/25",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "16/25",.str "0",.str "0",.str "0"]]])]
theorem matrix21_decodes : matrix? rawMatrix21 = some matrix21 := by decide +kernel

/- JSON path: commuting/ambient_reference -/
def matrix22 : SparseData := ⟨4,4,[⟨0,0,⟨((27 : ℚ)/100),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,2,⟨(0 : ℚ),(0 : ℚ),((-9 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,1,⟨((1 : ℚ)/4),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,0,⟨(0 : ℚ),(0 : ℚ),((9 : ℚ)/25),(0 : ℚ)⟩⟩,⟨2,2,⟨((12 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix22 : Json := Json.mkObj [("shape",.arr #[.num ⟨4,0⟩,.num ⟨4,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "27/100",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨2,0⟩,.arr #[.str "0",.str "0",.str "-9/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1/4",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "9/25",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "12/25",.str "0",.str "0",.str "0"]]])]
theorem matrix22_decodes : matrix? rawMatrix22 = some matrix22 := by decide +kernel

/- JSON path: commuting/ambient_tangent -/
def matrix23 : SparseData := ⟨4,4,[⟨0,0,⟨((9 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨0,2,⟨(0 : ℚ),(0 : ℚ),((-12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨1,1,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨2,0,⟨(0 : ℚ),(0 : ℚ),((12 : ℚ)/25),(0 : ℚ)⟩⟩,⟨2,2,⟨((16 : ℚ)/25),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix23 : Json := Json.mkObj [("shape",.arr #[.num ⟨4,0⟩,.num ⟨4,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "9/25",.str "0",.str "0",.str "0"]],.arr #[.num ⟨0,0⟩,.num ⟨2,0⟩,.arr #[.str "0",.str "0",.str "-12/25",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨0,0⟩,.arr #[.str "0",.str "0",.str "12/25",.str "0"]],.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩,.arr #[.str "16/25",.str "0",.str "0",.str "0"]]])]
theorem matrix23_decodes : matrix? rawMatrix23 = some matrix23 := by decide +kernel

/- JSON path: commuting/unnormalized_control/tangent -/
def matrix24 : SparseData := ⟨2,2,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix24 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix24_decodes : matrix? rawMatrix24 = some matrix24 := by decide +kernel

/- JSON path: commuting/changing_support_control/reference -/
def matrix25 : SparseData := ⟨2,2,[⟨0,0,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix25 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix25_decodes : matrix? rawMatrix25 = some matrix25 := by decide +kernel

/- JSON path: commuting/changing_support_control/tangent -/
def matrix26 : SparseData := ⟨2,2,[⟨0,0,⟨(-1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩,⟨1,1,⟨(1 : ℚ),(0 : ℚ),(0 : ℚ),(0 : ℚ)⟩⟩]⟩
def rawMatrix26 : Json := Json.mkObj [("shape",.arr #[.num ⟨2,0⟩,.num ⟨2,0⟩]),("entries",.arr #[.arr #[.num ⟨0,0⟩,.num ⟨0,0⟩,.arr #[.str "-1",.str "0",.str "0",.str "0"]],.arr #[.num ⟨1,0⟩,.num ⟨1,0⟩,.arr #[.str "1",.str "0",.str "0",.str "0"]]])]
theorem matrix26_decodes : matrix? rawMatrix26 = some matrix26 := by decide +kernel

def raw_noncommuting : Json := Json.mkObj [("schema_version",.num ⟨1,0⟩),("family",.str "noncommuting"),("reference",rawMatrix0),("tangent",rawMatrix1),("support_isometry",rawMatrix2),("support_projector",rawMatrix3),("radius",.str "1/64"),("diagonal_dominance_lower",.arr #[.str "61/128",.str "29/128",.str "1/4"]),("reference_weights",.arr #[.str "1/2",.str "1/4",.str "1/4"]),("ambient_reference",rawMatrix4),("ambient_tangent",rawMatrix5),("entropy_derivative",Json.mkObj [("constant",.str "0"),("logs",.arr #[.arr #[.str "-1",.str "1/2"],.arr #[.str "1",.str "1/4"]])]),("relative_entropy_derivative",.str "0"),("unnormalized_control",Json.mkObj [("tangent",rawMatrix6),("missing_trace_correction",.str "-3")]),("changing_support_control",Json.mkObj [("reference",rawMatrix7),("tangent",rawMatrix8),("right_entropy_derivative",.str "positive_infinity"),("supported_pairing",.str "0")])]

def raw_flat : Json := Json.mkObj [("schema_version",.num ⟨1,0⟩),("family",.str "flat"),("reference",rawMatrix9),("tangent",rawMatrix10),("support_isometry",rawMatrix11),("support_projector",rawMatrix12),("radius",.str "1/64"),("diagonal_dominance_lower",.arr #[.str "119/384",.str "119/384",.str "1/3"]),("reference_weights",.arr #[.str "1/3",.str "1/3",.str "1/3"]),("ambient_reference",rawMatrix13),("ambient_tangent",rawMatrix14),("entropy_derivative",Json.mkObj [("constant",.str "0"),("logs",.arr #[.arr #[.str "-1",.str "1/3"],.arr #[.str "1",.str "1/3"]])]),("relative_entropy_derivative",.str "0"),("unnormalized_control",Json.mkObj [("tangent",rawMatrix15),("missing_trace_correction",.str "-3")]),("changing_support_control",Json.mkObj [("reference",rawMatrix16),("tangent",rawMatrix17),("right_entropy_derivative",.str "positive_infinity"),("supported_pairing",.str "0")])]

def raw_commuting : Json := Json.mkObj [("schema_version",.num ⟨1,0⟩),("family",.str "commuting"),("reference",rawMatrix18),("tangent",rawMatrix19),("support_isometry",rawMatrix20),("support_projector",rawMatrix21),("radius",.str "1/64"),("diagonal_dominance_lower",.arr #[.str "47/64",.str "15/64"]),("reference_weights",.arr #[.str "3/4",.str "1/4"]),("ambient_reference",rawMatrix22),("ambient_tangent",rawMatrix23),("entropy_derivative",Json.mkObj [("constant",.str "0"),("logs",.arr #[.arr #[.str "-1",.str "3/4"],.arr #[.str "1",.str "1/4"]])]),("relative_entropy_derivative",.str "0"),("unnormalized_control",Json.mkObj [("tangent",rawMatrix24),("missing_trace_correction",.str "-2")]),("changing_support_control",Json.mkObj [("reference",rawMatrix25),("tangent",rawMatrix26),("right_entropy_derivative",.str "positive_infinity"),("supported_pairing",.str "0")])]

def rawAll : Json := Json.mkObj [("noncommuting",raw_noncommuting),("flat",raw_flat),("commuting",raw_commuting)]

end SixBirdsQGGR.Certificate.EntropyVariationRecord.Original

/- P4855 SOURCE ONLY: complete original typed application and guard controls. -/
namespace SixBirdsQGGR.Certificate.EntropyVariationRecord.Original

def data_noncommuting : Data := ⟨1,.noncommuting,matrix0,matrix1,matrix2,matrix3,((1 : ℚ)/64),[((61 : ℚ)/128),((29 : ℚ)/128),((1 : ℚ)/4)],[((1 : ℚ)/2),((1 : ℚ)/4),((1 : ℚ)/4)],matrix4,matrix5,⟨(0 : ℚ),[((-1 : ℚ),((1 : ℚ)/2)),((1 : ℚ),((1 : ℚ)/4))]⟩,(0 : ℚ),⟨matrix6,(-3 : ℚ)⟩,⟨matrix7,matrix8,"positive_infinity",(0 : ℚ)⟩⟩
theorem data_noncommuting_decodes : decode? raw_noncommuting = some data_noncommuting := by decide +kernel
theorem data_noncommuting_checked : check data_noncommuting = true := by decide +kernel
theorem data_noncommuting_tests : Tests data_noncommuting := (check_iff data_noncommuting).mp data_noncommuting_checked
theorem raw_noncommuting_accepts : accepts raw_noncommuting = true := by
  simp only [accepts, data_noncommuting_decodes, data_noncommuting_checked]

def data_flat : Data := ⟨1,.flat,matrix9,matrix10,matrix11,matrix12,((1 : ℚ)/64),[((119 : ℚ)/384),((119 : ℚ)/384),((1 : ℚ)/3)],[((1 : ℚ)/3),((1 : ℚ)/3),((1 : ℚ)/3)],matrix13,matrix14,⟨(0 : ℚ),[((-1 : ℚ),((1 : ℚ)/3)),((1 : ℚ),((1 : ℚ)/3))]⟩,(0 : ℚ),⟨matrix15,(-3 : ℚ)⟩,⟨matrix16,matrix17,"positive_infinity",(0 : ℚ)⟩⟩
theorem data_flat_decodes : decode? raw_flat = some data_flat := by decide +kernel
theorem data_flat_checked : check data_flat = true := by decide +kernel
theorem data_flat_tests : Tests data_flat := (check_iff data_flat).mp data_flat_checked
theorem raw_flat_accepts : accepts raw_flat = true := by
  simp only [accepts, data_flat_decodes, data_flat_checked]

def data_commuting : Data := ⟨1,.commuting,matrix18,matrix19,matrix20,matrix21,((1 : ℚ)/64),[((47 : ℚ)/64),((15 : ℚ)/64)],[((3 : ℚ)/4),((1 : ℚ)/4)],matrix22,matrix23,⟨(0 : ℚ),[((-1 : ℚ),((3 : ℚ)/4)),((1 : ℚ),((1 : ℚ)/4))]⟩,(0 : ℚ),⟨matrix24,(-2 : ℚ)⟩,⟨matrix25,matrix26,"positive_infinity",(0 : ℚ)⟩⟩
theorem data_commuting_decodes : decode? raw_commuting = some data_commuting := by decide +kernel
theorem data_commuting_checked : check data_commuting = true := by decide +kernel
theorem data_commuting_tests : Tests data_commuting := (check_iff data_commuting).mp data_commuting_checked
theorem raw_commuting_accepts : accepts raw_commuting = true := by
  simp only [accepts, data_commuting_decodes, data_commuting_checked]

theorem wrong_ambient_tangent_rejected : check ({data_noncommuting with ambientTangent := data_noncommuting.ambientReference}) = false := by decide +kernel

theorem omitted_trace_correction_rejected : check ({data_noncommuting with unnormalized := {data_noncommuting.unnormalized with correction := 0}}) = false := by decide +kernel

theorem changing_support_finite_derivative_rejected : check ({data_noncommuting with boundary := {data_noncommuting.boundary with rightDerivative := "zero"}}) = false := by decide +kernel

theorem wrong_derivative_constant_rejected : check ({data_noncommuting with entropyDerivative := {data_noncommuting.entropyDerivative with constant := 1}}) = false := by decide +kernel

theorem noncommuting_flat_label_rejected : check ({data_noncommuting with family := .flat}) = false := by decide +kernel

end SixBirdsQGGR.Certificate.EntropyVariationRecord.Original




/-!
P4870 fuel_v2, original I.CERT: SOURCE ONLY, not compiled or accepted.

A proof-free layout certificate for an explicitly bounded JSON byte language.
The grammar precedes, and does not mention, certificates or their checker.
`certify` is a total fuel-bounded proof-producing checker. Its input
contains no proof fields. `check` forgets the constructed proof and returns an
actual `Lean.Json`. No use of `Lean.Json.parse` or of its partial internals.

The language contains ASCII whitespace, exact unescaped ASCII strings,
canonical unsigned decimal integer tokens, booleans, null, arrays, and objects
with distinct keys. It covers the syntax used by the actual P12 packet. It does
not claim all Unicode JSON, negative/fractional/exponential number tokens,
escape decoding, or equivalence with CPython/SymPy.
-/

namespace SixBirdsQGGR.Certificate.JsonBytes

open Lean

abbrev Bytes := List UInt8

/-- Exactly the four JSON whitespace bytes. -/
def WhiteByte (b : UInt8) : Prop :=
  b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13

def Whitespace (bs : Bytes) : Prop := ∀ b ∈ bs, WhiteByte b

instance (b : UInt8) : Decidable (WhiteByte b) :=
  inferInstanceAs (Decidable (b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13))

instance (bs : Bytes) : Decidable (Whitespace bs) :=
  inferInstanceAs (Decidable (∀ b ∈ bs, WhiteByte b))

/-- ASCII outside the C0 controls, excluding quote/backslash. No escapes. -/
def PlainByte (b : UInt8) : Prop :=
  32 ≤ b.toNat ∧ b.toNat < 128 ∧ b ≠ 34 ∧ b ≠ 92

def PlainASCII (bs : Bytes) : Prop := ∀ b ∈ bs, PlainByte b

instance (b : UInt8) : Decidable (PlainByte b) :=
  inferInstanceAs (Decidable
    (32 ≤ b.toNat ∧ b.toNat < 128 ∧ b ≠ 34 ∧ b ≠ 92))

instance (bs : Bytes) : Decidable (PlainASCII bs) :=
  inferInstanceAs (Decidable (∀ b ∈ bs, PlainByte b))

/-- The denotation of an ASCII string body, byte for character. -/
def asciiText (bs : Bytes) : String :=
  String.ofList (bs.map (fun b => Char.ofNat b.toNat))

def quoted (bs : Bytes) : Bytes := [34] ++ bs ++ [34]

/-- Independent lexical string grammar. -/
inductive StringToken : Bytes → String → Prop where
  | ascii {bs : Bytes} : PlainASCII bs → StringToken (quoted bs) (asciiText bs)

def Digit (b : UInt8) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57

instance (b : UInt8) : Decidable (Digit b) :=
  inferInstanceAs (Decidable (48 ≤ b.toNat ∧ b.toNat ≤ 57))

/-- Base-ten positional semantics; digit legality is separately required. -/
def decimal (bs : Bytes) : Nat :=
  bs.foldl (fun n b => 10 * n + (b.toNat - 48)) 0

/-- No sign, decimal point, exponent or redundant leading zero is admitted. -/
def CanonicalNatural : Bytes → Prop
  | [] => False
  | b :: bs =>
      (b = 48 ∧ bs = []) ∨
      (49 ≤ b.toNat ∧ b.toNat ≤ 57 ∧ ∀ d ∈ bs, Digit d)

instance : (bs : Bytes) → Decidable (CanonicalNatural bs)
  | [] => inferInstanceAs (Decidable False)
  | b :: bs => inferInstanceAs (Decidable
      ((b = 48 ∧ bs = []) ∨
        (49 ≤ b.toNat ∧ b.toNat ≤ 57 ∧ ∀ d ∈ bs, Digit d)))

/-- Independent lexical integer grammar and ordinary positional denotation. -/
inductive NaturalToken : Bytes → Nat → Prop where
  | zero : NaturalToken [48] 0
  | positive {b : UInt8} {bs : Bytes} :
      49 ≤ b.toNat → b.toNat ≤ 57 → (∀ d ∈ bs, Digit d) →
      NaturalToken (b :: bs) (decimal (b :: bs))

theorem canonicalNatural_sound {bs : Bytes} (h : CanonicalNatural bs) :
    NaturalToken bs (decimal bs) := by
  cases bs with
  | nil => exact False.elim h
  | cons b bs =>
      rcases h with ⟨rfl, rfl⟩ | ⟨hlo, hhi, htail⟩
      · exact NaturalToken.zero
      · exact NaturalToken.positive hlo hhi htail

/- The following mutual inductive grammar is independent of the checker.
`Items` and `Members` are NONEMPTY; empty containers have separate rules.
Consequently no rule admits a trailing comma. Field lists retain source order;
the object denotation is exactly Lean.Json.mkObj on that ordered list.
-/
mutual
  inductive Value : Bytes → Json → Prop where
    | null : Value [110, 117, 108, 108] .null
    | true : Value [116, 114, 117, 101] (.bool true)
    | false : Value [102, 97, 108, 115, 101] (.bool false)
    | natural {bs : Bytes} {n : Nat} : NaturalToken bs n →
        Value bs (.num ⟨Int.ofNat n, 0⟩)
    | string {bs : Bytes} {s : String} : StringToken bs s → Value bs (.str s)
    | emptyArray {gap : Bytes} : Whitespace gap →
        Value ([91] ++ gap ++ [93]) (.arr #[])
    | array {bs : Bytes} {js : List Json} : Items bs js →
        Value ([91] ++ bs ++ [93]) (.arr js.toArray)
    | emptyObject {gap : Bytes} : Whitespace gap →
        Value ([123] ++ gap ++ [125]) (Json.mkObj [])
    | object {bs : Bytes} {fields : List (String × Json)} : Members bs fields →
        (fields.map Prod.fst).Nodup →
        Value ([123] ++ bs ++ [125]) (Json.mkObj fields)
    | padded {pre bs post : Bytes} {j : Json} :
        Whitespace pre → Value bs j → Whitespace post →
        Value (pre ++ bs ++ post) j

  inductive Items : Bytes → List Json → Prop where
    | one {bs : Bytes} {j : Json} : Value bs j → Items bs [j]
    | more {head tail : Bytes} {j : Json} {js : List Json} :
        Value head j → Items tail js →
        Items (head ++ [44] ++ tail) (j :: js)

  inductive Members : Bytes → List (String × Json) → Prop where
    | one {pre key post body : Bytes} {k : String} {v : Json} :
        Whitespace pre → StringToken key k → Whitespace post → Value body v →
        Members (pre ++ key ++ post ++ [58] ++ body) [(k, v)]
    | more {pre key post body tail : Bytes} {k : String} {v : Json}
        {fields : List (String × Json)} :
        Whitespace pre → StringToken key k → Whitespace post → Value body v →
        Members tail fields →
        Members ((pre ++ key ++ post ++ [58] ++ body) ++ [44] ++ tail)
          ((k, v) :: fields)
end

/-- A document consumes exactly all its bytes. There is no ignored suffix. -/
inductive Document : Bytes → Json → Prop where
  | exact {bs : Bytes} {j : Json} : Value bs j → Document bs j

/- Proof-free syntax/layout data. An untrusted generator may supply this.
Whitespace before/after values uses `padded`; whitespace before a key and
between its closing quote and colon belongs to `MembersCert`. Whitespace
after the colon is the value's leading padding. Empty containers carry their
interior whitespace explicitly. No string or number parser is trusted.
-/
mutual
  inductive Cert where
    | null
    | bool (b : Bool)
    | natural (token : Bytes)
    | string (body : Bytes)
    | emptyArray (gap : Bytes)
    | array (items : ItemsCert)
    | emptyObject (gap : Bytes)
    | object (members : MembersCert)
    | padded (pre : Bytes) (value : Cert) (post : Bytes)

  inductive ItemsCert where
    | one (value : Cert)
    | more (value : Cert) (tail : ItemsCert)

  inductive MembersCert where
    | one (pre key post : Bytes) (value : Cert)
    | more (pre key post : Bytes) (value : Cert) (tail : MembersCert)
end

/- The grammar and input inductives above are unchanged. Executable recursion
below uses ONLY Nat.rec, which v4.28.0 lowers using the installed csimp theorem
Nat.rec_eq_recCompiled. We do not use mutual primitive recursors, generated
sizeOf functions, equation-compiler recursive definitions, or old executables.
-/

structure ValueResult where
  bytes : Bytes
  checked : Option {j : Json // Value bytes j}

structure ItemsResult where
  bytes : Bytes
  checked : Option {js : List Json // Items bytes js}

structure MembersResult where
  bytes : Bytes
  checked : Option {fields : List (String × Json) // Members bytes fields}

inductive Task where
  | value (c : Cert)
  | items (c : ItemsCert)
  | members (c : MembersCert)

def Result : Task → Type
  | .value _ => ValueResult
  | .items _ => ItemsResult
  | .members _ => MembersResult

private def stepNull : ValueResult :=
  ⟨[110, 117, 108, 108], some ⟨.null, Value.null⟩⟩

private def stepBool (b : Bool) : ValueResult :=
  match b with
  | true => ⟨[116, 114, 117, 101], some ⟨.bool true, Value.true⟩⟩
  | false => ⟨[102, 97, 108, 115, 101], some ⟨.bool false, Value.false⟩⟩

private def stepNatural (token : Bytes) : ValueResult :=
  ⟨token, if h : CanonicalNatural token then
    some ⟨.num ⟨Int.ofNat (decimal token), 0⟩,
      Value.natural (canonicalNatural_sound h)⟩ else none⟩

private def stepString (body : Bytes) : ValueResult :=
  ⟨quoted body, if h : PlainASCII body then
    some ⟨.str (asciiText body), Value.string (StringToken.ascii h)⟩ else none⟩

private def stepEmptyArray (gap : Bytes) : ValueResult :=
  ⟨[91] ++ gap ++ [93], if h : Whitespace gap then
    some ⟨.arr #[], Value.emptyArray h⟩ else none⟩

private def stepArray (r : ItemsResult) : ValueResult :=
  ⟨[91] ++ r.bytes ++ [93], match r.checked with
    | none => none
    | some result => some ⟨.arr result.val.toArray, Value.array result.property⟩⟩

private def stepEmptyObject (gap : Bytes) : ValueResult :=
  ⟨[123] ++ gap ++ [125], if h : Whitespace gap then
    some ⟨Json.mkObj [], Value.emptyObject h⟩ else none⟩

private def stepObject (r : MembersResult) : ValueResult :=
  ⟨[123] ++ r.bytes ++ [125], match r.checked with
    | none => none
    | some result =>
        if h : (result.val.map Prod.fst).Nodup then
          some ⟨Json.mkObj result.val, Value.object result.property h⟩
        else none⟩

private def stepPadded (pre : Bytes) (r : ValueResult) (post : Bytes) : ValueResult :=
  ⟨pre ++ r.bytes ++ post, if h : Whitespace pre ∧ Whitespace post then
    match r.checked with
    | none => none
    | some result => some ⟨result.val, Value.padded h.1 result.property h.2⟩
    else none⟩

private def stepItemsOne (r : ValueResult) : ItemsResult :=
  ⟨r.bytes, match r.checked with
    | none => none
    | some result => some ⟨[result.val], Items.one result.property⟩⟩

private def stepItemsMore (r : ValueResult) (s : ItemsResult) : ItemsResult :=
  ⟨r.bytes ++ [44] ++ s.bytes, match r.checked, s.checked with
    | some head, some rest =>
        some ⟨head.val :: rest.val, Items.more head.property rest.property⟩
    | _, _ => none⟩

private def stepMembersOne (pre key post : Bytes) (r : ValueResult) : MembersResult :=
  ⟨pre ++ quoted key ++ post ++ [58] ++ r.bytes,
    if h : Whitespace pre ∧ PlainASCII key ∧ Whitespace post then
      match r.checked with
      | none => none
      | some result =>
          some ⟨[(asciiText key, result.val)],
            Members.one h.1 (StringToken.ascii h.2.1) h.2.2 result.property⟩
    else none⟩

private def stepMembersMore (pre key post : Bytes) (r : ValueResult)
    (s : MembersResult) : MembersResult :=
  ⟨(pre ++ quoted key ++ post ++ [58] ++ r.bytes) ++ [44] ++ s.bytes,
    if h : Whitespace pre ∧ PlainASCII key ∧ Whitespace post then
      match r.checked, s.checked with
      | some head, some rest =>
          some ⟨(asciiText key, head.val) :: rest.val,
            Members.more h.1 (StringToken.ascii h.2.1) h.2.2 head.property
              rest.property⟩
      | _, _ => none
    else none⟩

/-- Nonrecursive transition; every child is evaluated through `previous`.
Outer `none` means insufficient fuel, while `checked = none` means lexical
or distinct-key rejection. Thus malformed data still has a rendering. -/
def advance (previous : (t : Task) → Option (Result t)) :
    (t : Task) → Option (Result t)
  | .value .null => some stepNull
  | .value (.bool b) => some (stepBool b)
  | .value (.natural token) => some (stepNatural token)
  | .value (.string body) => some (stepString body)
  | .value (.emptyArray gap) => some (stepEmptyArray gap)
  | .value (.array items) => (previous (.items items)).map stepArray
  | .value (.emptyObject gap) => some (stepEmptyObject gap)
  | .value (.object members) => (previous (.members members)).map stepObject
  | .value (.padded pre value post) =>
      (previous (.value value)).map (fun r => stepPadded pre r post)
  | .items (.one value) => (previous (.value value)).map stepItemsOne
  | .items (.more value tail) => do
      let r ← previous (.value value)
      let s ← previous (.items tail)
      some (stepItemsMore r s)
  | .members (.one pre key post value) =>
      (previous (.value value)).map (fun r => stepMembersOne pre key post r)
  | .members (.more pre key post value tail) => do
      let r ← previous (.value value)
      let s ← previous (.members tail)
      some (stepMembersMore pre key post r s)

/-- Explicit primitive recursion only on natural fuel. -/
def evaluate (fuel : Nat) : (t : Task) → Option (Result t) :=
  Nat.rec (motive := fun _ => (t : Task) → Option (Result t))
    (fun _ => none) (fun _ previous => advance previous) fuel

theorem evaluate_zero (t : Task) : evaluate 0 t = none := rfl

theorem evaluate_succ (fuel : Nat) (t : Task) :
    evaluate (fuel + 1) t = advance (evaluate fuel) t := rfl

/-- Shape-only depth check, with no lexical/scientific premises. -/
def fitsStep (previous : Task → Bool) : Task → Bool
  | .value .null => true
  | .value (.bool _) => true
  | .value (.natural _) => true
  | .value (.string _) => true
  | .value (.emptyArray _) => true
  | .value (.array items) => previous (.items items)
  | .value (.emptyObject _) => true
  | .value (.object members) => previous (.members members)
  | .value (.padded _ value _) => previous (.value value)
  | .items (.one value) => previous (.value value)
  | .items (.more value tail) => previous (.value value) && previous (.items tail)
  | .members (.one _ _ _ value) => previous (.value value)
  | .members (.more _ _ _ value tail) =>
      previous (.value value) && previous (.members tail)

def fits (fuel : Nat) : Task → Bool :=
  Nat.rec (motive := fun _ => Task → Bool)
    (fun _ => false) (fun _ previous => fitsStep previous) fuel

theorem fits_zero (t : Task) : fits 0 t = false := rfl

theorem fits_succ (fuel : Nat) (t : Task) :
    fits (fuel + 1) t = fitsStep (fits fuel) t := rfl

private theorem advance_total
    (previous : (t : Task) → Option (Result t)) (bound : Task → Bool)
    (ih : ∀ t, bound t = true → ∃ r, previous t = some r)
    (t : Task) (h : fitsStep bound t = true) :
    ∃ r, advance previous t = some r := by
  cases t with
  | value c =>
      cases c with
      | null => exact ⟨stepNull, rfl⟩
      | bool b => exact ⟨stepBool b, rfl⟩
      | natural token => exact ⟨stepNatural token, rfl⟩
      | string body => exact ⟨stepString body, rfl⟩
      | emptyArray gap => exact ⟨stepEmptyArray gap, rfl⟩
      | array items =>
          change bound (.items items) = true at h
          obtain ⟨r, hr⟩ := ih (.items items) h
          exact ⟨stepArray r, by simp only [advance, hr, Option.map_some]⟩
      | emptyObject gap => exact ⟨stepEmptyObject gap, rfl⟩
      | object members =>
          change bound (.members members) = true at h
          obtain ⟨r, hr⟩ := ih (.members members) h
          exact ⟨stepObject r, by simp only [advance, hr, Option.map_some]⟩
      | padded pre value post =>
          change bound (.value value) = true at h
          obtain ⟨r, hr⟩ := ih (.value value) h
          exact ⟨stepPadded pre r post, by simp only [advance, hr, Option.map_some]⟩
  | items c =>
      cases c with
      | one value =>
          change bound (.value value) = true at h
          obtain ⟨r, hr⟩ := ih (.value value) h
          exact ⟨stepItemsOne r, by simp only [advance, hr, Option.map_some]⟩
      | more value tail =>
          change (bound (.value value) && bound (.items tail)) = true at h
          obtain ⟨hv, ht⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨r, hr⟩ := ih (.value value) hv
          obtain ⟨s, hs⟩ := ih (.items tail) ht
          exact ⟨stepItemsMore r s, by simp [advance, hr, hs]⟩
  | members c =>
      cases c with
      | one pre key post value =>
          change bound (.value value) = true at h
          obtain ⟨r, hr⟩ := ih (.value value) h
          exact ⟨stepMembersOne pre key post r, by simp only [advance, hr, Option.map_some]⟩
      | more pre key post value tail =>
          change (bound (.value value) && bound (.members tail)) = true at h
          obtain ⟨hv, ht⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨r, hr⟩ := ih (.value value) hv
          obtain ⟨s, hs⟩ := ih (.members tail) ht
          exact ⟨stepMembersMore pre key post r s, by simp [advance, hr, hs]⟩

/-- A true finite shape bound earns evaluator completion. This is not a
lexical, scientific, or accepted-target assumption. It is discharged for the
entire original layout by the separate P12 bound application. -/
theorem evaluate_complete_of_fits (fuel : Nat) (t : Task)
    (h : fits fuel t = true) : ∃ r, evaluate fuel t = some r := by
  induction fuel generalizing t with
  | zero => change false = true at h; cases h
  | succ fuel ih =>
      exact advance_total (evaluate fuel) (fits fuel) ih t h

/-- Revised explicit-fuel API. Outer failure means insufficient fuel. -/
def certify (fuel : Nat) (c : Cert) : Option ValueResult := evaluate fuel (.value c)

def certifyItems (fuel : Nat) (c : ItemsCert) : Option ItemsResult :=
  evaluate fuel (.items c)

def certifyMembers (fuel : Nat) (c : MembersCert) : Option MembersResult :=
  evaluate fuel (.members c)

def render (fuel : Nat) (c : Cert) : Option Bytes :=
  (certify fuel c).map ValueResult.bytes

def renderItems (fuel : Nat) (c : ItemsCert) : Option Bytes :=
  (certifyItems fuel c).map ItemsResult.bytes

def renderMembers (fuel : Nat) (c : MembersCert) : Option Bytes :=
  (certifyMembers fuel c).map MembersResult.bytes

def check (fuel : Nat) (c : Cert) : Option Json := do
  let r ← certify fuel c
  r.checked.map Subtype.val

def checkItems (fuel : Nat) (c : ItemsCert) : Option (List Json) := do
  let r ← certifyItems fuel c
  r.checked.map Subtype.val

def checkMembers (fuel : Nat) (c : MembersCert) : Option (List (String × Json)) := do
  let r ← certifyMembers fuel c
  r.checked.map Subtype.val

private theorem valueResult_sound {r : ValueResult} {j : Json}
    (h : r.checked.map Subtype.val = some j) : Value r.bytes j := by
  cases hc : r.checked with
  | none => simp [hc] at h
  | some result =>
      have he : result.val = j := by simpa [hc] using h
      rw [← he]
      exact result.property

theorem check_sound {fuel : Nat} {c : Cert} {j : Json}
    (h : check fuel c = some j) :
    ∃ bs, render fuel c = some bs ∧ Value bs j := by
  cases hc : certify fuel c with
  | none => simp [check, hc] at h
  | some r =>
      have hj : r.checked.map Subtype.val = some j := by simpa [check, hc] using h
      exact ⟨r.bytes, by simp [render, hc], valueResult_sound hj⟩

theorem checkItems_sound {fuel : Nat} {c : ItemsCert} {js : List Json}
    (h : checkItems fuel c = some js) :
    ∃ bs, renderItems fuel c = some bs ∧ Items bs js := by
  cases hc : certifyItems fuel c with
  | none => simp [checkItems, hc] at h
  | some r =>
      have hj : r.checked.map Subtype.val = some js := by simpa [checkItems, hc] using h
      cases hp : r.checked with
      | none => simp [hp] at hj
      | some result =>
          have he : result.val = js := by simpa [hp] using hj
          refine ⟨r.bytes, by simp [renderItems, hc], ?_⟩
          rw [← he]
          exact result.property

theorem checkMembers_sound {fuel : Nat} {c : MembersCert} {fields : List (String × Json)}
    (h : checkMembers fuel c = some fields) :
    ∃ bs, renderMembers fuel c = some bs ∧ Members bs fields := by
  cases hc : certifyMembers fuel c with
  | none => simp [checkMembers, hc] at h
  | some r =>
      have hj : r.checked.map Subtype.val = some fields := by simpa [checkMembers, hc] using h
      cases hp : r.checked with
      | none => simp [hp] at hj
      | some result =>
          have he : result.val = fields := by simpa [hp] using hj
          refine ⟨r.bytes, by simp [renderMembers, hc], ?_⟩
          rw [← he]
          exact result.property

/-- Revised binding: rendering success includes the explicit finite fuel. -/
theorem bind_sound {fuel : Nat} {actualBytes : Bytes} {c : Cert} {j : Json}
    (hbytes : render fuel c = some actualBytes) (hcheck : check fuel c = some j) :
    Document actualBytes j := by
  obtain ⟨bs, hbs, hj⟩ := check_sound hcheck
  have he : bs = actualBytes := by
    rw [hbytes] at hbs
    exact (Option.some.inj hbs).symm
  rw [he] at hj
  exact Document.exact hj

/-- Byte-to-AST checker, with fuel as explicit data. All bytes must match. -/
def decode (fuel : Nat) (actualBytes : Bytes) (c : Cert) : Option Json := do
  let r ← certify fuel c
  if actualBytes = r.bytes then r.checked.map Subtype.val else none

theorem decode_sound {fuel : Nat} {actualBytes : Bytes} {c : Cert} {j : Json}
    (h : decode fuel actualBytes c = some j) : Document actualBytes j := by
  cases hc : certify fuel c with
  | none => simp [decode, hc] at h
  | some r =>
      by_cases hb : actualBytes = r.bytes
      · have hj : r.checked.map Subtype.val = some j := by simpa [decode, hc, hb] using h
        rw [hb]
        exact Document.exact (valueResult_sound hj)
      · simp [decode, hc, hb] at h

theorem decode_of_binding {fuel : Nat} {actualBytes : Bytes} {c : Cert} {j : Json}
    (hbytes : render fuel c = some actualBytes) (hcheck : check fuel c = some j) :
    decode fuel actualBytes c = some j := by
  cases hc : certify fuel c with
  | none => simp [render, hc] at hbytes
  | some r =>
      have he : r.bytes = actualBytes := by simpa [render, hc] using hbytes
      have hj : r.checked.map Subtype.val = some j := by simpa [check, hc] using hcheck
      simpa [decode, hc, ← he] using hj

theorem Value.rebyte {actualBytes rendered : Bytes} {j : Json}
    (hbytes : actualBytes = rendered) (h : Value rendered j) :
    Value actualBytes j := by
  rw [hbytes]
  exact h

theorem Items.rebyte {actualBytes rendered : Bytes} {js : List Json}
    (hbytes : actualBytes = rendered) (h : Items rendered js) :
    Items actualBytes js := by
  rw [hbytes]
  exact h

theorem Members.rebyte {actualBytes rendered : Bytes} {fields : List (String × Json)}
    (hbytes : actualBytes = rendered) (h : Members rendered fields) :
    Members actualBytes fields := by
  rw [hbytes]
  exact h

theorem bytes_append_congr {a a' b b' : Bytes}
    (ha : a = a') (hb : b = b') : a ++ b = a' ++ b' := by
  cases ha
  cases hb
  rfl

end SixBirdsQGGR.Certificate.JsonBytes


/- P4867 SOURCE ONLY. Exact original P12 bytes/layout/AST binding candidates. -/
namespace SixBirdsQGGR.Certificate.EntropyVariationRecord.Original.P12Bytes
open Lean
def layout0 : JsonBytes.Cert := .padded [32] (.natural [49]) []
def layout1 : JsonBytes.Cert := .padded [32] (.string [110,111,110,99,111,109,109,117,116,105,110,103]) []
def layout2 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout3 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32]
def layout4 : JsonBytes.Cert := .padded [32] (.array (.more layout2 (.one layout3))) []
def layout5 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout6 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout7 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,50]) []
def layout8 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout9 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout10 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout11 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout7 (.more layout8 (.more layout9 (.one layout10))))) [10,32,32,32,32,32,32,32,32]
def layout12 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout5 (.more layout6 (.one layout11)))) []
def layout13 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout14 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout15 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) []
def layout16 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout17 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout18 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout19 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout15 (.more layout16 (.more layout17 (.one layout18))))) [10,32,32,32,32,32,32,32,32]
def layout20 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout13 (.more layout14 (.one layout19)))) []
def layout21 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout22 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout23 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) []
def layout24 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout25 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout26 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout27 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout23 (.more layout24 (.more layout25 (.one layout26))))) [10,32,32,32,32,32,32,32,32]
def layout28 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout21 (.more layout22 (.one layout27)))) [10,32,32,32,32,32,32]
def layout29 : JsonBytes.Cert := .padded [32] (.array (.more layout12 (.more layout20 (.one layout28)))) [10,32,32,32,32]
def layout30 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout4 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout29))) []
def layout31 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout32 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32]
def layout33 : JsonBytes.Cert := .padded [32] (.array (.more layout31 (.one layout32))) []
def layout34 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout35 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout36 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout37 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout38 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout39 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout40 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout36 (.more layout37 (.more layout38 (.one layout39))))) [10,32,32,32,32,32,32,32,32]
def layout41 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout34 (.more layout35 (.one layout40)))) []
def layout42 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout43 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout44 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout45 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout46 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,50]) []
def layout47 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout48 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout44 (.more layout45 (.more layout46 (.one layout47))))) [10,32,32,32,32,32,32,32,32]
def layout49 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout42 (.more layout43 (.one layout48)))) []
def layout50 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout51 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout52 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout53 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout54 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,47,50]) []
def layout55 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout56 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout52 (.more layout53 (.more layout54 (.one layout55))))) [10,32,32,32,32,32,32,32,32]
def layout57 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout50 (.more layout51 (.one layout56)))) []
def layout58 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout59 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout60 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout61 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout62 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout63 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout64 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout60 (.more layout61 (.more layout62 (.one layout63))))) [10,32,32,32,32,32,32,32,32]
def layout65 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout58 (.more layout59 (.one layout64)))) [10,32,32,32,32,32,32]
def layout66 : JsonBytes.Cert := .padded [32] (.array (.more layout41 (.more layout49 (.more layout57 (.one layout65))))) [10,32,32,32,32]
def layout67 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout33 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout66))) []
def layout68 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout69 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32]
def layout70 : JsonBytes.Cert := .padded [32] (.array (.more layout68 (.one layout69))) []
def layout71 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout72 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout73 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [51,47,53]) []
def layout74 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout75 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout76 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout77 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout73 (.more layout74 (.more layout75 (.one layout76))))) [10,32,32,32,32,32,32,32,32]
def layout78 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout71 (.more layout72 (.one layout77)))) []
def layout79 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout80 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout81 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout82 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout83 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout84 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout85 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout81 (.more layout82 (.more layout83 (.one layout84))))) [10,32,32,32,32,32,32,32,32]
def layout86 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout79 (.more layout80 (.one layout85)))) []
def layout87 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout88 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout89 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout90 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout91 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout92 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout93 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout89 (.more layout90 (.more layout91 (.one layout92))))) [10,32,32,32,32,32,32,32,32]
def layout94 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout87 (.more layout88 (.one layout93)))) []
def layout95 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout96 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout97 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout98 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout99 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [52,47,53]) []
def layout100 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout101 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout97 (.more layout98 (.more layout99 (.one layout100))))) [10,32,32,32,32,32,32,32,32]
def layout102 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout95 (.more layout96 (.one layout101)))) [10,32,32,32,32,32,32]
def layout103 : JsonBytes.Cert := .padded [32] (.array (.more layout78 (.more layout86 (.more layout94 (.one layout102))))) [10,32,32,32,32]
def layout104 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout70 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout103))) []
def layout105 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout106 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) [10,32,32,32,32,32,32]
def layout107 : JsonBytes.Cert := .padded [32] (.array (.more layout105 (.one layout106))) []
def layout108 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout109 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout110 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,50,53]) []
def layout111 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout112 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout113 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout114 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout110 (.more layout111 (.more layout112 (.one layout113))))) [10,32,32,32,32,32,32,32,32]
def layout115 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout108 (.more layout109 (.one layout114)))) []
def layout116 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout117 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout118 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout119 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout120 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,50,47,50,53]) []
def layout121 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout122 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout118 (.more layout119 (.more layout120 (.one layout121))))) [10,32,32,32,32,32,32,32,32]
def layout123 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout116 (.more layout117 (.one layout122)))) []
def layout124 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout125 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout126 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout127 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout128 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout129 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout130 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout126 (.more layout127 (.more layout128 (.one layout129))))) [10,32,32,32,32,32,32,32,32]
def layout131 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout124 (.more layout125 (.one layout130)))) []
def layout132 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout133 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout134 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout135 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout136 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout137 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout138 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout134 (.more layout135 (.more layout136 (.one layout137))))) [10,32,32,32,32,32,32,32,32]
def layout139 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout132 (.more layout133 (.one layout138)))) []
def layout140 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout141 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout142 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout143 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout144 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,50,47,50,53]) []
def layout145 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout146 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout142 (.more layout143 (.more layout144 (.one layout145))))) [10,32,32,32,32,32,32,32,32]
def layout147 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout140 (.more layout141 (.one layout146)))) []
def layout148 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout149 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout150 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,54,47,50,53]) []
def layout151 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout152 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout153 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout154 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout150 (.more layout151 (.more layout152 (.one layout153))))) [10,32,32,32,32,32,32,32,32]
def layout155 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout148 (.more layout149 (.one layout154)))) [10,32,32,32,32,32,32]
def layout156 : JsonBytes.Cert := .padded [32] (.array (.more layout115 (.more layout123 (.more layout131 (.more layout139 (.more layout147 (.one layout155))))))) [10,32,32,32,32]
def layout157 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout107 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout156))) []
def layout158 : JsonBytes.Cert := .padded [32] (.string [49,47,54,52]) []
def layout159 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [54,49,47,49,50,56]) []
def layout160 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [50,57,47,49,50,56]) []
def layout161 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,52]) [10,32,32,32,32]
def layout162 : JsonBytes.Cert := .padded [32] (.array (.more layout159 (.more layout160 (.one layout161)))) []
def layout163 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,50]) []
def layout164 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,52]) []
def layout165 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,52]) [10,32,32,32,32]
def layout166 : JsonBytes.Cert := .padded [32] (.array (.more layout163 (.more layout164 (.one layout165)))) []
def layout167 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout168 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) [10,32,32,32,32,32,32]
def layout169 : JsonBytes.Cert := .padded [32] (.array (.more layout167 (.one layout168))) []
def layout170 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout171 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout172 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,53,48]) []
def layout173 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout174 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout175 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout176 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout172 (.more layout173 (.more layout174 (.one layout175))))) [10,32,32,32,32,32,32,32,32]
def layout177 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout170 (.more layout171 (.one layout176)))) []
def layout178 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout179 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout180 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout181 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout182 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,54,47,50,53]) []
def layout183 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout184 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout180 (.more layout181 (.more layout182 (.one layout183))))) [10,32,32,32,32,32,32,32,32]
def layout185 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout178 (.more layout179 (.one layout184)))) []
def layout186 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout187 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout188 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) []
def layout189 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout190 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout191 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout192 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout188 (.more layout189 (.more layout190 (.one layout191))))) [10,32,32,32,32,32,32,32,32]
def layout193 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout186 (.more layout187 (.one layout192)))) []
def layout194 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout195 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout196 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) []
def layout197 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout198 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout199 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout200 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout196 (.more layout197 (.more layout198 (.one layout199))))) [10,32,32,32,32,32,32,32,32]
def layout201 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout194 (.more layout195 (.one layout200)))) []
def layout202 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout203 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout204 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout205 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout206 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [54,47,50,53]) []
def layout207 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout208 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout204 (.more layout205 (.more layout206 (.one layout207))))) [10,32,32,32,32,32,32,32,32]
def layout209 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout202 (.more layout203 (.one layout208)))) []
def layout210 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout211 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout212 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [56,47,50,53]) []
def layout213 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout214 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout215 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout216 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout212 (.more layout213 (.more layout214 (.one layout215))))) [10,32,32,32,32,32,32,32,32]
def layout217 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout210 (.more layout211 (.one layout216)))) [10,32,32,32,32,32,32]
def layout218 : JsonBytes.Cert := .padded [32] (.array (.more layout177 (.more layout185 (.more layout193 (.more layout201 (.more layout209 (.one layout217))))))) [10,32,32,32,32]
def layout219 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout169 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout218))) []
def layout220 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout221 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) [10,32,32,32,32,32,32]
def layout222 : JsonBytes.Cert := .padded [32] (.array (.more layout220 (.one layout221))) []
def layout223 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout224 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout225 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,50,53]) []
def layout226 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout227 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout228 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout229 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout225 (.more layout226 (.more layout227 (.one layout228))))) [10,32,32,32,32,32,32,32,32]
def layout230 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout223 (.more layout224 (.one layout229)))) []
def layout231 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout232 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout233 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout234 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout235 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [51,47,49,48]) []
def layout236 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout237 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout233 (.more layout234 (.more layout235 (.one layout236))))) [10,32,32,32,32,32,32,32,32]
def layout238 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout231 (.more layout232 (.one layout237)))) []
def layout239 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout240 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout241 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout242 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout243 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,50,47,50,53]) []
def layout244 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout245 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout241 (.more layout242 (.more layout243 (.one layout244))))) [10,32,32,32,32,32,32,32,32]
def layout246 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout239 (.more layout240 (.one layout245)))) []
def layout247 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout248 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout249 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout250 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout251 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,51,47,49,48]) []
def layout252 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout253 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout249 (.more layout250 (.more layout251 (.one layout252))))) [10,32,32,32,32,32,32,32,32]
def layout254 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout247 (.more layout248 (.one layout253)))) []
def layout255 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout256 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout257 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout258 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout259 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout260 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout261 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout257 (.more layout258 (.more layout259 (.one layout260))))) [10,32,32,32,32,32,32,32,32]
def layout262 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout255 (.more layout256 (.one layout261)))) []
def layout263 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout264 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout265 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,50,47,53]) []
def layout266 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout267 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout268 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout269 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout265 (.more layout266 (.more layout267 (.one layout268))))) [10,32,32,32,32,32,32,32,32]
def layout270 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout263 (.more layout264 (.one layout269)))) []
def layout271 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout272 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout273 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout274 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout275 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,50,47,50,53]) []
def layout276 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout277 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout273 (.more layout274 (.more layout275 (.one layout276))))) [10,32,32,32,32,32,32,32,32]
def layout278 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout271 (.more layout272 (.one layout277)))) []
def layout279 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout280 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout281 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,50,47,53]) []
def layout282 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout283 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout284 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout285 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout281 (.more layout282 (.more layout283 (.one layout284))))) [10,32,32,32,32,32,32,32,32]
def layout286 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout279 (.more layout280 (.one layout285)))) []
def layout287 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout288 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout289 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,54,47,50,53]) []
def layout290 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout291 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout292 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout293 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout289 (.more layout290 (.more layout291 (.one layout292))))) [10,32,32,32,32,32,32,32,32]
def layout294 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout287 (.more layout288 (.one layout293)))) [10,32,32,32,32,32,32]
def layout295 : JsonBytes.Cert := .padded [32] (.array (.more layout230 (.more layout238 (.more layout246 (.more layout254 (.more layout262 (.more layout270 (.more layout278 (.more layout286 (.one layout294)))))))))) [10,32,32,32,32]
def layout296 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout222 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout295))) []
def layout297 : JsonBytes.Cert := .padded [32] (.string [48]) []
def layout298 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout299 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49,47,50]) [10,32,32,32,32,32,32,32,32]
def layout300 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout298 (.one layout299))) []
def layout301 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout302 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) [10,32,32,32,32,32,32,32,32]
def layout303 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout301 (.one layout302))) [10,32,32,32,32,32,32]
def layout304 : JsonBytes.Cert := .padded [32] (.array (.more layout300 (.one layout303))) [10,32,32,32,32]
def layout305 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [99,111,110,115,116,97,110,116] [] layout297 (.one [10,32,32,32,32,32,32] [108,111,103,115] [] layout304))) []
def layout306 : JsonBytes.Cert := .padded [32] (.string [48]) []
def layout307 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout308 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32,32,32]
def layout309 : JsonBytes.Cert := .padded [32] (.array (.more layout307 (.one layout308))) []
def layout310 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout311 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout312 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout313 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout314 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout315 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout316 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout312 (.more layout313 (.more layout314 (.one layout315))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout317 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout310 (.more layout311 (.one layout316)))) []
def layout318 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout319 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout320 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout321 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout322 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout323 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout324 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout320 (.more layout321 (.more layout322 (.one layout323))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout325 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout318 (.more layout319 (.one layout324)))) []
def layout326 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout327 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout328 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout329 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout330 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout331 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout332 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout328 (.more layout329 (.more layout330 (.one layout331))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout333 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout326 (.more layout327 (.one layout332)))) [10,32,32,32,32,32,32,32,32]
def layout334 : JsonBytes.Cert := .padded [32] (.array (.more layout317 (.more layout325 (.one layout333)))) [10,32,32,32,32,32,32]
def layout335 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout309 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout334))) []
def layout336 : JsonBytes.Cert := .padded [32] (.string [45,51]) [10,32,32,32,32]
def layout337 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [116,97,110,103,101,110,116] [] layout335 (.one [10,32,32,32,32,32,32] [109,105,115,115,105,110,103,95,116,114,97,99,101,95,99,111,114,114,101,99,116,105,111,110] [] layout336))) []
def layout338 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout339 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32,32,32]
def layout340 : JsonBytes.Cert := .padded [32] (.array (.more layout338 (.one layout339))) []
def layout341 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout342 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout343 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout344 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout345 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout346 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout347 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout343 (.more layout344 (.more layout345 (.one layout346))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout348 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout341 (.more layout342 (.one layout347)))) [10,32,32,32,32,32,32,32,32]
def layout349 : JsonBytes.Cert := .padded [32] (.array (.one layout348)) [10,32,32,32,32,32,32]
def layout350 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout340 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout349))) []
def layout351 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout352 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32,32,32]
def layout353 : JsonBytes.Cert := .padded [32] (.array (.more layout351 (.one layout352))) []
def layout354 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout355 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout356 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout357 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout358 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout359 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout360 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout356 (.more layout357 (.more layout358 (.one layout359))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout361 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout354 (.more layout355 (.one layout360)))) []
def layout362 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout363 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout364 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout365 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout366 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout367 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout368 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout364 (.more layout365 (.more layout366 (.one layout367))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout369 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout362 (.more layout363 (.one layout368)))) [10,32,32,32,32,32,32,32,32]
def layout370 : JsonBytes.Cert := .padded [32] (.array (.more layout361 (.one layout369))) [10,32,32,32,32,32,32]
def layout371 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout353 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout370))) []
def layout372 : JsonBytes.Cert := .padded [32] (.string [112,111,115,105,116,105,118,101,95,105,110,102,105,110,105,116,121]) []
def layout373 : JsonBytes.Cert := .padded [32] (.string [48]) [10,32,32,32,32]
def layout374 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [114,101,102,101,114,101,110,99,101] [] layout350 (.more [10,32,32,32,32,32,32] [116,97,110,103,101,110,116] [] layout371 (.more [10,32,32,32,32,32,32] [114,105,103,104,116,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout372 (.one [10,32,32,32,32,32,32] [115,117,112,112,111,114,116,101,100,95,112,97,105,114,105,110,103] [] layout373))))) [10,32,32]
def layout375 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32] [115,99,104,101,109,97,95,118,101,114,115,105,111,110] [] layout0 (.more [10,32,32,32,32] [102,97,109,105,108,121] [] layout1 (.more [10,32,32,32,32] [114,101,102,101,114,101,110,99,101] [] layout30 (.more [10,32,32,32,32] [116,97,110,103,101,110,116] [] layout67 (.more [10,32,32,32,32] [115,117,112,112,111,114,116,95,105,115,111,109,101,116,114,121] [] layout104 (.more [10,32,32,32,32] [115,117,112,112,111,114,116,95,112,114,111,106,101,99,116,111,114] [] layout157 (.more [10,32,32,32,32] [114,97,100,105,117,115] [] layout158 (.more [10,32,32,32,32] [100,105,97,103,111,110,97,108,95,100,111,109,105,110,97,110,99,101,95,108,111,119,101,114] [] layout162 (.more [10,32,32,32,32] [114,101,102,101,114,101,110,99,101,95,119,101,105,103,104,116,115] [] layout166 (.more [10,32,32,32,32] [97,109,98,105,101,110,116,95,114,101,102,101,114,101,110,99,101] [] layout219 (.more [10,32,32,32,32] [97,109,98,105,101,110,116,95,116,97,110,103,101,110,116] [] layout296 (.more [10,32,32,32,32] [101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout305 (.more [10,32,32,32,32] [114,101,108,97,116,105,118,101,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout306 (.more [10,32,32,32,32] [117,110,110,111,114,109,97,108,105,122,101,100,95,99,111,110,116,114,111,108] [] layout337 (.one [10,32,32,32,32] [99,104,97,110,103,105,110,103,95,115,117,112,112,111,114,116,95,99,111,110,116,114,111,108] [] layout374)))))))))))))))) []
def layout376 : JsonBytes.Cert := .padded [32] (.natural [49]) []
def layout377 : JsonBytes.Cert := .padded [32] (.string [102,108,97,116]) []
def layout378 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout379 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32]
def layout380 : JsonBytes.Cert := .padded [32] (.array (.more layout378 (.one layout379))) []
def layout381 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout382 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout383 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,51]) []
def layout384 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout385 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout386 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout387 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout383 (.more layout384 (.more layout385 (.one layout386))))) [10,32,32,32,32,32,32,32,32]
def layout388 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout381 (.more layout382 (.one layout387)))) []
def layout389 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout390 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout391 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,51]) []
def layout392 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout393 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout394 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout395 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout391 (.more layout392 (.more layout393 (.one layout394))))) [10,32,32,32,32,32,32,32,32]
def layout396 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout389 (.more layout390 (.one layout395)))) []
def layout397 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout398 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout399 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,51]) []
def layout400 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout401 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout402 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout403 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout399 (.more layout400 (.more layout401 (.one layout402))))) [10,32,32,32,32,32,32,32,32]
def layout404 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout397 (.more layout398 (.one layout403)))) [10,32,32,32,32,32,32]
def layout405 : JsonBytes.Cert := .padded [32] (.array (.more layout388 (.more layout396 (.one layout404)))) [10,32,32,32,32]
def layout406 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout380 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout405))) []
def layout407 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout408 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32]
def layout409 : JsonBytes.Cert := .padded [32] (.array (.more layout407 (.one layout408))) []
def layout410 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout411 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout412 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout413 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout414 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout415 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout416 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout412 (.more layout413 (.more layout414 (.one layout415))))) [10,32,32,32,32,32,32,32,32]
def layout417 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout410 (.more layout411 (.one layout416)))) []
def layout418 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout419 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout420 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout421 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout422 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,50]) []
def layout423 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout424 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout420 (.more layout421 (.more layout422 (.one layout423))))) [10,32,32,32,32,32,32,32,32]
def layout425 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout418 (.more layout419 (.one layout424)))) []
def layout426 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout427 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout428 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout429 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout430 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,47,50]) []
def layout431 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout432 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout428 (.more layout429 (.more layout430 (.one layout431))))) [10,32,32,32,32,32,32,32,32]
def layout433 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout426 (.more layout427 (.one layout432)))) []
def layout434 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout435 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout436 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout437 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout438 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout439 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout440 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout436 (.more layout437 (.more layout438 (.one layout439))))) [10,32,32,32,32,32,32,32,32]
def layout441 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout434 (.more layout435 (.one layout440)))) [10,32,32,32,32,32,32]
def layout442 : JsonBytes.Cert := .padded [32] (.array (.more layout417 (.more layout425 (.more layout433 (.one layout441))))) [10,32,32,32,32]
def layout443 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout409 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout442))) []
def layout444 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout445 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32]
def layout446 : JsonBytes.Cert := .padded [32] (.array (.more layout444 (.one layout445))) []
def layout447 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout448 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout449 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [51,47,53]) []
def layout450 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout451 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout452 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout453 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout449 (.more layout450 (.more layout451 (.one layout452))))) [10,32,32,32,32,32,32,32,32]
def layout454 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout447 (.more layout448 (.one layout453)))) []
def layout455 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout456 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout457 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout458 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout459 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout460 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout461 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout457 (.more layout458 (.more layout459 (.one layout460))))) [10,32,32,32,32,32,32,32,32]
def layout462 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout455 (.more layout456 (.one layout461)))) []
def layout463 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout464 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout465 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout466 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout467 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout468 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout469 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout465 (.more layout466 (.more layout467 (.one layout468))))) [10,32,32,32,32,32,32,32,32]
def layout470 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout463 (.more layout464 (.one layout469)))) []
def layout471 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout472 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout473 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout474 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout475 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [52,47,53]) []
def layout476 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout477 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout473 (.more layout474 (.more layout475 (.one layout476))))) [10,32,32,32,32,32,32,32,32]
def layout478 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout471 (.more layout472 (.one layout477)))) [10,32,32,32,32,32,32]
def layout479 : JsonBytes.Cert := .padded [32] (.array (.more layout454 (.more layout462 (.more layout470 (.one layout478))))) [10,32,32,32,32]
def layout480 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout446 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout479))) []
def layout481 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout482 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) [10,32,32,32,32,32,32]
def layout483 : JsonBytes.Cert := .padded [32] (.array (.more layout481 (.one layout482))) []
def layout484 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout485 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout486 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,50,53]) []
def layout487 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout488 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout489 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout490 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout486 (.more layout487 (.more layout488 (.one layout489))))) [10,32,32,32,32,32,32,32,32]
def layout491 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout484 (.more layout485 (.one layout490)))) []
def layout492 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout493 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout494 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout495 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout496 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,50,47,50,53]) []
def layout497 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout498 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout494 (.more layout495 (.more layout496 (.one layout497))))) [10,32,32,32,32,32,32,32,32]
def layout499 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout492 (.more layout493 (.one layout498)))) []
def layout500 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout501 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout502 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout503 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout504 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout505 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout506 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout502 (.more layout503 (.more layout504 (.one layout505))))) [10,32,32,32,32,32,32,32,32]
def layout507 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout500 (.more layout501 (.one layout506)))) []
def layout508 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout509 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout510 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout511 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout512 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout513 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout514 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout510 (.more layout511 (.more layout512 (.one layout513))))) [10,32,32,32,32,32,32,32,32]
def layout515 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout508 (.more layout509 (.one layout514)))) []
def layout516 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout517 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout518 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout519 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout520 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,50,47,50,53]) []
def layout521 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout522 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout518 (.more layout519 (.more layout520 (.one layout521))))) [10,32,32,32,32,32,32,32,32]
def layout523 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout516 (.more layout517 (.one layout522)))) []
def layout524 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout525 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout526 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,54,47,50,53]) []
def layout527 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout528 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout529 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout530 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout526 (.more layout527 (.more layout528 (.one layout529))))) [10,32,32,32,32,32,32,32,32]
def layout531 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout524 (.more layout525 (.one layout530)))) [10,32,32,32,32,32,32]
def layout532 : JsonBytes.Cert := .padded [32] (.array (.more layout491 (.more layout499 (.more layout507 (.more layout515 (.more layout523 (.one layout531))))))) [10,32,32,32,32]
def layout533 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout483 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout532))) []
def layout534 : JsonBytes.Cert := .padded [32] (.string [49,47,54,52]) []
def layout535 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,49,57,47,51,56,52]) []
def layout536 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,49,57,47,51,56,52]) []
def layout537 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,51]) [10,32,32,32,32]
def layout538 : JsonBytes.Cert := .padded [32] (.array (.more layout535 (.more layout536 (.one layout537)))) []
def layout539 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,51]) []
def layout540 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,51]) []
def layout541 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,51]) [10,32,32,32,32]
def layout542 : JsonBytes.Cert := .padded [32] (.array (.more layout539 (.more layout540 (.one layout541)))) []
def layout543 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout544 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) [10,32,32,32,32,32,32]
def layout545 : JsonBytes.Cert := .padded [32] (.array (.more layout543 (.one layout544))) []
def layout546 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout547 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout548 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [51,47,50,53]) []
def layout549 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout550 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout551 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout552 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout548 (.more layout549 (.more layout550 (.one layout551))))) [10,32,32,32,32,32,32,32,32]
def layout553 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout546 (.more layout547 (.one layout552)))) []
def layout554 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout555 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout556 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout557 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout558 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,52,47,50,53]) []
def layout559 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout560 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout556 (.more layout557 (.more layout558 (.one layout559))))) [10,32,32,32,32,32,32,32,32]
def layout561 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout554 (.more layout555 (.one layout560)))) []
def layout562 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout563 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout564 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,51]) []
def layout565 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout566 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout567 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout568 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout564 (.more layout565 (.more layout566 (.one layout567))))) [10,32,32,32,32,32,32,32,32]
def layout569 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout562 (.more layout563 (.one layout568)))) []
def layout570 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout571 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout572 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,51]) []
def layout573 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout574 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout575 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout576 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout572 (.more layout573 (.more layout574 (.one layout575))))) [10,32,32,32,32,32,32,32,32]
def layout577 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout570 (.more layout571 (.one layout576)))) []
def layout578 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout579 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout580 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout581 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout582 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [52,47,50,53]) []
def layout583 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout584 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout580 (.more layout581 (.more layout582 (.one layout583))))) [10,32,32,32,32,32,32,32,32]
def layout585 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout578 (.more layout579 (.one layout584)))) []
def layout586 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout587 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout588 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,54,47,55,53]) []
def layout589 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout590 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout591 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout592 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout588 (.more layout589 (.more layout590 (.one layout591))))) [10,32,32,32,32,32,32,32,32]
def layout593 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout586 (.more layout587 (.one layout592)))) [10,32,32,32,32,32,32]
def layout594 : JsonBytes.Cert := .padded [32] (.array (.more layout553 (.more layout561 (.more layout569 (.more layout577 (.more layout585 (.one layout593))))))) [10,32,32,32,32]
def layout595 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout545 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout594))) []
def layout596 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) []
def layout597 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [53]) [10,32,32,32,32,32,32]
def layout598 : JsonBytes.Cert := .padded [32] (.array (.more layout596 (.one layout597))) []
def layout599 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout600 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout601 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,50,53]) []
def layout602 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout603 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout604 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout605 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout601 (.more layout602 (.more layout603 (.one layout604))))) [10,32,32,32,32,32,32,32,32]
def layout606 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout599 (.more layout600 (.one layout605)))) []
def layout607 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout608 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout609 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout610 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout611 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [51,47,49,48]) []
def layout612 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout613 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout609 (.more layout610 (.more layout611 (.one layout612))))) [10,32,32,32,32,32,32,32,32]
def layout614 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout607 (.more layout608 (.one layout613)))) []
def layout615 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout616 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout617 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout618 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout619 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,50,47,50,53]) []
def layout620 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout621 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout617 (.more layout618 (.more layout619 (.one layout620))))) [10,32,32,32,32,32,32,32,32]
def layout622 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout615 (.more layout616 (.one layout621)))) []
def layout623 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout624 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout625 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout626 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout627 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,51,47,49,48]) []
def layout628 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout629 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout625 (.more layout626 (.more layout627 (.one layout628))))) [10,32,32,32,32,32,32,32,32]
def layout630 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout623 (.more layout624 (.one layout629)))) []
def layout631 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout632 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout633 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout634 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout635 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout636 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout637 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout633 (.more layout634 (.more layout635 (.one layout636))))) [10,32,32,32,32,32,32,32,32]
def layout638 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout631 (.more layout632 (.one layout637)))) []
def layout639 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout640 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout641 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,50,47,53]) []
def layout642 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout643 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout644 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout645 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout641 (.more layout642 (.more layout643 (.one layout644))))) [10,32,32,32,32,32,32,32,32]
def layout646 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout639 (.more layout640 (.one layout645)))) []
def layout647 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout648 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout649 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout650 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout651 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,50,47,50,53]) []
def layout652 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout653 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout649 (.more layout650 (.more layout651 (.one layout652))))) [10,32,32,32,32,32,32,32,32]
def layout654 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout647 (.more layout648 (.one layout653)))) []
def layout655 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout656 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout657 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,50,47,53]) []
def layout658 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout659 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout660 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout661 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout657 (.more layout658 (.more layout659 (.one layout660))))) [10,32,32,32,32,32,32,32,32]
def layout662 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout655 (.more layout656 (.one layout661)))) []
def layout663 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout664 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout665 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,54,47,50,53]) []
def layout666 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout667 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout668 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout669 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout665 (.more layout666 (.more layout667 (.one layout668))))) [10,32,32,32,32,32,32,32,32]
def layout670 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout663 (.more layout664 (.one layout669)))) [10,32,32,32,32,32,32]
def layout671 : JsonBytes.Cert := .padded [32] (.array (.more layout606 (.more layout614 (.more layout622 (.more layout630 (.more layout638 (.more layout646 (.more layout654 (.more layout662 (.one layout670)))))))))) [10,32,32,32,32]
def layout672 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout598 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout671))) []
def layout673 : JsonBytes.Cert := .padded [32] (.string [48]) []
def layout674 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout675 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49,47,51]) [10,32,32,32,32,32,32,32,32]
def layout676 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout674 (.one layout675))) []
def layout677 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout678 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49,47,51]) [10,32,32,32,32,32,32,32,32]
def layout679 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout677 (.one layout678))) [10,32,32,32,32,32,32]
def layout680 : JsonBytes.Cert := .padded [32] (.array (.more layout676 (.one layout679))) [10,32,32,32,32]
def layout681 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [99,111,110,115,116,97,110,116] [] layout673 (.one [10,32,32,32,32,32,32] [108,111,103,115] [] layout680))) []
def layout682 : JsonBytes.Cert := .padded [32] (.string [48]) []
def layout683 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) []
def layout684 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [51]) [10,32,32,32,32,32,32,32,32]
def layout685 : JsonBytes.Cert := .padded [32] (.array (.more layout683 (.one layout684))) []
def layout686 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout687 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout688 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout689 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout690 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout691 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout692 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout688 (.more layout689 (.more layout690 (.one layout691))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout693 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout686 (.more layout687 (.one layout692)))) []
def layout694 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout695 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout696 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout697 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout698 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout699 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout700 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout696 (.more layout697 (.more layout698 (.one layout699))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout701 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout694 (.more layout695 (.one layout700)))) []
def layout702 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout703 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout704 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout705 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout706 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout707 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout708 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout704 (.more layout705 (.more layout706 (.one layout707))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout709 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout702 (.more layout703 (.one layout708)))) [10,32,32,32,32,32,32,32,32]
def layout710 : JsonBytes.Cert := .padded [32] (.array (.more layout693 (.more layout701 (.one layout709)))) [10,32,32,32,32,32,32]
def layout711 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout685 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout710))) []
def layout712 : JsonBytes.Cert := .padded [32] (.string [45,51]) [10,32,32,32,32]
def layout713 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [116,97,110,103,101,110,116] [] layout711 (.one [10,32,32,32,32,32,32] [109,105,115,115,105,110,103,95,116,114,97,99,101,95,99,111,114,114,101,99,116,105,111,110] [] layout712))) []
def layout714 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout715 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32,32,32]
def layout716 : JsonBytes.Cert := .padded [32] (.array (.more layout714 (.one layout715))) []
def layout717 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout718 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout719 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout720 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout721 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout722 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout723 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout719 (.more layout720 (.more layout721 (.one layout722))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout724 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout717 (.more layout718 (.one layout723)))) [10,32,32,32,32,32,32,32,32]
def layout725 : JsonBytes.Cert := .padded [32] (.array (.one layout724)) [10,32,32,32,32,32,32]
def layout726 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout716 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout725))) []
def layout727 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout728 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32,32,32]
def layout729 : JsonBytes.Cert := .padded [32] (.array (.more layout727 (.one layout728))) []
def layout730 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout731 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout732 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout733 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout734 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout735 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout736 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout732 (.more layout733 (.more layout734 (.one layout735))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout737 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout730 (.more layout731 (.one layout736)))) []
def layout738 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout739 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout740 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout741 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout742 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout743 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout744 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout740 (.more layout741 (.more layout742 (.one layout743))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout745 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout738 (.more layout739 (.one layout744)))) [10,32,32,32,32,32,32,32,32]
def layout746 : JsonBytes.Cert := .padded [32] (.array (.more layout737 (.one layout745))) [10,32,32,32,32,32,32]
def layout747 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout729 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout746))) []
def layout748 : JsonBytes.Cert := .padded [32] (.string [112,111,115,105,116,105,118,101,95,105,110,102,105,110,105,116,121]) []
def layout749 : JsonBytes.Cert := .padded [32] (.string [48]) [10,32,32,32,32]
def layout750 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [114,101,102,101,114,101,110,99,101] [] layout726 (.more [10,32,32,32,32,32,32] [116,97,110,103,101,110,116] [] layout747 (.more [10,32,32,32,32,32,32] [114,105,103,104,116,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout748 (.one [10,32,32,32,32,32,32] [115,117,112,112,111,114,116,101,100,95,112,97,105,114,105,110,103] [] layout749))))) [10,32,32]
def layout751 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32] [115,99,104,101,109,97,95,118,101,114,115,105,111,110] [] layout376 (.more [10,32,32,32,32] [102,97,109,105,108,121] [] layout377 (.more [10,32,32,32,32] [114,101,102,101,114,101,110,99,101] [] layout406 (.more [10,32,32,32,32] [116,97,110,103,101,110,116] [] layout443 (.more [10,32,32,32,32] [115,117,112,112,111,114,116,95,105,115,111,109,101,116,114,121] [] layout480 (.more [10,32,32,32,32] [115,117,112,112,111,114,116,95,112,114,111,106,101,99,116,111,114] [] layout533 (.more [10,32,32,32,32] [114,97,100,105,117,115] [] layout534 (.more [10,32,32,32,32] [100,105,97,103,111,110,97,108,95,100,111,109,105,110,97,110,99,101,95,108,111,119,101,114] [] layout538 (.more [10,32,32,32,32] [114,101,102,101,114,101,110,99,101,95,119,101,105,103,104,116,115] [] layout542 (.more [10,32,32,32,32] [97,109,98,105,101,110,116,95,114,101,102,101,114,101,110,99,101] [] layout595 (.more [10,32,32,32,32] [97,109,98,105,101,110,116,95,116,97,110,103,101,110,116] [] layout672 (.more [10,32,32,32,32] [101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout681 (.more [10,32,32,32,32] [114,101,108,97,116,105,118,101,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout682 (.more [10,32,32,32,32] [117,110,110,111,114,109,97,108,105,122,101,100,95,99,111,110,116,114,111,108] [] layout713 (.one [10,32,32,32,32] [99,104,97,110,103,105,110,103,95,115,117,112,112,111,114,116,95,99,111,110,116,114,111,108] [] layout750)))))))))))))))) []
def layout752 : JsonBytes.Cert := .padded [32] (.natural [49]) []
def layout753 : JsonBytes.Cert := .padded [32] (.string [99,111,109,109,117,116,105,110,103]) []
def layout754 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout755 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32]
def layout756 : JsonBytes.Cert := .padded [32] (.array (.more layout754 (.one layout755))) []
def layout757 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout758 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout759 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [51,47,52]) []
def layout760 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout761 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout762 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout763 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout759 (.more layout760 (.more layout761 (.one layout762))))) [10,32,32,32,32,32,32,32,32]
def layout764 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout757 (.more layout758 (.one layout763)))) []
def layout765 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout766 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout767 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) []
def layout768 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout769 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout770 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout771 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout767 (.more layout768 (.more layout769 (.one layout770))))) [10,32,32,32,32,32,32,32,32]
def layout772 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout765 (.more layout766 (.one layout771)))) [10,32,32,32,32,32,32]
def layout773 : JsonBytes.Cert := .padded [32] (.array (.more layout764 (.one layout772))) [10,32,32,32,32]
def layout774 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout756 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout773))) []
def layout775 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout776 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32]
def layout777 : JsonBytes.Cert := .padded [32] (.array (.more layout775 (.one layout776))) []
def layout778 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout779 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout780 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout781 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout782 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout783 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout784 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout780 (.more layout781 (.more layout782 (.one layout783))))) [10,32,32,32,32,32,32,32,32]
def layout785 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout778 (.more layout779 (.one layout784)))) []
def layout786 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout787 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout788 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout789 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout790 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout791 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout792 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout788 (.more layout789 (.more layout790 (.one layout791))))) [10,32,32,32,32,32,32,32,32]
def layout793 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout786 (.more layout787 (.one layout792)))) [10,32,32,32,32,32,32]
def layout794 : JsonBytes.Cert := .padded [32] (.array (.more layout785 (.one layout793))) [10,32,32,32,32]
def layout795 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout777 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout794))) []
def layout796 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [52]) []
def layout797 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32]
def layout798 : JsonBytes.Cert := .padded [32] (.array (.more layout796 (.one layout797))) []
def layout799 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout800 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout801 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [51,47,53]) []
def layout802 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout803 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout804 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout805 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout801 (.more layout802 (.more layout803 (.one layout804))))) [10,32,32,32,32,32,32,32,32]
def layout806 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout799 (.more layout800 (.one layout805)))) []
def layout807 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout808 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout809 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout810 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout811 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout812 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout813 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout809 (.more layout810 (.more layout811 (.one layout812))))) [10,32,32,32,32,32,32,32,32]
def layout814 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout807 (.more layout808 (.one layout813)))) []
def layout815 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout816 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout817 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout818 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout819 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [52,47,53]) []
def layout820 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout821 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout817 (.more layout818 (.more layout819 (.one layout820))))) [10,32,32,32,32,32,32,32,32]
def layout822 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout815 (.more layout816 (.one layout821)))) [10,32,32,32,32,32,32]
def layout823 : JsonBytes.Cert := .padded [32] (.array (.more layout806 (.more layout814 (.one layout822)))) [10,32,32,32,32]
def layout824 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout798 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout823))) []
def layout825 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [52]) []
def layout826 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [52]) [10,32,32,32,32,32,32]
def layout827 : JsonBytes.Cert := .padded [32] (.array (.more layout825 (.one layout826))) []
def layout828 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout829 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout830 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,50,53]) []
def layout831 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout832 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout833 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout834 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout830 (.more layout831 (.more layout832 (.one layout833))))) [10,32,32,32,32,32,32,32,32]
def layout835 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout828 (.more layout829 (.one layout834)))) []
def layout836 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout837 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout838 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout839 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout840 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,50,47,50,53]) []
def layout841 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout842 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout838 (.more layout839 (.more layout840 (.one layout841))))) [10,32,32,32,32,32,32,32,32]
def layout843 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout836 (.more layout837 (.one layout842)))) []
def layout844 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout845 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout846 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout847 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout848 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout849 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout850 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout846 (.more layout847 (.more layout848 (.one layout849))))) [10,32,32,32,32,32,32,32,32]
def layout851 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout844 (.more layout845 (.one layout850)))) []
def layout852 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout853 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout854 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout855 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout856 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,50,47,50,53]) []
def layout857 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout858 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout854 (.more layout855 (.more layout856 (.one layout857))))) [10,32,32,32,32,32,32,32,32]
def layout859 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout852 (.more layout853 (.one layout858)))) []
def layout860 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout861 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout862 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,54,47,50,53]) []
def layout863 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout864 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout865 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout866 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout862 (.more layout863 (.more layout864 (.one layout865))))) [10,32,32,32,32,32,32,32,32]
def layout867 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout860 (.more layout861 (.one layout866)))) [10,32,32,32,32,32,32]
def layout868 : JsonBytes.Cert := .padded [32] (.array (.more layout835 (.more layout843 (.more layout851 (.more layout859 (.one layout867)))))) [10,32,32,32,32]
def layout869 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout827 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout868))) []
def layout870 : JsonBytes.Cert := .padded [32] (.string [49,47,54,52]) []
def layout871 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [52,55,47,54,52]) []
def layout872 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,53,47,54,52]) [10,32,32,32,32]
def layout873 : JsonBytes.Cert := .padded [32] (.array (.more layout871 (.one layout872))) []
def layout874 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [51,47,52]) []
def layout875 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32] (.string [49,47,52]) [10,32,32,32,32]
def layout876 : JsonBytes.Cert := .padded [32] (.array (.more layout874 (.one layout875))) []
def layout877 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [52]) []
def layout878 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [52]) [10,32,32,32,32,32,32]
def layout879 : JsonBytes.Cert := .padded [32] (.array (.more layout877 (.one layout878))) []
def layout880 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout881 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout882 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [50,55,47,49,48,48]) []
def layout883 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout884 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout885 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout886 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout882 (.more layout883 (.more layout884 (.one layout885))))) [10,32,32,32,32,32,32,32,32]
def layout887 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout880 (.more layout881 (.one layout886)))) []
def layout888 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout889 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout890 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout891 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout892 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,57,47,50,53]) []
def layout893 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout894 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout890 (.more layout891 (.more layout892 (.one layout893))))) [10,32,32,32,32,32,32,32,32]
def layout895 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout888 (.more layout889 (.one layout894)))) []
def layout896 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout897 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout898 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) []
def layout899 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout900 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout901 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout902 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout898 (.more layout899 (.more layout900 (.one layout901))))) [10,32,32,32,32,32,32,32,32]
def layout903 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout896 (.more layout897 (.one layout902)))) []
def layout904 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout905 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout906 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout907 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout908 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,50,53]) []
def layout909 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout910 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout906 (.more layout907 (.more layout908 (.one layout909))))) [10,32,32,32,32,32,32,32,32]
def layout911 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout904 (.more layout905 (.one layout910)))) []
def layout912 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout913 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout914 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,50,47,50,53]) []
def layout915 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout916 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout917 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout918 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout914 (.more layout915 (.more layout916 (.one layout917))))) [10,32,32,32,32,32,32,32,32]
def layout919 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout912 (.more layout913 (.one layout918)))) [10,32,32,32,32,32,32]
def layout920 : JsonBytes.Cert := .padded [32] (.array (.more layout887 (.more layout895 (.more layout903 (.more layout911 (.one layout919)))))) [10,32,32,32,32]
def layout921 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout879 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout920))) []
def layout922 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [52]) []
def layout923 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.natural [52]) [10,32,32,32,32,32,32]
def layout924 : JsonBytes.Cert := .padded [32] (.array (.more layout922 (.one layout923))) []
def layout925 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout926 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout927 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [57,47,50,53]) []
def layout928 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout929 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout930 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout931 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout927 (.more layout928 (.more layout929 (.one layout930))))) [10,32,32,32,32,32,32,32,32]
def layout932 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout925 (.more layout926 (.one layout931)))) []
def layout933 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout934 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout935 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout936 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout937 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49,50,47,50,53]) []
def layout938 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout939 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout935 (.more layout936 (.more layout937 (.one layout938))))) [10,32,32,32,32,32,32,32,32]
def layout940 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout933 (.more layout934 (.one layout939)))) []
def layout941 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout942 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout943 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout944 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout945 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout946 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout947 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout943 (.more layout944 (.more layout945 (.one layout946))))) [10,32,32,32,32,32,32,32,32]
def layout948 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout941 (.more layout942 (.one layout947)))) []
def layout949 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout950 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout951 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout952 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout953 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,50,47,50,53]) []
def layout954 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout955 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout951 (.more layout952 (.more layout953 (.one layout954))))) [10,32,32,32,32,32,32,32,32]
def layout956 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout949 (.more layout950 (.one layout955)))) []
def layout957 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout958 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout959 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49,54,47,50,53]) []
def layout960 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout961 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout962 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32]
def layout963 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout959 (.more layout960 (.more layout961 (.one layout962))))) [10,32,32,32,32,32,32,32,32]
def layout964 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout957 (.more layout958 (.one layout963)))) [10,32,32,32,32,32,32]
def layout965 : JsonBytes.Cert := .padded [32] (.array (.more layout932 (.more layout940 (.more layout948 (.more layout956 (.one layout964)))))) [10,32,32,32,32]
def layout966 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [115,104,97,112,101] [] layout924 (.one [10,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout965))) []
def layout967 : JsonBytes.Cert := .padded [32] (.string [48]) []
def layout968 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout969 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [51,47,52]) [10,32,32,32,32,32,32,32,32]
def layout970 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout968 (.one layout969))) []
def layout971 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout972 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.string [49,47,52]) [10,32,32,32,32,32,32,32,32]
def layout973 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32] (.array (.more layout971 (.one layout972))) [10,32,32,32,32,32,32]
def layout974 : JsonBytes.Cert := .padded [32] (.array (.more layout970 (.one layout973))) [10,32,32,32,32]
def layout975 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [99,111,110,115,116,97,110,116] [] layout967 (.one [10,32,32,32,32,32,32] [108,111,103,115] [] layout974))) []
def layout976 : JsonBytes.Cert := .padded [32] (.string [48]) []
def layout977 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout978 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32,32,32]
def layout979 : JsonBytes.Cert := .padded [32] (.array (.more layout977 (.one layout978))) []
def layout980 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout981 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout982 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout983 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout984 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout985 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout986 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout982 (.more layout983 (.more layout984 (.one layout985))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout987 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout980 (.more layout981 (.one layout986)))) []
def layout988 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout989 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout990 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout991 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout992 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout993 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout994 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout990 (.more layout991 (.more layout992 (.one layout993))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout995 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout988 (.more layout989 (.one layout994)))) [10,32,32,32,32,32,32,32,32]
def layout996 : JsonBytes.Cert := .padded [32] (.array (.more layout987 (.one layout995))) [10,32,32,32,32,32,32]
def layout997 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout979 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout996))) []
def layout998 : JsonBytes.Cert := .padded [32] (.string [45,50]) [10,32,32,32,32]
def layout999 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [116,97,110,103,101,110,116] [] layout997 (.one [10,32,32,32,32,32,32] [109,105,115,115,105,110,103,95,116,114,97,99,101,95,99,111,114,114,101,99,116,105,111,110] [] layout998))) []
def layout1000 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout1001 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32,32,32]
def layout1002 : JsonBytes.Cert := .padded [32] (.array (.more layout1000 (.one layout1001))) []
def layout1003 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout1004 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout1005 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout1006 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout1007 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout1008 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout1009 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout1005 (.more layout1006 (.more layout1007 (.one layout1008))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout1010 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout1003 (.more layout1004 (.one layout1009)))) [10,32,32,32,32,32,32,32,32]
def layout1011 : JsonBytes.Cert := .padded [32] (.array (.one layout1010)) [10,32,32,32,32,32,32]
def layout1012 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout1002 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout1011))) []
def layout1013 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) []
def layout1014 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.natural [50]) [10,32,32,32,32,32,32,32,32]
def layout1015 : JsonBytes.Cert := .padded [32] (.array (.more layout1013 (.one layout1014))) []
def layout1016 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout1017 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [48]) []
def layout1018 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [45,49]) []
def layout1019 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout1020 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout1021 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout1022 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout1018 (.more layout1019 (.more layout1020 (.one layout1021))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout1023 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout1016 (.more layout1017 (.one layout1022)))) []
def layout1024 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout1025 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.natural [49]) []
def layout1026 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [49]) []
def layout1027 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout1028 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) []
def layout1029 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32,32,32] (.string [48]) [10,32,32,32,32,32,32,32,32,32,32,32,32]
def layout1030 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32,32,32] (.array (.more layout1026 (.more layout1027 (.more layout1028 (.one layout1029))))) [10,32,32,32,32,32,32,32,32,32,32]
def layout1031 : JsonBytes.Cert := .padded [10,32,32,32,32,32,32,32,32,32,32] (.array (.more layout1024 (.more layout1025 (.one layout1030)))) [10,32,32,32,32,32,32,32,32]
def layout1032 : JsonBytes.Cert := .padded [32] (.array (.more layout1023 (.one layout1031))) [10,32,32,32,32,32,32]
def layout1033 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32,32,32] [115,104,97,112,101] [] layout1015 (.one [10,32,32,32,32,32,32,32,32] [101,110,116,114,105,101,115] [] layout1032))) []
def layout1034 : JsonBytes.Cert := .padded [32] (.string [112,111,115,105,116,105,118,101,95,105,110,102,105,110,105,116,121]) []
def layout1035 : JsonBytes.Cert := .padded [32] (.string [48]) [10,32,32,32,32]
def layout1036 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32,32,32] [114,101,102,101,114,101,110,99,101] [] layout1012 (.more [10,32,32,32,32,32,32] [116,97,110,103,101,110,116] [] layout1033 (.more [10,32,32,32,32,32,32] [114,105,103,104,116,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout1034 (.one [10,32,32,32,32,32,32] [115,117,112,112,111,114,116,101,100,95,112,97,105,114,105,110,103] [] layout1035))))) [10,32,32]
def layout1037 : JsonBytes.Cert := .padded [32] (.object (.more [10,32,32,32,32] [115,99,104,101,109,97,95,118,101,114,115,105,111,110] [] layout752 (.more [10,32,32,32,32] [102,97,109,105,108,121] [] layout753 (.more [10,32,32,32,32] [114,101,102,101,114,101,110,99,101] [] layout774 (.more [10,32,32,32,32] [116,97,110,103,101,110,116] [] layout795 (.more [10,32,32,32,32] [115,117,112,112,111,114,116,95,105,115,111,109,101,116,114,121] [] layout824 (.more [10,32,32,32,32] [115,117,112,112,111,114,116,95,112,114,111,106,101,99,116,111,114] [] layout869 (.more [10,32,32,32,32] [114,97,100,105,117,115] [] layout870 (.more [10,32,32,32,32] [100,105,97,103,111,110,97,108,95,100,111,109,105,110,97,110,99,101,95,108,111,119,101,114] [] layout873 (.more [10,32,32,32,32] [114,101,102,101,114,101,110,99,101,95,119,101,105,103,104,116,115] [] layout876 (.more [10,32,32,32,32] [97,109,98,105,101,110,116,95,114,101,102,101,114,101,110,99,101] [] layout921 (.more [10,32,32,32,32] [97,109,98,105,101,110,116,95,116,97,110,103,101,110,116] [] layout966 (.more [10,32,32,32,32] [101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout975 (.more [10,32,32,32,32] [114,101,108,97,116,105,118,101,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101] [] layout976 (.more [10,32,32,32,32] [117,110,110,111,114,109,97,108,105,122,101,100,95,99,111,110,116,114,111,108] [] layout999 (.one [10,32,32,32,32] [99,104,97,110,103,105,110,103,95,115,117,112,112,111,114,116,95,99,111,110,116,114,111,108] [] layout1036)))))))))))))))) [10]
def layout1038 : JsonBytes.Cert := .padded [] (.object (.more [10,32,32] [110,111,110,99,111,109,109,117,116,105,110,103] [] layout375 (.more [10,32,32] [102,108,97,116] [] layout751 (.one [10,32,32] [99,111,109,109,117,116,105,110,103] [] layout1037)))) [10]
def inputChunk0 : JsonBytes.Bytes := [123,10,32,32,34,110,111,110,99,111,109,109,117,116,105,110,103,34,58,32,123,10,32,32,32,32,34,115,99,104,101,109,97,95,118,101,114,115,105,111,110,34,58,32,49,44,10,32,32,32,32,34,102,97,109,105,108,121,34,58,32,34,110,111,110,99,111,109,109,117,116,105,110,103,34,44,10,32,32,32,32,34,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,50,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32]
def inputChunk1 : JsonBytes.Bytes := [32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,44,10,32,32,32]
def inputChunk2 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32]
def inputChunk3 : JsonBytes.Bytes := [32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,50,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32]
def inputChunk4 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,47,50,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,115,117,112,112,111,114,116,95,105,115,111,109,101,116,114,121,34,58,32,123,10,32,32,32]
def inputChunk5 : JsonBytes.Bytes := [32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,51,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32]
def inputChunk6 : JsonBytes.Bytes := [32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32]
def inputChunk7 : JsonBytes.Bytes := [48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,52,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,115,117,112,112,111,114,116,95,112,114,111,106,101,99,116,111,114,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,53,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32]
def inputChunk8 : JsonBytes.Bytes := [32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32]
def inputChunk9 : JsonBytes.Bytes := [32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32]
def inputChunk10 : JsonBytes.Bytes := [32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32]
def inputChunk11 : JsonBytes.Bytes := [32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,114,97,100,105,117,115,34,58,32,34,49,47,54,52,34,44,10,32,32,32,32,34,100,105,97,103,111,110,97,108,95,100,111,109,105,110,97,110,99,101,95,108,111,119,101,114,34,58,32,91,10,32,32,32,32,32,32,34,54,49,47,49,50,56,34,44,10,32,32,32,32,32,32,34,50,57,47,49,50,56,34,44,10,32,32,32,32,32,32,34,49,47,52,34,10,32,32,32,32,93,44,10,32,32,32,32,34,114,101,102,101,114,101,110,99,101,95,119,101,105,103,104,116,115,34,58,32,91,10,32,32,32,32,32,32,34,49,47,50,34,44,10,32,32,32,32,32,32,34,49,47,52,34,44,10,32,32,32,32,32,32,34,49,47,52,34,10,32,32,32,32,93,44,10,32,32,32,32,34,97,109,98,105,101,110,116,95,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32]
def inputChunk12 : JsonBytes.Bytes := [32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,53,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,53,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32]
def inputChunk13 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32]
def inputChunk14 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10]
def inputChunk15 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,56,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,97,109,98,105,101,110,116,95,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,53,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10]
def inputChunk16 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,51,47,49,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32]
def inputChunk17 : JsonBytes.Bytes := [32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,51]
def inputChunk18 : JsonBytes.Bytes := [47,49,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,50,47,53,34,44,10,32,32,32,32]
def inputChunk19 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32]
def inputChunk20 : JsonBytes.Bytes := [32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,50,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32]
def inputChunk21 : JsonBytes.Bytes := [34,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,123,10,32,32,32,32,32,32,34,99,111,110,115,116,97,110,116,34,58,32,34,48,34,44,10,32,32,32,32,32,32,34,108,111,103,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,34,49,47,50,34,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,114,101,108,97,116,105,118,101,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,34,48,34,44,10,32,32,32,32,34,117,110,110,111,114,109,97,108,105,122,101,100,95,99,111,110,116,114,111,108,34,58,32,123,10,32,32,32,32]
def inputChunk22 : JsonBytes.Bytes := [32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32]
def inputChunk23 : JsonBytes.Bytes := [32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32]
def inputChunk24 : JsonBytes.Bytes := [32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,109,105,115,115,105,110,103,95,116,114,97,99,101,95,99,111,114,114,101,99,116,105,111,110,34,58,32,34,45,51,34,10,32,32,32,32,125,44,10,32,32,32,32,34,99,104,97,110,103,105,110,103,95,115,117,112,112,111,114,116,95,99,111,110,116,114,111,108,34,58,32,123,10,32,32,32,32,32,32,34,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32]
def inputChunk25 : JsonBytes.Bytes := [32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105]
def inputChunk26 : JsonBytes.Bytes := [101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34]
def inputChunk27 : JsonBytes.Bytes := [48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,114,105,103,104,116,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,34,112,111,115,105,116,105,118,101,95,105,110,102,105,110,105,116,121,34,44,10,32,32,32,32,32,32,34,115,117,112,112,111,114,116,101,100,95,112,97,105,114,105,110,103,34,58,32,34,48,34,10,32,32,32,32,125,10,32,32,125,44,10,32,32,34,102,108,97,116,34,58,32,123,10,32,32,32,32,34,115,99,104,101,109,97,95,118,101,114,115,105,111,110,34,58,32,49,44,10,32,32,32,32,34,102,97,109,105,108,121,34,58,32,34,102,108,97,116,34,44,10,32,32,32,32,34,114,101,102,101,114,101,110,99,101]
def inputChunk28 : JsonBytes.Bytes := [34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,51,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32]
def inputChunk29 : JsonBytes.Bytes := [32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,51,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,51,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,116,97]
def inputChunk30 : JsonBytes.Bytes := [110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32]
def inputChunk31 : JsonBytes.Bytes := [32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,50,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,47,50,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32]
def inputChunk32 : JsonBytes.Bytes := [32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,115,117,112,112,111,114,116,95,105,115,111,109,101,116,114,121,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32]
def inputChunk33 : JsonBytes.Bytes := [32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,51,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32]
def inputChunk34 : JsonBytes.Bytes := [32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,52,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32]
def inputChunk35 : JsonBytes.Bytes := [32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,115,117,112,112,111,114,116,95,112,114,111,106,101,99,116,111,114,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,53,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32]
def inputChunk36 : JsonBytes.Bytes := [32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32]
def inputChunk37 : JsonBytes.Bytes := [32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32]
def inputChunk38 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,34,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,114,97,100,105,117,115,34,58,32,34,49,47,54,52,34,44,10,32,32,32,32,34,100,105,97,103,111,110,97,108,95,100,111,109,105,110,97,110]
def inputChunk39 : JsonBytes.Bytes := [99,101,95,108,111,119,101,114,34,58,32,91,10,32,32,32,32,32,32,34,49,49,57,47,51,56,52,34,44,10,32,32,32,32,32,32,34,49,49,57,47,51,56,52,34,44,10,32,32,32,32,32,32,34,49,47,51,34,10,32,32,32,32,93,44,10,32,32,32,32,34,114,101,102,101,114,101,110,99,101,95,119,101,105,103,104,116,115,34,58,32,91,10,32,32,32,32,32,32,34,49,47,51,34,44,10,32,32,32,32,32,32,34,49,47,51,34,44,10,32,32,32,32,32,32,34,49,47,51,34,10,32,32,32,32,93,44,10,32,32,32,32,34,97,109,98,105,101,110,116,95,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,53,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32]
def inputChunk40 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,51,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,52,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93]
def inputChunk41 : JsonBytes.Bytes := [44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,51,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,51,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34]
def inputChunk42 : JsonBytes.Bytes := [48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,52,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,54,47,55,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32]
def inputChunk43 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,97,109,98,105,101,110,116,95,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,53,44,10,32,32,32,32,32,32,32,32,53,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34]
def inputChunk44 : JsonBytes.Bytes := [48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,51,47,49,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32]
def inputChunk45 : JsonBytes.Bytes := [32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,51,47,49,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32]
def inputChunk46 : JsonBytes.Bytes := [32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,50,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32]
def inputChunk47 : JsonBytes.Bytes := [32,51,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,50,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32]
def inputChunk48 : JsonBytes.Bytes := [32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,123,10,32,32,32,32,32,32,34,99,111,110,115,116,97,110,116,34,58,32,34,48,34,44,10,32,32,32,32,32,32,34,108,111,103,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44]
def inputChunk49 : JsonBytes.Bytes := [10,32,32,32,32,32,32,32,32,32,32,34,49,47,51,34,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,34,49,47,51,34,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,114,101,108,97,116,105,118,101,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,34,48,34,44,10,32,32,32,32,34,117,110,110,111,114,109,97,108,105,122,101,100,95,99,111,110,116,114,111,108,34,58,32,123,10,32,32,32,32,32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,51,44,10,32,32,32,32,32,32,32,32,32,32,51,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58]
def inputChunk50 : JsonBytes.Bytes := [32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32]
def inputChunk51 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,109,105,115,115,105,110,103,95,116,114]
def inputChunk52 : JsonBytes.Bytes := [97,99,101,95,99,111,114,114,101,99,116,105,111,110,34,58,32,34,45,51,34,10,32,32,32,32,125,44,10,32,32,32,32,34,99,104,97,110,103,105,110,103,95,115,117,112,112,111,114,116,95,99,111,110,116,114,111,108,34,58,32,123,10,32,32,32,32,32,32,34,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32]
def inputChunk53 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32]
def inputChunk54 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32]
def inputChunk55 : JsonBytes.Bytes := [32,32,32,32,34,114,105,103,104,116,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,34,112,111,115,105,116,105,118,101,95,105,110,102,105,110,105,116,121,34,44,10,32,32,32,32,32,32,34,115,117,112,112,111,114,116,101,100,95,112,97,105,114,105,110,103,34,58,32,34,48,34,10,32,32,32,32,125,10,32,32,125,44,10,32,32,34,99,111,109,109,117,116,105,110,103,34,58,32,123,10,32,32,32,32,34,115,99,104,101,109,97,95,118,101,114,115,105,111,110,34,58,32,49,44,10,32,32,32,32,34,102,97,109,105,108,121,34,58,32,34,99,111,109,109,117,116,105,110,103,34,44,10,32,32,32,32,34,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32]
def inputChunk56 : JsonBytes.Bytes := [32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,51,47,52,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32]
def inputChunk57 : JsonBytes.Bytes := [32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32]
def inputChunk58 : JsonBytes.Bytes := [32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,115,117,112,112,111,114,116,95,105,115,111,109,101,116,114,121,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,52,44,10,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32]
def inputChunk59 : JsonBytes.Bytes := [32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,51,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32]
def inputChunk60 : JsonBytes.Bytes := [32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,52,47,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,115,117,112,112,111,114,116,95,112,114,111,106,101,99,116,111,114,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,52,44,10,32,32,32,32,32,32,32,32,52,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32]
def inputChunk61 : JsonBytes.Bytes := [32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34]
def inputChunk62 : JsonBytes.Bytes := [48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32]
def inputChunk63 : JsonBytes.Bytes := [32,32,34,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,114,97,100,105,117,115,34,58,32,34,49,47,54,52,34,44,10,32,32,32,32,34,100,105,97,103,111,110,97,108,95,100,111,109,105,110,97,110,99,101,95,108,111,119,101]
def inputChunk64 : JsonBytes.Bytes := [114,34,58,32,91,10,32,32,32,32,32,32,34,52,55,47,54,52,34,44,10,32,32,32,32,32,32,34,49,53,47,54,52,34,10,32,32,32,32,93,44,10,32,32,32,32,34,114,101,102,101,114,101,110,99,101,95,119,101,105,103,104,116,115,34,58,32,91,10,32,32,32,32,32,32,34,51,47,52,34,44,10,32,32,32,32,32,32,34,49,47,52,34,10,32,32,32,32,93,44,10,32,32,32,32,34,97,109,98,105,101,110,116,95,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,52,44,10,32,32,32,32,32,32,32,32,52,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,50]
def inputChunk65 : JsonBytes.Bytes := [55,47,49,48,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32]
def inputChunk66 : JsonBytes.Bytes := [49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32]
def inputChunk67 : JsonBytes.Bytes := [91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,97,109,98,105,101,110,116,95,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,52,44,10,32,32,32,32,32,32,32,32,52,10,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32]
def inputChunk68 : JsonBytes.Bytes := [32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,57,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,50,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10]
def inputChunk69 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,50,47,50,53,34,44,10,32,32,32]
def inputChunk70 : JsonBytes.Bytes := [32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,34,49,54,47,50,53,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,123,10,32,32,32,32,32,32,34,99,111,110,115,116,97,110,116,34,58,32,34,48,34,44,10,32,32,32,32,32,32,34,108,111,103,115,34,58]
def inputChunk71 : JsonBytes.Bytes := [32,91,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,34,51,47,52,34,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,34,49,47,52,34,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,93,10,32,32,32,32,125,44,10,32,32,32,32,34,114,101,108,97,116,105,118,101,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,34,48,34,44,10,32,32,32,32,34,117,110,110,111,114,109,97,108,105,122,101,100,95,99,111,110,116,114,111,108,34,58,32,123,10,32,32,32,32,32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,10,32]
def inputChunk72 : JsonBytes.Bytes := [32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32]
def inputChunk73 : JsonBytes.Bytes := [32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,109,105,115,115,105,110,103,95,116,114,97,99,101,95,99,111,114,114,101,99,116,105,111,110,34,58,32,34,45,50,34,10,32,32,32,32,125,44,10,32,32,32,32,34,99,104,97,110,103,105,110,103,95,115,117,112,112,111,114,116,95,99,111,110,116,114,111,108,34,58,32,123,10,32,32,32,32,32,32,34,114,101,102,101,114,101,110,99,101,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44,10,32,32,32,32,32,32,32,32,32,32,50,10,32,32]
def inputChunk74 : JsonBytes.Bytes := [32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,116,97,110,103,101,110,116,34,58,32,123,10,32,32,32,32,32,32,32,32,34,115,104,97,112,101,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,50,44]
def inputChunk75 : JsonBytes.Bytes := [10,32,32,32,32,32,32,32,32,32,32,50,10,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,34,101,110,116,114,105,101,115,34,58,32,91,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,48,44,10,32,32,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,45,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,44,10,32,32,32,32,32,32,32,32,32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32,32,32,49,44,10,32,32,32,32,32,32,32,32,32,32]
def inputChunk76 : JsonBytes.Bytes := [32,32,91,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,49,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,44,10,32,32,32,32,32,32,32,32,32,32,32,32,32,32,34,48,34,10,32,32,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,32,32,93,10,32,32,32,32,32,32,125,44,10,32,32,32,32,32,32,34,114,105,103,104,116,95,101,110,116,114,111,112,121,95,100,101,114,105,118,97,116,105,118,101,34,58,32,34,112,111,115,105,116,105,118,101,95,105,110,102,105,110,105,116,121,34,44,10,32,32,32,32,32,32,34,115,117,112,112,111,114,116,101,100,95,112,97,105,114,105,110,103,34,58,32,34,48,34,10,32,32,32,32,125,10,32,32,125,10,125,10]

def originalBytes : JsonBytes.Bytes := [inputChunk0,inputChunk1,inputChunk2,inputChunk3,inputChunk4,inputChunk5,inputChunk6,inputChunk7,inputChunk8,inputChunk9,inputChunk10,inputChunk11,inputChunk12,inputChunk13,inputChunk14,inputChunk15,inputChunk16,inputChunk17,inputChunk18,inputChunk19,inputChunk20,inputChunk21,inputChunk22,inputChunk23,inputChunk24,inputChunk25,inputChunk26,inputChunk27,inputChunk28,inputChunk29,inputChunk30,inputChunk31,inputChunk32,inputChunk33,inputChunk34,inputChunk35,inputChunk36,inputChunk37,inputChunk38,inputChunk39,inputChunk40,inputChunk41,inputChunk42,inputChunk43,inputChunk44,inputChunk45,inputChunk46,inputChunk47,inputChunk48,inputChunk49,inputChunk50,inputChunk51,inputChunk52,inputChunk53,inputChunk54,inputChunk55,inputChunk56,inputChunk57,inputChunk58,inputChunk59,inputChunk60,inputChunk61,inputChunk62,inputChunk63,inputChunk64,inputChunk65,inputChunk66,inputChunk67,inputChunk68,inputChunk69,inputChunk70,inputChunk71,inputChunk72,inputChunk73,inputChunk74,inputChunk75,inputChunk76].flatten
def layout : JsonBytes.Cert := layout1038

end SixBirdsQGGR.Certificate.EntropyVariationRecord.Original.P12Bytes
/- P4870 fuel_v2 SOURCE ONLY. Append after the unchanged P4867 DATA declarations
through `def layout`, replacing the old provisional API's theorem suffix.
No original bytes, layout nodes, complete rawAll, or mathematical targets change.
-/
namespace SixBirdsQGGR.Certificate.EntropyVariationRecord.Original.P12Bytes
open Lean

def byteFuel : Nat := 128

/-- Earn the explicit bound for ALL 1039 layout nodes; no bound assumption. -/
theorem original_layout_fits :
    JsonBytes.fits byteFuel (.value layout) = true := by rfl

/-- The bound theorem guarantees completion, distinct from JSON acceptance. -/
theorem original_layout_evaluation_complete :
    ∃ r, JsonBytes.evaluate byteFuel (.value layout) = some r :=
  JsonBytes.evaluate_complete_of_fits byteFuel (.value layout) original_layout_fits

compositional_bytes_begin originalBytes_render :
  JsonBytes.render byteFuel layout = some originalBytes

compositional_bytes_chunk originalBytes_render p4875_index 0 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 1 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 2 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 3 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 4 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 5 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 6 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 7 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 8 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 9 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 10 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 11 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 12 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 13 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 14 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 15 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 16 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 17 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 18 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 19 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 20 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 21 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 22 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 23 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 24 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 25 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 26 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 27 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 28 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 29 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 30 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 31 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 32 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 33 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 34 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 35 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 36 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 37 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 38 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 39 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 40 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 41 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 42 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 43 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 44 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 45 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 46 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 47 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 48 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 49 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 50 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 51 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 52 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 53 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 54 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 55 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 56 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 57 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 58 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 59 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 60 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 61 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 62 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 63 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 64 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 65 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 66 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 67 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 68 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 69 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 70 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 71 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 72 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 73 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 74 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 75 p4875_width 256
compositional_bytes_chunk originalBytes_render p4875_index 76 p4875_width 222

compositional_bytes_end originalBytes_render p4875_chunks 77 p4875_bytes 19678

/- The existing `layout_checks` declaration follows unchanged, then the existing
original_document/original_decode proofs apply to this exact same theorem type.
-/

theorem layout_checks : JsonBytes.check byteFuel layout = some rawAll := by rfl

theorem original_document : JsonBytes.Document originalBytes rawAll :=
  JsonBytes.bind_sound originalBytes_render layout_checks

theorem original_decode :
    JsonBytes.decode byteFuel originalBytes layout = some rawAll :=
  JsonBytes.decode_of_binding originalBytes_render layout_checks

/- Each malformed control also earns sufficient fuel. Its rejection therefore
cannot be explained by running out of fuel. -/
theorem nonWhitespace_padding_fits :
    JsonBytes.fits 8 (.value (.padded [0] .null [])) = true := by rfl

theorem nonWhitespace_padding_rejected :
    JsonBytes.check 8 (.padded [0] .null []) = none := by rfl

theorem redundant_leading_zero_fits :
    JsonBytes.fits 8 (.value (.natural [48,49])) = true := by rfl

theorem redundant_leading_zero_rejected :
    JsonBytes.check 8 (.natural [48,49]) = none := by rfl

theorem duplicate_key_fits :
    JsonBytes.fits 8
      (.value (.object (.more [] [120] [] .null (.one [] [120] [] .null)))) = true := by rfl

theorem duplicate_key_rejected :
    JsonBytes.check 8
      (.object (.more [] [120] [] .null (.one [] [120] [] .null))) = none := by rfl

end SixBirdsQGGR.Certificate.EntropyVariationRecord.Original.P12Bytes

/- P4881 SOURCE ONLY: append after complete Variation007 and the qualified
JsonBytes006/P12Bytes binding declarations. No existing source/data is changed.
The new executable entry point has proof-free inputs and an explicit label
guard. NativeReturn is an OUTPUT proposition proved from existing finite Tests.
-/
namespace SixBirdsQGGR.Certificate.EntropyVariationRecord

open Lean
open Filter Topology Asymptotics EntropyVariation
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

/-- Execute the whole outer-document/family-field/data path. All failure
branches reject, including a selected key whose decoded family label differs. -/
def decodeByteFamily? (fuel : Nat) (bytes : JsonBytes.Bytes) (cert : JsonBytes.Cert)
    (selected : Family) : Option Data := do
  let outer ← JsonBytes.decode fuel bytes cert
  let raw ← Recovery.field outer selected.text
  let d ← decode? raw
  if d.family = selected then some d else none

/-- The same independent finite check used for structured P12 certificates. -/
def acceptsByteFamily (fuel : Nat) (bytes : JsonBytes.Bytes) (cert : JsonBytes.Cert)
    (selected : Family) : Bool :=
  match decodeByteFamily? fuel bytes cert selected with
  | none => false
  | some d => check d

/-- Generic acceptance introduction keeps large concrete inputs opaque. -/
theorem acceptsByteFamily_of_decoded
    {fuel : Nat} {bytes : JsonBytes.Bytes} {cert : JsonBytes.Cert}
    {selected : Family} {d : Data}
    (hd : decodeByteFamily? fuel bytes cert selected = some d)
    (hc : check d = true) : acceptsByteFamily fuel bytes cert selected = true := by
  simpa only [acceptsByteFamily, hd] using hc

theorem decodeByteFamily_of_steps
    {fuel : Nat} {bytes : JsonBytes.Bytes} {cert : JsonBytes.Cert}
    {selected : Family} {outer raw : Json} {d : Data}
    (hb : JsonBytes.decode fuel bytes cert = some outer)
    (hf : Recovery.field outer selected.text = some raw)
    (hd : decode? raw = some d) (hl : d.family = selected) :
    decodeByteFamily? fuel bytes cert selected = some d := by
  simp only [decodeByteFamily?, Bind.bind, hb, Option.bind_some, hf, hd, if_pos hl]

theorem decodeByteFamily_steps
    {fuel : Nat} {bytes : JsonBytes.Bytes} {cert : JsonBytes.Cert}
    {selected : Family} {d : Data}
    (h : decodeByteFamily? fuel bytes cert selected = some d) :
    ∃ outer raw, JsonBytes.decode fuel bytes cert = some outer ∧
      Recovery.field outer selected.text = some raw ∧
      decode? raw = some d ∧ d.family = selected := by
  unfold decodeByteFamily? at h
  simp only [Bind.bind] at h
  cases hb : JsonBytes.decode fuel bytes cert with
  | none => simp [hb] at h
  | some outer =>
      simp only [hb, Option.bind_some] at h
      cases hf : Recovery.field outer selected.text with
      | none => simp [hf] at h
      | some raw =>
          simp only [hf, Option.bind_some] at h
          cases hd : decode? raw with
          | none => simp [hd] at h
          | some result =>
              simp only [hd, Option.bind_some] at h
              by_cases hl : result.family = selected
              · simp only [if_pos hl, Option.some.injEq] at h
                cases h
                exact ⟨outer, raw, rfl, hf, hd, hl⟩
              · simp [hl] at h

/- This proposition preserves the actual native carriers/readouts, not a
rational surrogate or a definition of entropy as a spectral sum. Every field
below is proved by a checked generic mathematical theorem in Variation007.
The closed interval and every all-real-t statement are kept distinct.
-/
structure NativeReturn (d : Data) : Prop where
  referencePositive : (A d).value.PosDef
  referenceTrace : Matrix.trace (A d).value = 1
  tangentHermitian : (H d).value.IsHermitian
  tangentTrace : Matrix.trace (H d).value = 0
  curveHermitian : ∀ t : ℝ, (curve d t).IsHermitian
  curveTrace : ∀ t : ℝ, Matrix.trace (curve d t) = 1
  sourcePositive : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) → (curve d t).PosDef
  sourceDensity : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) →
    ∃ ρ : Density (Fin (dimension d)), ρ.matrix = curve d t ∧ ρ.matrix.PosDef
  sourceRank : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) → (curve d t).rank = dimension d
  sourceNullity : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) → matrixNullity (curve d t) = 0
  ambientDensity : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) →
    ∃ ρ : Density (Fin (dimension d + 2)), ρ.matrix = ambientCurve d t
  encoding : IsEncoding (V d).value
  projector : (P d).value = (V d).value * (V d).valueᴴ
  projectorIdempotent : (P d).value * (P d).value = (P d).value
  encodedCurve : ∀ t : ℝ,
    ambientCurve d t = (V d).value * curve d t * (V d).valueᴴ
  tangentSupport : (P d).value * (ambientH d).value * (P d).value = (ambientH d).value
  curveSupport : ∀ t : ℝ,
    (P d).value * ambientCurve d t * (P d).value = ambientCurve d t
  ambientRank : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) →
    (ambientCurve d t).rank = dimension d
  ambientNullity : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) →
    matrixNullity (ambientCurve d t) = 2
  positiveSourceSpectrum : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) →
    ∀ i : Fin (dimension d), 0 < spectralValue d t i
  exactAmbientZeros : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) →
    ∀ i : Fin (dimension d + 2),
      ambientSpectralValue d t i = 0 ↔ dimension d ≤ i.val
  sourceCharpoly : ∀ t : ℝ, (curve d t).charpoly =
    ∏ i : Fin (dimension d), (Polynomial.X - Polynomial.C (spectralValue d t i : ℂ))
  ambientCharpoly : ∀ t : ℝ, (ambientCurve d t).charpoly =
    ∏ i : Fin (dimension d + 2),
      (Polynomial.X - Polynomial.C (ambientSpectralValue d t i : ℂ))
  ambientKernelFactor : ∀ t : ℝ, (ambientCurve d t).charpoly =
    (Polynomial.X : Polynomial ℂ)^2 * (curve d t).charpoly
  sourceRoots : ∀ t : ℝ, (curve d t).charpoly.roots =
    Multiset.map (fun i => (spectralValue d t i : ℂ)) Finset.univ.val
  ambientRoots : ∀ t : ℝ, (ambientCurve d t).charpoly.roots =
    Multiset.map (fun i => (ambientSpectralValue d t i : ℂ)) Finset.univ.val
  sourceCFC : ∀ t : ℝ, vonNeumannEntropy (curve d t) = spectralEntropy d t
  ambientCFC : ∀ t : ℝ, vonNeumannEntropy (ambientCurve d t) =
    -∑ i : Fin (dimension d + 2),
      ambientSpectralValue d t i * Real.log (ambientSpectralValue d t i)
  entropyEncoding : ∀ t : ℝ,
    vonNeumannEntropy (ambientCurve d t) = vonNeumannEntropy (curve d t)
  entropyDerivative : HasDerivAt (fun t : ℝ => vonNeumannEntropy (curve d t))
    (logValue d.entropyDerivative) 0
  ambientEntropyDerivative : HasDerivAt (fun t : ℝ => vonNeumannEntropy (ambientCurve d t))
    (logValue d.entropyDerivative) 0
  spectralEntropyDerivative : HasDerivAt (spectralEntropy d) (logValue d.entropyDerivative) 0
  sourceLog : supportedLog (A d).value =
    Matrix.diagonal (fun i => (Real.log (weight d i : ℝ) : ℂ))
  ambientLog : supportedLog (ambientA d).value = (V d).value *
    Matrix.diagonal (fun i => (Real.log (weight d i : ℝ) : ℂ)) * (V d).valueᴴ
  logArgumentsPositive : ∀ pair ∈ d.entropyDerivative.logs, (0 : ℝ) < pair.2
  sourcePairing : (Matrix.trace ((H d).value * (-supportedLog (A d).value))).re =
    logValue d.entropyDerivative
  ambientPairing : (Matrix.trace ((ambientH d).value * (-supportedLog (ambientA d).value))).re =
    logValue d.entropyDerivative
  relativeZero : relativeEntropy (curve d 0) (A d).value = 0
  relativeDerivative : HasDerivAt
    (fun t : ℝ => relativeEntropy (curve d t) (A d).value) 0 0
  ambientRelativeDerivative : HasDerivAt
    (fun t : ℝ => relativeEntropy (ambientCurve d t) (ambientA d).value) 0 0
  relativeRemainder :
    (fun t : ℝ => relativeEntropy (curve d t) (A d).value) =o[𝓝 0] (fun t : ℝ => t)
  ambientRelativeRemainder :
    (fun t : ℝ => relativeEntropy (ambientCurve d t) (ambientA d).value) =o[𝓝 0]
      (fun t : ℝ => t)
  relativeEncoding : ∀ t : ℝ, relativeEntropy (ambientCurve d t) (ambientA d).value =
    relativeEntropy (curve d t) (A d).value
  spectralRelative : ∀ t : ℝ,
    relativeEntropy (curve d t) (A d).value = spectralRelativeEntropy d t
  spectralRelativeZero : spectralRelativeEntropy d 0 = 0
  spectralRelativeDerivative : HasDerivAt (spectralRelativeEntropy d)
    (d.relativeDerivative : ℝ) 0
  relativeNonnegative : ∀ t : ℝ, |t| ≤ (d.radius : ℝ) →
    0 ≤ relativeEntropy (curve d t) (A d).value
  nativeIncrement : ∀ t : ℝ,
    vonNeumannEntropy (curve d t) - vonNeumannEntropy (A d).value +
      (Matrix.trace ((curve d t - (A d).value) * supportedLog (A d).value)).re +
      relativeEntropy (curve d t) (A d).value = 0
  spectralIncrement : ∀ t : ℝ, spectralEntropy d t - spectralEntropy d 0 +
    (Matrix.trace ((curve d t - (A d).value) * supportedLog (A d).value)).re +
      spectralRelativeEntropy d t = 0
  unnormalizedInput : (E.view (dimension d) (dimension d) d.unnormalized.tangent).value =
    (1 : CMatrix (Fin (dimension d)) (Fin (dimension d)))
  unnormalizedCorrection : (d.unnormalized.correction : ℝ) = -(dimension d : ℝ)
  unnormalizedDerivative : HasDerivAt (fun t : ℝ => vonNeumannEntropy ((A d).value + t •
    (E.view (dimension d) (dimension d) d.unnormalized.tangent).value))
      (-(Matrix.trace (supportedLog (A d).value)).re + (d.unnormalized.correction : ℝ)) 0
  unnormalizedCFC : ∀ t : ℝ,
    vonNeumannEntropy ((A d).value + t •
      (E.view (dimension d) (dimension d) d.unnormalized.tangent).value) =
      -∑ i : Fin (dimension d), ((weight d i : ℝ) + t) * Real.log ((weight d i : ℝ) + t)
  unnormalizedMissingTrace : ¬ HasDerivAt (fun t : ℝ => vonNeumannEntropy
    ((A d).value + t • (E.view (dimension d) (dimension d) d.unnormalized.tangent).value))
      (-(Matrix.trace (supportedLog (A d).value)).re) 0
  unnormalizedPairing :
    (Matrix.trace ((E.view (dimension d) (dimension d) d.unnormalized.tangent).value *
      (-supportedLog (A d).value))).re = -(Matrix.trace (supportedLog (A d).value)).re
  unnormalizedPairingNotDerivative : ¬ HasDerivAt (fun t : ℝ => vonNeumannEntropy
    ((A d).value + t • (E.view (dimension d) (dimension d) d.unnormalized.tangent).value))
      (Matrix.trace ((E.view (dimension d) (dimension d) d.unnormalized.tangent).value *
        (-supportedLog (A d).value))).re 0
  boundaryReference : (E.view 2 2 d.boundary.reference).value = EntropyControl.boundaryMatrix 0
  boundaryTangent : (E.view 2 2 d.boundary.tangent).value = EntropyControl.boundaryTangent
  boundaryCurve : ∀ t : ℝ,
    (E.view 2 2 d.boundary.reference).value + t • (E.view 2 2 d.boundary.tangent).value =
      EntropyControl.boundaryMatrix t
  boundaryNoFiniteDerivative : ∀ s : ℝ, ¬ HasDerivWithinAt (fun t : ℝ => vonNeumannEntropy
    ((E.view 2 2 d.boundary.reference).value + t • (E.view 2 2 d.boundary.tangent).value))
      s (Set.Ioi 0) 0
  boundaryDiverges : Filter.Tendsto (deriv (fun t : ℝ => vonNeumannEntropy
    ((E.view 2 2 d.boundary.reference).value + t • (E.view 2 2 d.boundary.tangent).value)))
      (𝓝[>] 0) Filter.atTop
  boundaryPairing : (Matrix.trace ((E.view 2 2 d.boundary.tangent).value *
    (-supportedLog (E.view 2 2 d.boundary.reference).value))).re =
      (d.boundary.supportedPairing : ℝ)
  noncommutingFamily : d.family = .noncommuting →
    (A d).value * (H d).value ≠ (H d).value * (A d).value ∧
      ∃ i j : Fin (dimension d), i ≠ j ∧ weight d i = weight d j
  commutingFamily : d.family = .commuting →
    (A d).value * (H d).value = (H d).value * (A d).value
  flatFamily : d.family = .flat → ∀ i j : Fin (dimension d), weight d i = weight d j
  flatStationary : d.family = .flat →
    HasDerivAt (fun t : ℝ => vonNeumannEntropy (curve d t)) 0 0

/-- Derived mathematical return. The caller supplies only independently
checked finite Tests; no native conclusion is assumed in Data or a premise. -/
theorem tests_nativeReturn {d : Data} (h : Tests d) : NativeReturn d := by
  refine {
    referencePositive := reference_positive h
    referenceTrace := reference_trace h
    tangentHermitian := tangent_hermitian h
    tangentTrace := tangent_trace h
    curveHermitian := curve_hermitian h
    curveTrace := curve_trace h
    sourcePositive := curve_positive_interval h
    sourceDensity := curve_density_interval h
    sourceRank := ?_
    sourceNullity := ?_
    ambientDensity := ambient_density_interval h
    encoding := isometry h
    projector := projector_value h
    projectorIdempotent := projector_idempotent h
    encodedCurve := ambient_curve h
    tangentSupport := tangent_fixed_support h
    curveSupport := ambient_curve_fixed_support h
    ambientRank := ambient_rank_interval h
    ambientNullity := ambient_kernel_dimension h
    positiveSourceSpectrum := spectralValue_positive_interval h
    exactAmbientZeros := ambient_zero_roots_exact h
    sourceCharpoly := source_charpoly h
    ambientCharpoly := ambient_charpoly_complete h
    ambientKernelFactor := ambient_charpoly h
    sourceRoots := source_roots h
    ambientRoots := ambient_roots h
    sourceCFC := spectralEntropy_native h
    ambientCFC := ambient_spectralEntropy_native h
    entropyEncoding := ambient_entropy h
    entropyDerivative := entropy_derivative h
    ambientEntropyDerivative := ambient_entropy_derivative h
    spectralEntropyDerivative := spectralEntropy_derivative h
    sourceLog := modular_log_diagonal h
    ambientLog := ambient_supported_log h
    logArgumentsPositive := log_arguments_positive h
    sourcePairing := slope_value h
    ambientPairing := ambient_modular_pair h
    relativeZero := relative_zero h
    relativeDerivative := ?_
    ambientRelativeDerivative := ambient_relative_derivative h
    relativeRemainder := relative_remainder h
    ambientRelativeRemainder := ambient_relative_remainder h
    relativeEncoding := ambient_relative h
    spectralRelative := spectralRelativeEntropy_native h
    spectralRelativeZero := spectralRelativeEntropy_zero h
    spectralRelativeDerivative := spectralRelativeEntropy_derivative h
    relativeNonnegative := relative_nonnegative_interval h
    nativeIncrement := increment_identity h
    spectralIncrement := spectral_increment_identity h
    unnormalizedInput := unnormalized_value h
    unnormalizedCorrection := ?_
    unnormalizedDerivative := unnormalized_derivative h
    unnormalizedCFC := unnormalized_entropy_sum h
    unnormalizedMissingTrace := unnormalized_missing_trace_detected h
    unnormalizedPairing := unnormalized_actual_pairing h
    unnormalizedPairingNotDerivative := unnormalized_actual_pairing_not_derivative h
    boundaryReference := boundary_reference_value h
    boundaryTangent := boundary_tangent_value h
    boundaryCurve := boundary_curve_value h
    boundaryNoFiniteDerivative := boundary_no_finite_derivative h
    boundaryDiverges := boundary_diverges h
    boundaryPairing := boundary_pairing h
    noncommutingFamily := family_noncommuting h
    commutingFamily := family_commuting h
    flatFamily := family_flat h
    flatStationary := flat_stationary h
  }
  · intro t ht
    rw [Matrix.rank_of_isUnit _ (curve_positive_interval h t ht).isUnit]
    simp
  · intro t ht
    rw [matrix_nullity_eq_sub_rank,
      Matrix.rank_of_isUnit _ (curve_positive_interval h t ht).isUnit]
    simp
  · simpa [h.relativeDerivative] using relative_derivative h
  · exact_mod_cast h.correction

/-- OUTPUT relation tying the same outer document and selected field to the
same decoded Data and all native conclusions. It is never an input record. -/
structure ByteFamilyReturn (fuel : Nat) (bytes : JsonBytes.Bytes) (cert : JsonBytes.Cert)
    (selected : Family) (outer raw : Json) (d : Data) : Prop where
  bytesDecode : JsonBytes.decode fuel bytes cert = some outer
  document : JsonBytes.Document bytes outer
  fieldDecode : Recovery.field outer selected.text = some raw
  hasField : Recovery.HasField outer selected.text raw
  dataDecode : decode? raw = some d
  denotes : Denotes raw d
  label : d.family = selected
  independentCheck : check d = true
  tests : Tests d
  native : NativeReturn d

theorem byteFamilyReturn_of_steps
    {fuel : Nat} {bytes : JsonBytes.Bytes} {cert : JsonBytes.Cert}
    {selected : Family} {outer raw : Json} {d : Data}
    (hb : JsonBytes.decode fuel bytes cert = some outer)
    (hf : Recovery.field outer selected.text = some raw)
    (hd : decode? raw = some d) (hl : d.family = selected) (hc : check d = true) :
    ByteFamilyReturn fuel bytes cert selected outer raw d := by
  have ht : Tests d := check_sound hc
  exact {
    bytesDecode := hb
    document := JsonBytes.decode_sound hb
    fieldDecode := hf
    hasField := (Recovery.field_iff outer selected.text raw).mp hf
    dataDecode := hd
    denotes := decode_sound hd
    label := hl
    independentCheck := hc
    tests := ht
    native := tests_nativeReturn ht
  }

/-- Universal executable-byte acceptance soundness: every fuel, actual byte
list, layout certificate, and selected family. No frozen-file specialization
or native property is assumed. Fuel exhaustion and wrong labels reject. -/
theorem acceptsByteFamily_sound
    {fuel : Nat} {bytes : JsonBytes.Bytes} {cert : JsonBytes.Cert} {selected : Family}
    (h : acceptsByteFamily fuel bytes cert selected = true) :
    ∃ outer raw d, ByteFamilyReturn fuel bytes cert selected outer raw d := by
  cases hd : decodeByteFamily? fuel bytes cert selected with
  | none => simp [acceptsByteFamily, hd] at h
  | some d =>
      have hc : check d = true := by simpa only [acceptsByteFamily, hd] using h
      obtain ⟨outer, raw, hb, hf, hdata, hl⟩ := decodeByteFamily_steps hd
      exact ⟨outer, raw, d, byteFamilyReturn_of_steps hb hf hdata hl hc⟩

namespace Original

def rawCase : Family → Json
  | .noncommuting => raw_noncommuting
  | .flat => raw_flat
  | .commuting => raw_commuting

def checkedData : Family → Data
  | .noncommuting => data_noncommuting
  | .flat => data_flat
  | .commuting => data_commuting

/-- Only the three-key outer lookup is reduced; matrix decoding is reused. -/
theorem rawAll_field (selected : Family) :
    Recovery.field rawAll selected.text = some (rawCase selected) := by
  cases selected <;> rfl

theorem rawCase_decodes (selected : Family) :
    decode? (rawCase selected) = some (checkedData selected) := by
  cases selected with
  | noncommuting => exact data_noncommuting_decodes
  | flat => exact data_flat_decodes
  | commuting => exact data_commuting_decodes

theorem checkedData_checked (selected : Family) : check (checkedData selected) = true := by
  cases selected with
  | noncommuting => exact data_noncommuting_checked
  | flat => exact data_flat_checked
  | commuting => exact data_commuting_checked

theorem checkedData_tests (selected : Family) : Tests (checkedData selected) := by
  cases selected with
  | noncommuting => exact data_noncommuting_tests
  | flat => exact data_flat_tests
  | commuting => exact data_commuting_tests

theorem rawCase_accepts (selected : Family) : accepts (rawCase selected) = true := by
  cases selected with
  | noncommuting => exact raw_noncommuting_accepts
  | flat => exact raw_flat_accepts
  | commuting => exact raw_commuting_accepts

theorem checkedData_label (selected : Family) : (checkedData selected).family = selected := by
  cases selected <;> rfl

namespace P12Bytes

/-- Reuse the accepted ALL-19678-byte original_decode theorem. -/
theorem original_byte_family_decodes (selected : Family) :
    decodeByteFamily? byteFuel originalBytes layout selected = some (checkedData selected) :=
  decodeByteFamily_of_steps original_decode (rawAll_field selected)
    (rawCase_decodes selected) (checkedData_label selected)

theorem original_byte_family_accepts (selected : Family) :
    acceptsByteFamily byteFuel originalBytes layout selected = true :=
  acceptsByteFamily_of_decoded (original_byte_family_decodes selected) (checkedData_checked selected)

/-- Exact instantiation: the outer AST is the decoded original rawAll, the
inner AST is its named field, and the Data is the corresponding original case. -/
theorem original_byte_family_native (selected : Family) :
    ByteFamilyReturn byteFuel originalBytes layout selected rawAll
      (rawCase selected) (checkedData selected) :=
  byteFamilyReturn_of_steps original_decode (rawAll_field selected)
    (rawCase_decodes selected) (checkedData_label selected) (checkedData_checked selected)

theorem original_noncommuting_byte_native :
    ByteFamilyReturn byteFuel originalBytes layout .noncommuting rawAll
      raw_noncommuting data_noncommuting := original_byte_family_native .noncommuting

theorem original_flat_byte_native :
    ByteFamilyReturn byteFuel originalBytes layout .flat rawAll
      raw_flat data_flat := original_byte_family_native .flat

theorem original_commuting_byte_native :
    ByteFamilyReturn byteFuel originalBytes layout .commuting rawAll
      raw_commuting data_commuting := original_byte_family_native .commuting

theorem original_all_byte_families : ∀ selected : Family,
    acceptsByteFamily byteFuel originalBytes layout selected = true ∧
    ByteFamilyReturn byteFuel originalBytes layout selected rawAll
      (rawCase selected) (checkedData selected) :=
  fun selected => ⟨original_byte_family_accepts selected, original_byte_family_native selected⟩

end P12Bytes
end Original
end SixBirdsQGGR.Certificate.EntropyVariationRecord
