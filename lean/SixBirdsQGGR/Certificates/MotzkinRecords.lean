import SixBirdsQGGR.Certificates.JsonMatrix
import SixBirdsQGGR.Moves.Motzkin

/-! P4475 CONSTRUCTION / UNQUALIFIED: root owns all compilation and acceptance.
Actual qggr-rational-motzkin-v1 typed JSON grammar, NOT scalar-string grammar.
The starting boundary is Lean.Json with strict integer tokens; neither raw byte
parsing nor CPython/Fraction interpreter equivalence is asserted. All scientific
record fields are data. No target, soundness assertion or reconstruction proof
is an input. Every dimension, including zero, remains legal. -/
namespace SixBirdsQGGR.Certificate.MotzkinRecord
open Lean
open scoped BigOperators
namespace M
export SixBirdsQGGR.Moves.Motzkin (Cell Multipliers SlackWitness balance boundary strictMass
  CertificateCondition WitnessCondition certificateCheck witnessCheck RealSolution rowValue rowValueQ
  checked_excludes_real_solution checked_witness_real_solution realSolution_iff_bounded_slack)
end M

/-- Strict integer AST tokens; Bool and nonzero decimal exponent are excluded. -/
def integer? : Json → Option ℤ
  | .num ⟨i,0⟩ => some i
  | _ => none

theorem integer_iff (raw : Json) (i : ℤ) :
    integer? raw=some i ↔ raw=.num ⟨i,0⟩ := by
  cases raw <;> simp only [integer?,reduceCtorEq]
  rename_i num
  rcases num with ⟨j,e⟩
  cases e <;> simp [integer?]

/-- Exactly the source _decode_q: [p,q], q>0, gcd(|p|,|q|)=1. -/
def rational? : Json → Option ℚ
  | .arr xs => match xs.toList with
      | [a,b] => do
          let p ← integer? a
          let q ← integer? b
          if 0<q ∧ p.natAbs.gcd q.natAbs=1 then some ((p:ℚ)/(q:ℚ)) else none
      | _ => none
  | _ => none

def RationalDenotes (raw : Json) (r : ℚ) : Prop :=
  ∃ p q : ℤ,raw=.arr #[.num ⟨p,0⟩,.num ⟨q,0⟩] ∧
    0<q ∧ p.natAbs.gcd q.natAbs=1 ∧ r=(p:ℚ)/(q:ℚ)

theorem rational_sound {raw : Json} {r : ℚ} (h : rational? raw=some r) :
    RationalDenotes raw r := by
  unfold rational? at h
  split at h
  · rename_i xs
    split at h
    · rename_i a b he
      cases hp : integer? a with
      | none => simp [hp] at h
      | some p =>
        cases hq : integer? b with
        | none => simp [hp,hq] at h
        | some q =>
          simp only [hp,hq] at h
          change (if 0<q ∧ p.natAbs.gcd q.natAbs=1 then some ((p:ℚ)/(q:ℚ)) else none)=some r at h
          split_ifs at h with hc
          cases h
          have hx : xs=#[a,b] := Array.toList_inj.mp he
          refine ⟨p,q,?_,hc.1,hc.2,rfl⟩
          rw [hx,(integer_iff _ _).mp hp,(integer_iff _ _).mp hq]
    · contradiction
  · contradiction

theorem rational_complete {raw : Json} {r : ℚ} (h : RationalDenotes raw r) :
    rational? raw=some r := by
  obtain ⟨p,q,rfl,hp,hg,rfl⟩ := h
  simp [rational?,integer?,hp,hg]

theorem rational_iff (raw : Json) (r : ℚ) :
    rational? raw=some r ↔ RationalDenotes raw r := ⟨rational_sound,rational_complete⟩

def array? {α : Type} (f : Json → Option α) : Json → Option (List α)
  | .arr xs => decodeList f xs.toList
  | _ => none

def ArrayDenotes {α : Type} (P : Json → α → Prop) (raw : Json) (xs : List α) : Prop :=
  ∃ js,raw=.arr js ∧ List.Forall₂ P js.toList xs

theorem array_iff {α : Type} (f : Json → Option α) (P : Json → α → Prop)
    (hf : ∀ j x,f j=some x ↔ P j x) (raw : Json) (xs : List α) :
    array? f raw=some xs ↔ ArrayDenotes P raw xs := by
  cases raw with
  | arr js =>
    rw [array?,decodeList_iff]
    constructor
    · intro h
      exact ⟨js,rfl,h.imp (fun j x h => (hf j x).mp h)⟩
    · rintro ⟨ks,he,h⟩
      cases he
      exact h.imp (fun j x h => (hf j x).mpr h)
  | _ => simp [array?,ArrayDenotes]

def HasField (raw : Json) (key : String) (v : Json) : Prop :=
  match raw with | .obj fs => field? fs key=some v | _ => False

def get? {α : Type} (raw : Json) (key : String) (f : Json → Option α) : Option α :=
  match raw with | .obj fs => (field? fs key).bind f | _ => none

def ExactKeys (raw : Json) (keys : List String) : Prop :=
  match raw with | .obj fs => fs.keys.Perm keys | _ => False

instance (raw : Json) (keys : List String) : Decidable (ExactKeys raw keys) := by
  cases raw <;> simp only [ExactKeys] <;> infer_instance

theorem bind_some_iff {α β : Type} (o : Option α) (f : α → Option β) (y : β) :
    o.bind f=some y ↔ ∃ x,o=some x ∧ f x=some y := by cases o <;> simp

theorem get_iff {α : Type} (raw : Json) (key : String) (f : Json → Option α) (x : α) :
    get? raw key f=some x ↔ ∃ v,HasField raw key v ∧ f v=some x := by
  cases raw <;> simp [get?,HasField,bind_some_iff]

structure Row where
  coefficients : List ℚ
  bound : ℚ
  deriving DecidableEq, Repr

structure CellData where
  «variables» : ℕ
  weak : List Row
  strict : List Row
  equal : List Row
  deriving DecidableEq, Repr

structure Weights where
  weak : List ℚ
  strict : List ℚ
  equal : List ℚ
  deriving DecidableEq, Repr

structure Data where
  cell : CellData
  multipliers : Weights
  deriving DecidableEq, Repr

def CellData.Valid (c : CellData) : Prop :=
  (∀ r∈c.weak,r.coefficients.length=c.variables) ∧
  (∀ r∈c.strict,r.coefficients.length=c.variables) ∧
  (∀ r∈c.equal,r.coefficients.length=c.variables)
instance (c : CellData) : Decidable c.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Data.Valid (d : Data) : Prop := d.cell.Valid ∧
  d.multipliers.weak.length=d.cell.weak.length ∧
  d.multipliers.strict.length=d.cell.strict.length ∧
  d.multipliers.equal.length=d.cell.equal.length
instance (d : Data) : Decidable d.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def row? (raw : Json) : Option Row :=
  if ExactKeys raw ["coefficients","bound"] then do
    let a ← get? raw "coefficients" (array? rational?)
    let b ← get? raw "bound" rational?
    some ⟨a,b⟩
  else none

def RowDenotes (raw : Json) (r : Row) : Prop :=
  ExactKeys raw ["coefficients","bound"] ∧
  (∃ a,HasField raw "coefficients" a ∧ ArrayDenotes RationalDenotes a r.coefficients) ∧
  (∃ b,HasField raw "bound" b ∧ RationalDenotes b r.bound)

theorem row_iff (raw : Json) (r : Row) : row? raw=some r ↔ RowDenotes raw r := by
  simp only [row?,RowDenotes]
  split_ifs with hk
  · simp only [bind,pure,bind_some_iff,Option.some.injEq]
    constructor
    · rintro ⟨a,ha,b,hb,he⟩
      cases he
      obtain ⟨ja,hja,hpa⟩ := (get_iff _ _ _ _).mp ha
      obtain ⟨jb,hjb,hpb⟩ := (get_iff _ _ _ _).mp hb
      exact ⟨hk,⟨ja,hja,(array_iff rational? RationalDenotes rational_iff _ _).mp hpa⟩,
        ⟨jb,hjb,rational_sound hpb⟩⟩
    · rintro ⟨_,⟨ja,hja,hpa⟩,⟨jb,hjb,hpb⟩⟩
      exact ⟨r.coefficients,(get_iff _ _ _ _).mpr ⟨ja,hja,
        (array_iff rational? RationalDenotes rational_iff _ _).mpr hpa⟩,
        r.bound,(get_iff _ _ _ _).mpr ⟨jb,hjb,rational_complete hpb⟩,rfl⟩
  · simp [hk]

def cell? (raw : Json) : Option CellData :=
  if ExactKeys raw ["variables","weak","strict","equal"] then do
    let n ← get? raw "variables" natural?
    let a ← get? raw "weak" (array? row?)
    let b ← get? raw "strict" (array? row?)
    let c ← get? raw "equal" (array? row?)
    let d : CellData := ⟨n,a,b,c⟩
    if d.Valid then some d else none
  else none

def CellDenotes (raw : Json) (c : CellData) : Prop :=
  ExactKeys raw ["variables","weak","strict","equal"] ∧
  HasField raw "variables" (.num ⟨.ofNat c.variables,0⟩) ∧
  (∃ a,HasField raw "weak" a ∧ ArrayDenotes RowDenotes a c.weak) ∧
  (∃ a,HasField raw "strict" a ∧ ArrayDenotes RowDenotes a c.strict) ∧
  (∃ a,HasField raw "equal" a ∧ ArrayDenotes RowDenotes a c.equal) ∧ c.Valid

theorem cell_iff (raw : Json) (c : CellData) : cell? raw=some c ↔ CellDenotes raw c := by
  simp only [cell?,CellDenotes]
  split_ifs with hk
  · simp only [bind,pure,bind_some_iff]
    constructor
    · rintro ⟨n,hn,a,ha,b,hb,e,he,hh⟩
      split_ifs at hh with hv
      cases hh
      obtain ⟨jn,hjn,hpn⟩ := (get_iff _ _ _ _).mp hn
      obtain ⟨ja,hja,hpa⟩ := (get_iff _ _ _ _).mp ha
      obtain ⟨jb,hjb,hpb⟩ := (get_iff _ _ _ _).mp hb
      obtain ⟨je,hje,hpe⟩ := (get_iff _ _ _ _).mp he
      exact ⟨hk,(natural_iff _ _).mp hpn ▸ hjn,
        ⟨ja,hja,(array_iff row? RowDenotes row_iff _ _).mp hpa⟩,
        ⟨jb,hjb,(array_iff row? RowDenotes row_iff _ _).mp hpb⟩,
        ⟨je,hje,(array_iff row? RowDenotes row_iff _ _).mp hpe⟩,hv⟩
    · rintro ⟨_,hn,⟨ja,hja,hpa⟩,⟨jb,hjb,hpb⟩,⟨je,hje,hpe⟩,hv⟩
      refine ⟨c.variables,(get_iff _ _ _ _).mpr ⟨_,hn,(natural_iff _ _).mpr rfl⟩,
        c.weak,(get_iff _ _ _ _).mpr ⟨ja,hja,(array_iff row? RowDenotes row_iff _ _).mpr hpa⟩,
        c.strict,(get_iff _ _ _ _).mpr ⟨jb,hjb,(array_iff row? RowDenotes row_iff _ _).mpr hpb⟩,
        c.equal,(get_iff _ _ _ _).mpr ⟨je,hje,(array_iff row? RowDenotes row_iff _ _).mpr hpe⟩,?_⟩
      simpa only [if_pos hv]
  · simp [hk]

def weights? (raw : Json) : Option Weights :=
  if ExactKeys raw ["weak","strict","equal"] then do
    let a ← get? raw "weak" (array? rational?)
    let b ← get? raw "strict" (array? rational?)
    let c ← get? raw "equal" (array? rational?)
    some ⟨a,b,c⟩
  else none

def WeightsDenotes (raw : Json) (w : Weights) : Prop :=
  ExactKeys raw ["weak","strict","equal"] ∧
  (∃ a,HasField raw "weak" a ∧ ArrayDenotes RationalDenotes a w.weak) ∧
  (∃ a,HasField raw "strict" a ∧ ArrayDenotes RationalDenotes a w.strict) ∧
  (∃ a,HasField raw "equal" a ∧ ArrayDenotes RationalDenotes a w.equal)

theorem weights_iff (raw : Json) (w : Weights) :
    weights? raw=some w ↔ WeightsDenotes raw w := by
  simp only [weights?,WeightsDenotes]
  split_ifs with hk
  · simp only [bind,pure,bind_some_iff,Option.some.injEq]
    constructor
    · rintro ⟨a,ha,b,hb,c,hc,he⟩
      cases he
      obtain ⟨ja,hja,hpa⟩ := (get_iff _ _ _ _).mp ha
      obtain ⟨jb,hjb,hpb⟩ := (get_iff _ _ _ _).mp hb
      obtain ⟨jc,hjc,hpc⟩ := (get_iff _ _ _ _).mp hc
      exact ⟨hk,⟨ja,hja,(array_iff rational? RationalDenotes rational_iff _ _).mp hpa⟩,
        ⟨jb,hjb,(array_iff rational? RationalDenotes rational_iff _ _).mp hpb⟩,
        ⟨jc,hjc,(array_iff rational? RationalDenotes rational_iff _ _).mp hpc⟩⟩
    · rintro ⟨_,⟨ja,hja,hpa⟩,⟨jb,hjb,hpb⟩,⟨jc,hjc,hpc⟩⟩
      exact ⟨w.weak,(get_iff _ _ _ _).mpr ⟨ja,hja,(array_iff rational? RationalDenotes rational_iff _ _).mpr hpa⟩,
        w.strict,(get_iff _ _ _ _).mpr ⟨jb,hjb,(array_iff rational? RationalDenotes rational_iff _ _).mpr hpb⟩,
        w.equal,(get_iff _ _ _ _).mpr ⟨jc,hjc,(array_iff rational? RationalDenotes rational_iff _ _).mpr hpc⟩,rfl⟩
  · simp [hk]

def schema? : Json → Option Unit
  | .str "qggr-rational-motzkin-v1" => some ()
  | _ => none

theorem schema_iff (raw : Json) :
    schema? raw=some () ↔ raw=.str "qggr-rational-motzkin-v1" := by
  unfold schema?
  split <;> simp_all

def decode? (raw : Json) : Option Data :=
  if ExactKeys raw ["schema","cell","multipliers"] then do
    let _ ← get? raw "schema" schema?
    let c ← get? raw "cell" cell?
    let w ← get? raw "multipliers" weights?
    let d : Data := ⟨c,w⟩
    if d.Valid then some d else none
  else none

def Denotes (raw : Json) (d : Data) : Prop :=
  ExactKeys raw ["schema","cell","multipliers"] ∧
  HasField raw "schema" (.str "qggr-rational-motzkin-v1") ∧
  (∃ c,HasField raw "cell" c ∧ CellDenotes c d.cell) ∧
  (∃ w,HasField raw "multipliers" w ∧ WeightsDenotes w d.multipliers) ∧ d.Valid

theorem decode_iff (raw : Json) (d : Data) : decode? raw=some d ↔ Denotes raw d := by
  simp only [decode?,Denotes]
  split_ifs with hk
  · simp only [bind,pure,bind_some_iff]
    constructor
    · rintro ⟨u,hu,c,hc,w,hw,he⟩
      cases u
      split_ifs at he with hv
      cases he
      obtain ⟨ju,hju,hpu⟩ := (get_iff _ _ _ _).mp hu
      obtain ⟨jc,hjc,hpc⟩ := (get_iff _ _ _ _).mp hc
      obtain ⟨jw,hjw,hpw⟩ := (get_iff _ _ _ _).mp hw
      exact ⟨hk,(schema_iff _).mp hpu ▸ hju,⟨jc,hjc,(cell_iff _ _).mp hpc⟩,
        ⟨jw,hjw,(weights_iff _ _).mp hpw⟩,hv⟩
    · rintro ⟨_,hu,⟨jc,hjc,hpc⟩,⟨jw,hjw,hpw⟩,hv⟩
      refine ⟨(),(get_iff _ _ _ _).mpr ⟨_,hu,(schema_iff _).mpr rfl⟩,
        d.cell,(get_iff _ _ _ _).mpr ⟨jc,hjc,(cell_iff _ _).mpr hpc⟩,
        d.multipliers,(get_iff _ _ _ _).mpr ⟨jw,hjw,(weights_iff _ _).mpr hpw⟩,?_⟩
      simpa only [if_pos hv]
  · simp [hk]

/-- The source zip/weighted-sum arithmetic, preserving row order and repetitions.
Only malformed dimensions can truncate; decode? checks all such dimensions. -/
def weighted (rows : List α) (weights : List ℚ) (f : α → ℚ) : ℚ :=
  ((rows.zip weights).map (fun p => p.2*f p.1)).sum

theorem weighted_fin (rows : List α) (weights : List ℚ)
    (h : weights.length=rows.length) (f : α → ℚ) :
    weighted rows weights f = ∑ i : Fin rows.length,weights.getD i.val 0*f (rows.get i) := by
  induction rows generalizing weights with
  | nil => cases weights <;> simp_all [weighted]
  | cons r rs ih =>
    cases weights with
    | nil => simp at h
    | cons w ws =>
      have ht : ws.length=rs.length := Nat.succ.inj h
      simpa [weighted,Fin.sum_univ_succ] using congrArg (w*f r + ·) (ih ws ht)

theorem forall_getD (xs : List ℚ) (P : ℚ → Prop) :
    (∀ q∈xs,P q) ↔ ∀ i : Fin xs.length,P (xs.getD i.val 0) := by
  simpa only [List.getD_eq_get] using (List.forall_mem_iff_get (l := xs) (p := P))

def CellData.toCell (c : CellData) : M.Cell c.variables c.weak.length c.strict.length c.equal.length where
  weakCoeffs := fun i j => (c.weak.get i).coefficients.getD j.val 0
  weakBounds := fun i => (c.weak.get i).bound
  strictCoeffs := fun i j => (c.strict.get i).coefficients.getD j.val 0
  strictBounds := fun i => (c.strict.get i).bound
  eqCoeffs := fun i j => (c.equal.get i).coefficients.getD j.val 0
  eqBounds := fun i => (c.equal.get i).bound

def Data.toMultipliers (d : Data) : M.Multipliers d.cell.weak.length d.cell.strict.length d.cell.equal.length :=
  ⟨fun i => d.multipliers.weak.getD i.val 0,
   fun i => d.multipliers.strict.getD i.val 0,
   fun i => d.multipliers.equal.getD i.val 0⟩

def sourceBalance (d : Data) (j : Fin d.cell.variables) : ℚ :=
  weighted d.cell.weak d.multipliers.weak (fun r => r.coefficients.getD j.val 0) +
  weighted d.cell.strict d.multipliers.strict (fun r => r.coefficients.getD j.val 0) +
  weighted d.cell.equal d.multipliers.equal (fun r => r.coefficients.getD j.val 0)

def sourceBoundary (d : Data) : ℚ :=
  weighted d.cell.weak d.multipliers.weak Row.bound +
  weighted d.cell.strict d.multipliers.strict Row.bound +
  weighted d.cell.equal d.multipliers.equal Row.bound

def sourceStrictMass (d : Data) : ℚ := d.multipliers.strict.sum

def SourceCondition (d : Data) : Prop :=
  (∀ q∈d.multipliers.weak,0≤q) ∧ (∀ q∈d.multipliers.strict,0≤q) ∧
  (∀ j,sourceBalance d j=0) ∧ sourceBoundary d≤0 ∧
  (sourceBoundary d<0 ∨ 0<sourceStrictMass d)
instance (d : Data) : Decidable (SourceCondition d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Invalid data reject; at the AST interface invalid data instead decode to none. -/
def check (d : Data) : Bool := decide (d.Valid ∧ SourceCondition d)

def accepts (raw : Json) : Bool := match decode? raw with | none => false | some d => check d

theorem balance_return (d : Data) (hv : d.Valid) (j : Fin d.cell.variables) :
    sourceBalance d j=M.balance d.cell.toCell d.toMultipliers j := by
  simp only [sourceBalance,M.balance,CellData.toCell,Data.toMultipliers,
    weighted_fin _ _ hv.2.1,weighted_fin _ _ hv.2.2.1,weighted_fin _ _ hv.2.2.2]

theorem boundary_return (d : Data) (hv : d.Valid) :
    sourceBoundary d=M.boundary d.cell.toCell d.toMultipliers := by
  simp only [sourceBoundary,M.boundary,CellData.toCell,Data.toMultipliers,
    weighted_fin _ _ hv.2.1,weighted_fin _ _ hv.2.2.1,weighted_fin _ _ hv.2.2.2]

theorem list_sum_fin (xs : List ℚ) :
    xs.sum=∑ i : Fin xs.length,xs.getD i.val 0 := by
  simpa only [List.ofFn_get,List.getD_eq_get] using (List.sum_ofFn (f := xs.get))

theorem strict_mass_return (d : Data) (hv : d.Valid) :
    sourceStrictMass d=M.strictMass d.toMultipliers := by
  change d.multipliers.strict.sum = ∑ i : Fin d.cell.strict.length,d.multipliers.strict.getD i.val 0
  have hh := list_sum_fin d.multipliers.strict
  erw [hv.2.2.1] at hh
  exact hh

/-- Nonzero strict vector is exactly positive mass under the ORIGINAL
nonnegativity premise; when the strict family is empty, both are false. -/
theorem strict_mass_nonzero_return (d : Data) (hv : d.Valid)
    (hz : ∀ q∈d.multipliers.strict,0≤q) :
    0<sourceStrictMass d ↔ d.toMultipliers.z≠0 := by
  rw [strict_mass_return d hv]
  apply SixBirdsQGGR.Moves.Motzkin.strictMass_pos_iff
  have hh := (forall_getD d.multipliers.strict (0≤·)).mp hz
  erw [hv.2.2.1] at hh
  exact hh

theorem condition_return (d : Data) (hv : d.Valid) :
    SourceCondition d ↔ M.CertificateCondition d.cell.toCell d.toMultipliers := by
  have hw := forall_getD d.multipliers.weak (0≤·)
  have hs := forall_getD d.multipliers.strict (0≤·)
  have hy : (∀ q∈d.multipliers.weak,0≤q) ↔
      ∀ i : Fin d.cell.weak.length,0≤d.multipliers.weak.getD i.val 0 := by
    erw [hv.2.1] at hw
    exact hw
  have hz : (∀ q∈d.multipliers.strict,0≤q) ↔
      ∀ i : Fin d.cell.strict.length,0≤d.multipliers.strict.getD i.val 0 := by
    erw [hv.2.2.1] at hs
    exact hs
  simp only [SourceCondition,M.CertificateCondition,SixBirdsQGGR.Moves.Motzkin.CertificateCondition,Data.toMultipliers,
    hy,hz,balance_return d hv,boundary_return d hv,strict_mass_return d hv]

theorem check_return (d : Data) (hv : d.Valid) :
    check d=M.certificateCheck d.cell.toCell d.toMultipliers := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,decide_eq_true_eq,M.certificateCheck,condition_return d hv,and_iff_right hv]
  rfl

theorem decoded_valid {raw : Json} {d : Data} (h : decode? raw=some d) : d.Valid :=
  ((decode_iff raw d).mp h).2.2.2.2

/-- Every row survives at its exact original length; the adapter cannot drop a
coefficient or invent a coordinate in any decoded record, including n=0. -/
theorem decoded_dimensions {raw : Json} {d : Data} (h : decode? raw=some d) :
    d.cell.Valid ∧ d.multipliers.weak.length=d.cell.weak.length ∧
    d.multipliers.strict.length=d.cell.strict.length ∧ d.multipliers.equal.length=d.cell.equal.length :=
  decoded_valid h

/-- A representative explicit no-padding return; strict/equality families use
exactly the same row adapter with their separately checked dimension clauses. -/
theorem decoded_weak_coefficient {raw : Json} {d : Data} (h : decode? raw=some d)
    (i : Fin d.cell.weak.length) (j : Fin d.cell.variables) :
    d.cell.toCell.weakCoeffs i j=(d.cell.weak.get i).coefficients[j.val]'(by
      rw [(decoded_valid h).1.1 _ (List.get_mem d.cell.weak i)]
      exact j.isLt) := by
  exact List.getD_eq_getElem _ _ (by
    rw [(decoded_valid h).1.1 _ (List.get_mem d.cell.weak i)]
    exact j.isLt)

noncomputable section

theorem checked_excludes_real_solution (d : Data) (h : check d=true) :
    ¬ ∃ x : Fin d.cell.variables → ℝ,M.RealSolution d.cell.toCell x := by
  have hh : d.Valid ∧ SourceCondition d := of_decide_eq_true h
  have hc : M.certificateCheck d.cell.toCell d.toMultipliers=true := by
    rw [← check_return d hh.1]
    exact h
  exact M.checked_excludes_real_solution d.cell.toCell d.toMultipliers hc

theorem accepted_excludes_real_solution {raw : Json} (h : accepts raw=true) :
    ∃ d,Denotes raw d ∧ ¬ ∃ x : Fin d.cell.variables → ℝ,M.RealSolution d.cell.toCell x := by
  cases hd : decode? raw with
  | none => simp [accepts,hd] at h
  | some d =>
    exact ⟨d,(decode_iff _ _).mp hd,checked_excludes_real_solution d (by simpa [accepts,hd] using h)⟩

/-- The SAME arbitrary real point has a positive bounded common strict slack;
this is the accepted original theorem, applied to the decoded original rows. -/
theorem decoded_real_solution_iff_bounded_slack {raw : Json} {d : Data}
    (_hd : decode? raw=some d) (x : Fin d.cell.variables → ℝ) :
    M.RealSolution d.cell.toCell x ↔
      (∀ i,M.rowValue (d.cell.toCell.weakCoeffs i) x≤(d.cell.toCell.weakBounds i:ℝ)) ∧
      (∀ i,M.rowValue (d.cell.toCell.eqCoeffs i) x=(d.cell.toCell.eqBounds i:ℝ)) ∧
      ∃ delta : ℝ,0<delta ∧ delta≤1 ∧
        ∀ j,M.rowValue (d.cell.toCell.strictCoeffs j) x+delta≤(d.cell.toCell.strictBounds j:ℝ) :=
  M.realSolution_iff_bounded_slack d.cell.toCell x
end

/-- Point/slack is the actual Python Witness data, not an invented JSON schema:
Python's certificate JSON has NO witness fields. The list checker below returns
to the original generic rational witness checker after the dimension test. -/
structure WitnessData where
  point : List ℚ
  slack : ℚ
  deriving DecidableEq, Repr

def WitnessData.toWitness (q : WitnessData) (n : ℕ) : M.SlackWitness n :=
  ⟨fun j => q.point.getD j.val 0,q.slack⟩

/-- Literal source _dot, with exact length checks supplied separately. -/
def sourceDot (xs ys : List ℚ) : ℚ := ((xs.zip ys).map (fun p => p.1*p.2)).sum

theorem source_dot_fin (xs ys : List ℚ) (h : ys.length=xs.length) :
    sourceDot xs ys=∑ i : Fin xs.length,xs.getD i.val 0*ys.getD i.val 0 := by
  simpa only [weighted,sourceDot,id_eq,List.getD_eq_get,mul_comm] using
    weighted_fin xs ys h id

theorem source_dot_return {n : ℕ} (xs ys : List ℚ) (hx : xs.length=n) (hy : ys.length=n) :
    sourceDot xs ys=M.rowValueQ (fun i : Fin n => xs.getD i.val 0) (fun i => ys.getD i.val 0) := by
  have hh := source_dot_fin xs ys (hy.trans hx.symm)
  erw [hx] at hh
  exact hh

/-- _dot(bounds,weights) is the row/weight weighted sum, using commutativity
of exact rational multiplication rather than changing an equality sign rule. -/
theorem source_dot_map (rows : List α) (weights : List ℚ) (f : α → ℚ) :
    sourceDot (rows.map f) weights=weighted rows weights f := by
  induction rows generalizing weights with
  | nil => simp [sourceDot,weighted]
  | cons r rs ih =>
    cases weights <;> simp_all [sourceDot,weighted,mul_comm]

/-- Actual Python balance comprehension is flattened over weak/strict/equal
families in this order. This exposes its grouping dictionary explicitly. -/
def evaluationBalance (d : Data) (j : Fin d.cell.variables) : ℚ :=
  (((d.cell.weak.zip d.multipliers.weak).map (fun p => p.2*p.1.coefficients.getD j.val 0)) ++
    ((d.cell.strict.zip d.multipliers.strict).map (fun p => p.2*p.1.coefficients.getD j.val 0)) ++
    ((d.cell.equal.zip d.multipliers.equal).map (fun p => p.2*p.1.coefficients.getD j.val 0))).sum

theorem evaluation_balance_grouped (d : Data) (j : Fin d.cell.variables) :
    evaluationBalance d j=sourceBalance d j := by
  simp only [evaluationBalance,sourceBalance,weighted,List.sum_append]

def evaluationBoundary (d : Data) : ℚ :=
  sourceDot (d.cell.weak.map Row.bound) d.multipliers.weak +
  sourceDot (d.cell.strict.map Row.bound) d.multipliers.strict +
  sourceDot (d.cell.equal.map Row.bound) d.multipliers.equal

theorem evaluation_boundary_grouped (d : Data) : evaluationBoundary d=sourceBoundary d := by
  simp only [evaluationBoundary,sourceBoundary,source_dot_map]

theorem evaluation_balance_return (d : Data) (hv : d.Valid) (j : Fin d.cell.variables) :
    evaluationBalance d j=M.balance d.cell.toCell d.toMultipliers j :=
  (evaluation_balance_grouped d j).trans (balance_return d hv j)

theorem evaluation_boundary_return (d : Data) (hv : d.Valid) :
    evaluationBoundary d=M.boundary d.cell.toCell d.toMultipliers :=
  (evaluation_boundary_grouped d).trans (boundary_return d hv)

/-- The source CertificateEvaluation.accepted, including nonnegativity of the
concatenated inequality weights and the strict/nonnegative-boundary branch. -/
def evaluationAccepted (d : Data) : Bool := decide
  ((∀ q∈d.multipliers.weak++d.multipliers.strict,0≤q) ∧
   (∀ j,evaluationBalance d j=0) ∧ evaluationBoundary d≤0 ∧
   (evaluationBoundary d<0 ∨ 0<d.multipliers.strict.sum))

theorem evaluation_acceptance_return (d : Data) (hv : d.Valid) :
    evaluationAccepted d=check d := by
  apply Bool.eq_iff_iff.mpr
  simp only [evaluationAccepted,check,decide_eq_true_eq,SourceCondition,
    List.forall_mem_append,evaluation_balance_grouped,evaluation_boundary_grouped,
    sourceStrictMass,and_iff_right hv,and_assoc]

def SourceWitnessCondition (c : CellData) (q : WitnessData) : Prop :=
  0<q.slack ∧ q.slack≤1 ∧
  (∀ r∈c.weak,sourceDot r.coefficients q.point≤r.bound) ∧
  (∀ r∈c.strict,sourceDot r.coefficients q.point+q.slack≤r.bound) ∧
  (∀ r∈c.equal,sourceDot r.coefficients q.point=r.bound)
instance (c : CellData) (q : WitnessData) : Decidable (SourceWitnessCondition c q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def witnessCheck (c : CellData) (q : WitnessData) : Bool :=
  decide (c.Valid ∧ q.point.length=c.variables ∧ SourceWitnessCondition c q)

theorem witness_condition_return (c : CellData) (q : WitnessData)
    (hv : c.Valid) (hp : q.point.length=c.variables) :
    SourceWitnessCondition c q ↔ M.WitnessCondition c.toCell (q.toWitness c.variables) := by
  simp only [SourceWitnessCondition,M.WitnessCondition,CellData.toCell,WitnessData.toWitness,
    List.forall_mem_iff_get]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · apply forall_congr'
    intro i
    rw [source_dot_return _ _ (hv.1 _ (List.get_mem c.weak i)) hp]
  · apply forall_congr'
    intro i
    rw [source_dot_return _ _ (hv.2.1 _ (List.get_mem c.strict i)) hp]
  · apply forall_congr'
    intro i
    rw [source_dot_return _ _ (hv.2.2 _ (List.get_mem c.equal i)) hp]

theorem witness_return (c : CellData) (q : WitnessData) (h : witnessCheck c q=true) :
    c.Valid ∧ q.point.length=c.variables ∧ M.witnessCheck c.toCell (q.toWitness c.variables)=true := by
  have hh : c.Valid ∧ q.point.length=c.variables ∧ SourceWitnessCondition c q := of_decide_eq_true h
  refine ⟨hh.1,hh.2.1,?_⟩
  exact (SixBirdsQGGR.Moves.Motzkin.witnessCheck_iff _ _).mpr
    ((witness_condition_return c q hh.1 hh.2.1).mp hh.2.2)

noncomputable section

theorem checked_witness_real_solution (c : CellData) (q : WitnessData)
    (h : witnessCheck c q=true) :
    M.RealSolution c.toCell (fun j => (q.point.getD j.val 0:ℝ)) :=
  M.checked_witness_real_solution c.toCell (q.toWitness c.variables) (witness_return c q h).2.2
end

namespace Original
/-- AST constructors only; no constructor assumes reducedness or acceptance. -/
def q (p d : ℤ) : Json := .arr #[.num ⟨p,0⟩,.num ⟨d,0⟩]
def vector (qs : List Json) : Json := .arr qs.toArray
def row (coefficients : List Json) (bound : Json) : Json :=
  Json.mkObj [("coefficients",vector coefficients),("bound",bound)]
def cell (n : Json) (weak strict equal : List Json) : Json :=
  Json.mkObj [("variables",n),("weak",vector weak),("strict",vector strict),("equal",vector equal)]
def weights (weak strict equal : List Json) : Json :=
  Json.mkObj [("weak",vector weak),("strict",vector strict),("equal",vector equal)]
def envelope (c w : Json) : Json :=
  Json.mkObj [("schema",.str "qggr-rational-motzkin-v1"),("cell",c),("multipliers",w)]
def nat (n : ℕ) : Json := .num ⟨.ofNat n,0⟩

/-- Literal AST transcription of run001/certificates.json[0], also run002[0]. -/
def raw001 : Json := envelope (cell (nat 0) [] [] [row [] (q 1 1)]) (weights [] [] [q (-1) 1])
def data001 : Data := ⟨⟨0,[],[],[⟨[],1⟩]⟩,⟨[],[],[-1]⟩⟩
/-- run001[1] = run002[1]: zero boundary, positive strict mass. -/
def raw002 : Json := envelope (cell (nat 0) [] [row [] (q 0 1)] []) (weights [] [q 1 1] [])
def data002 : Data := ⟨⟨0,[],[⟨[],0⟩],[]⟩,⟨[],[1],[]⟩⟩
/-- run001[2] = run002[2]: cancellation of two weak rows. -/
def raw003 : Json := envelope
  (cell (nat 1) [row [q 1 1] (q 0 1),row [q (-1) 1] (q (-1) 1)] [] [])
  (weights [q 1 1,q 1 1] [] [])
def data003 : Data := ⟨⟨1,[⟨[1],0⟩,⟨[-1],-1⟩],[],[]⟩,⟨[1,1],[],[]⟩⟩
/-- run002[3]: exact nonintegral weak row/multiplier arithmetic. -/
def raw004 : Json := envelope
  (cell (nat 1) [row [q 1 2] (q 0 1),row [q (-1) 3] (q (-1) 3)] [] [])
  (weights [q 2 3,q 1 1] [] [])
def data004 : Data := ⟨⟨1,[⟨[1/2],0⟩,⟨[-1/3],-1/3⟩],[],[]⟩,⟨[2/3,1],[],[]⟩⟩
/-- run002[4]: signed nonintegral equality multipliers. -/
def raw005 : Json := envelope
  (cell (nat 1) [] [] [row [q 2 3] (q 1 2),row [q (-1) 5] (q 0 1)])
  (weights [] [] [q (-3) 2,q (-5) 1])
def data005 : Data := ⟨⟨1,[],[],[⟨[2/3],1/2⟩,⟨[-1/5],0⟩]⟩,⟨[],[],[-3/2,-5]⟩⟩

theorem decoded001 : decode? raw001=some data001 := by decide +kernel
theorem decoded002 : decode? raw002=some data002 := by decide +kernel
theorem decoded003 : decode? raw003=some data003 := by decide +kernel
theorem decoded004 : decode? raw004=some data004 := by decide +kernel
theorem decoded005 : decode? raw005=some data005 := by decide +kernel

theorem checked001 : check data001=true := by decide +kernel
theorem checked002 : check data002=true := by decide +kernel
theorem checked003 : check data003=true := by decide +kernel
theorem checked004 : check data004=true := by decide +kernel
theorem checked005 : check data005=true := by decide +kernel

theorem accepted001 : accepts raw001=true := by rw [accepts,decoded001]; exact checked001
theorem accepted002 : accepts raw002=true := by rw [accepts,decoded002]; exact checked002
theorem accepted003 : accepts raw003=true := by rw [accepts,decoded003]; exact checked003
theorem accepted004 : accepts raw004=true := by rw [accepts,decoded004]; exact checked004
theorem accepted005 : accepts raw005=true := by rw [accepts,decoded005]; exact checked005

def run001 : Json := vector [raw001,raw002,raw003]
def run002 : Json := vector [raw001,raw002,raw003,raw004,raw005]

theorem run001_decoded : array? decode? run001=some [data001,data002,data003] := by
  simp only [run001,vector,array?,List.toList_toArray,decodeList,decoded001,decoded002,decoded003,
    Option.bind_some]
  rfl
theorem run002_decoded : array? decode? run002=some [data001,data002,data003,data004,data005] := by
  simp only [run002,vector,array?,List.toList_toArray,decodeList,decoded001,decoded002,decoded003,
    decoded004,decoded005,Option.bind_some]
  rfl

theorem fractional_weak_boundary : sourceBoundary data004= -1/3 := by decide +kernel
theorem fractional_equal_boundary : sourceBoundary data005= -3/4 := by decide +kernel
theorem strict_boundary_mass : sourceBoundary data002=0 ∧ sourceStrictMass data002=1 := by decide +kernel

noncomputable section

theorem excludes001 : ¬ ∃ x : Fin data001.cell.variables → ℝ,M.RealSolution data001.cell.toCell x :=
  checked_excludes_real_solution data001 checked001
theorem excludes002 : ¬ ∃ x : Fin data002.cell.variables → ℝ,M.RealSolution data002.cell.toCell x :=
  checked_excludes_real_solution data002 checked002
theorem excludes003 : ¬ ∃ x : Fin data003.cell.variables → ℝ,M.RealSolution data003.cell.toCell x :=
  checked_excludes_real_solution data003 checked003
theorem excludes004 : ¬ ∃ x : Fin data004.cell.variables → ℝ,M.RealSolution data004.cell.toCell x :=
  checked_excludes_real_solution data004 checked004
theorem excludes005 : ¬ ∃ x : Fin data005.cell.variables → ℝ,M.RealSolution data005.cell.toCell x :=
  checked_excludes_real_solution data005 checked005
end

/-- Valid-but-rejected records return some data and false, not a schema error. -/
def negativeStrict : Json := envelope (cell (nat 0) [] [row [] (q 0 1)] []) (weights [] [q (-1) 1] [])
def zeroStrict : Json := envelope (cell (nat 0) [] [row [] (q 0 1)] []) (weights [] [q 0 1] [])
def unbalanced : Json := envelope
  (cell (nat 1) [row [q 1 1] (q 0 1),row [q (-1) 1] (q (-1) 1)] [] [])
  (weights [q 0 1,q 1 1] [] [])
def empty : Json := envelope (cell (nat 0) [] [] []) (weights [] [] [])
def emptyData : Data := ⟨⟨0,[],[],[]⟩,⟨[],[],[]⟩⟩

theorem negative_strict_rejected : accepts negativeStrict=false := by decide +kernel
theorem zero_strict_rejected : accepts zeroStrict=false := by decide +kernel
theorem unbalanced_rejected : accepts unbalanced=false := by decide +kernel
theorem empty_decoded : decode? empty=some emptyData := by decide +kernel
theorem empty_certificate_rejected : accepts empty=false := by decide +kernel

def feasible : CellData := ⟨1,[⟨[1],1⟩],[⟨[-1],0⟩],[]⟩
def positiveWitness : WitnessData := ⟨[1/2],1/4⟩

theorem positive_slack_accepted : witnessCheck feasible positiveWitness=true := by decide +kernel
theorem zero_slack_rejected : witnessCheck feasible ⟨[1/2],0⟩=false := by decide +kernel
theorem empty_slack_accepted : witnessCheck emptyData.cell ⟨[],1⟩=true := by decide +kernel
theorem slack_cap_rejected : witnessCheck emptyData.cell ⟨[],2⟩=false := by decide +kernel

noncomputable section

theorem feasible_real_return : M.RealSolution feasible.toCell (fun j => (positiveWitness.point.getD j.val 0:ℝ)) :=
  checked_witness_real_solution feasible positiveWitness positive_slack_accepted

theorem empty_real_return : M.RealSolution emptyData.cell.toCell (fun _ => (0:ℝ)) := by
  exact checked_witness_real_solution emptyData.cell ⟨[],1⟩ empty_slack_accepted
end

/-- The thirteen exact malformed controls from verify_motzkin.py. Strict token
shape retains [true,1] and [0.5,1] rejection; no raw JSON parser is assumed. -/
def baseCell (b : Json) : Json := cell (nat 1) [row [q 1 1] b] [row [q (-1) 1] (q 0 1)] []
def baseWeights : Json := weights [q 0 1] [q 0 1] []
def base (b : Json) : Json := envelope (baseCell b) baseWeights

def malformed : List Json :=
  [base (q 1 0),base (q 2 2),base (q 0 2),base (q 1 (-2)),
   base (.arr #[.bool true,nat 1]),base (.arr #[.num ⟨5,1⟩,nat 1]),base (.str "1/2"),
   Json.mkObj [("schema",.str "unknown"),("cell",baseCell (q 1 1)),("multipliers",baseWeights)],
   envelope (cell (.bool true) [row [q 1 1] (q 1 1)] [row [q (-1) 1] (q 0 1)] []) baseWeights,
   envelope (cell (.num ⟨-1,0⟩) [row [q 1 1] (q 1 1)] [row [q (-1) 1] (q 0 1)] []) baseWeights,
   envelope (cell (nat 1) [row [] (q 1 1)] [row [q (-1) 1] (q 0 1)] []) baseWeights,
   envelope (baseCell (q 1 1)) (weights [q 0 1] [] []),
   Json.mkObj [("schema",.str "qggr-rational-motzkin-v1"),("cell",baseCell (q 1 1)),
     ("multipliers",baseWeights),("assumed_infeasible",.bool true)]]

theorem thirteen_malformed : malformed.length=13 := rfl
theorem all_malformed_rejected : ∀ raw∈malformed,decode? raw=none := by decide +kernel

end Original
end SixBirdsQGGR.Certificate.MotzkinRecord
