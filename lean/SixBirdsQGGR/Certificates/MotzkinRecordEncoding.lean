import SixBirdsQGGR.Certificates.MotzkinRecords
import SixBirdsQGGR.Moves.Motzkin

/-! P4513 SOURCE CONSTRUCTION — UNQUALIFIED. No compiler was run here.
Forward bridge: arbitrary original rational Cell/Multipliers -> ordered lists ->
actual qggr-rational-motzkin-v1 AST -> checked original real-cell semantics.
All dimensions may be zero. No reconstruction or soundness law is an input.
Only typed JSON AST/list semantics are claimed, not byte/CPython equivalence. -/
namespace SixBirdsQGGR.Certificate.MotzkinRecordEncoding
open Lean
open scoped BigOperators
namespace R
export SixBirdsQGGR.Certificate.MotzkinRecord (Row CellData Weights Data RationalDenotes
  ArrayDenotes RowDenotes CellDenotes WeightsDenotes Denotes)
end R
namespace M
export SixBirdsQGGR.Moves.Motzkin (Cell Multipliers SlackWitness CertificateCondition
  WitnessCondition certificateCheck witnessCheck RealSolution rowValueQ rowValue
  balance boundary strictMass certificateCheck_iff witnessCheck_iff
  checked_excludes_real_solution checked_witness_real_solution)
end M

/-- Canonical reduced integer pair, with an actual integer denominator token. -/
def rationalAst (r : ℚ) : Json := .arr #[.num ⟨r.num,0⟩,.num ⟨(r.den:ℤ),0⟩]

theorem rationalAst_denotes (r : ℚ) : R.RationalDenotes (rationalAst r) r := by
  refine ⟨r.num,(r.den:ℤ),rfl,?_,?_,?_⟩
  · exact_mod_cast r.den_pos
  · simpa only [Int.natAbs_natCast] using r.reduced
  · simpa only [Int.cast_natCast] using (Rat.num_div_den r).symm

def vectorAst (xs : List ℚ) : Json := .arr (xs.map rationalAst).toArray

theorem array_map_denotes {α : Type} (f : α → Json) (P : Json → α → Prop)
    (h : ∀ x,P (f x) x) (xs : List α) :
    R.ArrayDenotes P (.arr (xs.map f).toArray) xs := by
  refine ⟨(xs.map f).toArray,rfl,?_⟩
  simp only [List.toList_toArray]
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih => exact List.Forall₂.cons (h x) ih

theorem vectorAst_denotes (xs : List ℚ) : R.ArrayDenotes R.RationalDenotes (vectorAst xs) xs :=
  array_map_denotes rationalAst R.RationalDenotes rationalAst_denotes xs

def rowAst (r : R.Row) : Json := Json.mkObj
  [("coefficients",vectorAst r.coefficients),("bound",rationalAst r.bound)]

theorem rowAst_denotes (r : R.Row) : R.RowDenotes (rowAst r) r := by
  refine ⟨?_,⟨vectorAst r.coefficients,by rfl,vectorAst_denotes _⟩,
    ⟨rationalAst r.bound,by rfl,rationalAst_denotes _⟩⟩
  change (["bound","coefficients"] : List String).Perm ["coefficients","bound"]
  decide +kernel

def rowsAst (rs : List R.Row) : Json := .arr (rs.map rowAst).toArray

theorem rowsAst_denotes (rs : List R.Row) : R.ArrayDenotes R.RowDenotes (rowsAst rs) rs :=
  array_map_denotes rowAst R.RowDenotes rowAst_denotes rs

def cellAst (c : R.CellData) : Json := Json.mkObj
  [("variables",.num ⟨.ofNat c.variables,0⟩),("weak",rowsAst c.weak),
   ("strict",rowsAst c.strict),("equal",rowsAst c.equal)]

theorem cellAst_denotes (c : R.CellData) (hv : c.Valid) : R.CellDenotes (cellAst c) c := by
  refine ⟨?_,by rfl,⟨rowsAst c.weak,by rfl,rowsAst_denotes _⟩,
    ⟨rowsAst c.strict,by rfl,rowsAst_denotes _⟩,
    ⟨rowsAst c.equal,by rfl,rowsAst_denotes _⟩,hv⟩
  change (["equal","strict","variables","weak"] : List String).Perm ["variables","weak","strict","equal"]
  decide +kernel

def weightsAst (w : R.Weights) : Json := Json.mkObj
  [("weak",vectorAst w.weak),("strict",vectorAst w.strict),("equal",vectorAst w.equal)]

theorem weightsAst_denotes (w : R.Weights) : R.WeightsDenotes (weightsAst w) w := by
  refine ⟨?_,⟨vectorAst w.weak,by rfl,vectorAst_denotes _⟩,
    ⟨vectorAst w.strict,by rfl,vectorAst_denotes _⟩,
    ⟨vectorAst w.equal,by rfl,vectorAst_denotes _⟩⟩
  change (["equal","strict","weak"] : List String).Perm ["weak","strict","equal"]
  decide +kernel

def dataAst (d : R.Data) : Json := Json.mkObj
  [("schema",.str "qggr-rational-motzkin-v1"),("cell",cellAst d.cell),
   ("multipliers",weightsAst d.multipliers)]

theorem dataAst_denotes (d : R.Data) (hv : d.Valid) : R.Denotes (dataAst d) d := by
  refine ⟨?_,by rfl,⟨cellAst d.cell,by rfl,cellAst_denotes _ hv.1⟩,
    ⟨weightsAst d.multipliers,by rfl,weightsAst_denotes _⟩,hv⟩
  change (["cell","multipliers","schema"] : List String).Perm ["schema","cell","multipliers"]
  decide +kernel

theorem decode_dataAst (d : R.Data) (hv : d.Valid) :
    MotzkinRecord.decode? (dataAst d)=some d :=
  (MotzkinRecord.decode_iff _ _).mpr (dataAst_denotes d hv)

/-- The exact source family order is Fin order, with every row occurrence kept.
No deduplication, sign normalization, row scaling or empty-row deletion occurs. -/
def rows {n r : ℕ} (a : Fin r → Fin n → ℚ) (b : Fin r → ℚ) : List R.Row :=
  List.ofFn (fun i => ⟨List.ofFn (a i),b i⟩)

def cellData {n m k e : ℕ} (C : M.Cell n m k e) : R.CellData :=
  ⟨n,rows C.weakCoeffs C.weakBounds,rows C.strictCoeffs C.strictBounds,
    rows C.eqCoeffs C.eqBounds⟩

def weightsData {m k e : ℕ} (W : M.Multipliers m k e) : R.Weights :=
  ⟨List.ofFn W.y,List.ofFn W.z,List.ofFn W.w⟩

def encodeData {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) : R.Data :=
  ⟨cellData C,weightsData W⟩

def encode {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) : Json :=
  dataAst (encodeData C W)

theorem cellData_valid {n m k e : ℕ} (C : M.Cell n m k e) : (cellData C).Valid := by
  dsimp only [MotzkinRecord.CellData.Valid]
  simp [cellData,rows,List.forall_mem_ofFn_iff]

theorem encodeData_valid {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) :
    (encodeData C W).Valid := by
  refine ⟨cellData_valid C,?_,?_,?_⟩ <;> simp [encodeData,cellData,weightsData,rows]

theorem encode_dimensions {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) :
    (encodeData C W).cell.variables=n ∧
    (encodeData C W).cell.weak.length=m ∧ (encodeData C W).cell.strict.length=k ∧
    (encodeData C W).cell.equal.length=e ∧
    (encodeData C W).multipliers.weak.length=m ∧
    (encodeData C W).multipliers.strict.length=k ∧ (encodeData C W).multipliers.equal.length=e := by
  simp [encodeData,cellData,weightsData,rows]

/-- Both pair normalization and every record shape condition are constructed. -/
theorem encoded_denotes {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) :
    R.Denotes (encode C W) (encodeData C W) :=
  dataAst_denotes _ (encodeData_valid C W)

theorem decode_encode {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) :
    MotzkinRecord.decode? (encode C W)=some (encodeData C W) :=
  decode_dataAst _ (encodeData_valid C W)

/-- Any successful decoder output for this encoded original is the constructed
ordered record. This equality is earned from the executable decoder round trip. -/
theorem decode_encode_unique {n m k e : ℕ} (C : M.Cell n m k e)
    (W : M.Multipliers m k e) {d : R.Data}
    (h : MotzkinRecord.decode? (encode C W)=some d) : d=encodeData C W := by
  exact Option.some.inj (h.symm.trans (decode_encode C W))

/-- Ordered original rows, including repeated rows, return by their actual index.
The Fin.cast below is earned solely from List.length_ofFn. -/
theorem rows_get {n r : ℕ} (a : Fin r → Fin n → ℚ) (b : Fin r → ℚ) (i : Fin r) :
    (rows a b).get (Fin.cast (by simp [rows]) i)=⟨List.ofFn (a i),b i⟩ := by
  simp [rows,List.get_ofFn]

theorem ofFn_getD {n : ℕ} (f : Fin n → ℚ) (i : Fin n) :
    (List.ofFn f).getD i.val 0=f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  simp

theorem rows_coefficient {n r : ℕ} (a : Fin r → Fin n → ℚ) (b : Fin r → ℚ)
    (i : Fin r) (j : Fin n) :
    ((rows a b).get (Fin.cast (by simp [rows]) i)).coefficients.getD j.val 0=a i j := by
  rw [rows_get]
  exact ofFn_getD _ _

theorem weights_ordered {m k e : ℕ} (W : M.Multipliers m k e) :
    (∀ i : Fin m,(weightsData W).weak.getD i.val 0=W.y i) ∧
    (∀ i : Fin k,(weightsData W).strict.getD i.val 0=W.z i) ∧
    (∀ i : Fin e,(weightsData W).equal.getD i.val 0=W.w i) := by
  exact ⟨ofFn_getD W.y,ofFn_getD W.z,ofFn_getD W.w⟩

/-- Direct list-sum dictionary. No dependent Cell equality is an input. -/
theorem weighted_ofFn {α : Type} {r : ℕ} (a : Fin r → α) (w : Fin r → ℚ) (f : α → ℚ) :
    MotzkinRecord.weighted (List.ofFn a) (List.ofFn w) f=∑ i,w i*f (a i) := by
  induction r with
  | zero => simp [MotzkinRecord.weighted]
  | succ r ih =>
    simpa [MotzkinRecord.weighted,List.ofFn_succ,Fin.sum_univ_succ] using
      congrArg (w 0*f (a 0)+·) (ih (fun i => a i.succ) (fun i => w i.succ))

theorem source_balance_original {n m k e : ℕ} (C : M.Cell n m k e)
    (W : M.Multipliers m k e) (j : Fin n) :
    MotzkinRecord.sourceBalance (encodeData C W) j=M.balance C W j := by
  simp [MotzkinRecord.sourceBalance,encodeData,cellData,weightsData,rows,
    weighted_ofFn,ofFn_getD,M.balance]

theorem source_boundary_original {n m k e : ℕ} (C : M.Cell n m k e)
    (W : M.Multipliers m k e) :
    MotzkinRecord.sourceBoundary (encodeData C W)=M.boundary C W := by
  simp [MotzkinRecord.sourceBoundary,encodeData,cellData,weightsData,rows,
    weighted_ofFn,M.boundary]

theorem source_strict_mass_original {n m k e : ℕ} (C : M.Cell n m k e)
    (W : M.Multipliers m k e) :
    MotzkinRecord.sourceStrictMass (encodeData C W)=M.strictMass W := by
  simp [MotzkinRecord.sourceStrictMass,encodeData,weightsData,List.sum_ofFn,M.strictMass]

theorem source_condition_original {n m k e : ℕ} (C : M.Cell n m k e)
    (W : M.Multipliers m k e) :
    MotzkinRecord.SourceCondition (encodeData C W) ↔ M.CertificateCondition C W := by
  simp only [MotzkinRecord.SourceCondition,source_balance_original,source_boundary_original,
    source_strict_mass_original,M.CertificateCondition,SixBirdsQGGR.Moves.Motzkin.CertificateCondition]
  simp [encodeData,cellData,weightsData,List.forall_mem_ofFn_iff]

theorem checker_original {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) :
    MotzkinRecord.check (encodeData C W)=M.certificateCheck C W := by
  apply Bool.eq_iff_iff.mpr
  rw [MotzkinRecord.check,decide_eq_true_eq,M.certificateCheck_iff]
  exact (and_iff_right (encodeData_valid C W)).trans (source_condition_original C W)

theorem accepts_original {n m k e : ℕ} (C : M.Cell n m k e) (W : M.Multipliers m k e) :
    MotzkinRecord.accepts (encode C W)=M.certificateCheck C W := by
  rw [MotzkinRecord.accepts,decode_encode]
  exact checker_original C W

/-- Every represented row predicate returns to the same ordered original row.
This is universal in its predicate, so real evaluations and strict/equality
comparisons use the earned row return rather than a supplied reconstruction law. -/
theorem forall_rows {n r : ℕ} (a : Fin r → Fin n → ℚ) (b : Fin r → ℚ)
    (P : (Fin n → ℚ) → ℚ → Prop) :
    (∀ i : Fin (rows a b).length,
      P (fun j => ((rows a b).get i).coefficients.getD j.val 0) ((rows a b).get i).bound) ↔
    ∀ i : Fin r,P (a i) (b i) := by
  rw [← List.forall_mem_iff_get (l := rows a b)
    (p := fun row : R.Row => P (fun j => row.coefficients.getD j.val 0) row.bound)]
  simp [rows,List.forall_mem_ofFn_iff,ofFn_getD]

noncomputable section

/-- SAME original real point and every weak, strict and equality row. -/
theorem same_real_point {n m k e : ℕ} (C : M.Cell n m k e) (x : Fin n → ℝ) :
    M.RealSolution (cellData C).toCell x ↔ M.RealSolution C x := by
  change
    ((∀ i : Fin (rows C.weakCoeffs C.weakBounds).length,
      M.rowValue (fun j => ((rows C.weakCoeffs C.weakBounds).get i).coefficients.getD j.val 0) x≤
        (((rows C.weakCoeffs C.weakBounds).get i).bound:ℝ)) ∧
     (∀ i : Fin (rows C.strictCoeffs C.strictBounds).length,
      M.rowValue (fun j => ((rows C.strictCoeffs C.strictBounds).get i).coefficients.getD j.val 0) x<
        (((rows C.strictCoeffs C.strictBounds).get i).bound:ℝ)) ∧
     (∀ i : Fin (rows C.eqCoeffs C.eqBounds).length,
      M.rowValue (fun j => ((rows C.eqCoeffs C.eqBounds).get i).coefficients.getD j.val 0) x=
        (((rows C.eqCoeffs C.eqBounds).get i).bound:ℝ))) ↔ M.RealSolution C x
  rw [forall_rows C.weakCoeffs C.weakBounds (fun a b => M.rowValue a x ≤ (b:ℝ)),
    forall_rows C.strictCoeffs C.strictBounds (fun a b => M.rowValue a x < (b:ℝ)),
    forall_rows C.eqCoeffs C.eqBounds (fun a b => M.rowValue a x = (b:ℝ))]
  rfl

theorem accepted_excludes_original {n m k e : ℕ} (C : M.Cell n m k e)
    (W : M.Multipliers m k e) (h : MotzkinRecord.accepts (encode C W)=true) :
    ¬ ∃ x : Fin n → ℝ,M.RealSolution C x := by
  exact M.checked_excludes_real_solution C W (by rw [← accepts_original C W]; exact h)

/-- An already checked original certificate supplies acceptance of its actual
encoded record; the check witness is the only extra input. -/
theorem checked_original_encodes {n m k e : ℕ} (C : M.Cell n m k e)
    (W : M.Multipliers m k e) (h : M.certificateCheck C W=true) :
    MotzkinRecord.accepts (encode C W)=true ∧
    ¬ ∃ x : Fin n → ℝ,M.RealSolution C x := by
  exact ⟨by rw [accepts_original]; exact h,M.checked_excludes_real_solution C W h⟩
end

/-- The decision's positive witness branch needs ordinary point/slack data.
No witness JSON fields are introduced: the actual certificate schema has none. -/
def witnessData {n : ℕ} (q : M.SlackWitness n) : MotzkinRecord.WitnessData :=
  ⟨List.ofFn q.point,q.delta⟩

theorem dot_ofFn {n : ℕ} (a b : Fin n → ℚ) :
    MotzkinRecord.sourceDot (List.ofFn a) (List.ofFn b)=M.rowValueQ a b := by
  have h := MotzkinRecord.source_dot_map (List.ofFn a) (List.ofFn b) id
  simpa [weighted_ofFn,M.rowValueQ,mul_comm] using h

theorem witness_condition_original {n m k e : ℕ} (C : M.Cell n m k e) (q : M.SlackWitness n) :
    MotzkinRecord.SourceWitnessCondition (cellData C) (witnessData q) ↔ M.WitnessCondition C q := by
  simp [MotzkinRecord.SourceWitnessCondition,cellData,witnessData,rows,
    List.forall_mem_ofFn_iff,dot_ofFn,M.WitnessCondition,SixBirdsQGGR.Moves.Motzkin.WitnessCondition]

theorem witness_checker_original {n m k e : ℕ} (C : M.Cell n m k e) (q : M.SlackWitness n) :
    MotzkinRecord.witnessCheck (cellData C) (witnessData q)=M.witnessCheck C q := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [MotzkinRecord.witnessCheck]
  rw [decide_eq_true_eq,M.witnessCheck_iff]
  have hp : (witnessData q).point.length=(cellData C).variables := by
    simp only [witnessData,cellData,List.length_ofFn]
  exact (and_iff_right (cellData_valid C)).trans
    ((and_iff_right hp).trans (witness_condition_original C q))

noncomputable section

theorem checked_witness_original_real {n m k e : ℕ} (C : M.Cell n m k e) (q : M.SlackWitness n)
    (h : MotzkinRecord.witnessCheck (cellData C) (witnessData q)=true) :
    M.RealSolution C (fun j => (q.point j:ℝ)) := by
  exact M.checked_witness_real_solution C q (by rw [← witness_checker_original C q]; exact h)

end
end SixBirdsQGGR.Certificate.MotzkinRecordEncoding
