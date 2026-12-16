import SixBirdsQGGR.Certificates.JsonMatrix
import SixBirdsQGGR.Certificates.Q5CurveData
import SixBirdsQGGR.Certificates.Q5CapacityIntervalValues
import SixBirdsQGGR.Tensors.Q5RegularCurve


/-!
UNCOMPILED CONSTRUCTION CANDIDATE, P4099, original I.CERT / T5.Q5.

The moving curve entries are NOT the four-scalar ExactScalar grammar.
Their real and imaginary parts each contain a pair of nonempty descending
coefficient arrays.  This module preserves that actual nested JSON AST.
Soundness/completeness concern structured ASTs, not JSON bytes or CPython.
Pole exclusion is a separate mathematical property, earned for the actual
literal input in the companion module.  Nothing assumes response matching.
-/
namespace SixBirdsQGGR.Certificate.CurveJson
open Lean

def rational? : Json → Option ℚ
  | .str text => RationalText.parseText text
  | _ => none

def RationalDenotes (raw : Json) (q : ℚ) : Prop :=
  ∃ text, raw = .str text ∧ RationalText.Denotes text q

theorem rational_iff (raw : Json) (q : ℚ) :
    rational? raw = some q ↔ RationalDenotes raw q := by
  cases raw with
  | str text =>
      simpa [rational?, RationalDenotes] using RationalText.parseText_eq_some_iff text q
  | _ => simp [rational?, RationalDenotes]

def polynomial? : Json → Option (List ℚ)
  | .arr xs => do
      let coefficients ← decodeList rational? xs.toList
      if coefficients ≠ [] then some coefficients else none
  | _ => none

/-- Coefficients are in descending degree order, as in `_poly`, not ascending. -/
def PolynomialDenotes (raw : Json) (coefficients : List ℚ) : Prop :=
  ∃ xs, raw = .arr xs ∧ coefficients ≠ [] ∧
    List.Forall₂ RationalDenotes xs.toList coefficients

theorem polynomial_sound {raw : Json} {coefficients : List ℚ}
    (h : polynomial? raw = some coefficients) : PolynomialDenotes raw coefficients := by
  cases raw with
  | arr xs =>
      unfold polynomial? at h
      cases hd : decodeList rational? xs.toList with
      | none => simp [hd] at h
      | some cs =>
          simp only [hd] at h
          change (if cs ≠ [] then some cs else none) = some coefficients at h
          split_ifs at h with hn
          cases h
          exact ⟨xs, rfl, hn,
            ((decodeList_iff _ _ _).mp hd).imp (fun x q hh => (rational_iff x q).mp hh)⟩
  | _ => simp [polynomial?] at h

theorem polynomial_complete {raw : Json} {coefficients : List ℚ}
    (h : PolynomialDenotes raw coefficients) : polynomial? raw = some coefficients := by
  obtain ⟨xs, rfl, hn, hc⟩ := h
  have hd : decodeList rational? xs.toList = some coefficients :=
    (decodeList_iff _ _ _).mpr (hc.imp (fun x q hh => (rational_iff x q).mpr hh))
  simp [polynomial?, hd, hn]

theorem polynomial_iff (raw : Json) (cs : List ℚ) :
    polynomial? raw = some cs ↔ PolynomialDenotes raw cs :=
  ⟨polynomial_sound, polynomial_complete⟩

/-- The leading coefficient multiplies the largest power. Trailing zeros and
leading zeros are preserved as data; evaluation does not assume a degree. -/
noncomputable def evaluatePolynomial : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: as, t => (a : ℝ) * t ^ as.length + evaluatePolynomial as t

structure RationalFunction where
  numerator : List ℚ
  denominator : List ℚ
  deriving DecidableEq, Repr

noncomputable def RationalFunction.value (q : RationalFunction) (t : ℝ) : ℝ :=
  evaluatePolynomial q.numerator t / evaluatePolynomial q.denominator t

def RationalFunction.PoleFree (q : RationalFunction) (domain : Set ℝ) : Prop :=
  ∀ t ∈ domain, evaluatePolynomial q.denominator t ≠ 0

def rationalFunction? : Json → Option RationalFunction
  | .arr xs => match xs.toList with
      | [n, d] => do
          let numerator ← polynomial? n
          let denominator ← polynomial? d
          pure ⟨numerator, denominator⟩
      | _ => none
  | _ => none

def RationalFunctionDenotes (raw : Json) (q : RationalFunction) : Prop :=
  ∃ n d, raw = .arr #[n, d] ∧
    PolynomialDenotes n q.numerator ∧ PolynomialDenotes d q.denominator

theorem rationalFunction_sound {raw : Json} {q : RationalFunction}
    (h : rationalFunction? raw = some q) : RationalFunctionDenotes raw q := by
  unfold rationalFunction? at h
  split at h
  · rename_i xs
    split at h
    · rename_i n d he
      cases hn : polynomial? n with
      | none => simp [hn] at h
      | some numerator =>
        cases hd : polynomial? d with
        | none => simp [hn, hd] at h
        | some denominator =>
            simp [hn, hd] at h
            subst q
            have hx : xs = #[n, d] := Array.toList_inj.mp he
            exact ⟨n, d, by rw [hx], polynomial_sound hn, polynomial_sound hd⟩
    · contradiction
  · contradiction

theorem rationalFunction_complete {raw : Json} {q : RationalFunction}
    (h : RationalFunctionDenotes raw q) : rationalFunction? raw = some q := by
  obtain ⟨n, d, rfl, hn, hd⟩ := h
  simp [rationalFunction?, polynomial_complete hn, polynomial_complete hd]

theorem rationalFunction_iff (raw : Json) (q : RationalFunction) :
    rationalFunction? raw = some q ↔ RationalFunctionDenotes raw q :=
  ⟨rationalFunction_sound, rationalFunction_complete⟩

structure Entry where
  row : ℕ
  column : ℕ
  realPart : RationalFunction
  imaginaryPart : RationalFunction
  deriving DecidableEq, Repr

def Entry.key (e : Entry) : ℕ × ℕ := (e.row, e.column)

noncomputable def Entry.value (e : Entry) (t : ℝ) : ℂ :=
  (e.realPart.value t : ℂ) + Complex.I * (e.imaginaryPart.value t : ℂ)

def EntryDenotes (rows columns : ℕ) (raw : Json) (e : Entry) : Prop :=
  ∃ realPart imaginaryPart,
    raw = .arr #[.num ⟨.ofNat e.row, 0⟩, .num ⟨.ofNat e.column, 0⟩,
      realPart, imaginaryPart] ∧ e.row < rows ∧ e.column < columns ∧
    RationalFunctionDenotes realPart e.realPart ∧
    RationalFunctionDenotes imaginaryPart e.imaginaryPart

def entry? (rows columns : ℕ) : Json → Option Entry
  | .arr xs => match xs.toList with
      | [r, c, realPart, imaginaryPart] => do
          let i ← natural? r
          let j ← natural? c
          if i < rows ∧ j < columns then
            let re ← rationalFunction? realPart
            let im ← rationalFunction? imaginaryPart
            some ⟨i, j, re, im⟩
          else none
      | _ => none
  | _ => none

theorem entry_sound {rows columns : ℕ} {raw : Json} {e : Entry}
    (h : entry? rows columns raw = some e) : EntryDenotes rows columns raw e := by
  unfold entry? at h
  split at h
  · rename_i xs
    split at h
    · rename_i r c realPart imaginaryPart he
      cases hr : natural? r with
      | none => simp [hr] at h
      | some i =>
        cases hc : natural? c with
        | none => simp [hr, hc] at h
        | some j =>
            simp only [hr, hc] at h
            change (if i < rows ∧ j < columns then
              Option.bind (rationalFunction? realPart) (fun re =>
                Option.bind (rationalFunction? imaginaryPart) (fun im =>
                  some (Entry.mk i j re im))) else none) = some e at h
            split_ifs at h with hp
            cases hre : rationalFunction? realPart with
            | none => simp [hre] at h
            | some re =>
              cases him : rationalFunction? imaginaryPart with
              | none => simp [hre, him] at h
              | some im =>
                  simp only [hre, him] at h
                  change some (Entry.mk i j re im) = some e at h
                  cases h
                  have hx : xs = #[r, c, realPart, imaginaryPart] := Array.toList_inj.mp he
                  exact ⟨realPart, imaginaryPart,
                    by rw [hx, (natural_iff r i).mp hr, (natural_iff c j).mp hc],
                    hp.1, hp.2, rationalFunction_sound hre, rationalFunction_sound him⟩
    · contradiction
  · contradiction

theorem entry_complete {rows columns : ℕ} {raw : Json} {e : Entry}
    (h : EntryDenotes rows columns raw e) : entry? rows columns raw = some e := by
  obtain ⟨realPart, imaginaryPart, rfl, hr, hc, hre, him⟩ := h
  simp [entry?, natural?, hr, hc, rationalFunction_complete hre, rationalFunction_complete him]

theorem entry_iff (rows columns : ℕ) (raw : Json) (e : Entry) :
    entry? rows columns raw = some e ↔ EntryDenotes rows columns raw e :=
  ⟨entry_sound, entry_complete⟩

def entries? (rows columns : ℕ) : Json → Option (List Entry)
  | .arr xs => decodeList (entry? rows columns) xs.toList
  | _ => none

theorem entries_iff (rows columns : ℕ) (raw : Json) (es : List Entry) :
    entries? rows columns raw = some es ↔
      ∃ xs, raw = .arr xs ∧ List.Forall₂ (EntryDenotes rows columns) xs.toList es := by
  cases raw with
  | arr xs =>
      rw [entries?, decodeList_iff]
      constructor
      · intro h
        exact ⟨xs, rfl, h.imp (fun _ _ hh => entry_sound hh)⟩
      · rintro ⟨ys, he, h⟩
        cases he
        exact h.imp (fun _ _ hh => entry_complete hh)
  | _ => simp [entries?]

structure Data where
  rows : ℕ
  columns : ℕ
  entries : List Entry
  deriving DecidableEq, Repr

def MatrixDenotes (raw : Json) (data : Data) : Prop :=
  ∃ shape xs, Certificate.MatrixEnvelope raw shape (.arr xs) ∧
    Certificate.ShapeDenotes shape (data.rows, data.columns) ∧
    List.Forall₂ (EntryDenotes data.rows data.columns) xs.toList data.entries ∧
    (data.entries.map Entry.key).Nodup

def matrix? (raw : Json) : Option Data := do
  let fields ← Certificate.matrixFields? raw
  let dims ← Certificate.shape? fields.1
  let es ← entries? dims.1 dims.2 fields.2
  if (es.map Entry.key).Nodup then some ⟨dims.1, dims.2, es⟩ else none

theorem matrix_sound {raw : Json} {data : Data}
    (h : matrix? raw = some data) : MatrixDenotes raw data := by
  unfold matrix? at h
  cases hf : Certificate.matrixFields? raw with
  | none => simp [hf] at h
  | some fields =>
    cases hs : Certificate.shape? fields.1 with
    | none => simp [hf, hs] at h
    | some dims =>
      cases he : entries? dims.1 dims.2 fields.2 with
      | none => simp [hf, hs, he] at h
      | some es =>
          simp [hf, hs, he] at h
          obtain ⟨hn, rfl⟩ := h
          obtain ⟨xs, hxs, hh⟩ := (entries_iff _ _ _ _).mp he
          exact ⟨fields.1, xs, hxs ▸ Certificate.matrixFields_sound hf,
            Certificate.shape_sound hs, hh, hn⟩

theorem matrix_complete {raw : Json} {data : Data}
    (h : MatrixDenotes raw data) : matrix? raw = some data := by
  obtain ⟨shape, xs, hf, hs, he, hn⟩ := h
  have hentries : entries? data.rows data.columns (.arr xs) = some data.entries :=
    (entries_iff _ _ _ _).mpr ⟨xs, rfl, he⟩
  simp [matrix?, Certificate.matrixFields_complete hf, Certificate.shape_complete hs,
    hentries, hn]

theorem matrix_iff (raw : Json) (data : Data) :
    matrix? raw = some data ↔ MatrixDenotes raw data := ⟨matrix_sound, matrix_complete⟩

def bondCurves? : Json → Option (List Data)
  | .arr xs => decodeList matrix? xs.toList
  | _ => none

def BondCurvesDenotes (raw : Json) (data : List Data) : Prop :=
  ∃ xs, raw = .arr xs ∧ List.Forall₂ MatrixDenotes xs.toList data

theorem bondCurves_iff (raw : Json) (data : List Data) :
    bondCurves? raw = some data ↔ BondCurvesDenotes raw data := by
  cases raw with
  | arr xs =>
      rw [bondCurves?, decodeList_iff]
      constructor
      · intro h
        exact ⟨xs, rfl, h.imp (fun _ _ hh => matrix_sound hh)⟩
      · rintro ⟨ys, he, h⟩
        cases he
        exact h.imp (fun _ _ hh => matrix_complete hh)
  | _ => simp [bondCurves?, BondCurvesDenotes]

/-- The sparse mathematical matrix: absent coordinates are zero. There is no
division/pole assumption hidden here. Evaluation uses the field's total division. -/
noncomputable def entrySum : List Entry → ℕ → ℕ → ℝ → ℂ
  | [], _, _, _ => 0
  | e :: es, i, j, t =>
      (if e.row = i ∧ e.column = j then e.value t else 0) + entrySum es i j t

noncomputable def Data.value (data : Data) (t : ℝ) :
    Matrix (Fin data.rows) (Fin data.columns) ℂ :=
  fun i j => entrySum data.entries i.val j.val t

def Data.PoleFree (data : Data) (domain : Set ℝ) : Prop :=
  ∀ e ∈ data.entries, e.realPart.PoleFree domain ∧ e.imaginaryPart.PoleFree domain

/-- An accepted object has positive dimensions, all entries lie on the declared
carrier, and duplicates cannot silently be added or overwritten. -/
theorem matrix_accepted_carrier {raw : Json} {data : Data}
    (h : matrix? raw = some data) :
    0 < data.rows ∧ 0 < data.columns ∧
      (∀ e ∈ data.entries, e.row < data.rows ∧ e.column < data.columns) ∧
      (data.entries.map Entry.key).Nodup := by
  obtain ⟨shape, xs, _, hs, he, hn⟩ := matrix_sound h
  refine ⟨hs.2.1, hs.2.2, ?_, hn⟩
  have hb : ∀ {rs : List Json} {es : List Entry},
      List.Forall₂ (EntryDenotes data.rows data.columns) rs es →
      ∀ e ∈ es, e.row < data.rows ∧ e.column < data.columns := by
    intro rs es hh
    induction hh with
    | nil => simp
    | cons h ht ih =>
        intro e hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · obtain ⟨_, _, _, hr, hc, _, _⟩ := h
          exact ⟨hr, hc⟩
        · exact ih e hm
  exact hb he

end SixBirdsQGGR.Certificate.CurveJson


/-!
UNCOMPILED CONSTRUCTION CANDIDATE. Generated AST/data definitions from the
actual certificate; mathematical proofs follow in a separately kept suffix.
Input SHA256: 6b7234737e7ec2a22188ff5370a6ccc9b5954f56552018a879d740cb7e02d6cd
No scientific generator, checker, compiler, or external model was executed.
The input is the exact parity replacement, not the archived Gaussian QR model.
-/
namespace SixBirdsQGGR.Certificate.CurveJson.ActualQ5
open Lean

def rawColumn : Fin 3 → Json :=
  ![Json.mkObj [("shape", .arr #[.num ⟨.ofNat 3, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "-324", .str "-28800", .str "1440000"], .arr #[.str "441", .str "0", .str "1960000"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]], .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "-216", .str "43200", .str "960000"], .arr #[.str "441", .str "0", .str "1960000"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]], .arr #[.num ⟨.ofNat 2, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "23"], .arr #[.str "49"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]]])],
    Json.mkObj [("shape", .arr #[.num ⟨.ofNat 3, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "-48", .str "7200", .str "480000"], .arr #[.str "61", .str "0", .str "610000"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]], .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "-36", .str "-9600", .str "360000"], .arr #[.str "61", .str "0", .str "610000"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]], .arr #[.num ⟨.ofNat 2, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "11"], .arr #[.str "61"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]]])],
    Json.mkObj [("shape", .arr #[.num ⟨.ofNat 3, 0⟩, .num ⟨.ofNat 1, 0⟩]), ("entries", .arr #[.arr #[.num ⟨.ofNat 0, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "-90", .str "-12000", .str "576000"], .arr #[.str "143", .str "0", .str "915200"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]], .arr #[.num ⟨.ofNat 1, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "-75", .str "14400", .str "480000"], .arr #[.str "143", .str "0", .str "915200"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]], .arr #[.num ⟨.ofNat 2, 0⟩, .num ⟨.ofNat 0, 0⟩, .arr #[.arr #[.str "82"], .arr #[.str "143"]], .arr #[.arr #[.str "0"], .arr #[.str "1"]]]])]]

def realFunction : Fin 3 → Fin 3 → RationalFunction :=
  ![![⟨[-324, -28800, 1440000], [441, 0, 1960000]⟩, ⟨[-216, 43200, 960000], [441, 0, 1960000]⟩, ⟨[23], [49]⟩],
    ![⟨[-48, 7200, 480000], [61, 0, 610000]⟩, ⟨[-36, -9600, 360000], [61, 0, 610000]⟩, ⟨[11], [61]⟩],
    ![⟨[-90, -12000, 576000], [143, 0, 915200]⟩, ⟨[-75, 14400, 480000], [143, 0, 915200]⟩, ⟨[82], [143]⟩]]

def zeroFunction : RationalFunction := ⟨[0], [1]⟩

abbrev columnData (e : Fin 3) : Data :=
  ⟨3, 1, [⟨0, 0, realFunction e 0, zeroFunction⟩,
    ⟨1, 0, realFunction e 1, zeroFunction⟩,
    ⟨2, 0, realFunction e 2, zeroFunction⟩]⟩

def rawBondCurves : Json := .arr #[rawColumn 0, rawColumn 1, rawColumn 2]
def decodedBondCurves : List Data := [columnData 0, columnData 1, columnData 2]

/-! These three small independent claims keep evaluation of the finite literal
records separate from all-real algebra and analytic return. No native_decide. -/
theorem column_zero_decodes : matrix? (rawColumn 0) = some (columnData 0) := by
  decide +kernel

theorem column_one_decodes : matrix? (rawColumn 1) = some (columnData 1) := by
  decide +kernel

theorem column_two_decodes : matrix? (rawColumn 2) = some (columnData 2) := by
  decide +kernel

theorem column_decodes (e : Fin 3) : matrix? (rawColumn e) = some (columnData e) := by
  fin_cases e
  · exact column_zero_decodes
  · exact column_one_decodes
  · exact column_two_decodes

theorem bondCurves_decodes : bondCurves? rawBondCurves = some decodedBondCurves := by
  simp [bondCurves?, rawBondCurves, decodedBondCurves, decodeList,
    column_zero_decodes, column_one_decodes, column_two_decodes]

theorem column_denotes (e : Fin 3) : MatrixDenotes (rawColumn e) (columnData e) :=
  matrix_sound (column_decodes e)

theorem bondCurves_denotes : BondCurvesDenotes rawBondCurves decodedBondCurves :=
  (bondCurves_iff _ _).mp bondCurves_decodes

/-- Acceptance cannot produce a different rational polynomial record. -/
theorem column_output_unique (e : Fin 3) {data : Data}
    (h : matrix? (rawColumn e) = some data) : data = columnData e :=
  Option.some.inj (h.symm.trans (column_decodes e))

theorem bondCurves_output_unique {data : List Data}
    (h : bondCurves? rawBondCurves = some data) : data = decodedBondCurves :=
  Option.some.inj (h.symm.trans bondCurves_decodes)

/-- The three actual qutrit carriers, including every real and imaginary
rational function, are decoded from the complete outer field. -/
theorem bondCurves_exact_carriers : decodedBondCurves.length = 3 ∧
    ∀ data ∈ decodedBondCurves, data.rows = 3 ∧ data.columns = 1 := by
  simp [decodedBondCurves, columnData]

noncomputable section
open scoped BigOperators Matrix ComplexOrder

/-- The denominators in the actual numerator/denominator arrays never vanish,
even outside the positivity/entropy interval. This is proved, not assumed. -/
theorem realFunction_denominator_pos (e i : Fin 3) (t : ℝ) :
    0 < evaluatePolynomial (realFunction e i).denominator t := by
  fin_cases e <;> fin_cases i <;>
    norm_num [realFunction, evaluatePolynomial] <;> positivity

theorem zeroFunction_value (t : ℝ) : zeroFunction.value t = 0 := by
  norm_num [zeroFunction, RationalFunction.value, evaluatePolynomial]

theorem column_poleFree (e : Fin 3) : (columnData e).PoleFree Set.univ := by
  have hr (i : Fin 3) : (realFunction e i).PoleFree Set.univ :=
    fun t _ => ne_of_gt (realFunction_denominator_pos e i t)
  have hz : zeroFunction.PoleFree Set.univ := by
    intro t _
    norm_num [zeroFunction, evaluatePolynomial]
  intro entry he
  change entry ∈ [⟨0, 0, realFunction e 0, zeroFunction⟩,
    ⟨1, 0, realFunction e 1, zeroFunction⟩,
    ⟨2, 0, realFunction e 2, zeroFunction⟩] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨hr _, hz⟩

/-- Crucial coefficient-order return: the actual nested AST lists evaluate
to the previously checked expanded amplitudes, for every real t. -/
theorem realFunction_value_eq_data (e i : Fin 3) (t : ℝ) :
    (realFunction e i).value t = Certificates.q5AmplitudeData e t i := by
  fin_cases e <;> fin_cases i <;>
    norm_num [realFunction, RationalFunction.value, evaluatePolynomial,
      Certificates.q5AmplitudeData]
  all_goals congr 1 <;> ring

theorem realFunction_value_eq_amplitude (e i : Fin 3) (t : ℝ) :
    (realFunction e i).value t = Q5.Curve.amplitude e t i := by
  rw [realFunction_value_eq_data, Certificates.q5AmplitudeData_eq]

/-- Substantive actual-input return: a decoded complex sparse curve matrix
is the original analytic qutrit Schmidt-amplitude column, at every real t. -/
theorem column_value_eq (e : Fin 3) (t : ℝ) (i : Fin 3) (j : Fin 1) :
    (columnData e).value t i j = (Q5.Curve.amplitude e t i : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [Data.value, columnData, entrySum, Entry.value, zeroFunction_value,
      realFunction_value_eq_amplitude]

theorem column_normalized (e : Fin 3) (t : ℝ) :
    ∑ i : Fin 3, ((columnData e).value t i 0).re ^ 2 = 1 := by
  simpa only [column_value_eq, Complex.ofReal_re] using Q5.Curve.amplitude_norm e t

/-- The experiment's closed interval lies strictly inside the existing
unit-interval support theorem. Endpoints ±1/100 are retained. -/
theorem experiment_unit (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) : |t| < 1 := by
  apply abs_lt.mpr
  constructor <;> linarith [ht.1, ht.2]

theorem column_real_positive (e i : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    0 < ((columnData e).value t i 0).re := by
  rw [column_value_eq, Complex.ofReal_re]
  exact Q5.Curve.amplitude_pos_unit e i t (experiment_unit t ht)

noncomputable def decodedBond (t : ℝ) (e : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun i => (columnData e).value t i 0)

theorem decodedBond_eq (t : ℝ) (e : Fin 3) : decodedBond t e = Q5.Curve.bond t e := by
  unfold decodedBond Q5.Curve.bond
  apply congrArg Matrix.diagonal
  funext i
  exact column_value_eq e t i 0

noncomputable def decodedState (e : Fin 3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  decodedBond t e * (decodedBond t e)ᴴ

theorem decodedState_eq (e : Fin 3) (t : ℝ) :
    decodedState e t = (Q5.Curve.state t e).matrix := by
  simp only [decodedState, decodedBond_eq]
  exact (Q5.Curve.state_gram t e).symm

theorem decodedState_posDef (e : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) : (decodedState e t).PosDef := by
  rw [decodedState_eq]
  exact Q5.Curve.state_posDef_unit t (experiment_unit t ht) e

/-- Exact literal-input probability return to the actual closed-interval
Bernstein and log-certificate inputs; not a rational surrogate for entropy. -/
theorem decodedProbability_box (e i : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (Certificates.q5ProbabilityLo e i : ℝ) ≤ ((columnData e).value t i 0).re ^ 2 ∧
      ((columnData e).value t i 0).re ^ 2 ≤ (Certificates.q5ProbabilityHi e i : ℝ) := by
  simpa only [column_value_eq, Complex.ofReal_re, Q5.Curve.probability] using
    Q5.Curve.probability_bernstein_box e i t ht

/-- The ordinary analytic von Neumann entropy of the actual decoded Gram
matrix returns to the existing sharp rounded original capacity enclosure. -/
theorem decodedCapacity_box (e : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (Certificates.q5CapacityDecimalLo e : ℝ) ≤ vonNeumannEntropy (decodedState e t) ∧
      vonNeumannEntropy (decodedState e t) ≤ (Certificates.q5CapacityDecimalHi e : ℝ) := by
  rw [decodedState_eq]
  exact Certificates.q5Original_capacity_decimal_box e t ht

theorem decodedEntropy_hasDerivAt (e : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    HasDerivAt (fun s => vonNeumannEntropy (decodedState e s)) (Q5.Curve.entropySlopeAt t e) t := by
  have he : (fun s => vonNeumannEntropy (decodedState e s)) =
      (fun s => vonNeumannEntropy (Q5.Curve.state s e).matrix) := by
    funext s
    rw [decodedState_eq]
  rw [he]
  exact Q5.Curve.entropy_hasDerivAt_unit e t (experiment_unit t ht)

/-- Explicit source-output-to-mathematics theorem. Decoder uniqueness gives
the whole returned record; the second conjunct gives its analytic meaning. -/
theorem accepted_column_return (e : Fin 3) {data : Data}
    (h : matrix? (rawColumn e) = some data) :
    data = columnData e ∧ ∀ t : ℝ, ∀ i : Fin 3,
      entrySum data.entries i.val 0 t = (Q5.Curve.amplitude e t i : ℂ) := by
  have hd := column_output_unique e h
  refine ⟨hd, ?_⟩
  subst data
  intro t i
  exact column_value_eq e t i 0

/-- Preserve the corrected Q5 claim: the already proved three concrete
off-bridge entropy/cut response mismatches remain mismatches after this codec.
The full 252-versus-2 classification is carried by accepted regional modules,
not recomputed or claimed from these three bond columns. -/
theorem named_response_failures_preserved :
    deriv (fun t => vonNeumannEntropy (Q5.regionalState Q5.regionL0 t).marginalRight.matrix) 0 ≠
      deriv (fun t => CutGraph.minCut Q5.Graph.graph Q5.Graph.terminals
        (Q5.Graph.region (Q5.Graph.namedRegion 0)) (Q5.quantumCapacity t)) 0 ∧
    deriv (fun t => vonNeumannEntropy (Q5.regionalState Q5.regionL01 t).marginalRight.matrix) 0 ≠
      deriv (fun t => CutGraph.minCut Q5.Graph.graph Q5.Graph.terminals
        (Q5.Graph.region (Q5.Graph.namedRegion 1)) (Q5.quantumCapacity t)) 0 ∧
    deriv (fun t => vonNeumannEntropy (Q5.regionalState Q5.regionL0R0 t).marginalRight.matrix) 0 ≠
      deriv (fun t => CutGraph.minCut Q5.Graph.graph Q5.Graph.terminals
        (Q5.Graph.region (Q5.Graph.namedRegion 2)) (Q5.quantumCapacity t)) 0 :=
  Q5.named_original_response_failures

end
end SixBirdsQGGR.Certificate.CurveJson.ActualQ5
