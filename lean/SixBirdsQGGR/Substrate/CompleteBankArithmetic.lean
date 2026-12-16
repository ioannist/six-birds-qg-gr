import SixBirdsQGGR.Substrate.QuantumCensusApplicability

/-! P3927 unexecuted construction Source. Uniform materialized row reduction.
Every operation preserves determinant even on a singular matrix, failed pivot,
or ragged array. Only the finite successful-output check uses field arithmetic;
its determinant return is generic and does not assume algorithmic success. -/
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction

abbrev Index := Fin 32
abbrev Cache (F : Type*) := Array (Array F)
variable {F : Type*} [Field F] [DecidableEq F]

def entry (A : Cache F) (i j : ℕ) : F := (A.getD i #[]).getD j 0
def read (A : Cache F) : Matrix Index Index F := fun i j => entry A i.val j.val
def hold (A : Matrix Index Index F) : Cache F := Array.ofFn (fun i => Array.ofFn (A i))

theorem getD_ofFn_fin {α : Type*} {n : ℕ} (f : Fin n → α)
    (i : Fin n) (fallback : α) : (Array.ofFn f).getD i.val fallback = f i := by
  rcases i with ⟨i, hi⟩
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi]

theorem read_hold (A : Matrix Index Index F) : read (hold A) = A := by
  funext i j
  unfold read entry hold
  rw [getD_ofFn_fin, getD_ofFn_fin]

/-- Total lookup after an in-range Array.set; the read index may be outside. -/
theorem getD_set {α : Type*} (xs : Array α) (i : ℕ) (v fallback : α)
    (hi : i < xs.size) (j : ℕ) :
    (xs.set i v hi).getD j fallback = if i = j then v else xs.getD j fallback := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set hi]
  split <;> rfl

/-- Replacing just one outer-array slot has the exact Matrix.updateRow read.
No inner-row shape hypothesis is needed, including for unchanged ragged rows. -/
theorem read_setRow (A : Cache F) (dst : Index) (v : Index → F)
    (h : dst.val < A.size) :
    read (A.set dst.val (Array.ofFn v) h) = Matrix.updateRow (read A) dst v := by
  ext i j
  rw [Matrix.updateRow_apply]
  unfold read entry
  rw [getD_set]
  by_cases hi : i = dst
  · subst i
    rw [if_pos rfl, if_pos rfl, getD_ofFn_fin]
  · have hv : dst.val ≠ i.val := fun he => hi (Fin.ext he.symm)
    rw [if_neg hv, if_neg hi]

/-- Only the32-entry destination row is constructed. Other rows retain their
array values. Equal indices, zero coefficients, and missing destinations are
no-ops; source and destination rows are held once before forming the new row. -/
def addRow (A : Cache F) (dst src : Index) (c : F) : Cache F :=
  if dst = src ∨ c = 0 then A else
    if h : dst.val < A.size then
      let dstRow := A.getD dst.val #[]
      let srcRow := A.getD src.val #[]
      let row := Array.ofFn (fun j : Index =>
        dstRow.getD j.val 0 + c * srcRow.getD j.val 0)
      A.set dst.val row h
    else A

theorem addRow_zero (A : Cache F) (dst src : Index) : addRow A dst src 0 = A := by
  simp [addRow]

theorem addRow_same (A : Cache F) (p : Index) (c : F) : addRow A p p c = A := by
  simp [addRow]

/-- Exact original elementary row operation whenever its destination exists.
The two skip cases have their separate no-op returns above. -/
theorem read_addRow_of_inRange (A : Cache F) (dst src : Index) (c : F)
    (hds : dst ≠ src) (hc : c ≠ 0) (h : dst.val < A.size) :
    read (addRow A dst src c) =
      Matrix.updateRow (read A) dst ((read A) dst + c • (read A) src) := by
  rw [addRow, if_neg (not_or.mpr ⟨hds, hc⟩), dif_pos h]
  exact read_setRow A dst ((read A) dst + c • (read A) src) h

theorem det_addRow (A : Cache F) (dst src : Index) (c : F) :
    (read (addRow A dst src c)).det = (read A).det := by
  by_cases hskip : dst = src ∨ c = 0
  · rw [addRow, if_pos hskip]
  · by_cases h : dst.val < A.size
    · rw [read_addRow_of_inRange A dst src c
        (not_or.mp hskip).1 (not_or.mp hskip).2 h]
      exact Matrix.det_updateRow_add_smul_self _ (not_or.mp hskip).1 c
    · rw [addRow, if_neg hskip, dif_neg h]

theorem det_fold (f : Cache F → Index → Cache F)
    (hf : ∀ A i, (read (f A i)).det = (read A).det)
    (xs : List Index) (A : Cache F) :
    (read (xs.foldl f A)).det = (read A).det := by
  induction xs generalizing A with
  | nil => rfl
  | cons i xs ih => exact (ih (f A i)).trans (hf A i)

/-- Add a later nonzero row when the pivot vanishes. Failure leaves the matrix
unchanged and is rejected by ValidReduction. No determinant sign is needed. -/
def fixPivot (A : Cache F) (p : Index) : Cache F :=
  if entry A p.val p.val = 0 then
    match (List.finRange 32).find? (fun j =>
      decide (p.val < j.val ∧ entry A j.val p.val ≠ 0)) with
    | none => A
    | some j => addRow A p j 1
  else A

theorem det_fixPivot (A : Cache F) (p : Index) :
    (read (fixPivot A p)).det = (read A).det := by
  by_cases hp : entry A p.val p.val = 0
  · rw [fixPivot, if_pos hp]
    cases h : (List.finRange 32).find? (fun j =>
        decide (p.val < j.val ∧ entry A j.val p.val ≠ 0)) with
    | none => rfl
    | some j => exact det_addRow A p j 1
  · rw [fixPivot, if_neg hp]

/-- Gauss-Jordan stage. The pivot row is unchanged by the target loop.
Zero division is total; final successful-output checking rejects zero pivots. -/
def stage (A : Cache F) (p : Index) : Cache F :=
  let B := fixPivot A p
  let pivot := entry B p.val p.val
  (List.finRange 32).foldl (fun C dst =>
    addRow C dst p (-entry C dst.val p.val / pivot)) B

theorem det_stage (A : Cache F) (p : Index) :
    (read (stage A p)).det = (read A).det := by
  unfold stage
  exact (det_fold _ (fun C dst => det_addRow C dst p _) _ _).trans
    (det_fixPivot A p)

def reduce (A : Cache F) : Cache F := (List.finRange 32).foldl stage A

theorem det_reduce (A : Cache F) : (read (reduce A)).det = (read A).det :=
  det_fold stage det_stage _ A

/-- Only stored output coordinates are checked; det and autonomy are absent. -/
def ValidReduction (A : Cache F) : Prop :=
  let R := reduce A
  (∀ i j : Index, i ≠ j → entry R i.val j.val = 0) ∧
    (∀ i : Index, entry R i.val i.val ≠ 0)

instance validReductionDecidable (A : Cache F) : Decidable (ValidReduction A) := by
  unfold ValidReduction
  infer_instance

theorem det_ne_zero_of_validReduction (A : Cache F) (h : ValidReduction A) :
    (read A).det ≠ 0 := by
  obtain ⟨hoff, hdiag⟩ := h
  have he : read (reduce A) =
      Matrix.diagonal (fun i : Index => entry (reduce A) i.val i.val) := by
    ext i j
    change entry (reduce A) i.val j.val =
      if i = j then entry (reduce A) i.val i.val else 0
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
    · rw [if_neg hij]
      exact hoff i j hij
  have hd : (read (reduce A)).det ≠ 0 := by
    rw [he, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  rw [det_reduce] at hd
  exact hd

end SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction

#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.read_hold
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.getD_set
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.read_setRow
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.addRow_zero
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.addRow_same
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.read_addRow_of_inRange
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.det_addRow
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.det_fold
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.det_fixPivot
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.det_stage
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.det_reduce
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.Reduction.det_ne_zero_of_validReduction


/-! P3927 unexecuted construction Source. A common integer dyadic scale is
DERIVED as the maximum of each actual code's own exponents. No external exponent bound or
literal integer matrix is assumed. Finite elimination then runs entirely in
ZMod65521, avoiding large rational elimination intermediates. -/
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.CompleteBankConstruction
open SixBirdsQGGR.Substrate InputCode
abbrev Index := Fin 32
abbrev Residue := ZMod 65521

instance prime65521 : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

def terms (r : Row) : List Term := r.head :: r.tail
def rowBudget (r : Row) : ℕ := (terms r).foldr (fun t d => max t.exponent d) 0
def budget (k : Fin 1304) : ℕ := Finset.univ.sup (fun i : Index => rowBudget (allCode k i))

theorem exponent_le_foldmax (t : Term) (ts : List Term) (ht : t ∈ ts) :
    t.exponent ≤ ts.foldr (fun u d => max u.exponent d) 0 := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    rcases List.mem_cons.mp ht with he | hm
    · subst t
      exact Nat.le_max_left _ _
    · exact (ih hm).trans (Nat.le_max_right _ _)

theorem exponent_le_budget (k : Fin 1304) (i : Index) (t : Term)
    (ht : t ∈ terms (allCode k i)) : t.exponent ≤ budget k := by
  have hr : t.exponent ≤ rowBudget (allCode k i) :=
    exponent_le_foldmax t (terms (allCode k i)) ht
  have hi : rowBudget (allCode k i) ≤ budget k := by
    unfold budget
    exact Finset.le_sup (f := fun j : Index => rowBudget (allCode k j))
      (Finset.mem_univ i)
  exact hr.trans hi

def termZ (d : ℕ) (t : Term) : ℤ :=
  ((t.predecessor + 1 : ℕ) : ℤ) * (2 : ℤ) ^ (d - t.exponent)
def tailZ (d : ℕ) (ts : List Term) (j : Index) : ℤ :=
  (ts.map (fun t => if t.column = j then termZ d t else 0)).sum
def coefficientZ (d : ℕ) (r : Row) (j : Index) : ℤ :=
  (if r.head.column = j then termZ d r.head else 0) + tailZ d r.tail j
def integerMatrix (k : Fin 1304) : Matrix Index Index ℤ :=
  fun i j => coefficientZ (budget k) (allCode k i) j

theorem termZ_scale (d : ℕ) (t : Term) (h : t.exponent ≤ d) :
    (termZ d t : ℚ) = (2 : ℚ) ^ d * TrackAContinuation.NativeKernel.termQ t := by
  have hp : (2 : ℚ) ^ d = (2 : ℚ) ^ (d - t.exponent) * (2 : ℚ) ^ t.exponent := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold termZ TrackAContinuation.NativeKernel.termQ
  push_cast
  rw [hp]
  field_simp [pow_ne_zero t.exponent (by norm_num : (2 : ℚ) ≠ 0)] <;> ring

theorem tailZ_scale (d : ℕ) (ts : List Term) (j : Index) :
    (∀ t ∈ ts, t.exponent ≤ d) →
    (tailZ d ts j : ℚ) = (2 : ℚ) ^ d * TrackAContinuation.NativeKernel.tailQ ts j := by
  induction ts with
  | nil => intro h; simp [tailZ, TrackAContinuation.NativeKernel.tailQ]
  | cons t ts ih =>
    intro h
    have ht := h t (by simp)
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem t hu))
    simp only [tailZ, TrackAContinuation.NativeKernel.tailQ] at hs
    simp only [tailZ, TrackAContinuation.NativeKernel.tailQ,
      List.map_cons, List.sum_cons, Int.cast_add]
    by_cases hc : t.column = j
    · simp only [if_pos hc]
      rw [termZ_scale d t ht, hs]
      ring
    · simp only [if_neg hc, Int.cast_zero, zero_add]
      exact hs

theorem integer_scale (k : Fin 1304) : ∀ i j : Index,
    (integerMatrix k i j : ℚ) = (2 : ℚ) ^ budget k *
      TrackAContinuation.NativeKernel.coefficientQ (allCode k i) j := by
  intro i j
  have hh := exponent_le_budget k i (allCode k i).head (by simp [terms])
  have ht : ∀ t ∈ (allCode k i).tail, t.exponent ≤ budget k := by
    intro t h
    exact exponent_le_budget k i t (List.mem_cons_of_mem _ h)
  unfold integerMatrix coefficientZ TrackAContinuation.NativeKernel.coefficientQ
  rw [Int.cast_add]
  by_cases hc : (allCode k i).head.column = j
  · simp only [if_pos hc]
    rw [termZ_scale _ _ hh, tailZ_scale _ _ _ ht]
    ring
  · simp only [if_neg hc, Int.cast_zero, zero_add]
    exact tailZ_scale _ _ _ ht

/-- Cast directly into residues BEFORE exponentiation. The finite test never
constructs a giant integer power or a rational fraction of growing height. -/
def termM (d : ℕ) (t : Term) : Residue :=
  ((t.predecessor + 1 : ℕ) : Residue) * (2 : Residue) ^ (d - t.exponent)
def tailM (d : ℕ) (ts : List Term) (j : Index) : Residue :=
  (ts.map (fun t => if t.column = j then termM d t else 0)).sum
def coefficientM (d : ℕ) (r : Row) (j : Index) : Residue :=
  (if r.head.column = j then termM d r.head else 0) + tailM d r.tail j

theorem termZ_mod (d : ℕ) (t : Term) : (termZ d t : Residue) = termM d t := by
  simp [termZ, termM]

theorem tailZ_mod (d : ℕ) (ts : List Term) (j : Index) :
    (tailZ d ts j : Residue) = tailM d ts j := by
  induction ts with
  | nil => simp [tailZ, tailM]
  | cons t ts ih =>
    simp only [tailZ, tailM, List.map_cons, List.sum_cons, Int.cast_add] at *
    rw [ih]
    by_cases hc : t.column = j
    · simp only [if_pos hc, termZ_mod]
    · simp only [if_neg hc, Int.cast_zero]

theorem coefficientZ_mod (d : ℕ) (r : Row) (j : Index) :
    (coefficientZ d r j : Residue) = coefficientM d r j := by
  unfold coefficientZ coefficientM
  rw [Int.cast_add, tailZ_mod]
  by_cases hc : r.head.column = j
  · simp only [if_pos hc, termZ_mod]
  · simp only [if_neg hc, Int.cast_zero]

def modularCache (k : Fin 1304) : Reduction.Cache Residue :=
  let d := budget k
  Array.ofFn (fun i : Index =>
    let row := allCode k i
    Array.ofFn (fun j : Index => coefficientM d row j))

theorem modular_matrix_return (k : Fin 1304) : Reduction.read (modularCache k) =
    (integerMatrix k).map (Int.castRingHom Residue) := by
  change Reduction.read (Reduction.hold
    (fun i j => coefficientM (budget k) (allCode k i) j)) = _
  rw [Reduction.read_hold]
  ext i j
  exact (coefficientZ_mod (budget k) (allCode k i) j).symm

theorem raw_det_ne_zero_of_validReduction (k : Fin 1304)
    (h : Reduction.ValidReduction (modularCache k)) :
    (QuantumCensusApplicability.rawKernel k).det ≠ 0 := by
  have hm := Reduction.det_ne_zero_of_validReduction (modularCache k) h
  rw [modular_matrix_return] at hm
  rw [QuantumCensusApplicability.integer_scale_return k (budget k)
    (integerMatrix k) (integer_scale k)]
  exact QuantumPowerSupport.scaled_real_determinant_ne_zero_of_modular
    (integerMatrix k) 65521 hm _
    (inv_ne_zero (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)))

def codeQ (k : Fin 1304) : Matrix Index Index ℚ := fun i j =>
  TrackAContinuation.NativeKernel.coefficientQ (allCode k i) j

theorem codeQ_real_return (k : Fin 1304) (i j : Index) :
    (codeQ k i j : ℝ) = QuantumCensusApplicability.rawKernel k i j :=
  TrackAContinuation.NativeKernel.coefficientQ_return (allCode k i) j

def PositiveEntries (k : Fin 1304) : Prop :=
  (∀ i : Index, 0 < codeQ k i i) ∧
    (∃ i j : Index, i ≠ j ∧ 0 < codeQ k i j)

instance positiveEntriesDecidable (k : Fin 1304) : Decidable (PositiveEntries k) := by
  unfold PositiveEntries
  infer_instance

def FiniteData (k : Fin 1304) : Prop :=
  Reduction.ValidReduction (modularCache k) ∧ PositiveEntries k

instance finiteDataDecidable (k : Fin 1304) : Decidable (FiniteData k) := by
  unfold FiniteData
  infer_instance

abbrev MatrixInput (k : Fin 1304) : Prop :=
  (QuantumCensusApplicability.rawKernel k).det ≠ 0 ∧
    (∀ i, 0 < QuantumCensusApplicability.rawKernel k i i) ∧
    (∃ i j, i ≠ j ∧ 0 < QuantumCensusApplicability.rawKernel k i j)

theorem matrixInput_of_finiteData (k : Fin 1304) (h : FiniteData k) : MatrixInput k := by
  refine ⟨raw_det_ne_zero_of_validReduction k h.1, ?_, ?_⟩
  · intro i
    rw [← codeQ_real_return]
    exact_mod_cast h.2.1 i
  · obtain ⟨i, j, hij, hp⟩ := h.2.2
    refine ⟨i, j, hij, ?_⟩
    rw [← codeQ_real_return]
    exact_mod_cast hp

end SixBirdsQGGR.Substrate.CompleteBankConstruction

#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.prime65521
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.exponent_le_budget
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.termZ_scale
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.tailZ_scale
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.integer_scale
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.termZ_mod
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.tailZ_mod
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.coefficientZ_mod
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.modular_matrix_return
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.raw_det_ne_zero_of_validReduction
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.codeQ_real_return
#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.matrixInput_of_finiteData

#print axioms SixBirdsQGGR.Substrate.CompleteBankConstruction.exponent_le_foldmax


/-! P3948 UNEXECUTED Source. A supplied inverse candidate is checked by exact
Nat dot products against the ACTUAL canonical source matrix. No elimination,
inverse finding, GCD, field division, closed case query, or resource override
occurs in the executable checker. Acceptance itself supplies the left-inverse
equation; it is not an assumed certificate field. CompleteBankArithmetic is
the checked P3940 MAX-budget Source pinned in CONSTRUCTION.md. -/
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.NatInverseChecker
open SixBirdsQGGR.Substrate

abbrev Index := Fin 32
abbrev Cache := Array (Array ℕ)
abbrev Residue := ZMod 65521
def modulus : ℕ := 65521

def entry (A : Cache) (i j : ℕ) : ℕ := (A.getD i #[]).getD j 0
def read (A : Cache) : Matrix Index Index Residue :=
  fun i j => (entry A i.val j.val : Residue)

/-- Hold all32 source columns once as Nat rows. -/
def transposeCache (A : Cache) : Cache :=
  Array.ofFn (fun j : Index => Array.ofFn (fun i : Index => entry A i.val j.val))

theorem transpose_entry (A : Cache) (i j : Index) :
    entry (transposeCache A) i.val j.val = entry A j.val i.val := by
  unfold entry transposeCache
  rw [CompleteBankConstruction.Reduction.getD_ofFn_fin,
    CompleteBankConstruction.Reduction.getD_ofFn_fin]
  rfl

/-- Exact benchmark-style32-term Nat sum, reducing only after the sum. -/
def dot (u v : Array ℕ) : ℕ :=
  ((List.finRange 32).foldl (fun acc t =>
    acc + u.getD t.val 0 * v.getD t.val 0) 0) % modulus

def natProductEntry (N A : Cache) (i j : Index) : ℕ :=
  ((List.finRange 32).foldl (fun acc t =>
    acc + entry N i.val t.val * entry A t.val j.val) 0) % modulus

theorem foldl_add_sum (xs : List Index) (w : Index → ℕ) (s : ℕ) :
    xs.foldl (fun acc t => acc + w t) s = s + (xs.map w).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons t xs ih =>
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
      using ih (s + w t)

theorem fold_finRange_sum (w : Index → ℕ) :
    (List.finRange 32).foldl (fun acc t => acc + w t) 0 = ∑ t : Index, w t := by
  rw [foldl_add_sum, Nat.zero_add,
    ← List.sum_toFinset w (List.nodup_finRange 32), List.toFinset_finRange]

def productCache (N A : Cache) : Cache :=
  Array.ofFn (fun i : Index => Array.ofFn (fun j : Index => natProductEntry N A i j))

theorem product_entry (N A : Cache) (i j : Index) :
    entry (productCache N A) i.val j.val = natProductEntry N A i j := by
  unfold entry productCache
  rw [CompleteBankConstruction.Reduction.getD_ofFn_fin,
    CompleteBankConstruction.Reduction.getD_ofFn_fin]

/-- Generic exact cast of the finite Nat dot products. Arbitrary Nat values,
including entries larger than the modulus, are allowed in both input caches. -/
theorem product_read_return (N A : Cache) : read (productCache N A) = read N * read A := by
  ext i j
  change (entry (productCache N A) i.val j.val : Residue) =
    ∑ t : Index, (entry N i.val t.val : Residue) * (entry A t.val j.val : Residue)
  rw [product_entry]
  unfold natProductEntry
  rw [fold_finRange_sum]
  simp only [modulus, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]

/-- Finite Nat equality data only; no left-inverse/determinant target field. -/
def LeftInverseData (N A : Cache) : Prop :=
  let P := productCache N A
  ∀ i j : Index, entry P i.val j.val = if i = j then 1 else 0

instance leftInverseDataDecidable (N A : Cache) : Decidable (LeftInverseData N A) := by
  unfold LeftInverseData
  infer_instance

def check (N A : Cache) : Bool := decide (LeftInverseData N A)

theorem data_iff_coordinates (N A : Cache) : LeftInverseData N A ↔
    ∀ i j : Index, natProductEntry N A i j = if i = j then 1 else 0 := by
  simp only [LeftInverseData, product_entry]

theorem check_eq_true_iff (N A : Cache) : check N A = true ↔ LeftInverseData N A := by
  simp [check]

theorem left_inverse_of_data (N A : Cache) (h : LeftInverseData N A) :
    read N * read A = 1 := by
  rw [← product_read_return]
  ext i j
  change (entry (productCache N A) i.val j.val : Residue) =
    if i = j then 1 else 0
  rw [h i j]
  split_ifs <;> norm_num

theorem left_inverse_of_check (N A : Cache) (h : check N A = true) :
    read N * read A = 1 :=
  left_inverse_of_data N A ((check_eq_true_iff N A).mp h)

/-- Consume a previously checked benchmark-style coordinate theorem directly;
the materialized/transposed implementation need not be evaluated again. -/
theorem left_inverse_of_coordinates (N A : Cache)
    (h : ∀ i j : Index, natProductEntry N A i j = if i = j then 1 else 0) :
    read N * read A = 1 :=
  left_inverse_of_data N A ((data_iff_coordinates N A).mpr h)

/-! Direct Nat source decoder, with the established canonical max dyadic scale.
This is the source-derived cache/read bridge used in P3942, without importing
any elimination definitions. Only the necessary scalar/cast lemmas are needed.
-/
def termN (d : ℕ) (t : InputCode.Term) : ℕ :=
  (((t.predecessor + 1) % modulus) * ((2 ^ (d - t.exponent)) % modulus)) % modulus
def tailN (d : ℕ) (ts : List InputCode.Term) (j : Index) : ℕ :=
  (ts.map (fun t => if t.column = j then termN d t else 0)).sum % modulus
def coefficientN (d : ℕ) (r : InputCode.Row) (j : Index) : ℕ :=
  ((if r.head.column = j then termN d r.head else 0) + tailN d r.tail j) % modulus

theorem termN_cast (d : ℕ) (t : InputCode.Term) :
    (termN d t : Residue) = CompleteBankConstruction.termM d t := by
  simp only [termN, modulus, CompleteBankConstruction.termM,
    ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem tailN_cast (d : ℕ) (ts : List InputCode.Term) (j : Index) :
    (tailN d ts j : Residue) = CompleteBankConstruction.tailM d ts j := by
  induction ts with
  | nil => simp [tailN, CompleteBankConstruction.tailM]
  | cons t ts ih =>
    simp only [tailN, CompleteBankConstruction.tailM, List.map_cons, List.sum_cons,
      modulus, ZMod.natCast_mod, Nat.cast_add] at *
    rw [ih]
    by_cases hc : t.column = j
    · simp only [if_pos hc, termN_cast]
    · simp only [if_neg hc, Nat.cast_zero]

theorem coefficientN_cast (d : ℕ) (r : InputCode.Row) (j : Index) :
    (coefficientN d r j : Residue) = CompleteBankConstruction.coefficientM d r j := by
  unfold coefficientN CompleteBankConstruction.coefficientM
  simp only [modulus, ZMod.natCast_mod, Nat.cast_add]
  rw [tailN_cast]
  by_cases hc : r.head.column = j
  · simp only [if_pos hc, termN_cast]
  · simp only [if_neg hc, Nat.cast_zero]

def sourceCache (k : Fin 1304) : Cache :=
  let d := CompleteBankConstruction.budget k
  Array.ofFn (fun i : Index =>
    let row := InputCode.allCode k i
    Array.ofFn (fun j : Index => coefficientN d row j))

theorem source_matrix_return (k : Fin 1304) : read (sourceCache k) =
    (CompleteBankConstruction.integerMatrix k).map (Int.castRingHom Residue) := by
  ext i j
  change (entry (sourceCache k) i.val j.val : Residue) = _
  unfold sourceCache entry
  rw [CompleteBankConstruction.Reduction.getD_ofFn_fin,
    CompleteBankConstruction.Reduction.getD_ofFn_fin, coefficientN_cast]
  exact (CompleteBankConstruction.coefficientZ_mod
    (CompleteBankConstruction.budget k) (InputCode.allCode k i) j).symm

/-- A successful finite equality check supplies the ACTUAL modular premise. -/
theorem actual_left_inverse_of_check (k : Fin 1304) (N : Cache)
    (h : check N (sourceCache k) = true) :
    read N * (CompleteBankConstruction.integerMatrix k).map
      (Int.castRingHom Residue) = 1 := by
  have hi := left_inverse_of_check N (sourceCache k) h
  rw [source_matrix_return] at hi
  exact hi

theorem raw_det_ne_zero_of_check (k : Fin 1304) (N : Cache)
    (h : check N (sourceCache k) = true) :
    (QuantumCensusApplicability.rawKernel k).det ≠ 0 := by
  have hm : ((CompleteBankConstruction.integerMatrix k).map
      (Int.castRingHom Residue)).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse (actual_left_inverse_of_check k N h)
  rw [QuantumCensusApplicability.integer_scale_return k
    (CompleteBankConstruction.budget k) (CompleteBankConstruction.integerMatrix k)
    (CompleteBankConstruction.integer_scale k)]
  exact QuantumPowerSupport.scaled_real_determinant_ne_zero_of_modular
    (CompleteBankConstruction.integerMatrix k) 65521 hm _
    (inv_ne_zero (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)))

def CheckedInputs (k : Fin 1304) (N : Cache) : Prop :=
  check N (sourceCache k) = true ∧ CompleteBankConstruction.PositiveEntries k

instance checkedInputsDecidable (k : Fin 1304) (N : Cache) : Decidable (CheckedInputs k N) := by
  unfold CheckedInputs
  infer_instance

theorem matrixInput_of_checkedInputs (k : Fin 1304) (N : Cache) (h : CheckedInputs k N) :
    CompleteBankConstruction.MatrixInput k := by
  refine ⟨raw_det_ne_zero_of_check k N h.1, ?_, ?_⟩
  · intro i
    rw [← CompleteBankConstruction.codeQ_real_return]
    exact_mod_cast h.2.1 i
  · obtain ⟨i, j, hij, hp⟩ := h.2.2
    refine ⟨i, j, hij, ?_⟩
    rw [← CompleteBankConstruction.codeQ_real_return]
    exact_mod_cast hp

theorem matrixInput_of_coordinates (k : Fin 1304) (N : Cache)
    (h : ∀ i j : Index, natProductEntry N (sourceCache k) i j = if i = j then 1 else 0)
    (hp : CompleteBankConstruction.PositiveEntries k) :
    CompleteBankConstruction.MatrixInput k :=
  matrixInput_of_checkedInputs k N
    ⟨(check_eq_true_iff N (sourceCache k)).mpr
      ((data_iff_coordinates N (sourceCache k)).mpr h), hp⟩

end SixBirdsQGGR.Substrate.NatInverseChecker

#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.transpose_entry
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.foldl_add_sum
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.fold_finRange_sum
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.product_entry
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.product_read_return
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.check_eq_true_iff
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.data_iff_coordinates
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.left_inverse_of_data
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.left_inverse_of_check
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.left_inverse_of_coordinates
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.termN_cast
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.tailN_cast
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.coefficientN_cast
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.source_matrix_return
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.actual_left_inverse_of_check
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.raw_det_ne_zero_of_check
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.matrixInput_of_checkedInputs
#print axioms SixBirdsQGGR.Substrate.NatInverseChecker.matrixInput_of_coordinates
