import SixBirdsQGGR.Substrate.Inputs.KernelInputs
import SixBirdsQGGR.Substrate.Inputs.FamilyReadouts

/-! P3203 fresh canonical-carrier proof port of inspected P263/P267 logic.
No legacy SupportGeometry/SupportCertificate/GeometryAutonomy module is
imported, and no old opaque proof/object is renamed or aliased. The actual
canonical input definitions are the same genuine dependencies used by full41.
This Source has not been executed. No resource options are introduced.
-/

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.CanonicalGeometrySupport
open SixBirdsQGGR.Substrate

/-- Six finite DATA fields; no matrix equation or desired qG return as a field. -/
structure SupportCertificate where
  code : Fin 1304
  closed : List (Fin 32)
  left : Fin 32
  right : Fin 32
  target : Fin 32
  label : Fin 4

def terms (r : InputCode.Row) : List InputCode.Term := r.head :: r.tail

def check (rows : Fin 32 → InputCode.Row) (c : SupportCertificate) : Bool :=
  decide (c.left ∈ c.closed) &&
  decide (InputFamily.primaryLens c.left = InputFamily.primaryLens c.right) &&
  decide (InputFamily.primaryLens c.target = c.label) &&
  c.closed.all (fun s => decide (InputFamily.primaryLens s ≠ c.label) &&
    (terms (rows s)).all (fun t => decide (t.column ∈ c.closed))) &&
  (terms (rows c.right)).any (fun t => decide (t.column = c.target)) &&
  (terms (rows c.target)).any (fun t => decide (t.column = c.target))

def Valid (rows : Fin 32 → InputCode.Row) (c : SupportCertificate) : Prop :=
  c.left ∈ c.closed ∧
  InputFamily.primaryLens c.left = InputFamily.primaryLens c.right ∧
  InputFamily.primaryLens c.target = c.label ∧
  (∀ s ∈ c.closed, InputFamily.primaryLens s ≠ c.label ∧
    ∀ t ∈ terms (rows s), t.column ∈ c.closed) ∧
  (∃ t ∈ terms (rows c.right), t.column = c.target) ∧
  (∃ t ∈ terms (rows c.target), t.column = c.target)

theorem check_iff_valid (rows : Fin 32 → InputCode.Row) (c : SupportCertificate) :
    check rows c = true ↔ Valid rows c := by
  simp only [check, Valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, and_assoc]

def sourceCheck (c : SupportCertificate) : Bool := check (InputCode.allCode c.code) c

theorem tail_zero (ts : List InputCode.Term) (j : Fin 32) :
    (∀ t ∈ ts, t.column ≠ j) → InputCode.tailCoefficient ts j = 0 := by
  induction ts with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro h
    have ht : t.column ≠ j := h t (by simp)
    have hs : ∀ u ∈ ts, u.column ≠ j := fun u hu => h u (by simp [hu])
    change (if t.column = j then t.value else 0) + InputCode.tailCoefficient ts j = 0
    rw [if_neg ht, ih hs, add_zero]

theorem coefficient_zero (r : InputCode.Row) (j : Fin 32)
    (h : ∀ t ∈ terms r, t.column ≠ j) : InputCode.coefficient r j = 0 := by
  have hh : r.head.column ≠ j := h r.head (by simp [terms])
  have ht : InputCode.tailCoefficient r.tail j = 0 :=
    tail_zero r.tail j (fun t hm => h t (by simp [terms, hm]))
  change (if r.head.column = j then r.head.value else 0) +
    InputCode.tailCoefficient r.tail j = 0
  rw [if_neg hh, ht, add_zero]

theorem tail_positive (ts : List InputCode.Term) (t : InputCode.Term) (j : Fin 32) :
    t ∈ ts → t.column = j → 0 < InputCode.tailCoefficient ts j := by
  induction ts with
  | nil => intro ht; simp at ht
  | cons u us ih =>
    intro ht hc
    change 0 < (if u.column = j then u.value else 0) + InputCode.tailCoefficient us j
    rcases List.mem_cons.mp ht with ht | ht
    · have hu : u.column = j := by simpa only [ht] using hc
      rw [if_pos hu]
      exact add_pos_of_pos_of_nonneg (InputCode.term_positive u)
        (InputCode.tail_nonnegative us j)
    · have hn : 0 ≤ (if u.column = j then u.value else 0) := by
        split_ifs
        · exact (InputCode.term_positive u).le
        · exact le_rfl
      exact add_pos_of_nonneg_of_pos hn (ih ht hc)

theorem coefficient_positive (r : InputCode.Row) (t : InputCode.Term) (j : Fin 32)
    (ht : t ∈ terms r) (hc : t.column = j) : 0 < InputCode.coefficient r j := by
  change t ∈ r.head :: r.tail at ht
  rcases List.mem_cons.mp ht with ht | ht
  · have hh : r.head.column = j := by simpa only [ht] using hc
    rw [← hh]
    exact InputCode.coefficient_head_positive r
  · have hn : 0 ≤ (if r.head.column = j then r.head.value else 0) := by
      split_ifs
      · exact (InputCode.term_positive r.head).le
      · exact le_rfl
    exact add_pos_of_nonneg_of_pos hn (tail_positive r.tail t j ht hc)

def rowKernel (rows : Fin 32 → InputCode.Row) : Retained.Kernel :=
  fun i j => InputCode.coefficient (rows i) j

theorem rowKernel_nonnegative (rows : Fin 32 → InputCode.Row) :
    ∀ i j, 0 ≤ rowKernel rows i j :=
  fun i j => InputCode.coefficient_nonnegative (rows i) j

theorem rowKernel_positive_rows (rows : Fin 32 → InputCode.Row) :
    ∀ i, 0 < Retained.rows (rowKernel rows) i :=
  fun i => InputCode.row_positive (rows i)

theorem closed_power_zero (K : Retained.Kernel) (P : Fin 32 → Prop)
    (hclosed : ∀ i, P i → ∀ j, ¬ P j → K i j = 0) :
    ∀ m : ℕ, ∀ i, P i → ∀ j, ¬ P j → (K^m) i j = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro i hi j hj
    have hij : i ≠ j := by intro h; subst j; exact hj hi
    rw [pow_zero, Matrix.one_apply, if_neg hij]
  | succ m ih =>
    intro i hi j hj
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : P k
    · rw [hclosed k hk j hj, mul_zero]
    · rw [ih i hi k hk, zero_mul]

theorem positive_edge_loop (K : Retained.Kernel)
    (hK : ∀ i j, 0 ≤ K i j) (hR : ∀ i, 0 < Retained.rows K i)
    (i j : Fin 32) (hedge : 0 < K i j) (hloop : 0 < K j j) :
    ∀ m : ℕ, 0 < m → 0 < (K^m) i j := by
  have hsucc : ∀ n : ℕ, 0 < (K^(n+1)) i j := by
    intro n
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one] using hedge
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun k _ => mul_nonneg
        ((Retained.powers_admissible K hK hR (n+1)).1 i k) (hK k j))
        ⟨j, Finset.mem_univ j, mul_pos ih hloop⟩
  intro m hm
  cases m with
  | zero => omega
  | succ n => exact hsucc n

theorem checked_real_closed (rows : Fin 32 → InputCode.Row) (c : SupportCertificate)
    (hc : check rows c = true) :
    ∀ i, i ∈ c.closed → ∀ j, j ∉ c.closed → rowKernel rows i j = 0 := by
  rcases (check_iff_valid rows c).mp hc with ⟨_, _, _, hs, _, _⟩
  intro i hi j hj
  apply coefficient_zero
  intro t ht he
  apply hj
  rw [← he]
  exact (hs i hi).2 t ht

theorem checked_real_edge_loop (rows : Fin 32 → InputCode.Row) (c : SupportCertificate)
    (hc : check rows c = true) :
    0 < rowKernel rows c.right c.target ∧ 0 < rowKernel rows c.target c.target := by
  rcases (check_iff_valid rows c).mp hc with ⟨_, _, _, _, ⟨t, ht, he⟩, ⟨u, hu, hh⟩⟩
  exact ⟨coefficient_positive (rows c.right) t c.target ht he,
    coefficient_positive (rows c.target) u c.target hu hh⟩

theorem checked_label_outside (rows : Fin 32 → InputCode.Row) (c : SupportCertificate)
    (hc : check rows c = true) (j : Fin 32) (hj : InputFamily.primaryLens j = c.label) :
    j ∉ c.closed := by
  rcases (check_iff_valid rows c).mp hc with ⟨_, _, _, hs, _, _⟩
  exact fun hm => (hs j hm).1 hj

def grouped (K : Retained.Kernel) (i : Fin 32) (b : Fin 4) : ℝ :=
  ∑ j, if InputFamily.primaryLens j = b then K i j else 0

theorem checked_grouped_zero (rows : Fin 32 → InputCode.Row) (c : SupportCertificate)
    (hc : check rows c = true) (m : ℕ) :
    grouped (rowKernel rows ^ m) c.left c.label = 0 := by
  have hi := ((check_iff_valid rows c).mp hc).1
  unfold grouped
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : InputFamily.primaryLens j = c.label
  · rw [if_pos hj]
    exact closed_power_zero (rowKernel rows) (fun s => s ∈ c.closed)
      (checked_real_closed rows c hc) m c.left hi j (checked_label_outside rows c hc j hj)
  · rw [if_neg hj]

theorem checked_grouped_positive (rows : Fin 32 → InputCode.Row) (c : SupportCertificate)
    (hc : check rows c = true) (m : ℕ) (hm : 0 < m) :
    0 < grouped (rowKernel rows ^ m) c.right c.label := by
  have ht := ((check_iff_valid rows c).mp hc).2.2.1
  obtain ⟨he, hl⟩ := checked_real_edge_loop rows c hc
  unfold grouped
  apply Finset.sum_pos'
  · intro j _
    split_ifs
    · exact (Retained.powers_admissible (rowKernel rows) (rowKernel_nonnegative rows)
        (rowKernel_positive_rows rows) m).1 c.right j
    · exact le_rfl
  · refine ⟨c.target, Finset.mem_univ c.target, ?_⟩
    rw [if_pos ht]
    exact positive_edge_loop (rowKernel rows) (rowKernel_nonnegative rows)
      (rowKernel_positive_rows rows) c.right c.target he hl m hm

def caseIndex (a : Fin 2122) : Fin 1304 :=
  InputCode.caseIndices[a.val]'(by rw [InputCode.case_indices_size]; exact a.isLt)

theorem caseCode_return (a : Fin 2122) :
    InputCode.caseCode a = InputCode.allCode (caseIndex a) := rfl

theorem retained_kernel_return (a : Fin 2122) (code : Fin 1304)
    (ha : caseIndex a = code) :
    InputCode.retainedK a = rowKernel (InputCode.allCode code) := by
  ext i j
  change InputCode.coefficient (InputCode.caseCode a i) j =
    InputCode.coefficient (InputCode.allCode code i) j
  rw [caseCode_return, ha]

def point (i : Fin 32) : BornCalculus.Simplex32 := BornCalculus.simplexPoint i

theorem point_measure (i : Fin 32) (b : Fin 4) :
    InputFamily.measure (point i) b = if InputFamily.primaryLens i = b then 1 else 0 :=
  BornCalculus.frame_record_point InputFamily.primaryLens i b

/-- Direct delta calculation avoids requesting any imported lazy equation. -/
theorem point_raw (K : Retained.Kernel) (i j : Fin 32) :
    Retained.raw K (point i).val j = K i j := by
  change (∑ k : Fin 32, (if k = i then (1 : ℝ) else 0) * K k j) = K i j
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, one_mul]
  · intro k _ hki
    rw [if_neg hki, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem point_total (K : Retained.Kernel) (i : Fin 32) :
    Retained.total K (point i).val = Retained.rows K i := by
  change (∑ j, Retained.raw K (point i).val j) = ∑ j, K i j
  exact Finset.sum_congr rfl (fun j _ => point_raw K i j)

def advance (a : Fin 2122) (m : ℕ) (p : BornCalculus.Simplex32) : BornCalculus.Simplex32 :=
  Retained.originalDynamics (InputCode.retainedK a) (InputCode.retained_nonnegative a)
    (InputCode.retained_rows_positive a) m p

theorem original_point_measure (a : Fin 2122) (m : ℕ) (i : Fin 32) (b : Fin 4) :
    InputFamily.measure (advance a m (point i)) b =
      grouped (InputCode.retainedK a ^ m) i b / Retained.rows (InputCode.retainedK a ^ m) i := by
  let K := InputCode.retainedK a ^ m
  change (∑ j, if InputFamily.primaryLens j = b then
    Retained.normalized K (point i).val j else 0) = grouped K i b / Retained.rows K i
  have he (j : Fin 32) :
      (if InputFamily.primaryLens j = b then Retained.normalized K (point i).val j else 0) =
        (if InputFamily.primaryLens j = b then K i j else 0) / Retained.rows K i := by
    by_cases hj : InputFamily.primaryLens j = b
    · rw [if_pos hj, if_pos hj]
      change Retained.raw K (point i).val j / Retained.total K (point i).val =
        K i j / Retained.rows K i
      rw [point_raw, point_total]
    · rw [if_neg hj, if_neg hj, zero_div]
  calc
    _ = ∑ j, (if InputFamily.primaryLens j = b then K i j else 0) / Retained.rows K i :=
      Finset.sum_congr rfl (fun j _ => he j)
    _ = grouped K i b / Retained.rows K i := (Finset.sum_div _ _ _).symm

theorem checked_future_coordinate_separation (a : Fin 2122) (c : SupportCertificate)
    (ha : caseIndex a = c.code) (hc : sourceCheck c = true) (m : ℕ) (hm : 0 < m) :
    InputFamily.measure (advance a m (point c.left)) c.label = 0 ∧
      0 < InputFamily.measure (advance a m (point c.right)) c.label := by
  have hz : grouped (InputCode.retainedK a ^ m) c.left c.label = 0 := by
    rw [retained_kernel_return a c.code ha]
    exact checked_grouped_zero (InputCode.allCode c.code) c hc m
  have hp : 0 < grouped (InputCode.retainedK a ^ m) c.right c.label := by
    rw [retained_kernel_return a c.code ha]
    exact checked_grouped_positive (InputCode.allCode c.code) c hc m hm
  have hd := (Retained.powers_admissible (InputCode.retainedK a)
    (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) m).2 c.right
  rw [original_point_measure, original_point_measure, hz, zero_div]
  exact ⟨rfl, div_pos hp hd⟩

theorem checked_future_measure_difference (a : Fin 2122) (c : SupportCertificate)
    (ha : caseIndex a = c.code) (hc : sourceCheck c = true) (m : ℕ) (hm : 0 < m) :
    InputFamily.measure (advance a m (point c.left)) ≠
      InputFamily.measure (advance a m (point c.right)) := by
  obtain ⟨hz, hp⟩ := checked_future_coordinate_separation a c ha hc m hm
  intro he
  have hl := congrFun he c.label
  rw [hz] at hl
  exact (ne_of_gt hp) hl.symm

theorem checked_full_parent_split (a : Fin 2122) (c : SupportCertificate)
    (ha : caseIndex a = c.code) (hc : sourceCheck c = true) (m : ℕ) (hm : 0 < m) :
    InputFamily.qG InputCode.retainedK a (point c.left) =
      InputFamily.qG InputCode.retainedK a (point c.right) ∧
    InputFamily.qG InputCode.retainedK a (advance a m (point c.left)) ≠
      InputFamily.qG InputCode.retainedK a (advance a m (point c.right)) := by
  have hlabels := ((check_iff_valid (InputCode.allCode c.code) c).mp hc).2.1
  constructor
  · apply Prod.ext
    · rfl
    · change InputFamily.measure (point c.left) = InputFamily.measure (point c.right)
      funext b
      rw [point_measure, point_measure, hlabels]
  · intro hq
    have hm' : InputFamily.measure (advance a m (point c.left)) =
        InputFamily.measure (advance a m (point c.right)) := congrArg Prod.snd hq
    exact checked_future_measure_difference a c ha hc m hm hm'

def QGImageFactors (a : Fin 2122) (m : ℕ) : Prop :=
  ∃ g : Set.range (InputFamily.qG InputCode.retainedK a) →
      ((Fin 4 → Fin 4 → ENNReal) × (Fin 4 → ℝ)),
    ∀ p : BornCalculus.Simplex32, InputFamily.qG InputCode.retainedK a (advance a m p) =
      g ⟨InputFamily.qG InputCode.retainedK a p, ⟨p, rfl⟩⟩

theorem checked_full_parent_no_factor (a : Fin 2122) (c : SupportCertificate)
    (ha : caseIndex a = c.code) (hc : sourceCheck c = true) (m : ℕ) (hm : 0 < m) :
    ¬ QGImageFactors a m := by
  rintro ⟨g, hg⟩
  obtain ⟨he, hne⟩ := checked_full_parent_split a c ha hc m hm
  apply hne
  rw [hg (point c.left), hg (point c.right)]
  exact congrArg g (Subtype.ext he)

theorem advance_zero (a : Fin 2122) (p : BornCalculus.Simplex32) : advance a 0 p = p := by
  apply Subtype.ext
  change (Retained.originalDynamics (InputCode.retainedK a)
    (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) 0 p).val = p.val
  rw [Retained.original_power_update_return, pow_zero, BornCalculus.normalizedKernel32_identity]

theorem zero_power_full_parent_factors (a : Fin 2122) : QGImageFactors a 0 := by
  refine ⟨fun y => y.val, ?_⟩
  intro p
  change InputFamily.qG InputCode.retainedK a (advance a 0 p) = InputFamily.qG InputCode.retainedK a p
  rw [advance_zero]

end SixBirdsQGGR.Substrate.CanonicalGeometrySupport

#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.check_iff_valid
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.tail_zero
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.coefficient_zero
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.tail_positive
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.coefficient_positive
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.rowKernel_nonnegative
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.rowKernel_positive_rows
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.closed_power_zero
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.positive_edge_loop
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_real_closed
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_real_edge_loop
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_label_outside
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_grouped_zero
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_grouped_positive
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.caseCode_return
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.retained_kernel_return
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.point_measure
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.point_raw
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.point_total
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.original_point_measure
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_future_coordinate_separation
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_future_measure_difference
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_full_parent_split
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.checked_full_parent_no_factor
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.advance_zero
#print axioms SixBirdsQGGR.Substrate.CanonicalGeometrySupport.zero_power_full_parent_factors
