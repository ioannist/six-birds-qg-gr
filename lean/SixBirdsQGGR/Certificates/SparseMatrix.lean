import SixBirdsQGGR.Certificates.ExactScalar
import SixBirdsQGGR.Foundation.Quantum

/-! Exact sparse storage and its independent finite-sum matrix interpretation.
Entry order is arbitrary.  Duplicate coordinates are checked by the decoder;
no positivity, isometry or recovery conclusion is stored as an assumed field. -/
namespace SixBirdsQGGR.Certificate

structure Entry where
  row : ℕ
  column : ℕ
  scalar : ExactScalar
  deriving DecidableEq, Repr

def Entry.key (e : Entry) : ℕ × ℕ := (e.row,e.column)
def Entry.InBounds (rows columns : ℕ) (e : Entry) : Prop := e.row<rows ∧ e.column<columns
instance (rows columns : ℕ) (e : Entry) : Decidable (e.InBounds rows columns) :=
  inferInstanceAs (Decidable (e.row<rows ∧ e.column<columns))

def entryLookup : List Entry → ℕ → ℕ → ExactScalar
  | [],_,_ => ExactScalar.zero
  | e::es,i,j => if e.row=i ∧ e.column=j then e.scalar else entryLookup es i j

noncomputable def entrySum (entries : List Entry) (i j : ℕ) : ℂ :=
  (entries.map (fun e => if e.row=i ∧ e.column=j then e.scalar.value else 0)).sum

theorem entrySum_zero {entries : List Entry} {i j : ℕ}
    (h : ∀ e∈entries, ¬(e.row=i ∧ e.column=j)) : entrySum entries i j=0 := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
      have he := h e (by simp)
      simp only [entrySum,List.map_cons,List.sum_cons,if_neg he]
      change 0+entrySum es i j=0
      rw [ih (fun x hx => h x (by simp [hx])),zero_add]

theorem entryLookup_missing {entries : List Entry} {i j : ℕ}
    (h : ∀ e∈entries, ¬(e.row=i ∧ e.column=j)) : entryLookup entries i j=ExactScalar.zero := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
      simp only [entryLookup,if_neg (h e (by simp))]
      exact ih (fun x hx => h x (by simp [hx]))

theorem entryLookup_member {entries : List Entry} (hn : (entries.map Entry.key).Nodup)
    {e : Entry} (he : e∈entries) : entryLookup entries e.row e.column=e.scalar := by
  induction entries with
  | nil => simp at he
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp hn
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · simp [entryLookup]
      · have hx : ¬(x.row=e.row ∧ x.column=e.column) := by
          rintro ⟨hr,hc⟩
          apply hnd.1
          exact List.mem_map.mpr ⟨e,he,by simp [Entry.key,hr,hc]⟩
        simp only [entryLookup,if_neg hx]
        exact ih hnd.2 he

theorem entryLookup_value_sum {entries : List Entry}
    (hn : (entries.map Entry.key).Nodup) (i j : ℕ) :
    (entryLookup entries i j).value=entrySum entries i j := by
  induction entries with
  | nil => simp [entryLookup,entrySum]
  | cons e es ih =>
      have hnd := List.nodup_cons.mp hn
      by_cases he : e.row=i ∧ e.column=j
      · have ht : ∀ x∈es, ¬(x.row=i ∧ x.column=j) := by
          intro x hx hxy
          apply hnd.1
          exact List.mem_map.mpr ⟨x,hx,by simp [Entry.key,he.1,he.2,hxy.1,hxy.2]⟩
        simp only [entryLookup,if_pos he,entrySum,List.map_cons,List.sum_cons]
        change e.scalar.value=e.scalar.value+entrySum es i j
        rw [entrySum_zero ht,add_zero]
      · simp only [entryLookup,if_neg he,entrySum,List.map_cons,List.sum_cons]
        change (entryLookup es i j).value=0+entrySum es i j
        rw [zero_add]
        exact ih hnd.2

structure SparseData where
  rows : ℕ
  columns : ℕ
  entries : List Entry
  deriving DecidableEq, Repr

def SparseData.Valid (data : SparseData) : Prop :=
  0<data.rows ∧ 0<data.columns ∧
  (∀ e∈data.entries,e.InBounds data.rows data.columns) ∧
  (data.entries.map Entry.key).Nodup

instance (data : SparseData) : Decidable data.Valid := by unfold SparseData.Valid; infer_instance

noncomputable def SparseData.matrix (data : SparseData) : CMatrix (Fin data.rows) (Fin data.columns) :=
  fun i j => (entryLookup data.entries i.val j.val).value

theorem SparseData.matrix_sum (data : SparseData) (h : data.Valid)
    (i : Fin data.rows) (j : Fin data.columns) :
    data.matrix i j=entrySum data.entries i.val j.val := entryLookup_value_sum h.2.2.2 _ _

theorem SparseData.matrix_stored (data : SparseData) (h : data.Valid) {e : Entry}
    (he : e∈data.entries) :
    data.matrix ⟨e.row,(h.2.2.1 e he).1⟩ ⟨e.column,(h.2.2.1 e he).2⟩=e.scalar.value := by
  unfold SparseData.matrix
  rw [entryLookup_member h.2.2.2 he]

theorem SparseData.matrix_missing (data : SparseData) (i : Fin data.rows) (j : Fin data.columns)
    (h : ∀ e∈data.entries, ¬(e.row=i.val ∧ e.column=j.val)) : data.matrix i j=0 := by
  simp [SparseData.matrix,entryLookup_missing h]

theorem entrySum_perm {es fs : List Entry} (h : es.Perm fs) (i j : ℕ) :
    entrySum es i j=entrySum fs i j := (h.map _).sum_eq

end SixBirdsQGGR.Certificate
