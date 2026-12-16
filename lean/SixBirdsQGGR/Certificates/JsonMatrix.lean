import SixBirdsQGGR.Certificates.JsonScalar
import SixBirdsQGGR.Certificates.SparseMatrix

/-! The source sparse-matrix JSON AST grammar: exactly shape/entries fields,
two positive integer dimensions, unique bounded coordinates, four scalar
strings per entry, and zero at every unstored coordinate.  These are checked
conditions.  Isometry and recovery are not assumed in decoded records. -/
namespace SixBirdsQGGR.Certificate
open Lean

def ShapeDenotes (raw : Json) (dims : ℕ × ℕ) : Prop :=
  raw=.arr #[.num ⟨.ofNat dims.1,0⟩,.num ⟨.ofNat dims.2,0⟩] ∧ 0<dims.1 ∧ 0<dims.2

def shape? : Json → Option (ℕ × ℕ)
  | .arr xs => match xs.toList with
      | [r,c] => do
          let rows ← natural? r
          let columns ← natural? c
          if 0<rows ∧ 0<columns then some (rows,columns) else none
      | _ => none
  | _ => none

theorem shape_sound {raw : Json} {dims : ℕ × ℕ} (h : shape? raw=some dims) : ShapeDenotes raw dims := by
  unfold shape? at h
  split at h
  · rename_i xs
    split at h
    · rename_i r c he
      cases hr : natural? r with
      | none => simp [hr] at h
      | some rows =>
        cases hc : natural? c with
        | none => simp [hr,hc] at h
        | some columns =>
            simp only [hr,hc] at h
            change (if 0<rows ∧ 0<columns then some (rows,columns) else none)=some dims at h
            split_ifs at h with hp
            simp only [Option.some.injEq] at h
            subst dims
            have hx : xs=#[r,c] := Array.toList_inj.mp he
            exact ⟨by rw [hx,(natural_iff r rows).mp hr,(natural_iff c columns).mp hc],hp⟩
    · contradiction
  · contradiction

theorem shape_complete {raw : Json} {dims : ℕ × ℕ} (h : ShapeDenotes raw dims) : shape? raw=some dims := by
  obtain ⟨rfl,hp⟩ := h
  simp [shape?,natural?,hp]

theorem shape_iff (raw : Json) (dims : ℕ × ℕ) : shape? raw=some dims ↔ ShapeDenotes raw dims :=
  ⟨shape_sound,shape_complete⟩

def EntryDenotes (rows columns : ℕ) (raw : Json) (e : Entry) : Prop :=
  ∃ coeff,raw=.arr #[.num ⟨.ofNat e.row,0⟩,.num ⟨.ofNat e.column,0⟩,coeff] ∧
    e.InBounds rows columns ∧ ScalarDenotes coeff e.scalar

def entry? (rows columns : ℕ) : Json → Option Entry
  | .arr xs => match xs.toList with
      | [r,c,coeff] => do
          let i ← natural? r
          let j ← natural? c
          if i<rows ∧ j<columns then
            let q ← scalar? coeff
            some ⟨i,j,q⟩
          else none
      | _ => none
  | _ => none

theorem entry_sound {rows columns : ℕ} {raw : Json} {e : Entry}
    (h : entry? rows columns raw=some e) : EntryDenotes rows columns raw e := by
  unfold entry? at h
  split at h
  · rename_i xs
    split at h
    · rename_i r c coeff he
      cases hr : natural? r with
      | none => simp [hr] at h
      | some i =>
        cases hc : natural? c with
        | none => simp [hr,hc] at h
        | some j =>
            simp only [hr,hc] at h
            change (if i<rows ∧ j<columns then Option.bind (scalar? coeff)
              (fun q => some (Entry.mk i j q)) else none)=some e at h
            split_ifs at h with hp
            cases hq : scalar? coeff with
            | none => simp [hq] at h
            | some q =>
                simp only [hq] at h
                change some (Entry.mk i j q)=some e at h
                cases h
                have hx : xs=#[r,c,coeff] := Array.toList_inj.mp he
                exact ⟨coeff,by rw [hx,(natural_iff r i).mp hr,(natural_iff c j).mp hc],
                  hp,scalar_sound hq⟩
    · contradiction
  · contradiction

theorem entry_complete {rows columns : ℕ} {raw : Json} {e : Entry}
    (h : EntryDenotes rows columns raw e) : entry? rows columns raw=some e := by
  obtain ⟨coeff,rfl,hb,hq⟩ := h
  simp only [entry?,natural?]
  have hp : e.row<rows ∧ e.column<columns := hb
  simp [hp,scalar_complete hq]

theorem entry_iff (rows columns : ℕ) (raw : Json) (e : Entry) :
    entry? rows columns raw=some e ↔ EntryDenotes rows columns raw e := ⟨entry_sound,entry_complete⟩

def entries? (rows columns : ℕ) : Json → Option (List Entry)
  | .arr xs => decodeList (entry? rows columns) xs.toList
  | _ => none

theorem entries_iff (rows columns : ℕ) (raw : Json) (es : List Entry) :
    entries? rows columns raw=some es ↔
      ∃ xs,raw=.arr xs ∧ List.Forall₂ (EntryDenotes rows columns) xs.toList es := by
  cases raw with
  | arr xs =>
      rw [entries?,decodeList_iff]
      constructor
      · intro h
        exact ⟨xs,rfl,h.imp (fun _ _ hh => entry_sound hh)⟩
      · rintro ⟨ys,he,h⟩
        cases he
        exact h.imp (fun _ _ hh => entry_complete hh)
  | _ => simp [entries?]

def field? (fields : Std.TreeMap.Raw String Json compare) (key : String) : Option Json :=
  Std.TreeMap.Raw.get? fields key

def MatrixEnvelope (raw shape entries : Json) : Prop :=
  match raw with
  | .obj fields => fields.keys.Perm ["shape","entries"] ∧
      field? fields "shape"=some shape ∧ field? fields "entries"=some entries
  | _ => False

def matrixFields? : Json → Option (Json × Json)
  | .obj fields =>
      if fields.keys.Perm ["shape","entries"] then do
        let shape ← field? fields "shape"
        let entries ← field? fields "entries"
        pure (shape,entries)
      else none
  | _ => none

theorem matrixFields_sound {raw : Json} {p : Json × Json} (h : matrixFields? raw=some p) :
    MatrixEnvelope raw p.1 p.2 := by
  cases raw with
  | obj fields =>
    change (if fields.keys.Perm ["shape","entries"] then
      Option.bind (field? fields "shape") (fun shape =>
        Option.bind (field? fields "entries") (fun entries => some (shape,entries)))
      else none)=some p at h
    split_ifs at h with hk
    cases hs : field? fields "shape" with
    | none => simp [hs] at h
    | some shape =>
      cases he : field? fields "entries" with
      | none => simp [hs,he] at h
      | some entries =>
          simp [hs,he] at h
          subst p
          exact ⟨hk,hs,he⟩
  | _ => simp [matrixFields?] at h

theorem matrixFields_complete {raw shape entries : Json} (h : MatrixEnvelope raw shape entries) :
    matrixFields? raw=some (shape,entries) := by
  cases raw <;> try contradiction
  obtain ⟨hk,hs,he⟩ := h
  simp [matrixFields?,hk,hs,he]

def MatrixDenotes (raw : Json) (data : SparseData) : Prop :=
  ∃ shape xs, MatrixEnvelope raw shape (.arr xs) ∧ ShapeDenotes shape (data.rows,data.columns) ∧
    List.Forall₂ (EntryDenotes data.rows data.columns) xs.toList data.entries ∧
    (data.entries.map Entry.key).Nodup

def matrix? (raw : Json) : Option SparseData := do
  let fields ← matrixFields? raw
  let dims ← shape? fields.1
  let es ← entries? dims.1 dims.2 fields.2
  if (es.map Entry.key).Nodup then some ⟨dims.1,dims.2,es⟩ else none

theorem matrix_sound {raw : Json} {data : SparseData} (h : matrix? raw=some data) : MatrixDenotes raw data := by
  unfold matrix? at h
  cases hf : matrixFields? raw with
  | none => simp [hf] at h
  | some fields =>
    cases hs : shape? fields.1 with
    | none => simp [hf,hs] at h
    | some dims =>
      cases he : entries? dims.1 dims.2 fields.2 with
      | none => simp [hf,hs,he] at h
      | some es =>
          simp [hf,hs,he] at h
          obtain ⟨hn,rfl⟩ := h
          obtain ⟨xs,hxs,hh⟩ := (entries_iff _ _ _ _).mp he
          exact ⟨fields.1,xs,hxs ▸ matrixFields_sound hf,shape_sound hs,hh,hn⟩

theorem matrix_complete {raw : Json} {data : SparseData} (h : MatrixDenotes raw data) : matrix? raw=some data := by
  obtain ⟨shape,xs,hf,hs,he,hn⟩ := h
  have hentries : entries? data.rows data.columns (.arr xs)=some data.entries :=
    (entries_iff _ _ _ _).mpr ⟨xs,rfl,he⟩
  simp [matrix?,matrixFields_complete hf,shape_complete hs,hentries,hn]

theorem matrix_iff (raw : Json) (data : SparseData) : matrix? raw=some data ↔ MatrixDenotes raw data :=
  ⟨matrix_sound,matrix_complete⟩

theorem MatrixDenotes.valid {raw : Json} {data : SparseData} (h : MatrixDenotes raw data) : data.Valid := by
  obtain ⟨shape,xs,_,hs,he,hn⟩ := h
  refine ⟨hs.2.1,hs.2.2,?_,hn⟩
  intro e hm
  have hb : ∀ {rs : List Json} {es : List Entry},
      List.Forall₂ (EntryDenotes data.rows data.columns) rs es →
      ∀ e∈es,e.InBounds data.rows data.columns := by
    intro rs es hh
    induction hh with
    | nil => simp
    | cons h ht ih =>
        intro e hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact h.choose_spec.2.1
        · exact ih e hm
  exact hb he e hm

theorem matrix_accepted_valid {raw : Json} {data : SparseData} (h : matrix? raw=some data) : data.Valid :=
  (matrix_sound h).valid

theorem matrix_accepted_sum {raw : Json} {data : SparseData} (h : matrix? raw=some data)
    (i : Fin data.rows) (j : Fin data.columns) :
    data.matrix i j=entrySum data.entries i.val j.val := data.matrix_sum (matrix_accepted_valid h) i j

end SixBirdsQGGR.Certificate
