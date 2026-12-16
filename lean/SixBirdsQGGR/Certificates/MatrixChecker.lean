import SixBirdsQGGR.Certificates.JsonMatrix
import SixBirdsQGGR.Certificates.ExactMatrix

/-! Actual decoding plus exact finite equation checks on declared carriers.
This verifies individual isometry/all-state intertwining equations.  Complete
sector/basis-record traversal and JSON text parsing are separate obligations. -/
namespace SixBirdsQGGR.Certificate
open Lean

def MatrixOnDenotes {m n : ℕ} (raw : Json) (A : ExactMatrix m n) : Prop :=
  ∃ es,MatrixDenotes raw ⟨m,n,es⟩ ∧ A=(SparseData.mk m n es).exact

def matrixOn? (m n : ℕ) (raw : Json) : Option (ExactMatrix m n) := do
  let data ← matrix? raw
  if data.rows=m ∧ data.columns=n then
    some (fun i j => entryLookup data.entries i.val j.val)
  else none

theorem matrixOn_sound {m n : ℕ} {raw : Json} {A : ExactMatrix m n}
    (h : matrixOn? m n raw=some A) : MatrixOnDenotes raw A := by
  unfold matrixOn? at h
  cases hd : matrix? raw with
  | none => simp [hd] at h
  | some data =>
      simp only [hd] at h
      change (if data.rows=m ∧ data.columns=n then
        some (fun (i : Fin m) (j : Fin n) => entryLookup data.entries i.val j.val) else none)=some A at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst A
      rcases data with ⟨rows,columns,es⟩
      obtain ⟨rfl,rfl⟩ := hc
      exact ⟨es,matrix_sound hd,rfl⟩

theorem matrixOn_complete {m n : ℕ} {raw : Json} {A : ExactMatrix m n}
    (h : MatrixOnDenotes raw A) : matrixOn? m n raw=some A := by
  obtain ⟨es,hm,rfl⟩ := h
  simp [matrixOn?,matrix_complete hm]
  rfl

theorem matrixOn_iff {m n : ℕ} (raw : Json) (A : ExactMatrix m n) :
    matrixOn? m n raw=some A ↔ MatrixOnDenotes raw A := ⟨matrixOn_sound,matrixOn_complete⟩

theorem MatrixOnDenotes.carrier {m n : ℕ} {raw : Json} {A : ExactMatrix m n}
    (h : MatrixOnDenotes raw A) : 0 < m ∧ 0 < n := by
  obtain ⟨es,hm,_⟩ := h
  exact ⟨hm.valid.1,hm.valid.2.1⟩

theorem MatrixOnDenotes.sum_return {m n : ℕ} {raw : Json} {A : ExactMatrix m n}
    (h : MatrixOnDenotes raw A) :
    ∃ es,MatrixDenotes raw ⟨m,n,es⟩ ∧ ∀ i j,A.value i j=entrySum es i.val j.val := by
  obtain ⟨es,hm,rfl⟩ := h
  exact ⟨es,hm,fun i j => (SparseData.mk m n es).matrix_sum hm.valid i j⟩

def isometryOn? (m n : ℕ) (raw : Json) : Bool :=
  match matrixOn? m n raw with
  | none => false
  | some A => ExactMatrix.isometry? A

theorem isometryOn_sound {m n : ℕ} {raw : Json} (h : isometryOn? m n raw=true) :
    ∃ A : ExactMatrix m n,MatrixOnDenotes raw A ∧ IsEncoding A.value := by
  unfold isometryOn? at h
  cases hm : matrixOn? m n raw with
  | none => simp [hm] at h
  | some A => exact ⟨A,matrixOn_sound hm,ExactMatrix.isometry_sound (by simpa [hm] using h)⟩

def intertwiningOn? (m n : ℕ) (upper encoding lower : Json) : Bool :=
  match matrixOn? m m upper,matrixOn? m n encoding,matrixOn? n n lower with
  | some U,some V,some L => ExactMatrix.intertwines? U V L
  | _,_,_ => false

theorem intertwiningOn_sound {m n : ℕ} {upper encoding lower : Json}
    (h : intertwiningOn? m n upper encoding lower=true) :
    ∃ (U : ExactMatrix m m) (V : ExactMatrix m n) (L : ExactMatrix n n),
      MatrixOnDenotes upper U ∧ MatrixOnDenotes encoding V ∧ MatrixOnDenotes lower L ∧
      U.value*V.value=V.value*L.value := by
  unfold intertwiningOn? at h
  cases hu : matrixOn? m m upper with
  | none => simp [hu] at h
  | some U =>
    cases hv : matrixOn? m n encoding with
    | none => simp [hu,hv] at h
    | some V =>
      cases hl : matrixOn? n n lower with
      | none => simp [hu,hv,hl] at h
      | some L =>
          simp only [hu,hv,hl] at h
          exact ⟨U,V,L,matrixOn_sound hu,matrixOn_sound hv,matrixOn_sound hl,
            ExactMatrix.intertwines_sound h⟩

end SixBirdsQGGR.Certificate
