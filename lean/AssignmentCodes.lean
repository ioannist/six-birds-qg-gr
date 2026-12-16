import CutPartition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange

/-! P223 SOURCE ONLY: executable Boolean codes, and a complete bijection to
all terminal-compatible vertex assignments. No Cut Fintype is executed. -/
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.Codes
open Replica

/-- Little-endian binary codes. Both maps are explicit computational maps. -/
def assignmentEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) where
  toFun a j := finTwoEquiv (finFunctionFinEquiv.symm a j)
  invFun s := finFunctionFinEquiv (fun j => finTwoEquiv.symm (s j))
  left_inv a := by
    apply finFunctionFinEquiv.symm.injective
    funext j
    simp
  right_inv s := by
    funext j
    simp

def allCodes (n : ℕ) : List (Fin (2 ^ n)) := List.finRange (2 ^ n)
def allAssignments (n : ℕ) : List (Fin n → Bool) :=
  (allCodes n).map (assignmentEquiv n)

theorem allCodes_nodup (n : ℕ) : (allCodes n).Nodup := List.nodup_finRange _
theorem allCodes_length (n : ℕ) : (allCodes n).length = 2 ^ n := by
  simp [allCodes]
theorem allAssignments_nodup (n : ℕ) : (allAssignments n).Nodup :=
  (allCodes_nodup n).map (assignmentEquiv n).injective
theorem allAssignments_length (n : ℕ) : (allAssignments n).length = 2 ^ n := by
  simp [allAssignments, allCodes]
theorem allAssignments_complete (n : ℕ) (s : Fin n → Bool) :
    s ∈ allAssignments n := by
  apply List.mem_map.mpr
  exact ⟨(assignmentEquiv n).symm s, List.mem_finRange _,
    (assignmentEquiv n).apply_symm_apply s⟩

/-- First t vertices are boundary; the i remaining vertices are free. -/
def terminals (t i : ℕ) : Finset (Fin (t + i)) :=
  Finset.univ.filter (fun v => v.val < t)

def spin {t i : ℕ} (mask : Fin t → Bool) (free : Fin i → Bool) :
    Fin (t + i) → Bool := Fin.append mask free

def region {t i : ℕ} (mask : Fin t → Bool) : Finset (Fin (t + i)) :=
  Finset.univ.filter (fun v => v.val < t ∧ spin mask (fun _ : Fin i => false) v = true)

@[simp] theorem terminal_castAdd {t i : ℕ} (j : Fin t) :
    j.castAdd i ∈ terminals t i := by simp [terminals, j.isLt]
@[simp] theorem region_castAdd {t i : ℕ} (mask : Fin t → Bool) (j : Fin t) :
    j.castAdd i ∈ region (i := i) mask ↔ mask j = true := by
  simp [region, spin, j.isLt]

theorem region_subset {t i : ℕ} (mask : Fin t → Bool) :
    region (i := i) mask ⊆ terminals t i := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩

def toCut {t i : ℕ} (mask : Fin t → Bool) (free : Fin i → Bool) :
    CutGraph.Cut (terminals t i) (region mask) :=
  ⟨spin mask free, by
    intro v hv
    have hvt : v.val < t := (Finset.mem_filter.mp hv).2
    let j : Fin t := ⟨v.val, hvt⟩
    have hj : j.castAdd i = v := Fin.ext rfl
    rw [← hj]
    cases h : mask j <;> simp [spin, h]⟩

theorem cut_terminal_value {t i : ℕ} (mask : Fin t → Bool)
    (s : CutGraph.Cut (terminals t i) (region mask)) (j : Fin t) :
    s.val (j.castAdd i) = mask j := by
  have h := s.property (j.castAdd i) (terminal_castAdd j)
  cases hm : mask j <;> simpa [hm] using h

def cutEquiv {t i : ℕ} (mask : Fin t → Bool) :
    (Fin i → Bool) ≃ CutGraph.Cut (terminals t i) (region mask) where
  toFun := toCut mask
  invFun s j := s.val (Fin.natAdd t j)
  left_inv free := by funext j; simp [toCut, spin]
  right_inv s := by
    apply Subtype.ext
    change Fin.append mask (fun j => s.val (Fin.natAdd t j)) = s.val
    have hf : (fun j : Fin t => s.val (j.castAdd i)) = mask :=
      funext (cut_terminal_value mask s)
    calc
      Fin.append mask (fun j => s.val (Fin.natAdd t j)) =
          Fin.append (fun j : Fin t => s.val (j.castAdd i))
            (fun j => s.val (Fin.natAdd t j)) :=
        congrArg (fun first : Fin t → Bool =>
          Fin.append first (fun j => s.val (Fin.natAdd t j))) hf.symm
      _ = s.val := Fin.append_castAdd_natAdd

def codeCutEquiv {t i : ℕ} (mask : Fin t → Bool) :
    Fin (2 ^ i) ≃ CutGraph.Cut (terminals t i) (region mask) :=
  (assignmentEquiv i).trans (cutEquiv mask)

/-- Every original vertex-subset boundary region is represented, provided A⊆T.
This coverage theorem does not restrict the census to one chosen region. -/
theorem region_complete {t i : ℕ} (A : Finset (Fin (t + i)))
    (hA : A ⊆ terminals t i) :
    ∃ b : Fin (2 ^ t), region (i := i) (assignmentEquiv t b) = A := by
  let mask : Fin t → Bool := fun j => decide (j.castAdd i ∈ A)
  refine ⟨(assignmentEquiv t).symm mask, ?_⟩
  rw [(assignmentEquiv t).apply_symm_apply]
  ext v
  by_cases hv : v.val < t
  · let j : Fin t := ⟨v.val, hv⟩
    have hj : j.castAdd i = v := Fin.ext rfl
    rw [← hj]
    simp [mask]
  · have hn : v ∉ A := fun ha => hv ((Finset.mem_filter.mp (hA ha)).2)
    simp [region, hv, hn]

end SixBirdsQGGR.CutPartition.Codes
