import SixBirdsQGGR.Replica.Gradient.Derivative

/-! The actual l1 radius of a labelled cut family. Boolean incidence turns
this into the maximum support symmetric-difference cardinality, not a constant2. -/
noncomputable section
open scoped BigOperators symmDiff
namespace SixBirdsQGGR.Replica.SoftMinGradient
variable {J E : Type*} [Fintype J] [Nonempty J] [Fintype E]
local instance : DecidableEq J := Classical.decEq J
local instance : DecidableEq E := Classical.decEq E

def l1 (v : E → ℝ) : ℝ := ∑ e,|v e|
def radius (Y : J → E → ℝ) (i : J) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => l1 (Y j-Y i))

theorem distance_le_radius (Y : J → E → ℝ) (i j : J) : l1 (Y j-Y i) ≤ radius Y i :=
  Finset.le_sup' (fun k => l1 (Y k-Y i)) (Finset.mem_univ j)

theorem radius_nonnegative (Y : J → E → ℝ) (i : J) : 0 ≤ radius Y i := by
  have h := distance_le_radius Y i i
  simpa [l1] using h

theorem binary_difference_le_one (Y : J → E → ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i j : J) (e : E) : |Y j e-Y i e| ≤ 1 := by
  rcases hY j e with h|h <;> rcases hY i e with k|k <;> norm_num [h,k]

theorem radius_le_edge_count (Y : J → E → ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i : J) : radius Y i ≤ Fintype.card E := by
  apply Finset.sup'_le
  intro j _
  calc
    l1 (Y j-Y i) ≤ ∑ _e : E,(1 : ℝ) := by
      exact Finset.sum_le_sum (fun e _ => binary_difference_le_one Y hY i j e)
    _ = _ := by simp

def support (y : E → ℝ) : Finset E := Finset.univ.filter (fun e => y e=1)

theorem binary_l1_symmDiff (Y : J → E → ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i j : J) :
    l1 (Y j-Y i)=((support (Y j) ∆ support (Y i)).card : ℝ) := by
  have hs : (Finset.univ.filter (fun e => Y j e ≠ Y i e))=
      support (Y j) ∆ support (Y i) := by
    ext e
    rcases hY j e with h|h <;> rcases hY i e with k|k <;>
      simp [support,h,k,Finset.mem_symmDiff]
  calc
    _ = ∑ e : E,if Y j e ≠ Y i e then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rcases hY j e with h|h <;> rcases hY i e with k|k <;> norm_num [h,k]
    _ = ((Finset.univ.filter (fun e => Y j e ≠ Y i e)).card : ℝ) := Finset.sum_boole _ _
    _ = _ := by rw [hs]

theorem radius_is_max_symmDiff (Y : J → E → ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i : J) :
    radius Y i=Finset.univ.sup' Finset.univ_nonempty
      (fun j => ((support (Y j) ∆ support (Y i)).card : ℝ)) := by
  unfold radius
  congr 1
  funext j
  exact binary_l1_symmDiff Y hY i j

end SixBirdsQGGR.Replica.SoftMinGradient
