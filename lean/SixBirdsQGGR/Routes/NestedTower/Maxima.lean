import SixBirdsQGGR.Routes.NestedTower.Source.MultiRung

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.NestedTower
open SixBirdsQGGR.Imported.RealTower
universe u v w

/-- Actual finite maximum with zero included, valid also on empty carriers. -/
def finiteMax {J : Type*} [Fintype J] (f : J → ℝ) : ℝ := by
 classical
 exact (insert 0 (Finset.univ.image f)).max' (by simp)

theorem finiteMax_nonneg {J : Type*} [Fintype J] (f : J → ℝ) : 0≤finiteMax f := by
 classical
 exact Finset.le_max' _ 0 (by simp)

theorem le_finiteMax {J : Type*} [Fintype J] (f : J → ℝ) (j : J) : f j≤finiteMax f := by
 classical
 exact Finset.le_max' _ (f j) (by simp)

theorem finiteMax_le {J : Type*} [Fintype J] (f : J → ℝ) (c : ℝ)
 (hc : 0≤c) (h : ∀ j,f j≤c) : finiteMax f≤c := by
 classical
 apply Finset.max'_le
 intro y hy
 simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hy
 rcases hy with rfl | ⟨j,rfl⟩
 · exact hc
 · exact h j

def rowTVNorm {Z Y : Type*} [Fintype Z] [Fintype Y] (K : Kernel Z Y) : ℝ := finiteMax (fun z=>tv (K z))

theorem rowTVNorm_nonneg {Z Y : Type*} [Fintype Z] [Fintype Y] (K : Kernel Z Y) : 0≤rowTVNorm K :=
 finiteMax_nonneg _
theorem rowTVNorm_bound {Z Y : Type*} [Fintype Z] [Fintype Y] (K : Kernel Z Y) : RowTVBound K (rowTVNorm K) :=
 le_finiteMax _
theorem rowTVNorm_le {Z Y : Type*} [Fintype Z] [Fintype Y] (K : Kernel Z Y) (c : ℝ)
 (hc : 0≤c) (h : RowTVBound K c) : rowTVNorm K≤c := finiteMax_le _ c hc h

def fiberDiameter {Z X Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq X]
 (f : ReachedLens Z X) (R : Kernel Z Y) : ℝ :=
 finiteMax (fun pair : Z×Z=>if f.map pair.1=f.map pair.2 then tv (subRow (R pair.1) (R pair.2)) else 0)

theorem fiberDiameter_nonneg {Z X Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq X]
 (f : ReachedLens Z X) (R : Kernel Z Y) : 0≤fiberDiameter f R := finiteMax_nonneg _
theorem fiberDiameter_bound {Z X Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq X]
 (f : ReachedLens Z X) (R : Kernel Z Y) : FiberDiameterBound f R (fiberDiameter f R) := by
 intro z z' h
 have hp := le_finiteMax (fun pair : Z×Z=>if f.map pair.1=f.map pair.2 then tv (subRow (R pair.1) (R pair.2)) else 0) (z,z')
 simpa only [h,if_true] using hp

theorem fiberDiameter_le {Z X Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq X]
 (f : ReachedLens Z X) (R : Kernel Z Y) (c : ℝ) (hc : 0≤c) (h : FiberDiameterBound f R c) :
 fiberDiameter f R≤c := by
 apply finiteMax_le _ c hc
 intro pair
 split_ifs with hp
 · exact h pair.1 pair.2 hp
 · exact hc

end SixBirdsQGGR.Routes.NestedTower
