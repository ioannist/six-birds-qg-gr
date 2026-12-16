import SixBirdsQGGR.Routes.NestedTower.ActualTower

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.NestedTower
open SixBirdsQGGR.Imported.RealTower
universe u v w
variable {Z : Type u} {X : Type v} {Y : Type w}
 [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def mismatch (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z) (U : BlockLift Z X T.fine) : ℝ :=
 rowTVNorm (T.routeDifference A B U)
def prototypeMisfit (T : ReachedTower Z X Y) (A : StochasticKernel Z Z) (U : BlockLift Z X T.fine) : ℝ :=
 rowTVNorm (T.prototypeErrorKernel A U)
def relativeExposure (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) : ℝ :=
 fiberDiameter T.fine (T.relativeReadout B)
def ordinaryExposure (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) : ℝ :=
 fiberDiameter T.fine (T.ordinaryFineReadout B)

theorem Q14a_actual_routes (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z)
 (U : BlockLift Z X T.fine) :
 T.sequentialRouteViaMacro A B U=T.sequentialRoute A B U ∧
 T.routeDifference A B U=T.closedFormDifference A B U :=
 T.DLC_T2_exact_two_segment_route_mismatch A B U

theorem relative_le_ordinary (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) :
 relativeExposure T B ≤ ordinaryExposure T B := by
 apply fiberDiameter_le _ _ _ (fiberDiameter_nonneg _ _)
 exact T.relativeLumpability_of_ordinary B _ (fiberDiameter_bound _ _)

/-- Q14c with ACTUAL finite maxima, not supplied coefficient/budget fields. -/
theorem Q14c_actual_product (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z)
 (U : BlockLift Z X T.fine) :
 mismatch T A B U ≤ prototypeMisfit T A U*relativeExposure T B ∧
 prototypeMisfit T A U*relativeExposure T B ≤ prototypeMisfit T A U*ordinaryExposure T B := by
 have hp : 0 ≤ prototypeMisfit T A U := rowTVNorm_nonneg _
 have hl : 0 ≤ relativeExposure T B := fiberDiameter_nonneg _ _
 have hb := T.DLC_T4_sharp_product_law_proved A B U
  (prototypeMisfit T A U) (relativeExposure T B) (ordinaryExposure T B)
  hl (fiberDiameter_nonneg _ _) (rowTVNorm_bound _) (fiberDiameter_bound _ _) (fiberDiameter_bound _ _)
 exact ⟨rowTVNorm_le _ _ (mul_nonneg hp hl) hb.1,
  mul_le_mul_of_nonneg_left (relative_le_ordinary T B) hp⟩

/-- The lift/stochastic segment/readout primitives construct actual routes. -/
def stagedRouteStoch (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z)
 (U : BlockLift Z X T.fine) : StochasticKernel Z Y :=
 StochasticKernel.comp (StochasticKernel.comp
  (StochasticKernel.comp A (StochasticKernel.comp T.fine.stochasticKernel U.kernel)) B)
  T.composite.stochasticKernel

def directRouteStoch (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z) : StochasticKernel Z Y :=
 StochasticKernel.comp (StochasticKernel.comp A B) T.composite.stochasticKernel

theorem route_difference_mass_zero (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z)
 (U : BlockLift Z X T.fine) (z : Z) : rowMass (T.routeDifference A B U z)=0 := by
 have hs := (stagedRouteStoch T A B U).row_mass_one z
 have hd := (directRouteStoch T A B).row_mass_one z
 change rowMass (subRow ((stagedRouteStoch T A B U).val z) ((directRouteStoch T A B).val z))=0
 simp only [rowMass,subRow,Finset.sum_sub_distrib] at *
 rw [hs,hd]
 ring

theorem stochastic_difference_tv_le_one {J : Type*} [Fintype J] (p q : Row J)
 (hp : IsProbability p) (hq : IsProbability q) : tv (subRow p q) ≤ 1 := by
 have h : l1 (subRow p q) ≤ 2 := by
  calc
   _ ≤ ∑ j, (p j+q j) := by
    apply Finset.sum_le_sum
    intro j _
    change |p j-q j| ≤ p j+q j
    exact abs_le.mpr ⟨by linarith [hp.1 j,hq.1 j],by linarith [hp.1 j,hq.1 j]⟩
   _=2 := by rw [Finset.sum_add_distrib]; change rowMass p+rowMass q=2; rw [hp.2,hq.2]; ring
 unfold tv
 linarith

theorem Q14a_mismatch_interval (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z)
 (U : BlockLift Z X T.fine) : 0 ≤ mismatch T A B U ∧ mismatch T A B U ≤ 1 := by
 refine ⟨rowTVNorm_nonneg _,rowTVNorm_le _ _ (by norm_num) ?_⟩
 intro z
 exact stochastic_difference_tv_le_one _ _ ((stagedRouteStoch T A B U).isStochastic z)
  ((directRouteStoch T A B).isStochastic z)

theorem Q14a_top_contraction {W : Type*} [Fintype W] [DecidableEq W]
 (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z) (U : BlockLift Z X T.fine)
 (r : ReachedLens Y W) : mismatch (T.coarsenTop r) A B U ≤ mismatch T A B U := by
 apply rowTVNorm_le _ _ (rowTVNorm_nonneg _)
 exact T.topCoarsening_preserves_routeMismatchBound r A B U _ (rowTVNorm_bound _)

theorem Q14a_shared_lift_isometry (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z)
 (U : BlockLift Z X T.fine) (V : BlockLift Z Y T.composite) :
 rowTVNorm (T.reconstructedRouteDifference A B U V)=mismatch T A B U := by
 unfold rowTVNorm mismatch
 congr 1
 funext z
 exact T.sharedFinalLift_preserves_rowTV A B U V z

end SixBirdsQGGR.Routes.NestedTower
