import SixBirdsQGGR.Routes.NestedTower.ReachedDomain

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.NestedTower.Sharpness
open SixBirdsQGGR.Imported.RealTower SixBirdsQGGR.Routes.NestedTower

private theorem f01 : (0:Fin 3)≠1 := by decide
private theorem f02 : (0:Fin 3)≠2 := by decide
private theorem f10 : (1:Fin 3)≠0 := by decide
private theorem f12 : (1:Fin 3)≠2 := by decide
private theorem f20 : (2:Fin 3)≠0 := by decide
private theorem f21 : (2:Fin 3)≠1 := by decide
attribute [local simp] f01 f02 f10 f12 f20 f21

/-- Actual source LCM-07 primitive data, over real scalars. -/
def fine : ReachedLens (Fin 3) (Fin 2) where
 map z := if z=2 then 1 else 0
 reached := by intro x; fin_cases x; exact ⟨0,by decide⟩; exact ⟨2,by decide⟩
def top : ReachedLens (Fin 2) (Fin 2) := ⟨id,Function.surjective_id⟩
def T : ReachedTower (Fin 3) (Fin 2) (Fin 2) := ⟨fine,top⟩
def A : StochasticKernel (Fin 3) (Fin 3) where
 val _ z := if z=0 then 1 else 0
 nonnegative _ z := by split_ifs <;> norm_num
 row_mass_one _ := by simp [rowMass]
def liftKernel : Kernel (Fin 2) (Fin 3) := fun x z=>
 if x=0 then if z=0 then 1/3 else if z=1 then 2/3 else 0 else if z=2 then 1 else 0
def U : BlockLift (Fin 3) (Fin 2) fine where
 kernel := ⟨liftKernel,
  by intro x z; unfold liftKernel; split_ifs <;> norm_num,
  by intro x; fin_cases x <;> norm_num [rowMass,liftKernel,BlockLift.weight,Fin.sum_univ_three] <;> norm_num [Fin.ext_iff]⟩
 supported := by
  intro x z h
  fin_cases x <;> fin_cases z <;> norm_num [liftKernel,BlockLift.weight,fine] at * <;> norm_num [Fin.ext_iff] at *
 «section» := by
  funext x y
  fin_cases x <;> fin_cases y <;>
   norm_num [kernelComp,liftKernel,BlockLift.weight,fine,ReachedLens.qKernel,identityKernel,Fin.sum_univ_three] <;> norm_num [Fin.ext_iff] at *
def B : StochasticKernel (Fin 3) (Fin 3) where
 val z w := if z=0 then if w=0 then 1 else 0 else if z=1 then
  if w=0 then 2/5 else if w=2 then 3/5 else 0 else if w=2 then 1 else 0
 nonnegative z w := by split_ifs <;> norm_num
 row_mass_one z := by fin_cases z <;> norm_num [rowMass,Fin.sum_univ_three]

theorem prototype_tv (z : Fin 3) : tv (T.prototypeErrorKernel A U z)=(2:ℝ)/3 := by
 fin_cases z <;>
 norm_num [tv,l1,ReachedTower.prototypeErrorKernel,reconstructionProjection,kernelComp,subKernel,
  A,U,liftKernel,BlockLift.weight,T,fine,ReachedLens.qKernel,identityKernel,Fin.sum_univ_three,Fin.sum_univ_two] <;> norm_num [Fin.ext_iff] at *

theorem relative_bound : T.RelativeLumpabilityBound B ((3:ℝ)/5) := by
 intro z w h
 fin_cases z <;> fin_cases w <;>
 norm_num [tv,l1,subRow,ReachedTower.relativeReadout,ReachedTower.composite,
  ReachedLens.«then»,Function.comp_def,kernelComp,T,fine,top,B,ReachedLens.qKernel,
  Fin.sum_univ_three,Fin.sum_univ_two] at * <;> norm_num [Fin.ext_iff] at *

theorem route_tv (z : Fin 3) : tv (T.routeDifference A B U z)=(2:ℝ)/5 := by
 rw [ReachedTower.routeDifference_eq_prototypeError_action]
 fin_cases z <;>
 norm_num [tv,l1,ReachedTower.prototypeErrorKernel,reconstructionProjection,kernelComp,subKernel,
  A,B,U,liftKernel,BlockLift.weight,T,fine,top,ReachedTower.composite,ReachedLens.«then»,Function.comp_def,
  ReachedLens.qKernel,identityKernel,Fin.sum_univ_three,Fin.sum_univ_two] <;> norm_num [Fin.ext_iff] at *

theorem actual_product_equality :
 mismatch T A B U=(2:ℝ)/5 ∧ prototypeMisfit T A U=(2:ℝ)/3 ∧ relativeExposure T B=(3:ℝ)/5 := by
 have hp : prototypeMisfit T A U=(2:ℝ)/3 := by
  apply le_antisymm
  · exact rowTVNorm_le _ _ (by norm_num) (fun z=>(prototype_tv z).le)
  · have h := rowTVNorm_bound (T.prototypeErrorKernel A U) 0
    rwa [prototype_tv] at h
 have hr : mismatch T A B U=(2:ℝ)/5 := by
  apply le_antisymm
  · exact rowTVNorm_le _ _ (by norm_num) (fun z=>(route_tv z).le)
  · have h := rowTVNorm_bound (T.routeDifference A B U) 0
    rwa [route_tv] at h
 have hle : relativeExposure T B ≤ (3:ℝ)/5 := fiberDiameter_le _ _ _ (by norm_num) relative_bound
 have hge : (3:ℝ)/5 ≤ relativeExposure T B := by
  have h := (Q14c_actual_product T A B U).1
  rw [hp,hr] at h
  linarith
 exact ⟨hr,hp,le_antisymm hle hge⟩

theorem sharp_constant_one (C : ℝ)
 (h : mismatch T A B U ≤ C*prototypeMisfit T A U*relativeExposure T B) : 1 ≤ C := by
 obtain ⟨hr,hp,hl⟩:=actual_product_equality
 rw [hr,hp,hl] at h
 linarith

end SixBirdsQGGR.Routes.NestedTower.Sharpness

namespace SixBirdsQGGR.Routes.NestedTower.Sharpness
open SixBirdsQGGR.Imported.RealTower SixBirdsQGGR.Routes.NestedTower

theorem smaller_constant_rejected :
 ¬ (mismatch T A B U ≤ (1/2:ℝ)*prototypeMisfit T A U*relativeExposure T B) := by
 intro h
 have hc := sharp_constant_one (1/2) h
 norm_num at hc

def crossingReadout (z : Fin 3) : Fin 2 := if z=0 then 0 else 1

theorem nonnested_readout_rejected :
 ¬∃ g : Fin 2 → Fin 2,∀ z : Fin 3,g (if z=2 then 1 else 0)=crossingReadout z := by
 rintro ⟨g,h⟩
 have h0 := h 0
 have h1 := h 1
 norm_num [crossingReadout] at h0 h1
 exact (by decide : (0:Fin 2)≠1) (h0.symm.trans h1)

theorem unreached_label_rejected :
 ¬∃ U : StochasticKernel (Fin 3) (Fin 3),
  ∀ x z,U.val x z≠0 → (if z=2 then (2:Fin 3) else 0)=x := by
 rintro ⟨U,h⟩
 have hn : ∀ z : Fin 3,(if z=2 then (2:Fin 3) else 0)≠1 := by
  intro z
  split_ifs <;> decide
 exact (unreached_prototype_impossible (fun z:Fin 3=>if z=2 then (2:Fin 3) else 0) 1 hn (U.val 1) (h 1))
  (U.isStochastic 1)

end SixBirdsQGGR.Routes.NestedTower.Sharpness
