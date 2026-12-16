import SixBirdsQGGR.Continuum.ActualCompactNormalBallReturn
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Homeomorph.Defs

/- Frozen input: p6675_c4_actual_gauss_normal_tube/LorentzGaussVariation.fragment.lean -/

/-! P6675 / original V2.C4.DICTIONARY, V2.C4.LOCAL and P6609 geometry.
Proposed source, UNCOMPILED. ROOT alone compiles. Intended imports:
ActualUniformNormalChart, ActualWeightedBallReturn, FDeriv.Symmetric and
Calculus.Deriv.MeanValue. The connection is the SAME actual lowering-inverse
Koszul Gamma. No normalization, orthogonality or Gauss conclusion is a field.
The variation identity uses ONLY first variations and C1 metric regularity;
it does not differentiate the geodesic equation into a third-derivative law. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675
open C2AmbientLorentzChartConnection P6651

section KoszulC1
variable (g : E4 → Metric) (hg : ContDiff ℝ 1 g)
  (hs : ∀ x u v, g x u v = g x v u)
  (hi : ∀ x, (g x).IsInvertible)

include hg hs in
theorem derivative_metric_symmetric (x a u v : E4) :
    fderiv ℝ g x a u v = fderiv ℝ g x a v u := by
  have hd := ((hg.differentiable (by norm_num)) x).hasFDerivAt
  have hl := (hd.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have hr := (hd.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const u x)
  have he : (fun y => g y u v) = (fun y => g y v u) := funext (fun y => hs y u v)
  have hel : fderiv ℝ (fun y => g y u v) x a = fderiv ℝ g x a u v := by
    rw [hl.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,add_zero,zero_add]
  have her : fderiv ℝ (fun y => g y v u) x a = fderiv ℝ g x a v u := by
    rw [hr.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,add_zero,zero_add]
  rw [← hel,← her,he]

include hi in
theorem metric_nondegenerate (x v : E4) (hv : ∀ w, g x v w = 0) : v = 0 := by
  have hz : g x v = 0 := by ext w; exact hv w
  have h := (hi x).inverse_apply_self v
  rw [hz,map_zero] at h
  exact h.symm

include hg hs hi in
/-- Smooth, rather than analytic, metric applicability to the SAME Koszul
formula. The first-kind pairing theorem itself has no analytic hypothesis. -/
theorem koszul_compatible (x a u v : E4) :
    fderiv ℝ g x a u v = g x (Gamma g x a u) v + g x u (Gamma g x a v) := by
  have hnd : ∀ x ∈ (univ : Set E4), ∀ v : E4, (∀ w, g x v w = 0) → v = 0 :=
    fun x _ v hv => metric_nondegenerate g hi x v hv
  rw [Gamma_pairing g hnd x (mem_univ _) a u v,hs x u (Gamma g x a v),
    Gamma_pairing g hnd x (mem_univ _) a v u]
  dsimp only [metricDerivative]
  rw [derivative_metric_symmetric g hg hs x a v u]
  ring

include hg hs in
theorem koszul_torsion_free (x a b : E4) : Gamma g x a b = Gamma g x b a := by
  change (g x).inverse (firstKind g x a b) = (g x).inverse (firstKind g x b a)
  apply congrArg ((g x).inverse)
  ext w
  change (2 : ℝ)⁻¹ * (fderiv ℝ g x a b w + fderiv ℝ g x b a w - fderiv ℝ g x w a b) =
    (2 : ℝ)⁻¹ * (fderiv ℝ g x b a w + fderiv ℝ g x a b w - fderiv ℝ g x w b a)
  rw [derivative_metric_symmetric g hg hs x w a b]
  ring

include hg hs hi in
theorem metric_pair_hasDerivAt (q V W : ℝ → E4) (t : ℝ) (v a b : E4)
    (hq : HasDerivAt q v t) (hV : HasDerivAt V a t) (hW : HasDerivAt W b t) :
    HasDerivAt (fun r => g (q r) (V r) (W r))
      (g (q t) (a + Gamma g (q t) v (V t)) (W t) +
        g (q t) (V t) (b + Gamma g (q t) v (W t))) t := by
  have hd := (((hg.differentiable (by norm_num)) (q t)).hasFDerivAt.comp_hasDerivAt t hq)
  have hp := (hd.clm_apply hV).clm_apply hW
  apply hp.congr_deriv
  rw [ContinuousLinearMap.add_apply,koszul_compatible g hg hs hi]
  simp only [map_add,ContinuousLinearMap.add_apply,Function.comp_apply]
  ring

def variationEnergy (q v J K : ℝ → E4) (t : ℝ) : ℝ :=
  fderiv ℝ g (q t) (J t) (v t) (v t) +
    g (q t) (K t) (v t) + g (q t) (v t) (K t)

include hg hs hi in
/-- The structural Lorentzian Gauss identity. K is the mixed FIRST
variation of velocity; no Jacobi equation or D^3q is required. -/
theorem geodesic_variation_pair_hasDerivAt (q v J K : ℝ → E4) (t : ℝ)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma g (q t) (v t) (v t)) t)
    (hJ : HasDerivAt J (K t) t) :
    HasDerivAt (fun r => g (q r) (v r) (J r))
      (variationEnergy g q v J K t / 2) t := by
  have h := metric_pair_hasDerivAt g hg hs hi q v J t _ _ _ hq hv hJ
  apply h.congr_deriv
  unfold variationEnergy
  rw [koszul_compatible g hg hs hi (q t) (J t) (v t) (v t),
    hs (q t) (Gamma g (q t) (J t) (v t)) (v t),
    koszul_torsion_free g hg hs (q t) (J t) (v t),hs (q t) (K t) (v t)]
  simp only [neg_add_cancel,map_zero,ContinuousLinearMap.zero_apply,zero_add,map_add]
  ring

include hg hs hi in
theorem geodesic_energy_hasDerivAt_zero (q v : ℝ → E4) (t : ℝ)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma g (q t) (v t) (v t)) t) :
    HasDerivAt (fun r => g (q r) (v r) (v r)) 0 t := by
  have h := metric_pair_hasDerivAt g hg hs hi q v v t _ _ _ hq hv hv
  simpa only [neg_add_cancel,map_zero,ContinuousLinearMap.zero_apply,add_zero] using h

private theorem constant_closed_interval (f : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 t) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 := by
  apply constant_of_has_deriv_right_zero
  · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hf t (mem_Icc_of_Ico ht)).hasDerivWithinAt.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)

include hg hs hi in
theorem geodesic_energy_constant (q v : ℝ → E4)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-Gamma g (q t) (v t) (v t)) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, g (q t) (v t) (v t) = g (q 0) (v 0) (v 0) :=
  constant_closed_interval _ (fun t ht => geodesic_energy_hasDerivAt_zero g hg hs hi q v t (hq t ht) (hv t ht))

include hg hs hi in
/-- ONE affine pairing invariant for every first-variation family. The
energy variation is computed from actual parameter derivatives, then shown
constant by differentiating the earned ENERGY IDENTITY, not the geodesic ODE. -/
theorem geodesic_variation_pair_affine (q v : ℝ → ℝ → E4) (J K : ℝ → E4)
    (δ : ℝ) (hδ : 0 < δ)
    (hq : ∀ a ∈ Ioo (-δ) δ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (q a) (v a t) t)
    (hv : ∀ a ∈ Ioo (-δ) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (v a) (-Gamma g (q a t) (v a t) (v a t)) t)
    (hqa : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun a => q a t) (J t) 0)
    (hva : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun a => v a t) (K t) 0)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      g (q 0 t) (v 0 t) (J t) = g (q 0 0) (v 0 0) (J 0) +
        t * (variationEnergy g (q 0) (v 0) J K 0 / 2) := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have henergy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun a => g (q a t) (v a t) (v a t))
        (variationEnergy g (q 0) (v 0) J K t) 0 := by
    have hd := (((hg.differentiable (by norm_num)) (q 0 t)).hasFDerivAt.comp_hasDerivAt 0 (hqa t ht))
    simpa only [variationEnergy,ContinuousLinearMap.add_apply] using
      ((hd.clm_apply (hva t ht)).clm_apply (hva t ht))
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      variationEnergy g (q 0) (v 0) J K t = variationEnergy g (q 0) (v 0) J K 0 := by
    have he : (fun a => g (q a t) (v a t) (v a t)) =ᶠ[𝓝 0]
        (fun a => g (q a 0) (v a 0) (v a 0)) := by
      filter_upwards [Ioo_mem_nhds h0.1 h0.2] with a ha
      exact geodesic_energy_constant g hg hs hi (q a) (v a) (hq a ha) (hv a ha) t ht
    exact (henergy t ht).unique ((henergy 0 ht0).congr_of_eventuallyEq he)
  let c := variationEnergy g (q 0) (v 0) J K 0 / 2
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => g (q 0 r) (v 0 r) (J r) - r*c) 0 t := by
    have h := geodesic_variation_pair_hasDerivAt g hg hs hi (q 0) (v 0) J K t
      (hq 0 h0 t ht) (hv 0 h0 t ht) (hJ t ht)
    rw [hc t ht] at h
    simpa only [c,Pi.sub_apply,id_eq,one_mul,sub_self] using h.sub ((hasDerivAt_id t).mul_const c)
  intro t ht
  have h := constant_closed_interval _ hder t ht
  dsimp [c] at h ⊢
  simp only [zero_mul,sub_zero] at h
  linarith

end KoszulC1

section ActualFourier
variable (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
  (he : |e| ≤ P6639.sourceInterval s hbar GN)

def physicalMetric (x : E4) : Metric := actualLowering s hbar GN (e,x)

theorem physicalMetric_C1 : ContDiff ℝ 1 (physicalMetric s hbar GN e) :=
  ((P6656.actual_lowering_smooth s hbar GN).comp (contDiff_const.prodMk contDiff_id)).of_le
    (by simp)

include he in
theorem physicalMetric_symmetric (x u v : E4) :
    physicalMetric s hbar GN e x u v = physicalMetric s hbar GN e x v u :=
  (P6656.actual_seedGood s hbar GN (e,x) he).symmetric u v

include he in
theorem physicalMetric_invertible (x : E4) : (physicalMetric s hbar GN e x).IsInvertible :=
  actual_sourceInterval_in_locus s hbar GN e he x 0

include he in
theorem actual_koszul_compatible (x a u v : E4) :
    fderiv ℝ (physicalMetric s hbar GN e) x a u v =
      actualLowering s hbar GN (e,x) (actualConnection s hbar GN (e,x) a u) v +
      actualLowering s hbar GN (e,x) u (actualConnection s hbar GN (e,x) a v) :=
  koszul_compatible (physicalMetric s hbar GN e) (physicalMetric_C1 s hbar GN e)
    (physicalMetric_symmetric s hbar GN e he) (physicalMetric_invertible s hbar GN e he) x a u v

include he in
theorem actual_koszul_torsion_free (x a b : E4) :
    actualConnection s hbar GN (e,x) a b = actualConnection s hbar GN (e,x) b a :=
  koszul_torsion_free (physicalMetric s hbar GN e) (physicalMetric_C1 s hbar GN e)
    (physicalMetric_symmetric s hbar GN e he) x a b

end ActualFourier
end SixBirdsQGGR.Continuum.P6675
end


/- Frozen input: p6675_c4_actual_gauss_normal_tube/SameExpRay.fragment.lean -/

/-! P6675 SOURCE ONLY. SAME-G actual ray/trajectory adapter.
Append after LorentzGaussVariation. It applies to ANY one selected actual
G/rho with P6656's earned source-constant physical time ODE. No second
existential chart/cutoff is selected. All uniqueness is the accepted uncut
physical-spray uniqueness, not global homogeneity of the auxiliary cutoff G. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675
open C2AmbientLorentzChartConnection P6651

def scaleVelocity (a : ℝ) : Aug →L[ℝ] Aug :=
  (ContinuousLinearMap.fst ℝ ℝ State).prod
    (((ContinuousLinearMap.fst ℝ E4 E4).comp (ContinuousLinearMap.snd ℝ ℝ State)).prod
      (a • ((ContinuousLinearMap.snd ℝ E4 E4).comp (ContinuousLinearMap.snd ℝ ℝ State))))

@[simp] theorem scaleVelocity_apply (a : ℝ) (y : Aug) :
    scaleVelocity a y = (y.1,(y.2.1,a • y.2.2)) := rfl

/-- The genuine physical spray has exactly quadratic velocity homogeneity.
The compact auxiliary extension is NEVER claimed homogeneous. -/
theorem actualSpray_scaleVelocity (s : P6614.SpinTwoSource) (hbar GN a : ℝ) (y : Aug) :
    actualSpray s hbar GN (scaleVelocity a y) = a • scaleVelocity a (actualSpray s hbar GN y) := by
  simp only [scaleVelocity_apply,actualSpray,map_smul,ContinuousLinearMap.smul_apply,
    RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,smul_zero,smul_neg,smul_smul]
  change (0, a • y.2.2, -((a*a) • (actualConnection s hbar GN (y.1,y.2.1) y.2.2 y.2.2))) =
    (a • (0 : ℝ), a • y.2.2, a • -(a • (actualConnection s hbar GN (y.1,y.2.1) y.2.2 y.2.2)))
  simp only [smul_zero,smul_neg,smul_smul]

def scaleTime (a t : Time) : Time :=
  ⟨a.val*t.val,⟨mul_nonneg a.property.1 t.property.1,by nlinarith [a.property.1,a.property.2,t.property.1,t.property.2]⟩⟩

theorem scaleTime_continuous (a : Time) : Continuous (scaleTime a) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

@[simp] theorem scaleTime_zero (a : Time) : scaleTime a tzero = tzero := by apply Subtype.ext; simp [scaleTime,tzero]
@[simp] theorem scaleTime_one (a : Time) : scaleTime a tone = a := by apply Subtype.ext; simp [scaleTime,tone]

def rescaledPath (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (y : Aug) (a : Time) : C(Time,Aug) :=
  ⟨fun t => scaleVelocity a.val (unitFlow G hG hGc y (scaleTime a t)),
    (scaleVelocity a.val).continuous.comp ((unitFlow G hG hGc y).continuous.comp (scaleTime_continuous a))⟩

def realRescaledPath (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (y : Aug) (a : Time) (t : ℝ) : Aug :=
  scaleVelocity a.val (realUnitFlow G hG hGc y (a.val*t))

/-- Exact ray-position identity for the literal normalExp used by P6656 and
P6674. The primitive input is the already earned genuine source/time ODE
on one ball, not a normalization or orthogonality field. -/
theorem actual_normalExp_ray_position
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (ρ : ℝ)
    (hphysical : ∀ w : E4, ‖w‖ ≤ ρ → ∀ t : Time,
      (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t).1 = p.1.1 ∧
      HasDerivAt (realUnitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)))
        (actualSpray s hbar GN
          (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t)) t.val)
    (v : E4) (hv : ‖v‖ ≤ ρ) (a : Time) :
    P6656.normalExp s hbar GN G hG hGc p (a.val • v) =
      positionProjection (unitFlow G hG hGc
        (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p v)) a) := by
  let y : Aug := (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p v))
  let ya : Aug := (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p (a.val • v)))
  have hav : ‖a.val • v‖ ≤ ρ := by
    calc
      _ = a.val*‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a.property.1]
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) a.property.2
      _ ≤ ρ := hv
  have hscale : scaleVelocity a.val y = ya := by
    simp only [y,ya,scaleVelocity_apply,map_smul]
  have hreal (t : Time) : realRescaledPath G hG hGc y a t.val = rescaledPath G hG hGc y a t := by
    change scaleVelocity a.val (realUnitFlow G hG hGc y (a.val*t.val)) =
      scaleVelocity a.val (unitFlow G hG hGc y (scaleTime a t))
    exact congrArg (scaleVelocity a.val) (realUnitFlow_on G hG hGc y (scaleTime a t))
  have hinit : rescaledPath G hG hGc y a tzero = ya := by
    simp only [rescaledPath,ContinuousMap.coe_mk,scaleTime_zero,unitFlow_initial,hscale]
  have hmem : range (rescaledPath G hG hGc y a) ⊆ actualLocus s hbar GN := by
    rintro z ⟨t,rfl⟩
    have hsource := (hphysical v hv (scaleTime a t)).1
    change (actualLowering s hbar GN
      ((unitFlow G hG hGc y (scaleTime a t)).1,
        (unitFlow G hG hGc y (scaleTime a t)).2.1)).IsInvertible
    rw [hsource]
    exact actual_sourceInterval_in_locus s hbar GN p.1.1 he _ _
  have hmem' : range (unitFlow G hG hGc ya) ⊆ actualLocus s hbar GN := by
    rintro z ⟨t,rfl⟩
    have hsource := (hphysical (a.val • v) hav t).1
    change (actualLowering s hbar GN
      ((unitFlow G hG hGc ya t).1,(unitFlow G hG hGc ya t).2.1)).IsInvertible
    rw [hsource]
    exact actual_sourceInterval_in_locus s hbar GN p.1.1 he _ _
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (realRescaledPath G hG hGc y a)
        (actualSpray s hbar GN (realRescaledPath G hG hGc y a t)) t := by
    let ti : Time := ⟨t,⟨ht.1.le,ht.2.le⟩⟩
    have hd := (scaleVelocity a.val).hasFDerivAt.comp_hasDerivAt t
      (((hphysical v hv (scaleTime a ti)).2).scomp t ((hasDerivAt_id t).const_mul a.val))
    have hreal' : realUnitFlow G hG hGc y (a.val*t) = unitFlow G hG hGc y (scaleTime a ti) :=
      realUnitFlow_on G hG hGc y (scaleTime a ti)
    simpa only [realRescaledPath,Function.comp_apply,id_eq,mul_one,hreal',map_smul,← actualSpray_scaleVelocity] using hd
  have hder' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (realUnitFlow G hG hGc ya)
        (actualSpray s hbar GN (realUnitFlow G hG hGc ya t)) t := by
    let ti : Time := ⟨t,⟨ht.1.le,ht.2.le⟩⟩
    have hd := (hphysical (a.val • v) hav ti).2
    change HasDerivAt (realUnitFlow G hG hGc ya)
      (actualSpray s hbar GN (unitFlow G hG hGc ya ti)) ti.val at hd
    rw [← realUnitFlow_on G hG hGc ya ti] at hd
    exact hd
  have hu := genuine_unit_flow_unique (actualSpray s hbar GN) (actualLocus s hbar GN)
    (actualLocus_open s hbar GN) (actualSpray_smooth s hbar GN) ya
    (rescaledPath G hG hGc y a) (unitFlow G hG hGc ya)
    (realRescaledPath G hG hGc y a) (realUnitFlow G hG hGc ya)
    hreal (realUnitFlow_on G hG hGc ya) hinit (unitFlow_initial G hG hGc ya)
    hmem hmem' hder hder'
  have hend := congrArg (fun u : C(Time,Aug) => positionProjection (u tone)) hu
  simpa only [rescaledPath,ContinuousMap.coe_mk,scaleTime_one,scaleVelocity_apply,
    positionProjection,ContinuousLinearMap.comp_apply,
    y,ya,P6656.normalExp,P6656.rawExp,unitExp] using hend.symm

end SixBirdsQGGR.Continuum.P6675
end


/- Frozen input: p6675_c4_actual_gauss_normal_tube/RadialGauss.fragment.lean -/

/-! P6675 source only; append after LorentzGaussVariation.
The radial Gauss law below needs C2 of the ACTUAL chart, not C3 and not
a field assuming orthogonality. Its sole geometric differential input is
the original radial geodesic ODE; SameExpRay/TraceRadialReturn earn this
for the SAME G, without replacing it by a second exponential map. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675
open C2AmbientLorentzChartConnection P6651

def radialVelocity (H : E4 → E4) (v : E4) (t : ℝ) : E4 := fderiv ℝ H (t • v) v

/-- C2 suffices: only one derivative of DH and symmetry of that second
derivative are used. No derivative of the radial geodesic ODE is taken. -/
theorem radial_gauss_C2 (g : E4 → Metric) (hg : ContDiff ℝ 1 g)
    (hs : ∀ x u v, g x u v = g x v u) (hi : ∀ x, (g x).IsInvertible)
    (H : E4 → E4) (hH : ContDiff ℝ 2 H) (o : E4) (L : E4 →L[ℝ] E4)
    (hH0 : H 0 = o) (hD0 : fderiv ℝ H 0 = L) (r : ℝ)
    (hgeo : ∀ v ∈ Metric.ball (0 : E4) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (radialVelocity H v)
        (-Gamma g (H (t • v)) (radialVelocity H v t) (radialVelocity H v t)) t)
    (v : E4) (hv : v ∈ Metric.ball (0 : E4) r) (w : E4) :
    g (H v) (fderiv ℝ H v v) (fderiv ℝ H v w) = g o (L v) (L w) := by
  have hDH : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have ha : ∀ᶠ a : ℝ in 𝓝 0, v + a • w ∈ Metric.ball (0 : E4) r := by
    exact ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt)
      (Metric.isOpen_ball.mem_nhds (by simpa only [Pi.add_apply,id_eq,zero_smul,add_zero] using hv))
  obtain ⟨δ,hδ,hδa⟩ := Metric.mem_nhds_iff.mp ha
  have hmem (a : ℝ) (ha : a ∈ Ioo (-δ) δ) : v + a • w ∈ Metric.ball (0 : E4) r :=
    hδa (by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using abs_lt.mpr ha)
  let Q : ℝ → ℝ → E4 := fun a t => H (t • (v+a•w))
  let V : ℝ → ℝ → E4 := fun a t => fderiv ℝ H (t • (v+a•w)) (v+a•w)
  let J : ℝ → E4 := fun t => fderiv ℝ H (t • v) (t • w)
  let K : ℝ → E4 := fun t => fderiv ℝ (fderiv ℝ H) (t • v) (t • w) v + fderiv ℝ H (t • v) w
  have hq (a t : ℝ) : HasDerivAt (Q a) (V a t) t := by
    have hd := ((hH.differentiable (by norm_num)) (t • (v+a•w))).hasFDerivAt
    simpa only [Q,V,one_smul] using hd.comp_hasDerivAt t ((hasDerivAt_id t).smul_const (v+a•w))
  have hparam (t : ℝ) : HasDerivAt (fun a : ℝ => t • (v+a•w)) (t • w) 0 := by
    simpa only [zero_add,one_smul] using
      (((hasDerivAt_const (x := (0 : ℝ)) (c := v)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const w)).const_smul t)
  have hqa (t : ℝ) : HasDerivAt (fun a => Q a t) (J t) 0 := by
    have hd := ((hH.differentiable (by norm_num)) (t • v)).hasFDerivAt
    simpa only [Q,J,zero_smul,add_zero] using
      hd.comp_hasDerivAt_of_eq 0 (hparam t) (by simp only [zero_smul,add_zero])
  have hva (t : ℝ) : HasDerivAt (fun a => V a t) (K t) 0 := by
    have hd := (((hDH.differentiable (by norm_num)) (t • v)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hparam t) (by simp only [zero_smul,add_zero]))
    have hb := (hasDerivAt_const (x := (0 : ℝ)) (c := v)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w)
    simpa only [V,K,Pi.add_apply,Function.comp_apply,id_eq,zero_smul,add_zero,zero_add,one_smul] using hd.clm_apply hb
  have hJ (t : ℝ) : HasDerivAt J (K t) t := by
    have hd := (((hDH.differentiable (by norm_num)) (t • v)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const v))
    have hh := hd.clm_apply ((hasDerivAt_id t).smul_const w)
    have hsym := ((hH.contDiffAt (x := t • v)).isSymmSndFDerivAt
      (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq v (t•w)
    simpa only [J,K,Function.comp_apply,id_eq,one_smul,hsym] using hh
  have h := geodesic_variation_pair_affine g hg hs hi Q V J K δ hδ
    (fun a ha t _ => hq a t)
    (fun a ha t ht => hgeo (v+a•w) (hmem a ha) t ht)
    (fun t _ => hqa t) (fun t _ => hva t) (fun t _ => hJ t) 1 (by constructor <;> norm_num)
  have hJ0 : J 0 = 0 := by simp only [J,zero_smul,map_zero]
  have hK0 : K 0 = L w := by simp only [K,zero_smul,map_zero,ContinuousLinearMap.zero_apply,zero_add,hD0]
  have hV0 : V 0 0 = L v := by simp only [V,zero_smul,add_zero,hD0]
  have hQ0 : Q 0 0 = o := by simp only [Q,zero_smul,hH0]
  have he : variationEnergy g (Q 0) (V 0) J K 0 / 2 = g o (L v) (L w) := by
    rw [variationEnergy,hJ0,hK0,hV0,hQ0]
    simp only [map_zero,ContinuousLinearMap.zero_apply,zero_add]
    rw [hs o (L w) (L v)]
    ring
  rw [he,hJ0] at h
  simpa only [Q,V,J,zero_smul,add_zero,one_smul,map_zero,one_mul,zero_add] using h

/-- Literal SAME P6656 normalExp consumer. The source/center/reference-frame
data are unchanged. The one remaining actual-ray ODE input is an ordinary
geodesic identity, not normalization/orthogonality or a desired radius law. -/
theorem actual_normalExp_gauss_of_radial_ODE
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hL : P6656.Lorentz p.2) (r : ℝ)
    (hgeo : ∀ v ∈ Metric.ball (0 : E4) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (radialVelocity (P6656.normalExp s hbar GN G hG hGc p) v)
        (-actualConnection s hbar GN (p.1.1,P6656.normalExp s hbar GN G hG hGc p (t•v))
          (radialVelocity (P6656.normalExp s hbar GN G hG hGc p) v t)
          (radialVelocity (P6656.normalExp s hbar GN G hG hGc p) v t)) t)
    (hcenter : P6656.normalExp s hbar GN G hG hGc p 0 = p.1.2)
    (hzero : HasFDerivAt (P6656.normalExp s hbar GN G hG hGc p)
      (P6656.physicalFrame s hbar GN p) 0)
    (v : E4) (hv : v ∈ Metric.ball (0 : E4) r) (w : E4) :
    actualLowering s hbar GN (p.1.1,P6656.normalExp s hbar GN G hG hGc p v)
      (fderiv ℝ (P6656.normalExp s hbar GN G hG hGc p) v v)
      (fderiv ℝ (P6656.normalExp s hbar GN G hG hGc p) v w) = P6656.eta v w := by
  have h := radial_gauss_C2 (physicalMetric s hbar GN p.1.1)
    (physicalMetric_C1 s hbar GN p.1.1) (physicalMetric_symmetric s hbar GN p.1.1 he)
    (physicalMetric_invertible s hbar GN p.1.1 he)
    (P6656.normalExp s hbar GN G hG hGc p) (P6656.normalExp_C2 s hbar GN G hG hGc p)
    p.1.2 (P6656.physicalFrame s hbar GN p) hcenter hzero.fderiv r hgeo v hv w
  exact h.trans (P6656.physicalFrame_pairing s hbar GN p he hL v w)

end SixBirdsQGGR.Continuum.P6675
end


/- Frozen input: p6675_c4_actual_gauss_normal_tube/TraceRadialReturn.fragment.lean -/

/-! P6675 SOURCE ONLY. Append after SameExpRay and RadialGauss.
This returns the SAME selected G's genuine time trajectories to the radial
ODE of the SAME literal normalExp, including endpoints by within-interval
derivative uniqueness. C2 of normalExp suffices; no third derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675
open C2AmbientLorentzChartConnection P6651

theorem radial_ODE_from_trace (g : E4 → Metric) (H : E4 → E4) (hH : ContDiff ℝ 2 H)
    (v : E4) (Q V : ℝ → E4)
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1, H (t•v) = Q t)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (V t) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (-Gamma g (Q t) (V t) (V t)) t) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (radialVelocity H v)
        (-Gamma g (H (t•v)) (radialVelocity H v t) (radialVelocity H v t)) t := by
  have hF (t : ℝ) : HasDerivAt (fun u : ℝ => H (u•v)) (radialVelocity H v t) t := by
    simpa only [radialVelocity,one_smul] using
      (((hH.differentiable (by norm_num)) (t•v)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const v))
  have hRV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : radialVelocity H v t = V t := by
    have hd := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ)<1)).uniqueDiffWithinAt ht
    have hF' := (hQ t ht).hasDerivWithinAt.congr_of_mem htrace ht
    exact ((hF t).hasDerivWithinAt.derivWithin hd).symm.trans (hF'.derivWithin hd)
  have hRC : ContDiff ℝ 1 (radialVelocity H v) :=
    (((hH.fderiv_right (m := 1) (by norm_num)).comp
      (contDiff_id.smul contDiff_const)).clm_apply contDiff_const)
  intro t ht
  have hd := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ)<1)).uniqueDiffWithinAt ht
  have hR' := (hV t ht).hasDerivWithinAt.congr_of_mem hRV ht
  have hder := (((hRC.differentiable (by norm_num)) t).hasDerivAt.hasDerivWithinAt.derivWithin hd).symm.trans
    (hR'.derivWithin hd)
  rw [← htrace t ht,← hRV t ht] at hder
  exact ((hRC.differentiable (by norm_num)) t).hasDerivAt.congr_deriv hder

/-- Every selected P6656/P6674 chart returns to its own radial geodesic
equation. The premise is only its earned genuine source/time ODE. -/
theorem actual_normalExp_radial_ODE
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (ρ : ℝ)
    (hphysical : ∀ w : E4, ‖w‖ ≤ ρ → ∀ t : Time,
      (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t).1 = p.1.1 ∧
      HasDerivAt (realUnitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)))
        (actualSpray s hbar GN
          (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t)) t.val) :
    ∀ v ∈ Metric.ball (0 : E4) ρ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (radialVelocity (P6656.normalExp s hbar GN G hG hGc p) v)
        (-actualConnection s hbar GN (p.1.1,P6656.normalExp s hbar GN G hG hGc p (t•v))
          (radialVelocity (P6656.normalExp s hbar GN G hG hGc p) v t)
          (radialVelocity (P6656.normalExp s hbar GN G hG hGc p) v t)) t := by
  intro v hv
  have hv' : ‖v‖ ≤ ρ := (by simpa only [Metric.mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le
  let y : Aug := (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p v))
  let Q : ℝ → E4 := fun t => positionProjection (realUnitFlow G hG hGc y t)
  let V : ℝ → E4 := fun t => velocityProjection (realUnitFlow G hG hGc y t)
  have htrace (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      P6656.normalExp s hbar GN G hG hGc p (t•v) = Q t := by
    let ti : Time := ⟨t,ht⟩
    have h := actual_normalExp_ray_position s hbar GN G hG hGc p he ρ hphysical v hv' ti
    change P6656.normalExp s hbar GN G hG hGc p (ti.val • v) =
      positionProjection (realUnitFlow G hG hGc y ti.val)
    rw [realUnitFlow_on G hG hGc y ti]
    exact h
  have hQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt Q (V t) t := by
    let ti : Time := ⟨t,ht⟩
    have hd := positionProjection.hasFDerivAt.comp_hasDerivAt t (hphysical v hv' ti).2
    change HasDerivAt Q (positionProjection (actualSpray s hbar GN (unitFlow G hG hGc y ti))) t at hd
    apply hd.congr_deriv
    change velocityProjection (unitFlow G hG hGc y ti) = velocityProjection (realUnitFlow G hG hGc y t)
    rw [realUnitFlow_on G hG hGc y ti]
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt V (-Gamma (physicalMetric s hbar GN p.1.1) (Q t) (V t) (V t)) t := by
    let ti : Time := ⟨t,ht⟩
    have hd := velocityProjection.hasFDerivAt.comp_hasDerivAt t (hphysical v hv' ti).2
    change HasDerivAt V (velocityProjection (actualSpray s hbar GN (unitFlow G hG hGc y ti))) t at hd
    apply hd.congr_deriv
    dsimp only [Q,V]
    rw [realUnitFlow_on G hG hGc y ti]
    change -actualConnection s hbar GN
      ((unitFlow G hG hGc y ti).1,(unitFlow G hG hGc y ti).2.1)
      (unitFlow G hG hGc y ti).2.2 (unitFlow G hG hGc y ti).2.2 =
      -actualConnection s hbar GN (p.1.1,(unitFlow G hG hGc y ti).2.1)
      (unitFlow G hG hGc y ti).2.2 (unitFlow G hG hGc y ti).2.2
    rw [(hphysical v hv' ti).1]
  exact radial_ODE_from_trace (physicalMetric s hbar GN p.1.1)
    (P6656.normalExp s hbar GN G hG hGc p) (P6656.normalExp_C2 s hbar GN G hG hGc p)
    v Q V htrace hQ hV

/-- Actual Lorentzian Gauss lemma for ANY one admitted original normal
chart, using its SAME selected G/rho. No normalization/orthogonality output
is assumed; the physical-frame initial pairing was already earned in P6656. -/
theorem actual_normalExp_gauss
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hL : P6656.Lorentz p.2) (ρ : ℝ)
    (hphysical : ∀ w : E4, ‖w‖ ≤ ρ → ∀ t : Time,
      (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t).1 = p.1.1 ∧
      HasDerivAt (realUnitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)))
        (actualSpray s hbar GN
          (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t)) t.val)
    (hcenter : P6656.normalExp s hbar GN G hG hGc p 0 = p.1.2)
    (hzero : HasFDerivAt (P6656.normalExp s hbar GN G hG hGc p)
      (P6656.physicalFrame s hbar GN p) 0)
    (v : E4) (hv : v ∈ Metric.ball (0 : E4) ρ) (w : E4) :
    actualLowering s hbar GN (p.1.1,P6656.normalExp s hbar GN G hG hGc p v)
      (fderiv ℝ (P6656.normalExp s hbar GN G hG hGc p) v v)
      (fderiv ℝ (P6656.normalExp s hbar GN G hG hGc p) v w) = P6656.eta v w :=
  actual_normalExp_gauss_of_radial_ODE s hbar GN G hG hGc p he hL ρ
    (actual_normalExp_radial_ODE s hbar GN G hG hGc p he ρ hphysical) hcenter hzero v hv w

end SixBirdsQGGR.Continuum.P6675
end


/- Frozen input: p6675_c4_actual_gauss_normal_tube/SpatialRadius.fragment.lean -/

/-! P6675 SOURCE ONLY. Append after TraceRadialReturn.
Actual spatial pullback, Euclidean reference radial vector, and the positive
spatial length inequality. Ambient Lorentzian separation is not a distance.
The path-domain/minimization return is stated precisely in DERIVATION. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675
open C2AmbientLorentzChartConnection P6651
abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem spatialInsertion_bound (z : Space) : ‖P6656.euclideanSpatialInsertion z‖ ≤ ‖z‖ := by
  change ‖P6656.spatialInsertion (fun i => z i)‖ ≤ ‖z‖
  exact P6656.spatialInsertion_euclidean_bound z

theorem eta_spatialInsertion (z w : Space) :
    P6656.eta (P6656.euclideanSpatialInsertion z) (P6656.euclideanSpatialInsertion w) = inner ℝ z w := by
  simp [P6656.eta,P6656.sign,P6656.euclideanSpatialInsertion,P6656.spatialInsertion,
    PiLp.inner_apply,Fin.sum_univ_succ]
  <;> ring

def spatialPullback (g : E4 → Metric) (H : E4 → E4) (z : Space) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  let T := (fderiv ℝ H (P6656.euclideanSpatialInsertion z)).comp P6656.euclideanSpatialInsertion
  (((g (H (P6656.euclideanSpatialInsertion z))).comp T).flip.comp T).flip

@[simp] theorem spatialPullback_apply (g : E4 → Metric) (H : E4 → E4) (z u v : Space) :
    spatialPullback g H z u v = g (H (P6656.euclideanSpatialInsertion z))
      (fderiv ℝ H (P6656.euclideanSpatialInsertion z) (P6656.euclideanSpatialInsertion u))
      (fderiv ℝ H (P6656.euclideanSpatialInsertion z) (P6656.euclideanSpatialInsertion v)) := rfl

/-- Algebraic consequence of the EARNED Gauss pairing. It identifies the
unit radial vector with the metric-dual radius covector, not a target field. -/
theorem radial_unit_pairing (b : Space →L[ℝ] Space →L[ℝ] ℝ) (z : Space) (hz : z ≠ 0)
    (hGauss : ∀ w, b z w = inner ℝ z w) :
    b (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = 1 ∧
      ∀ w, b (‖z‖⁻¹ • z) w = ‖z‖⁻¹ * inner ℝ z w := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨?_,?_⟩
  · simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hGauss,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [hn]
  · intro w
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hGauss]

/-- Positivity is used on the SPATIAL pullback, never the indefinite ambient
metric. This is the scalar inequality underlying the intrinsic length return. -/
theorem positive_bilinear_cauchy (b : Space →L[ℝ] Space →L[ℝ] ℝ)
    (hs : ∀ u v, b u v = b v u) (hp : ∀ u, 0 ≤ b u u)
    (x y : Space) (hxx : 0 < b x x) : (b x y)^2 ≤ b x x * b y y := by
  let a := b x y / b x x
  have h := hp (y-a•x)
  have he : b (y-a•x) (y-a•x) = b y y - (b x y)^2 / b x x := by
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [hs y x]
    dsimp [a]
    field_simp [hxx.ne']
    <;> ring
  rw [he] at h
  have hh := (div_le_iff₀ hxx).mp (sub_nonneg.mp h)
  nlinarith

theorem spatial_radius_speed_bound (b : Space →L[ℝ] Space →L[ℝ] ℝ)
    (hs : ∀ u v, b u v = b v u) (hp : ∀ u, 0 ≤ b u u)
    (z : Space) (hz : z ≠ 0) (hGauss : ∀ w, b z w = inner ℝ z w) (w : Space) :
    |‖z‖⁻¹ * inner ℝ z w| ≤ Real.sqrt (b w w) := by
  have hn := norm_pos_iff.mpr hz
  have hzz : b z z = ‖z‖^2 := (hGauss z).trans (real_inner_self_eq_norm_sq z)
  have hcs := positive_bilinear_cauchy b hs hp z w (by rw [hzz]; positivity)
  rw [hGauss w,hzz] at hcs
  have hsqrt := Real.sq_sqrt (hp w)
  have habs : |inner ℝ z w| ≤ ‖z‖ * Real.sqrt (b w w) := by
    have hl := abs_nonneg (inner ℝ z w)
    have hr := mul_nonneg hn.le (Real.sqrt_nonneg (b w w))
    nlinarith [sq_abs (inner ℝ z w)]
  rw [abs_mul,abs_inv,abs_of_pos hn]
  simpa only [div_eq_mul_inv,mul_comm] using
    (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using habs)

section ActualSpatial
variable (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hL : P6656.Lorentz p.2) (ρ : ℝ)
    (hphysical : ∀ w : E4, ‖w‖ ≤ ρ → ∀ t : Time,
      (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t).1 = p.1.1 ∧
      HasDerivAt (realUnitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)))
        (actualSpray s hbar GN
          (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t)) t.val)
    (hcenter : P6656.normalExp s hbar GN G hG hGc p 0 = p.1.2)
    (hzero : HasFDerivAt (P6656.normalExp s hbar GN G hG hGc p)
      (P6656.physicalFrame s hbar GN p) 0)

include he hL hphysical hcenter hzero in
/-- The SAME actual spatial pullback has the exact Euclidean radial covector.
No reference metric replaces the spatial metric away from the center. -/
theorem actual_spatial_gauss (z : Space) (hz : ‖z‖ < ρ) (w : Space) :
    spatialPullback (physicalMetric s hbar GN p.1.1)
      (P6656.normalExp s hbar GN G hG hGc p) z z w = inner ℝ z w := by
  have hv : P6656.euclideanSpatialInsertion z ∈ Metric.ball (0 : E4) ρ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (spatialInsertion_bound z).trans_lt hz
  have h := actual_normalExp_gauss s hbar GN G hG hGc p he hL ρ hphysical hcenter hzero
    (P6656.euclideanSpatialInsertion z) hv (P6656.euclideanSpatialInsertion w)
  exact h.trans (eta_spatialInsertion z w)

include he hL hphysical hcenter hzero in
theorem actual_spatial_radial_unit (z : Space) (hz : ‖z‖ < ρ) (hz0 : z ≠ 0) :
    let b := spatialPullback (physicalMetric s hbar GN p.1.1)
      (P6656.normalExp s hbar GN G hG hGc p) z
    b (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = 1 ∧
      ∀ w, b (‖z‖⁻¹ • z) w = ‖z‖⁻¹ * inner ℝ z w :=
  radial_unit_pairing _ z hz0
    (actual_spatial_gauss s hbar GN G hG hGc p he hL ρ hphysical hcenter hzero z hz)

include he hL hcenter hzero in
/-- The center value needed by radial-path attainment, where the radial
Gauss pairing alone degenerates to 0=0. This uses the earned D0 frame. -/
theorem actual_spatial_at_zero (u w : Space) :
    spatialPullback (physicalMetric s hbar GN p.1.1)
      (P6656.normalExp s hbar GN G hG hGc p) 0 u w = inner ℝ u w := by
  simp only [spatialPullback_apply,map_zero,hzero.fderiv]
  change actualLowering s hbar GN
    (p.1.1,P6656.normalExp s hbar GN G hG hGc p 0)
    (P6656.physicalFrame s hbar GN p (P6656.euclideanSpatialInsertion u))
    (P6656.physicalFrame s hbar GN p (P6656.euclideanSpatialInsertion w)) = _
  rw [hcenter,P6656.physicalFrame_pairing s hbar GN p he hL]
  exact eta_spatialInsertion u w

end ActualSpatial

end SixBirdsQGGR.Continuum.P6675
end


/- Frozen input: p6675_c4_actual_gauss_normal_tube/IntrinsicPath.fragment.lean -/

/-! P6675 SOURCE ONLY. Append after SpatialRadius.
Additional import: IntervalIntegral.FundThmCalculus, InnerProductSpace.Calculus.
The paths live in the POSITIVE SPATIAL pullback. The radius is not ambient
Lorentzian separation. The smooth regularization avoids a false derivative
of norm at the center or at any later zero of the path. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675

def regularizedRadius (ε : ℝ) (z : Space) : ℝ := Real.sqrt (‖z‖^2+ε^2)

theorem regularized_radius_derivative (c : ℝ → Space) (v : Space) (t ε : ℝ)
    (hε : 0 < ε) (hc : HasDerivAt c v t) :
    HasDerivAt (fun u => regularizedRadius ε (c u))
      (inner ℝ (c t) v / regularizedRadius ε (c t)) t := by
  have hp : 0 < ‖c t‖^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have h := (hc.norm_sq.add_const (ε^2)).sqrt hp.ne'
  have hn : regularizedRadius ε (c t) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  apply h.congr_deriv
  change (2*inner ℝ (c t) v)/(2*regularizedRadius ε (c t)) = _
  field_simp

theorem regularized_radial_speed_bound
    (b : Space →L[ℝ] Space →L[ℝ] ℝ)
    (hs : ∀ u v, b u v=b v u) (hp : ∀ u,0≤ b u u)
    (z w : Space) (hGauss : ∀ u,b z u=inner ℝ z u) (ε : ℝ) (hε : 0 < ε) :
    inner ℝ z w / regularizedRadius ε z ≤ Real.sqrt (b w w) := by
  have hr : 0 < regularizedRadius ε z :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  have hnorm : ‖z‖ ≤ regularizedRadius ε z := by
    change ‖z‖ ≤ Real.sqrt (‖z‖^2+ε^2)
    have hsq := Real.sq_sqrt (show 0 ≤ ‖z‖^2+ε^2 by positivity)
    nlinarith [norm_nonneg z,Real.sqrt_nonneg (‖z‖^2+ε^2),sq_nonneg ε]
  apply (div_le_iff₀ hr).mpr
  by_cases hz : z=0
  · subst z
    simp only [inner_zero_left]
    positivity
  · have hn := norm_pos_iff.mpr hz
    have hb := spatial_radius_speed_bound b hs hp z hz hGauss w
    have hc : inner ℝ z w ≤ ‖z‖*Real.sqrt (b w w) := by
      have hinner : inner ℝ z w ≤ |inner ℝ z w| := le_abs_self _
      have hab : |inner ℝ z w| ≤ ‖z‖*Real.sqrt (b w w) := by
        rw [abs_mul,abs_inv,abs_of_pos hn] at hb
        have hh := mul_le_mul_of_nonneg_left hb hn.le
        simpa only [← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul] using hh
      exact hinner.trans hab
    exact hc.trans (by nlinarith [Real.sqrt_nonneg (b w w)])

/-- Every C1 path in the SAME positive spatial chart has length at least
the endpoint radius. Hypotheses assert only path regularity and the already
earned positive spatial Gauss pairing; no minimization/distance is a field.
Finite piecewise-C1 paths follow by applying the estimate on their pieces
(or the endpoint-difference variant described in DERIVATION). -/
theorem chart_path_radius_le_length
    (b : Space → Space →L[ℝ] Space →L[ℝ] ℝ)
    (c v : ℝ → Space) (hc : ∀ t, HasDerivAt c (v t) t)
    (hv : Continuous v) (hc0 : c 0=0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u w,b (c t) u w=b (c t) w u)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u,0≤ b (c t) u u)
    (hGauss : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w,b (c t) (c t) w=inner ℝ (c t) w)
    (hspeed : Continuous (fun t => Real.sqrt (b (c t) (v t) (v t)))) :
    ‖c 1‖ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (b (c t) (v t) (v t)) := by
  have hcc : Continuous c := continuous_iff_continuousAt.mpr (fun t => (hc t).continuousAt)
  apply le_of_forall_pos_le_add
  intro ε hε
  let d : ℝ → ℝ := fun t => inner ℝ (c t) (v t) / regularizedRadius ε (c t)
  have hd : Continuous d := by
    apply (hcc.inner hv).div
      (Real.continuous_sqrt.comp ((hcc.norm.pow 2).add continuous_const))
    intro t
    exact (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne'
  have hder (t : ℝ) : HasDerivAt (fun u => regularizedRadius ε (c u)) (d t) t :=
    regularized_radius_derivative c (v t) t ε hε (hc t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hder t) (hd.intervalIntegrable 0 1)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ)≤1)
    (hd.intervalIntegrable (μ := volume) 0 1) (hspeed.intervalIntegrable (μ := volume) 0 1)
    (fun t ht => regularized_radial_speed_bound (b (c t)) (hs t ht) (hp t ht)
      (c t) (v t) (hGauss t ht) ε hε)
  rw [hFTC] at hmono
  have hzero : regularizedRadius ε (c 0)=ε := by
    rw [hc0,regularizedRadius,norm_zero,zero_pow (by norm_num),zero_add,
      Real.sqrt_sq_eq_abs,abs_of_pos hε]
  have hnorm : ‖c 1‖ ≤ regularizedRadius ε (c 1) := by
    change ‖c 1‖ ≤ Real.sqrt (‖c 1‖^2+ε^2)
    have hh := Real.sq_sqrt (show 0 ≤ ‖c 1‖^2+ε^2 by positivity)
    have hh' := Real.sqrt_nonneg (‖c 1‖^2+ε^2)
    nlinarith [norm_nonneg (c 1),sq_nonneg ε]
  rw [hzero] at hmono
  linarith

/-- The radial path attains the lower bound, in the same spatial metric.
Together with chart_path_radius_le_length this proves intrinsic radius for
the declared C1 path class, without importing a global distance assertion. -/
theorem radial_path_length
    (b : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (z : Space)
    (hGauss : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w,
      b (t•z) (t•z) w = inner ℝ (t•z) w)
    (hzero : b 0 z z=inner ℝ z z) :
    (∫ t in (0 : ℝ)..1, Real.sqrt (b (t•z) z z)) = ‖z‖ := by
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b (t•z) z z=‖z‖^2 := by
    by_cases ht0 : t=0
    · subst t
      simpa only [zero_smul,real_inner_self_eq_norm_sq] using hzero
    · have h := hGauss t ht z
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,real_inner_smul_left] at h
      exact (mul_left_cancel₀ ht0 h).trans (real_inner_self_eq_norm_sq z)
  calc
    (∫ t in (0 : ℝ)..1, Real.sqrt (b (t•z) z z)) =
        ∫ _t in (0 : ℝ)..1, ‖z‖ := by
      apply intervalIntegral.integral_congr
      intro t ht
      change Real.sqrt (b (t•z) z z) = ‖z‖
      rw [hq t (by simpa using ht),Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z)]
    _ = ‖z‖ := by simp

open C2AmbientLorentzChartConnection P6651 in
/-- Literal actual metric path return, on exactly the SAME selected chart
and its existing spatial positivity ball. No norm or distance on spacetime
is introduced. The domain condition quantifies over the entire path. -/
theorem actual_spatial_path_radius_le_length
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hL : P6656.Lorentz p.2) (ρ : ℝ)
    (hphysical : ∀ w : E4, ‖w‖ ≤ ρ → ∀ t : Time,
      (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t).1 = p.1.1 ∧
      HasDerivAt (realUnitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)))
        (actualSpray s hbar GN
          (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p w)) t)) t.val)
    (hcenter : P6656.normalExp s hbar GN G hG hGc p 0 = p.1.2)
    (hzero : HasFDerivAt (P6656.normalExp s hbar GN G hG hGc p)
      (P6656.physicalFrame s hbar GN p) 0)
    (hpositive : ∀ x : E4, ‖x‖ ≤ ρ → ∀ w : Fin 3 → ℝ, w ≠ 0 →
      0 < actualLowering s hbar GN (p.1.1,P6656.normalExp s hbar GN G hG hGc p x)
        (P6656.spatialTangent s hbar GN G hG hGc p x w)
        (P6656.spatialTangent s hbar GN G hG hGc p x w))
    (c v : ℝ → Space) (hc : ∀ t, HasDerivAt c (v t) t)
    (hv : Continuous v) (hc0 : c 0=0)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < ρ) :
    ‖c 1‖ ≤ ∫ t in (0 : ℝ)..1,
      Real.sqrt (spatialPullback (physicalMetric s hbar GN p.1.1)
        (P6656.normalExp s hbar GN G hG hGc p) (c t) (v t) (v t)) := by
  let H := P6656.normalExp s hbar GN G hG hGc p
  let g := physicalMetric s hbar GN p.1.1
  let b := spatialPullback g H
  have hcc : Continuous c := continuous_iff_continuousAt.mpr (fun t => (hc t).continuousAt)
  have hI : Continuous (fun t => P6656.euclideanSpatialInsertion (c t)) :=
    P6656.euclideanSpatialInsertion.continuous.comp hcc
  have hT : Continuous (fun t => fderiv ℝ H (P6656.euclideanSpatialInsertion (c t))
      (P6656.euclideanSpatialInsertion (v t))) :=
    ((((P6656.normalExp_C2 s hbar GN G hG hGc p).fderiv_right (m := 1)
      (by norm_num)).continuous.comp hI).clm_apply
        (P6656.euclideanSpatialInsertion.continuous.comp hv))
  have hspeed : Continuous (fun t => Real.sqrt (b (c t) (v t) (v t))) :=
    (((physicalMetric_C1 s hbar GN p.1.1).continuous.comp
      ((P6656.normalExp_C2 s hbar GN G hG hGc p).continuous.comp hI)).clm_apply hT |>.clm_apply hT).sqrt
  have hpair (z u w : Space) : b z u w =
      actualLowering s hbar GN (p.1.1,H (P6656.euclideanSpatialInsertion z))
        (P6656.spatialTangent s hbar GN G hG hGc p (P6656.euclideanSpatialInsertion z) (fun i => u i))
        (P6656.spatialTangent s hbar GN G hG hGc p (P6656.euclideanSpatialInsertion z) (fun i => w i)) := by
    dsimp only [b,spatialPullback,physicalMetric,H]
    rw [(P6656.normalExp_hasFDerivAt s hbar GN G hG hGc p _).fderiv]
    rfl
  apply chart_path_radius_le_length b c v hc hv hc0
  · intro t ht u w
    exact physicalMetric_symmetric s hbar GN p.1.1 he _ _ _
  · intro t ht u
    rw [hpair]
    by_cases hu : u=0
    · subst u
      have hz : (fun i : Fin 3 => (0 : Space) i) = (0 : Fin 3 → ℝ) := by
        ext i
        simp
      simpa only [hz,map_zero,ContinuousLinearMap.zero_apply] using
        (show (0 : ℝ) ≤ 0 from le_rfl)
    · apply (hpositive _ ((spatialInsertion_bound _).trans (hpath t ht).le) _ ?_).le
      intro hz
      apply hu
      ext i
      exact congrFun hz i
  · intro t ht w
    exact actual_spatial_gauss s hbar GN G hG hGc p he hL ρ hphysical hcenter hzero
      (c t) (hpath t ht) w
  · exact hspeed

end SixBirdsQGGR.Continuum.P6675
end


/- Frozen input: p6675_c4_actual_gauss_normal_tube/BlockLapse.fragment.lean -/

/-! P6675 SOURCE ONLY, independent lapse/volume algebra for the SAME chart.
Required import Mathlib.LinearAlgebra.Matrix.SchurComplement.
The primitive inputs are a symmetric Lorentz matrix with positive spatial
block, represented by det(spatial)>0, det(full)<0 and its actual inverse.
The unit normal, lapse and density factor are OUTPUTS, never record fields.
No statement says P6656 normal coordinates are Gaussian proper-normal ones. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Matrix
open scoped Topology BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675.Lapse

abbrev S := Fin 3
abbrev T := Fin 1
abbrev I := T ⊕ S
abbrev M3 := Matrix S S ℝ
abbrev M4 := Matrix I I ℝ

def timeBlock (a : ℝ) : Matrix T T ℝ := fun _ _ => a
def rowBlock (b : S → ℝ) : Matrix T S ℝ := fun _ i => b i
def colBlock (b : S → ℝ) : Matrix S T ℝ := fun i _ => b i
def full (a : ℝ) (b : S → ℝ) (γ : M3) : M4 :=
  Matrix.fromBlocks (timeBlock a) (rowBlock b) (colBlock b) γ
def shift (b : S → ℝ) (γ : M3) [Invertible γ] : S → ℝ := ⅟γ *ᵥ b
def schur (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] : ℝ :=
  a - b ⬝ᵥ shift b γ
def numerator (b : S → ℝ) (γ : M3) [Invertible γ] : I → ℝ :=
  Sum.elim (fun _ => 1) (fun i => -shift b γ i)
def lapse (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] : ℝ :=
  Real.sqrt (-schur a b γ)
def normal (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] : I → ℝ :=
  (lapse a b γ)⁻¹ • numerator b γ

theorem spatial_shift (b : S → ℝ) (γ : M3) [Invertible γ] : γ *ᵥ shift b γ = b := by
  rw [shift,Matrix.mulVec_mulVec,mul_invOf_self,Matrix.one_mulVec]

theorem schur_entry (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] :
    (timeBlock a-rowBlock b*⅟γ*colBlock b) 0 0 = schur a b γ := by
  simp only [timeBlock,rowBlock,colBlock,Matrix.sub_apply,Matrix.mul_apply,schur,shift,
    Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Exact Schur determinant, including the full shift contribution. -/
theorem full_determinant (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] :
    (full a b γ).det = γ.det * schur a b γ := by
  rw [full,Matrix.det_fromBlocks₂₂,Matrix.det_fin_one,schur_entry]

theorem schur_negative (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ]
    (hγ : 0 < γ.det) (hfull : (full a b γ).det < 0) : schur a b γ < 0 := by
  rw [full_determinant] at hfull
  by_contra hh
  have hs : 0 ≤ schur a b γ := le_of_not_gt hh
  have hn := mul_nonneg hγ.le hs
  linarith

theorem numerator_mul (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] :
    (full a b γ) *ᵥ numerator b γ =
      Sum.elim (fun _ => schur a b γ) (fun _ => 0) := by
  rw [full,Matrix.fromBlocks_mulVec]
  apply congrArg₂ Sum.elim
  · ext i
    simp [timeBlock,rowBlock,numerator,Matrix.mulVec,dotProduct,schur,sub_eq_add_neg]
  · have h := spatial_shift b γ
    ext i
    simp only [colBlock,numerator,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      Pi.add_apply,Matrix.mulVec_neg,Matrix.mulVec,dotProduct,Fin.sum_univ_one,
      mul_one,mul_neg,Finset.sum_neg_distrib]
    have hi := congrFun h i
    dsimp only [Matrix.mulVec,dotProduct] at hi
    linarith

theorem numerator_pair (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] (w : I → ℝ) :
    Matrix.toBilin' (full a b γ) w (numerator b γ) = schur a b γ * w (Sum.inl 0) := by
  rw [Matrix.toBilin'_apply',numerator_mul]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_zero,
    Finset.sum_const_zero,add_zero,Fin.sum_univ_one]
  ring

/-- The actual proper-unit normal and lapse relation, derived from signs.
The time-coordinate vector may have nonzero shift and need not be normal. -/
theorem normal_lapse_pairing (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ]
    (hγ : 0 < γ.det) (hfull : (full a b γ).det < 0) :
    0 < lapse a b γ ∧
      Matrix.toBilin' (full a b γ) (normal a b γ) (normal a b γ) = -1 ∧
      (∀ w : S → ℝ, Matrix.toBilin' (full a b γ) (Sum.elim (fun _ => 0) w) (normal a b γ) = 0) ∧
      normal a b γ (Sum.inl 0) = (lapse a b γ)⁻¹ := by
  have hσ := schur_negative a b γ hγ hfull
  have hN : 0 < lapse a b γ := Real.sqrt_pos.mpr (neg_pos.mpr hσ)
  have hN2 : (lapse a b γ)^2 = -schur a b γ := Real.sq_sqrt (neg_nonneg.mpr hσ.le)
  refine ⟨hN,?_,?_,?_⟩
  · simp only [normal,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [numerator_pair]
    simp only [numerator,Sum.elim_inl]
    field_simp [hN.ne']
    nlinarith
  · intro w
    rw [normal,map_smul,smul_eq_mul,numerator_pair]
    simp only [Sum.elim_inl,mul_zero,mul_zero]
  · simp only [normal,Pi.smul_apply,smul_eq_mul,numerator,Sum.elim_inl,mul_one]

/-- The exact factor needed by P6609's general-time thin-tube readout:
rho4=N*rho3, hence rho4/N=rho3. It is not the unproved assertion N=1. -/
theorem volume_density_lapse (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ]
    (hγ : 0 < γ.det) (hfull : (full a b γ).det < 0) :
    Real.sqrt |(full a b γ).det| = lapse a b γ * Real.sqrt γ.det ∧
      Real.sqrt |(full a b γ).det| / lapse a b γ = Real.sqrt γ.det := by
  have hσ := schur_negative a b γ hγ hfull
  have hN : 0 < lapse a b γ := Real.sqrt_pos.mpr (neg_pos.mpr hσ)
  have he : |(full a b γ).det| = (-schur a b γ)*γ.det := by
    rw [abs_of_neg hfull,full_determinant]
    ring
  have hfactor : Real.sqrt |(full a b γ).det| = lapse a b γ * Real.sqrt γ.det := by
    rw [he,Real.sqrt_mul (neg_nonneg.mpr hσ.le)]
    rfl
  refine ⟨hfactor,?_⟩
  rw [hfactor,mul_div_cancel_left₀ _ hN.ne']

def timeDual (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ] : I → ℝ :=
  -(lapse a b γ)⁻¹ • normal a b γ

/-- The inverse-metric time covector is CONSTRUCTED, with the correct
negative sign. Invertibility of the full matrix makes this dual unique.
Thus the positive Schur lapse is exactly the physical lapse of d tau. -/
theorem time_dual_pairing (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ]
    (hγ : 0 < γ.det) (hfull : (full a b γ).det < 0) :
    (∀ w : I → ℝ, (full a b γ).toBilin' w (timeDual a b γ) = w (Sum.inl 0)) ∧
      (full a b γ).toBilin' (timeDual a b γ) (timeDual a b γ) =
        -((lapse a b γ)⁻¹)^2 := by
  have hσ := schur_negative a b γ hγ hfull
  have hN := (normal_lapse_pairing a b γ hγ hfull).1
  have hN2 : (lapse a b γ)^2 = -schur a b γ := Real.sq_sqrt (neg_nonneg.mpr hσ.le)
  refine ⟨?_,?_⟩
  · intro w
    rw [timeDual,map_smul,smul_eq_mul,normal,map_smul,smul_eq_mul,numerator_pair]
    have hσ2 : schur a b γ = -(lapse a b γ)^2 := by linarith
    rw [hσ2]
    field_simp [hN.ne']
    <;> ring
  · simp only [timeDual,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [(normal_lapse_pairing a b γ hγ hfull).2.1]
    ring

theorem proper_lapse_formula (a : ℝ) (b : S → ℝ) (γ : M3) [Invertible γ]
    (hγ : 0 < γ.det) (hfull : (full a b γ).det < 0) :
    1 / Real.sqrt (-(full a b γ).toBilin' (timeDual a b γ) (timeDual a b γ)) =
      lapse a b γ := by
  have hN := (normal_lapse_pairing a b γ hγ hfull).1
  rw [(time_dual_pairing a b γ hγ hfull).2,neg_neg,
    Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hN),one_div,inv_inv]

end SixBirdsQGGR.Continuum.P6675.Lapse
end


/- Frozen input: p6675_c4_actual_gauss_normal_tube/ActualChartLapse.fragment.lean -/

/-! P6675 SOURCE ONLY. Append after BlockLapse.
Additional imports: Mathlib.Analysis.Matrix.PosDef and Matrix.BilinearForm.
The full matrix below is the literal Fourier metric pulled back by Dchi.
Its signs and shift are derived; lapse/proper-normal pairing are outputs.
No new exponential map, radius, frame or coefficient/source interval. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6675
open C2AmbientLorentzChartConnection P6651
namespace ChartLapse

abbrev I := Lapse.I
def index : I ≃ Fin 4 := finSumFinEquiv
def derivativeMatrix (D : E4 →L[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' D.toLinearMap
def pulledMatrix (A : Matrix (Fin 4) (Fin 4) ℝ) (D : E4 →L[ℝ] E4) : Lapse.M4 :=
  ((derivativeMatrix D)ᵀ * A * derivativeMatrix D).submatrix index index
def a (M : Lapse.M4) : ℝ := M (Sum.inl 0) (Sum.inl 0)
def b (M : Lapse.M4) : Fin 3 → ℝ := fun i => M (Sum.inl 0) (Sum.inr i)
def spatial (M : Lapse.M4) : Lapse.M3 := M.submatrix Sum.inr Sum.inr

theorem pulled_pair (A : Matrix (Fin 4) (Fin 4) ℝ) (D : E4 →L[ℝ] E4)
    (u v : E4) :
    (((derivativeMatrix D)ᵀ*A*derivativeMatrix D).toBilin') u v =
      A.toBilin' (D u) (D v) := by
  have h := congrArg (fun B : LinearMap.BilinForm ℝ E4 => B u v)
    (Matrix.toBilin'_comp A (derivativeMatrix D) (derivativeMatrix D))
  simpa only [derivativeMatrix,Matrix.toLin'_toMatrix',LinearMap.BilinForm.comp_apply] using h.symm

theorem index_right (i : Fin 3) : index (Sum.inr i) = i.succ := by
  apply Fin.ext
  change 1+i.val = i.val+1
  omega

theorem insertion_single (i : Fin 3) :
    P6656.spatialInsertion (Pi.single i 1) = Pi.single i.succ 1 := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [P6656.spatialInsertion]
  · simp [P6656.spatialInsertion,Pi.single_apply,Fin.succ_inj]

theorem spatial_pulled_pair (A : Matrix (Fin 4) (Fin 4) ℝ) (D : E4 →L[ℝ] E4)
    (u w : Fin 3 → ℝ) :
    (spatial (pulledMatrix A D)).toBilin' u w =
      A.toBilin' (D (P6656.spatialInsertion u)) (D (P6656.spatialInsertion w)) := by
  let B : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
    (A.toBilin'.comp D.toLinearMap D.toLinearMap).comp
      P6656.spatialInsertion.toLinearMap P6656.spatialInsertion.toLinearMap
  have he : spatial (pulledMatrix A D) = B.toMatrix' := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix'_apply]
    change ((derivativeMatrix D)ᵀ*A*derivativeMatrix D)
      (index (Sum.inr i)) (index (Sum.inr j)) =
      A.toBilin' (D (P6656.spatialInsertion (Pi.single i 1)))
        (D (P6656.spatialInsertion (Pi.single j 1)))
    rw [index_right,index_right,insertion_single,insertion_single]
    rw [← Matrix.toBilin'_single ((derivativeMatrix D)ᵀ*A*derivativeMatrix D) i.succ j.succ,
      pulled_pair]
  rw [he,Matrix.toBilin'_toMatrix']
  rfl

theorem actual_pulled_symmetric (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (x : E4) (D : E4 →L[ℝ] E4) :
    (pulledMatrix (P6639.actualField s hbar GN e x) D).IsSymm := by
  have hA : (P6639.actualField s hbar GN e x).IsSymm :=
    Matrix.IsSymm.ext (fun i j =>
      (P6639.actual_fourier_coefficient_bounds s hbar GN e he).symmetric x j i)
  have hQ : ((derivativeMatrix D)ᵀ*P6639.actualField s hbar GN e x*derivativeMatrix D).IsSymm := by
    dsimp only [Matrix.IsSymm]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hA,Matrix.mul_assoc]
  exact hQ.submatrix index

/-- Exact adapter of the accepted P6656 spatial-tangent positivity. -/
theorem actual_spatial_pulled_positive (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (χ : E4 → E4)
    (hχ : ∀ u, χ u = P6656.normalExp s hbar GN G hG hGc p u) (v : E4)
    (hp : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < actualLowering s hbar GN (p.1.1,χ v)
      (P6656.spatialTangent s hbar GN G hG hGc p v w)
      (P6656.spatialTangent s hbar GN G hG hGc p v w))
    (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    0 < (spatial (pulledMatrix (P6639.actualField s hbar GN p.1.1 (χ v))
      (fderiv ℝ χ v))).toBilin' w w := by
  have hfun : χ = P6656.normalExp s hbar GN G hG hGc p := funext hχ
  have hD := (P6656.normalExp_hasFDerivAt s hbar GN G hG hGc p v).fderiv
  rw [spatial_pulled_pair,← actualLowering_raw]
  simpa only [hfun,hD,P6656.spatialTangent,ContinuousLinearMap.comp_apply] using hp w hw

theorem derivative_det_ne_zero (D R : E4 →L[ℝ] E4)
    (hRD : R.comp D = ContinuousLinearMap.id ℝ E4) :
    (derivativeMatrix D).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := derivativeMatrix R)
  rw [derivativeMatrix,derivativeMatrix,← LinearMap.toMatrix'_comp]
  change LinearMap.toMatrix' (R.comp D).toLinearMap = 1
  rw [hRD]
  exact LinearMap.toMatrix'_id

theorem pulled_det_negative (A : Matrix (Fin 4) (Fin 4) ℝ) (D R : E4 →L[ℝ] E4)
    (hA : A.det < 0) (hRD : R.comp D = ContinuousLinearMap.id ℝ E4) :
    (pulledMatrix A D).det < 0 := by
  have hD := derivative_det_ne_zero D R hRD
  rw [pulledMatrix,Matrix.det_submatrix_equiv_self,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose]
  have he : (derivativeMatrix D).det * A.det * (derivativeMatrix D).det =
      A.det * (derivativeMatrix D).det^2 := by ring
  rw [he]
  exact mul_neg_of_neg_of_pos hA (sq_pos_of_ne_zero hD)

theorem full_decomposition (M : Lapse.M4) (hs : M.IsSymm) :
    Lapse.full (a M) (b M) (spatial M) = M := by
  ext i j
  cases i with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact (congrFun (congrFun hs (Sum.inl 0)) (Sum.inr i)).symm
    | inr j => rfl

/-- Primitive positivity is exactly the earned actual spatial-tangent
positivity. It constructs the positive-definite spatial block, not a lapse. -/
theorem spatial_posDef (M : Lapse.M4) (hs : M.IsSymm)
    (hp : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < (spatial M).toBilin' w w) :
    (spatial M).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simpa only [Matrix.IsHermitian,Matrix.conjTranspose,star_trivial] using hs.submatrix Sum.inr
  · intro w hw
    simpa only [star_trivial,Matrix.toBilin'_apply'] using hp w hw

/-- Earns invertibility of Dchi from the actual C2 inverse. The premise is
the ordinary partial-homeomorphism law on its open source, already in P6656. -/
theorem chart_inverse_derivative (χ : OpenPartialHomeomorph E4 E4)
    (hχ : ContDiff ℝ 2 χ) (hι : ContDiffOn ℝ 2 χ.symm χ.target)
    (v : E4) (hv : v ∈ χ.source) :
    (fderiv ℝ χ.symm (χ v)).comp (fderiv ℝ χ v) = ContinuousLinearMap.id ℝ E4 := by
  have hvt : χ v ∈ χ.target := χ.map_source hv
  have hχd := ((hχ.differentiable (by norm_num)) v).hasFDerivAt
  have hιd := ((hι.contDiffAt (χ.open_target.mem_nhds hvt)).differentiableAt (by norm_num)).hasFDerivAt
  have he : (fun w => χ.symm (χ w)) =ᶠ[𝓝 v] id := by
    filter_upwards [χ.open_source.mem_nhds hv] with w hw
    exact χ.left_inv hw
  exact ((hιd.comp v hχd).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id v)

/-- Full SAME-chart lapse return. All inputs preceding the conclusion are
actual metric/source, inverse-chart and spatial positivity data; the normal
and the density/lapse quotient are constructed by the Schur law. This is
pointwise and composes with ANY selected P6656/P6674 G/rho/chi. -/
theorem actual_chart_lapse (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (χ : OpenPartialHomeomorph E4 E4) (hχ : ContDiff ℝ 2 χ)
    (hι : ContDiffOn ℝ 2 χ.symm χ.target) (v : E4) (hv : v ∈ χ.source)
    (hs : (pulledMatrix (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v)).IsSymm)
    (hp : ∀ w : Fin 3 → ℝ, w ≠ 0 →
      (0 : ℝ) < (spatial (pulledMatrix (P6639.actualField s hbar GN e (χ v))
        (fderiv ℝ χ v))).toBilin' w w) :
    let M := pulledMatrix (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v)
    ∃ hγ : Invertible (spatial M),
      letI := hγ
      0 < Lapse.lapse (a M) (b M) (spatial M) ∧
      M.toBilin' (Lapse.normal (a M) (b M) (spatial M))
        (Lapse.normal (a M) (b M) (spatial M)) = -1 ∧
      (∀ w : Fin 3 → ℝ, M.toBilin' (Sum.elim (fun _ => 0) w)
        (Lapse.normal (a M) (b M) (spatial M)) = 0) ∧
      (∀ w : I → ℝ, M.toBilin' w (Lapse.timeDual (a M) (b M) (spatial M)) =
        w (Sum.inl 0)) ∧
      1 / Real.sqrt (-M.toBilin' (Lapse.timeDual (a M) (b M) (spatial M))
        (Lapse.timeDual (a M) (b M) (spatial M))) =
          Lapse.lapse (a M) (b M) (spatial M) ∧
      Real.sqrt |M.det| / Lapse.lapse (a M) (b M) (spatial M) =
        Real.sqrt (spatial M).det := by
  let M := pulledMatrix (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v)
  have hγ := spatial_posDef M hs hp
  letI : Invertible (spatial M) := hγ.isUnit.invertible
  refine ⟨inferInstance,?_⟩
  have hA := P6639.near_matrix_determinant_negative (P6639.actualField s hbar GN e (χ v))
    ((P6639.actual_fourier_coefficient_bounds s hbar GN e he).small (χ v))
  have hD := chart_inverse_derivative χ hχ hι v hv
  have hM := pulled_det_negative _ _ _ hA hD
  have hfull : (Lapse.full (a M) (b M) (spatial M)).det < 0 := by
    rw [full_decomposition M hs]
    exact hM
  have hn := Lapse.normal_lapse_pairing (a M) (b M) (spatial M) hγ.det_pos hfull
  have hdual := (Lapse.time_dual_pairing (a M) (b M) (spatial M) hγ.det_pos hfull).1
  have hproper := Lapse.proper_lapse_formula (a M) (b M) (spatial M) hγ.det_pos hfull
  have hd := (Lapse.volume_density_lapse (a M) (b M) (spatial M) hγ.det_pos hfull).2
  rw [full_decomposition M hs] at hn hdual hproper hd
  exact ⟨hn.1,hn.2.1,hn.2.2.1,hdual,hproper,hd⟩

/-- Direct consumer of the SAME selected chart's existing C2 inverse,
literal normalExp identity and existing spatial positivity. No sign, lapse,
unit-normal or volume-factor premise remains. -/
theorem actual_normal_chart_lapse (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6656.Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (χ : OpenPartialHomeomorph E4 E4) (hχ : ContDiff ℝ 2 χ)
    (hι : ContDiffOn ℝ 2 χ.symm χ.target)
    (hχH : ∀ u, χ u = P6656.normalExp s hbar GN G hG hGc p u)
    (v : E4) (hv : v ∈ χ.source)
    (hp : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < actualLowering s hbar GN (p.1.1,χ v)
      (P6656.spatialTangent s hbar GN G hG hGc p v w)
      (P6656.spatialTangent s hbar GN G hG hGc p v w)) :
    let M := pulledMatrix (P6639.actualField s hbar GN p.1.1 (χ v)) (fderiv ℝ χ v)
    ∃ hγ : Invertible (spatial M),
      letI := hγ
      0 < Lapse.lapse (a M) (b M) (spatial M) ∧
      M.toBilin' (Lapse.normal (a M) (b M) (spatial M))
        (Lapse.normal (a M) (b M) (spatial M)) = -1 ∧
      (∀ w : Fin 3 → ℝ, M.toBilin' (Sum.elim (fun _ => 0) w)
        (Lapse.normal (a M) (b M) (spatial M)) = 0) ∧
      (∀ w : I → ℝ, M.toBilin' w (Lapse.timeDual (a M) (b M) (spatial M)) =
        w (Sum.inl 0)) ∧
      1 / Real.sqrt (-M.toBilin' (Lapse.timeDual (a M) (b M) (spatial M))
        (Lapse.timeDual (a M) (b M) (spatial M))) =
          Lapse.lapse (a M) (b M) (spatial M) ∧
      Real.sqrt |M.det| / Lapse.lapse (a M) (b M) (spatial M) =
        Real.sqrt (spatial M).det := by
  exact actual_chart_lapse s hbar GN p.1.1 he χ hχ hι v hv
    (actual_pulled_symmetric s hbar GN p.1.1 he (χ v) (fderiv ℝ χ v))
    (actual_spatial_pulled_positive s hbar GN G hG hGc p χ hχH v hp)

end ChartLapse
end SixBirdsQGGR.Continuum.P6675
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/NativeQuadrature.fragment.lean -/

/-! P6680 SOURCE ONLY. ROOT owns compilation and qualification.
Direct P6639 native finite quadrature and source derivative. These are the
existing physical spacetimeMeasure/atomicMeasure/cells/sites, not the older
Schwarzschild transported measure. No finite total spacetime mass is used.
Required imports: ActualUniformNormalChart, ActualWeightedBallReturn,
MeasureTheory.Integral.DominatedConvergence, MeasureTheory.Measure.Dirac,
MeasureTheory.Integral.Bochner.ContinuousLinearMap, Calculus.ParametricIntegral.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal NNReal Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651
abbrev E := P6639.E

private abbrev nativeRawMatrixGroup : NormedAddCommGroup P6639.Mat :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
attribute [local instance] nativeRawMatrixGroup
private abbrev nativeRawMatrixSpace : NormedSpace ℝ P6639.Mat :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
attribute [local instance] nativeRawMatrixSpace

def rho (s : P6614.SpinTwoSource) (hbar GN : ℝ) (z : ℝ × E) : ℝ :=
  P6639.density (P6639.actualField s hbar GN z.1) z.2
def sourcePartial (F : ℝ × E → ℝ) (z : ℝ × E) : ℝ := fderiv ℝ F z (1,0)
def sourceStrip (s : P6614.SpinTwoSource) (hbar GN : ℝ) : Set (ℝ × E) :=
  {z | |z.1| < P6639.sourceInterval s hbar GN}

theorem rho_continuous (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    Continuous (rho s hbar GN) := by
  have hA : Continuous (fun z : ℝ × E => P6639.actualField s hbar GN z.1 z.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [P6639.actualField,P6619.family,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact continuous_const.add (continuous_fst.mul
      ((P6614.actual_metric_smooth s hbar GN _ _).continuous.comp
        (P6619.chart.symm.continuous.comp continuous_snd)))
  exact hA.matrix_det.abs.sqrt

theorem rho_C1 (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiffOn ℝ 1 (rho s hbar GN) (sourceStrip s hbar GN) := by
  have hA : ContDiff ℝ ∞ (fun z : ℝ × E => P6639.actualField s hbar GN z.1 z.2) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [P6639.actualField,P6619.family,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact contDiff_const.add (contDiff_fst.mul
      ((P6614.actual_metric_smooth s hbar GN _ _).comp
        (P6619.chart.symm.contDiff.comp contDiff_snd)))
  have hdet : ContDiff ℝ ∞ (fun z : ℝ × E => (P6639.actualField s hbar GN z.1 z.2).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum (fun σ _ => contDiff_const.mul
      (contDiff_prod (fun i _ => (contDiff_apply_apply ℝ ℝ (σ i) i).comp hA)))
  have hO : IsOpen (sourceStrip s hbar GN) := isOpen_lt continuous_fst.abs continuous_const
  apply hO.contDiffOn_iff.2
  intro z hz
  have hn := P6639.near_matrix_determinant_negative (P6639.actualField s hbar GN z.1 z.2)
    ((P6639.actual_fourier_coefficient_bounds s hbar GN z.1 hz.le).small z.2)
  have he : rho s hbar GN =ᶠ[𝓝 z]
      (fun q => Real.sqrt (-(P6639.actualField s hbar GN q.1 q.2).det)) := by
    filter_upwards [hO.mem_nhds hz] with q hq
    have hq' := P6639.near_matrix_determinant_negative (P6639.actualField s hbar GN q.1 q.2)
      ((P6639.actual_fourier_coefficient_bounds s hbar GN q.1 hq.le).small q.2)
    exact congrArg Real.sqrt (abs_of_neg hq')
  exact ((hdet.contDiffAt.neg.sqrt (neg_ne_zero.mpr hn.ne)).of_le (by simp)).congr_of_eventuallyEq he

theorem rho_source_derivative (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| < P6639.sourceInterval s hbar GN) (x : E) :
    HasDerivAt (fun a => rho s hbar GN (a,x)) (sourcePartial (rho s hbar GN) (e,x)) e := by
  exact (((rho_C1 s hbar GN).contDiffAt
    ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt e
        ((hasDerivAt_id e).prodMk (hasDerivAt_const e x))

def nativeReadout (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  ∫ x, F (e,x) ∂P6639.atomicMeasure (P6639.actualField s hbar GN e) n
def physicalReadout (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (e : ℝ) : ℝ :=
  ∫ x, F (e,x) ∂P6639.spacetimeMeasure (P6639.actualField s hbar GN e)
def sampledJet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  ∫ x in P6639.stage n,
    sourcePartial (rho s hbar GN) (e,x) * F (e,P6639.sampler n x) +
      rho s hbar GN (e,x) * sourcePartial F (e,P6639.sampler n x)
def physicalJet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (e : ℝ) : ℝ :=
  ∫ x, sourcePartial (rho s hbar GN) (e,x) * F (e,x) +
    rho s hbar GN (e,x) * sourcePartial F (e,x)

/-- Exact P6639 atomic/physical return at EVERY fixed finite stage. -/
theorem nativeReadout_eq_sampled_integral (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : Continuous F) (n : ℕ) (e : ℝ) :
    nativeReadout s hbar GN F n e =
      ∫ x in P6639.stage n, rho s hbar GN (e,x) * F (e,P6639.sampler n x) := by
  rw [nativeReadout,P6639.atomicMeasure]
  rw [integral_map (f := fun x : E => F (e,x)) (P6639.sampler n).measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : E => F (e,x)) _ from
      (show Continuous (fun x : E => F (e,x)) from
        hF.comp ((continuous_const (y := e)).prodMk continuous_id)).aestronglyMeasurable)]
  rw [P6639.spacetimeMeasure,
    restrict_withDensity (s := P6639.stage n)
      (show MeasurableSet (P6639.stage n) from Metric.isClosed_closedBall.measurableSet),
    integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change (ENNReal.ofReal (P6639.density (P6639.actualField s hbar GN e) x)).toReal *
        F (e,P6639.sampler n x) = rho s hbar GN (e,x) * F (e,P6639.sampler n x)
      rw [ENNReal.toReal_ofReal (show 0 ≤ P6639.density (P6639.actualField s hbar GN e) x from
        Real.sqrt_nonneg _)]
      rfl)
  · exact ENNReal.measurable_ofReal.comp
      ((rho_continuous s hbar GN).comp (continuous_const.prodMk continuous_id)).measurable
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

theorem physicalReadout_eq_density_integral (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (e : ℝ) :
    physicalReadout s hbar GN F e = ∫ x, rho s hbar GN (e,x)*F (e,x) := by
  rw [physicalReadout,P6639.spacetimeMeasure,integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change (ENNReal.ofReal (P6639.density (P6639.actualField s hbar GN e) x)).toReal *
        F (e,x) = rho s hbar GN (e,x) * F (e,x)
      rw [ENNReal.toReal_ofReal (show 0 ≤ P6639.density (P6639.actualField s hbar GN e) x from
        Real.sqrt_nonneg _)]
      rfl)
  · exact ENNReal.measurable_ofReal.comp
      ((rho_continuous s hbar GN).comp (continuous_const.prodMk continuous_id)).measurable
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

theorem native_mesh_tendsto : Tendsto P6639.mesh atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1 / ((n : ℝ)+1))^4 / 16) atTop (𝓝 0)
  simpa only [zero_pow (by norm_num : 4 ≠ 0),zero_div] using
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4).div_const 16

theorem eventually_ball_in_stage (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, Metric.closedBall (0 : E) R ⊆ P6639.stage n := by
  filter_upwards [eventually_ge_atTop (⌈max R 0⌉₊)] with n hn
  intro x hx
  have hR : R ≤ (n : ℝ) := (le_max_left R 0).trans
    ((Nat.le_ceil (max R 0)).trans (by exact_mod_cast hn))
  simpa only [P6639.stage,Metric.mem_closedBall,dist_zero_right] using
    (show ‖x‖ ≤ (n : ℝ)+10 by
      have hx' : ‖x‖ ≤ R := by simpa using hx
      linarith)

theorem sampler_tendsto (x : E) : Tendsto (fun n => P6639.sampler n x) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun n : ℕ => norm_nonneg (P6639.sampler n x-x)))
  · filter_upwards [eventually_ball_in_stage ‖x‖] with n hn
    exact P6639.sampler_close n x (hn (by simp))
  · exact native_mesh_tendsto

/-- Direct compact-test law for the ACTUAL sampler. The density factor is
evaluated at x, while the native test is evaluated at its actual site q_n x.
The compact buffer pays domination; no finite total spacetime measure or
Lipschitz modulus for the source derivative is required. -/
theorem sampled_product_limit (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hbc : HasCompactSupport b) :
    Tendsto (fun n => ∫ x in P6639.stage n, a x*b (P6639.sampler n x)) atTop
      (𝓝 (∫ x, a x*b x)) := by
  obtain ⟨R,hR⟩ := hbc.exists_bound_of_continuousOn (f := id) continuousOn_id
  let r := max R 0+2
  let C : Set E := Metric.closedBall 0 r
  have hCc : IsCompact C := isCompact_closedBall _ _
  have hCmeas : MeasurableSet C := hCc.measurableSet
  let ν : Measure E := volume.restrict C
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using (hCc.measure_lt_top (μ := volume))⟩
  obtain ⟨A,hA⟩ := hCc.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B,hB⟩ := hbc.exists_bound_of_continuousOn hb.continuousOn
  have hball : ∀ x, b x≠0 → ‖x‖≤ R := fun x hx =>
    hR x (subset_closure hx)
  have hbB (x : E) : ‖b x‖≤ max B 0 := by
    by_cases hx : b x=0
    · simp only [hx,norm_zero]; exact le_max_right _ _
    · exact (hB x (subset_closure hx)).trans (le_max_left _ _)
  have hevent : ∀ᶠ n : ℕ in atTop, C ⊆ P6639.stage n ∧ P6639.mesh n ≤ 1 := by
    filter_upwards [eventually_ball_in_stage r,
      native_mesh_tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hm
    exact ⟨hn,hm.le⟩
  have heq : (fun n => ∫ x in P6639.stage n,a x*b (P6639.sampler n x)) =ᶠ[atTop]
      (fun n => ∫ x in C,a x*b (P6639.sampler n x)) := by
    filter_upwards [hevent] with n hn
    rw [← integral_indicator (s := P6639.stage n)
      (show MeasurableSet (P6639.stage n) from Metric.isClosed_closedBall.measurableSet),
      ← integral_indicator (s := C) hCmeas]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hxC : x∈C
      · simp only [indicator_of_mem hxC,indicator_of_mem (hn.1 hxC)]
      · by_cases hxs : x∈P6639.stage n
        · have hz : b (P6639.sampler n x)=0 := by
            by_contra hne
            have hq := hball (P6639.sampler n x) hne
            have hd := P6639.sampler_close n x hxs
            have hnorm := norm_add_le (x-P6639.sampler n x) (P6639.sampler n x)
            have hxc : ‖x‖≤ r := by
              rw [sub_add_cancel] at hnorm
              rw [norm_sub_rev] at hd
              dsimp [r]
              linarith [le_max_left R 0]
            exact hxC (by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hxc)
          simp only [indicator_of_mem hxs,indicator_of_notMem hxC,hz,mul_zero]
        · simp only [indicator_of_notMem hxs,indicator_of_notMem hxC]
  have hlim : Tendsto (fun n => ∫ x in C,a x*b (P6639.sampler n x)) atTop
      (𝓝 (∫ x in C,a x*b x)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun n =>
        (ha.measurable.mul (hb.measurable.comp (P6639.sampler n).measurable)).aestronglyMeasurable)
    · refine ⟨max A 0*max B 0,Eventually.of_forall (fun n => ?_)⟩
      filter_upwards [ae_restrict_mem hCmeas] with x hx
      rw [norm_mul]
      exact mul_le_mul ((hA x hx).trans (le_max_left _ _)) (hbB _) (norm_nonneg _) (le_max_right _ _)
    · exact ae_of_all _ (fun x => tendsto_const_nhds.mul (hb.continuousAt.tendsto.comp (sampler_tendsto x)))
  have htarget : (∫ x in C,a x*b x) = ∫ x,a x*b x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : b x=0 := by
      by_contra hne
      have hx' := (hball x hne).trans (show R≤ r by dsimp [r];linarith [le_max_left R 0])
      exact hx (by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx')
    rw [hz,mul_zero]
  rw [htarget] at hlim
  exact hlim.congr' heq.symm

theorem nativeReadout_value_limit (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : Continuous F) (e : ℝ)
    (hFc : HasCompactSupport (fun x => F (e,x))) :
    Tendsto (fun n => nativeReadout s hbar GN F n e) atTop
      (𝓝 (physicalReadout s hbar GN F e)) := by
  simp_rw [nativeReadout_eq_sampled_integral s hbar GN F hF,
    physicalReadout_eq_density_integral]
  exact sampled_product_limit _ _
    ((rho_continuous s hbar GN).comp (continuous_const.prodMk continuous_id))
    (hF.comp (continuous_const.prodMk continuous_id)) hFc

/-- Every original native site/cell is retained in this finite sum, even
when different sites receive equal test values or a cell has zero mass. -/
theorem nativeReadout_eq_native_sum (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : Continuous F) (n : ℕ) (e : ℝ) :
    nativeReadout s hbar GN F n e =
      ∑ i ∈ (P6639.sampler n).range,
        (P6639.spacetimeMeasure (P6639.actualField s hbar GN e)
          (P6639.stage n ∩ (P6639.sampler n) ⁻¹' {i})).toReal * F (e,i) := by
  let μ := P6639.spacetimeMeasure (P6639.actualField s hbar GN e)
  let ν := μ.restrict (P6639.stage n)
  have hρ : Continuous (fun x : E => P6639.density (P6639.actualField s hbar GN e) x) := by
    change Continuous (fun x : E => rho s hbar GN (e,x))
    exact (rho_continuous s hbar GN).comp
      ((continuous_const (y := e)).prodMk (continuous_id : Continuous (fun x : E => x)))
  letI : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  have hfinite : μ (P6639.stage n) ≠ (⊤ : ENNReal) :=
    (isCompact_closedBall (0 : E) ((n : ℝ)+10)).measure_lt_top.ne
  have hmap := (Measure.ae_mem_finset_iff_map_eq_sum_dirac
    (s := (P6639.sampler n).range) (μ := ν) (P6639.sampler n).measurable.aemeasurable).mp
      (ae_of_all _ (fun x => (P6639.sampler n).mem_range_self x))
  rw [nativeReadout,P6639.atomicMeasure,hmap,integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul_measure,integral_dirac]
    rw [Measure.restrict_apply ((P6639.sampler n).measurableSet_fiber i),inter_comm]
    rfl
  · intro i hi
    have hw : ν ((P6639.sampler n) ⁻¹' {i}) ≠ (⊤ : ENNReal) :=
      ne_top_of_le_ne_top hfinite (by
        rw [Measure.restrict_apply ((P6639.sampler n).measurableSet_fiber i)]
        exact measure_mono inter_subset_right)
    exact (integrable_dirac (a := i) (f := fun x => F (e,x)) (by simp)).smul_measure hw

theorem rhoPartial_continuousOn (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContinuousOn (sourcePartial (rho s hbar GN)) (sourceStrip s hbar GN) := by
  have hO : IsOpen (sourceStrip s hbar GN) := isOpen_lt continuous_fst.abs continuous_const
  exact (((rho_C1 s hbar GN).fderiv_of_isOpen hO (by norm_num :
    (0 : WithTop ℕ∞)+1≤1)).continuousOn).clm_apply continuousOn_const

theorem sourcePartial_continuous (F : ℝ × E → ℝ) (hF : ContDiff ℝ 1 F) :
    Continuous (sourcePartial F) :=
  (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The finite-stage differentiation law is paid on one compact source
collar, one compact x-domain and the actual compact image of the sampler.
q need only be measurable. Thus original discontinuous native cells are
retained; source differentiation never differentiates membership in a cell. -/
theorem compact_sampled_hasDerivAt (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : ContDiff ℝ 1 F)
    (D Q : Set E) (hD : IsCompact D) (hQ : IsCompact Q)
    (q : E → E) (hq : Measurable q) (hqQ : MapsTo q D Q)
    (e : ℝ) (he : |e| < P6639.sourceInterval s hbar GN) :
    HasDerivAt (fun a => ∫ x in D, rho s hbar GN (a,x)*F (a,q x))
      (∫ x in D, sourcePartial (rho s hbar GN) (e,x)*F (e,q x) +
        rho s hbar GN (e,x)*sourcePartial F (e,q x)) e := by
  let I : Set ℝ := {a | |a| < P6639.sourceInterval s hbar GN}
  have hIo : IsOpen I := isOpen_lt continuous_id.abs continuous_const
  obtain ⟨η,hη,hηI⟩ := Metric.mem_nhds_iff.mp (hIo.mem_nhds he)
  let δ := η/2
  have hδ : 0<δ := half_pos hη
  let J := Metric.closedBall e δ
  have hJI : J ⊆ I := by
    intro a ha
    exact hηI (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ha).trans_lt (by dsimp [δ];linarith)))
  let C : Set (ℝ × (E × E)) := J ×ˢ (D ×ˢ Q)
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (hD.prod hQ)
  let V : ℝ × (E × E) → ℝ := fun p => rho s hbar GN (p.1,p.2.1)*F (p.1,p.2.2)
  let W : ℝ × (E × E) → ℝ := fun p =>
    sourcePartial (rho s hbar GN) (p.1,p.2.1)*F (p.1,p.2.2) +
      rho s hbar GN (p.1,p.2.1)*sourcePartial F (p.1,p.2.2)
  have hV : Continuous V := by
    exact ((rho_continuous s hbar GN).comp (continuous_fst.prodMk continuous_snd.fst)).mul
      (hF.continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  have hW : ContinuousOn W C := by
    have hr : ContinuousOn (fun p : ℝ × (E × E) =>
        sourcePartial (rho s hbar GN) (p.1,p.2.1)) C :=
      (rhoPartial_continuousOn s hbar GN).comp
        (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun p hp => hJI hp.1)
    exact (hr.mul (hF.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).continuousOn).add
      (((rho_continuous s hbar GN).comp (continuous_fst.prodMk continuous_snd.fst)).continuousOn.mul
        ((sourcePartial_continuous F hF).comp (continuous_fst.prodMk continuous_snd.snd)).continuousOn)
  obtain ⟨A,hA⟩ := hC.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn hW
  let ν : Measure E := volume.restrict D
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using (hD.measure_lt_top (μ := volume))⟩
  have hFmeas (a : ℝ) : Measurable (fun x => rho s hbar GN (a,x)*F (a,q x)) :=
    (((rho_continuous s hbar GN).comp (continuous_const.prodMk continuous_id)).measurable).mul
      (hF.continuous.measurable.comp (measurable_const.prodMk hq))
  have hWmeas : AEStronglyMeasurable (fun x => W (e,(x,q x))) ν := by
    have hr : Continuous (fun x : E => sourcePartial (rho s hbar GN) (e,x)) :=
      continuous_iff_continuousAt.mpr (fun x =>
        ((rhoPartial_continuousOn s hbar GN).continuousAt
          ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)).comp
            (continuous_const.prodMk continuous_id).continuousAt)
    exact ((hr.measurable.mul
      (hF.continuous.measurable.comp (measurable_const.prodMk hq))).add
        ((((rho_continuous s hbar GN).comp (continuous_const.prodMk continuous_id)).measurable).mul
          ((sourcePartial_continuous F hF).measurable.comp (measurable_const.prodMk hq)))).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a x => rho s hbar GN (a,x)*F (a,q x))
    (F' := fun a x => W (a,(x,q x)))
    (bound := fun _ => max B 0) (μ := ν)
    (Metric.ball_mem_nhds e hδ)
    (Eventually.of_forall (fun a => (hFmeas a).aestronglyMeasurable)) ?_ hWmeas ?_
    (integrable_const _) ?_).2
  · exact Measure.integrableOn_of_bounded hD.measure_lt_top.ne
      (hFmeas e).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        exact hA (e,(x,q x)) ⟨Metric.mem_closedBall_self hδ.le,hx,hqQ hx⟩)
  · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    intro a ha
    exact (hB (a,(x,q x)) ⟨Metric.ball_subset_closedBall ha,hx,hqQ hx⟩).trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    intro a ha
    have hai := hJI (Metric.ball_subset_closedBall ha)
    have hf := (hF.differentiable_one (a,q x)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a (q x)))
    exact (rho_source_derivative s hbar GN a hai x).mul hf

theorem nativeReadout_hasDerivAt (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : ContDiff ℝ 1 F) (n : ℕ) (e : ℝ)
    (he : |e| < P6639.sourceInterval s hbar GN) :
    HasDerivAt (nativeReadout s hbar GN F n) (sampledJet s hbar GN F n e) e := by
  have hd := compact_sampled_hasDerivAt s hbar GN F hF
    (P6639.stage n) ((P6639.sampler n).range : Set E) (isCompact_closedBall _ _)
    ((P6639.sampler n).range.finite_toSet.isCompact) (P6639.sampler n) (P6639.sampler n).measurable
      (fun x _ => (P6639.sampler n).mem_range_self x) e he
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall (fun a => nativeReadout_eq_sampled_integral s hbar GN F hF.continuous n a)

/-- Full first source jet of the ACTUAL native quadrature. The two product
terms are retained literally. No derivative of a binary order test appears. -/
theorem nativeReadout_firstJet_limit (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : ContDiff ℝ 1 F) (e : ℝ)
    (he : |e| < P6639.sourceInterval s hbar GN)
    (hFc : HasCompactSupport (fun x => F (e,x)))
    (hFec : HasCompactSupport (fun x => sourcePartial F (e,x))) :
    Tendsto (fun n => (nativeReadout s hbar GN F n e,
      deriv (nativeReadout s hbar GN F n) e)) atTop
      (𝓝 (physicalReadout s hbar GN F e,physicalJet s hbar GN F e)) := by
  have hr : Continuous (fun x : E => sourcePartial (rho s hbar GN) (e,x)) :=
    continuous_iff_continuousAt.mpr (fun x =>
      ((rhoPartial_continuousOn s hbar GN).continuousAt
        ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)).comp
          (continuous_const.prodMk continuous_id).continuousAt)
  have hv := nativeReadout_value_limit s hbar GN F hF.continuous e hFc
  have h1 := sampled_product_limit _ _ hr
    (hF.continuous.comp (continuous_const.prodMk continuous_id)) hFc
  have h2 := sampled_product_limit
    (fun x : E => rho s hbar GN (e,x)) (fun x : E => sourcePartial F (e,x))
    ((rho_continuous s hbar GN).comp ((continuous_const (y := e)).prodMk continuous_id))
    ((sourcePartial_continuous F hF).comp
      ((continuous_const (y := e)).prodMk continuous_id)) hFec
  have h1i : ∀ n,IntegrableOn (fun x => sourcePartial (rho s hbar GN) (e,x)*F (e,P6639.sampler n x))
      (P6639.stage n) := by
    intro n
    obtain ⟨B,hB⟩ := hFc.exists_bound_of_continuousOn
      (hF.continuous.comp ((continuous_const (y := e)).prodMk continuous_id)).continuousOn
    apply (hr.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mul_bdd
      (c := max B 0)
    · exact (hF.continuous.measurable.comp (measurable_const.prodMk (P6639.sampler n).measurable)).aestronglyMeasurable
    · refine ae_of_all _ (fun x => ?_)
      by_cases hx : F (e,P6639.sampler n x)=0
      · simp only [hx,norm_zero];exact le_max_right _ _
      · exact (hB _ (subset_closure hx)).trans (le_max_left _ _)
  have h2i : ∀ n,IntegrableOn (fun x => rho s hbar GN (e,x)*sourcePartial F (e,P6639.sampler n x))
      (P6639.stage n) := by
    intro n
    obtain ⟨B,hB⟩ := hFec.exists_bound_of_continuousOn
      ((sourcePartial_continuous F hF).comp
        ((continuous_const (y := e)).prodMk continuous_id)).continuousOn
    apply (((rho_continuous s hbar GN).comp
      ((continuous_const (y := e)).prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mul_bdd (c := max B 0)
    · exact ((sourcePartial_continuous F hF).measurable.comp
        (measurable_const.prodMk (P6639.sampler n).measurable)).aestronglyMeasurable
    · refine ae_of_all _ (fun x => ?_)
      by_cases hx : sourcePartial F (e,P6639.sampler n x)=0
      · simp only [hx,norm_zero];exact le_max_right _ _
      · exact (hB _ (subset_closure hx)).trans (le_max_left _ _)
  have hi1 : Integrable (fun x : E => sourcePartial (rho s hbar GN) (e,x)*F (e,x)) volume :=
    (hr.mul (hF.continuous.comp ((continuous_const (y := e)).prodMk continuous_id))).integrable_of_hasCompactSupport
      hFc.mul_left
  have hi2 : Integrable (fun x : E => rho s hbar GN (e,x)*sourcePartial F (e,x)) volume :=
    (((rho_continuous s hbar GN).comp ((continuous_const (y := e)).prodMk continuous_id)).mul
      ((sourcePartial_continuous F hF).comp
        ((continuous_const (y := e)).prodMk continuous_id))).integrable_of_hasCompactSupport
          hFec.mul_left
  have hj : Tendsto (fun n => sampledJet s hbar GN F n e) atTop
      (𝓝 (physicalJet s hbar GN F e)) := by
    simp only [sampledJet,physicalJet,integral_add (h1i _) (h2i _),integral_add hi1 hi2]
    exact h1.add h2
  simpa only [(nativeReadout_hasDerivAt s hbar GN F hF _ e he).deriv] using hv.prodMk_nhds hj

/-- The limiting source component is the derivative of the SAME genuine
physical4-volume integral. Uniform compact support is local in the original
source variable; no finite total spacetime measure is assumed. -/
theorem physicalReadout_hasDerivAt (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : ContDiff ℝ 1 F) (K : Set E) (hK : IsCompact K)
    (e : ℝ) (he : |e| < P6639.sourceInterval s hbar GN)
    (hlocal : ∀ᶠ a in 𝓝 e, ∀ x ∉ K, F (a,x)=0) :
    HasDerivAt (physicalReadout s hbar GN F) (physicalJet s hbar GN F e) e := by
  have hd := compact_sampled_hasDerivAt s hbar GN F hF K K hK hK id measurable_id
    (fun _ hx => hx) e he
  have hzero (x : E) (hx : x∉K) : F (e,x)=0 := (hlocal.self_of_nhds) x hx
  have hezero (x : E) (hx : x∉K) : sourcePartial F (e,x)=0 := by
    have hf := (hF.differentiable_one (e,x)).hasFDerivAt.comp_hasDerivAt e
      ((hasDerivAt_id e).prodMk (hasDerivAt_const e x))
    have hz : (fun a => F (a,x)) =ᶠ[𝓝 e] (fun _ => (0 : ℝ)) := hlocal.mono (fun a ha => ha x hx)
    exact hf.unique ((hasDerivAt_const e (0 : ℝ)).congr_of_eventuallyEq hz)
  have hjet : physicalJet s hbar GN F e =
      ∫ x in K, sourcePartial (rho s hbar GN) (e,x)*F (e,x)+rho s hbar GN (e,x)*sourcePartial F (e,x) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [hzero x hx,hezero x hx,mul_zero,zero_add]
  rw [hjet]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hlocal] with a ha
  rw [physicalReadout_eq_density_integral]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simpa only [id_eq,ha x hx,mul_zero]

theorem fixedSource_compact (F : ℝ × E → ℝ) (hc : HasCompactSupport F) (e : ℝ) :
    HasCompactSupport (fun x => F (e,x)) := by
  have hK : IsCompact (Prod.snd '' tsupport F) := hc.image continuous_snd
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  exact ⟨(e,x),subset_closure hx,rfl⟩

theorem sourcePartial_compact (F : ℝ × E → ℝ) (hc : HasCompactSupport F) :
    HasCompactSupport (sourcePartial F) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  have hf : F =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_tsupport F |>.isOpen_compl.mem_nhds hn] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hd : fderiv ℝ F z=0 := by
    rw [hf.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  exact hz (by simp only [sourcePartial,hd,ContinuousLinearMap.zero_apply])

/-- Exact native finite-first value/source-derivative return for every
genuine compact C1 physical test. The right side is the derivative of the
existing P6639 spacetimeMeasure integral, not a coordinate replacement. -/
theorem nativeReadout_jet_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : ℝ × E → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (e : ℝ) (he : |e| < P6639.sourceInterval s hbar GN) :
    Tendsto (fun n => (nativeReadout s hbar GN F n e,
      deriv (nativeReadout s hbar GN F n) e)) atTop
      (𝓝 (physicalReadout s hbar GN F e,deriv (physicalReadout s hbar GN F) e)) := by
  have hK := hc.image continuous_snd
  have hlocal : ∀ᶠ a in 𝓝 e,∀ x∉Prod.snd '' tsupport F,F (a,x)=0 := by
    exact Eventually.of_forall (fun a x hx => by
      by_contra hn
      exact hx ⟨(a,x),subset_closure hn,rfl⟩)
  have hd := physicalReadout_hasDerivAt s hbar GN F hF _ hK e he hlocal
  simpa only [hd.deriv] using nativeReadout_firstJet_limit s hbar GN F hF e he
    (fixedSource_compact F hc e) (fixedSource_compact _ (sourcePartial_compact F hc) e)

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/JointNativeChart.fragment.lean -/

/-! P6680 SOURCE ONLY. Append after NativeQuadrature; imports also
ActualCompactNormalBallReturn, Calculus.ImplicitContDiff and Function.Jacobian.
This local IFT is used immediately for the literal SAME normalExp test.
The inverse is chosen by its original ball preimage, not by a desired volume.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651

section ParameterInverse
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A]

def chartInverse (H : A × E → E) (B : Set E) (z : A × E) : E :=
  if h : ∃ v∈B,H (z.1,v)=z.2 then h.choose else 0

theorem chartInverse_left (H : A × E → E) (B : Set E) (a : A)
    (hinj : InjOn (fun v => H (a,v)) B) (v : E) (hv : v∈B) :
    chartInverse H B (a,H (a,v))=v := by
  have hex : ∃ w∈B,H (a,w)=H (a,v) := ⟨v,hv,rfl⟩
  rw [chartInverse,dif_pos hex]
  exact hinj hex.choose_spec.1 hv hex.choose_spec.2

/-- A C2 family of actual invertible coordinate maps has a C2 joint
inverse on its true image. Only the primitive D_v H inverse and injectivity
are inputs; no C1 native test or tube/volume law is assumed. -/
theorem chart_inverse_local (H : A × E → E) (U : Set A) (hU : IsOpen U)
    (B : Set E) (hB : IsOpen B) (hH : ContDiffOn ℝ 2 H (U ×ˢ B))
    (hinj : ∀ a∈U,InjOn (fun v => H (a,v)) B)
    (a : A) (ha : a∈U) (v : E) (hv : v∈B)
    (hD : Function.Bijective ((fderiv ℝ H (a,v)).comp (ContinuousLinearMap.inr ℝ A E))) :
    ContDiffAt ℝ 2 (chartInverse H B) (a,H (a,v)) ∧
      ∀ᶠ z in 𝓝 (a,H (a,v)), z.1∈U ∧ ∃ w∈B,H (z.1,w)=z.2 := by
  let x := H (a,v)
  let Ψ : (A × E) × E → E := fun z => H (z.1.1,z.2)-z.1.2
  have hHC : ContDiffAt ℝ 2 H (a,v) :=
    hH.contDiffAt ((hU.prod hB).mem_nhds ⟨ha,hv⟩)
  have harg : ContDiffAt ℝ 2
      (fun z : (A × E) × E => (z.1.1,z.2)) ((a,x),v) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hΨC : ContDiffAt ℝ 2 Ψ ((a,x),v) :=
    (hHC.comp ((a,x),v) harg).sub contDiffAt_fst.snd
  let L := fderiv ℝ Ψ ((a,x),v)
  have hd : HasFDerivAt Ψ L ((a,x),v) := (hΨC.differentiableAt (by norm_num)).hasFDerivAt
  have hDv : L.comp (ContinuousLinearMap.inr ℝ (A × E) E)=
      (fderiv ℝ H (a,v)).comp (ContinuousLinearMap.inr ℝ A E) := by
    have h1 := hd.comp v (hasFDerivAt_prodMk_right (a,x) v)
    have h2 := (hHC.differentiableAt (by norm_num)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right a v)
    have h2' := h2.sub_const x
    exact h1.unique h2'
  have hi : IsContDiffImplicitAt 2 Ψ L ((a,x),v) :=
    ⟨hd,hΨC,by rw [hDv];exact hD,by norm_num⟩
  have hφ0 : hi.implicitFunction (a,x)=v :=
    hi.eventually_implicitFunction_apply_eq.self_of_nhds rfl
  have hφC := hi.contDiffAt_implicitFunction
  have hφB : ∀ᶠ z in 𝓝 (a,x),hi.implicitFunction z∈B :=
    hφC.continuousAt.eventually (hB.mem_nhds (by rw [hφ0];exact hv))
  have hev : chartInverse H B =ᶠ[𝓝 (a,x)] hi.implicitFunction := by
    filter_upwards [(hU.preimage continuous_fst).mem_nhds ha,hφB,hi.apply_implicitFunction]
      with z hz hφ hzΨ
    have hzero : H (z.1,hi.implicitFunction z)=z.2 := by
      have hbase : Ψ ((a,x),v)=0 := by simp [Ψ,x]
      rw [hbase] at hzΨ
      exact sub_eq_zero.mp hzΨ
    have hleft := chartInverse_left H B z.1 (hinj z.1 hz) (hi.implicitFunction z) hφ
    simpa only [hzero] using hleft
  refine ⟨hφC.congr_of_eventuallyEq hev,?_⟩
  filter_upwards [(hU.preimage continuous_fst).mem_nhds ha,hφB,hi.apply_implicitFunction]
    with z hz hφ hzΨ
  refine ⟨hz,hi.implicitFunction z,hφ,?_⟩
  have hbase : Ψ ((a,x),v)=0 := by simp [Ψ,x]
  rw [hbase] at hzΨ
  exact sub_eq_zero.mp hzΨ

def pushTest (H : A × E → E) (U : Set A) (B : Set E)
    (φ : A × E → ℝ) (z : A × E) : ℝ :=
  if h : z.1∈U ∧ ∃ v∈B,H (z.1,v)=z.2 then φ (z.1,chartInverse H B z) else 0

theorem pushTest_pullback (H : A × E → E) (U : Set A) (B : Set E)
    (φ : A × E → ℝ) (a : A) (ha : a∈U)
    (hinj : InjOn (fun v => H (a,v)) B) (v : E) (hv : v∈B) :
    pushTest H U B φ (a,H (a,v))=φ (a,v) := by
  rw [pushTest,dif_pos ⟨ha,v,hv,rfl⟩,chartInverse_left H B a hinj v hv]

/-- Compactly supported C1 coordinate profiles become genuine compactly
supported C1 physical tests. Joint inverse regularity is DERIVED by the IFT;
outside the actual image the zero extension is protected by compact support.
This is the physical-test bridge consumed by the actual native quadrature. -/
theorem pushTest_C1_compact (H : A × E → E) (U : Set A) (hU : IsOpen U)
    (B : Set E) (hB : IsOpen B) (hH : ContDiffOn ℝ 2 H (U ×ˢ B))
    (hinj : ∀ a∈U,InjOn (fun v => H (a,v)) B)
    (hD : ∀ a∈U,∀ v∈B,Function.Bijective
      ((fderiv ℝ H (a,v)).comp (ContinuousLinearMap.inr ℝ A E)))
    (φ : A × E → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U ×ˢ B) :
    ContDiff ℝ 1 (pushTest H U B φ) ∧ HasCompactSupport (pushTest H U B φ) := by
  let Ψ : A × E → A × E := fun z => (z.1,H z)
  let K : Set (A × E) := Ψ '' tsupport φ
  have hK : IsCompact K := hφc.image_of_continuousOn
    (continuousOn_fst.prodMk (hH.continuousOn.mono hφU))
  have hzero (z : A × E) (hz : z∉K) : pushTest H U B φ z=0 := by
    unfold pushTest
    split_ifs with hex
    · obtain ⟨v,hv,hHv⟩ := hex.2
      have hinv : chartInverse H B z=v := by
        simpa only [hHv] using chartInverse_left H B z.1 (hinj z.1 hex.1) v hv
      rw [hinv]
      by_contra hne
      exact hz ⟨(z.1,v),subset_closure hne,by simp only [Ψ,hHv]⟩
    · rfl
  have hC1 : ContDiff ℝ 1 (pushTest H U B φ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hex : z.1∈U ∧ ∃ v∈B,H (z.1,v)=z.2
    · obtain ⟨v,hv,hHv⟩ := hex.2
      have hlocal := chart_inverse_local H U hU B hB hH hinj z.1 hex.1 v hv (hD z.1 hex.1 v hv)
      rw [hHv] at hlocal
      have hc := hφ.contDiffAt.comp z
        (contDiffAt_fst.prodMk (hlocal.1.of_le (by norm_num)))
      apply hc.congr_of_eventuallyEq
      filter_upwards [hlocal.2] with w hw
      exact dif_pos hw
    · have hzK : z∉K := by
        rintro ⟨w,hw,hwz⟩
        have hwU := hφU hw
        have hzfst := congrArg Prod.fst hwz
        change w.1=z.1 at hzfst
        have hzsnd := congrArg Prod.snd hwz
        change H w=z.2 at hzsnd
        apply hex
        refine ⟨hzfst ▸ hwU.1,w.2,hwU.2,?_⟩
        rw [← hzfst]
        exact hzsnd
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
      exact hzero w hw
  refine ⟨hC1,hK.of_isClosed_subset (isClosed_tsupport _) ?_⟩
  exact closure_minimal (fun z hz => by by_contra hn;exact hz (hzero z hn)) hK.isClosed

end ParameterInverse

def fullNormal (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (P6674.Family × ℝ) × E) : E :=
  P6656.normalExp s hbar GN G hG hGc (P6674.atSource z.1.1 z.1.2) z.2

theorem fullNormal_C2 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ContDiffOn ℝ 2 (fullNormal s hbar GN G hG hGc)
      {z | |z.1.2| < P6639.sourceInterval s hbar GN} := by
  have hO : IsOpen {z : (P6674.Family × ℝ) × E | |z.1.2| < P6639.sourceInterval s hbar GN} :=
    isOpen_lt continuous_fst.snd.abs continuous_const
  apply hO.contDiffOn_iff.2
  intro z hz
  have hc := P6656.normalExp_joint_C2At s hbar GN G hG hGc
    (P6674.atSource z.1.1 z.1.2) hz.le z.2
  have ha : ContDiffAt ℝ 2
      (fun q : (P6674.Family × ℝ) × E => (P6674.atSource q.1.1 q.1.2,q.2)) z := by
    unfold P6674.atSource
    fun_prop
  have hout : ContDiffAt ℝ 2
      ((fun q : P6674.Family × E => P6656.normalExp s hbar GN G hG hGc q.1 q.2) ∘
        (fun q : (P6674.Family × ℝ) × E => (P6674.atSource q.1.1 q.1.2,q.2))) z :=
    hc.comp z ha
  simpa only [Function.comp_def,fullNormal] using hout

/-- D_v of the SAME family is invertible because its selected original
chart already has a C2 inverse. No source inverse was an input field. -/
theorem normal_vertical_bijective (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ)
    (he : |e|< P6639.sourceInterval s hbar GN)
    (hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (v : E) (hv : v∈Metric.ball 0 (2*ρ)) :
    Function.Bijective ((fderiv ℝ (fullNormal s hbar GN G hG hGc) ((p,e),v)).comp
      (ContinuousLinearMap.inr ℝ (P6674.Family × ℝ) E)) := by
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hchart
  have hvχ : v∈χ.source := hsrc.symm ▸ hv
  have ht := χ.map_source hvχ
  have hdχ := (hχC.differentiable (by norm_num) v).hasFDerivAt
  have hdι := ((hι.contDiffAt (χ.open_target.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
  have hleft : (fderiv ℝ χ.symm (χ v)).comp (fderiv ℝ χ v)=ContinuousLinearMap.id ℝ E := by
    have hev : (fun w => χ.symm (χ w)) =ᶠ[𝓝 v] id := by
      filter_upwards [χ.open_source.mem_nhds hvχ] with w hw
      exact χ.left_inv hw
    exact ((hdι.comp v hdχ).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id v)
  have hright : (fderiv ℝ χ v).comp (fderiv ℝ χ.symm (χ v))=ContinuousLinearMap.id ℝ E := by
    have hev : (fun w => χ (χ.symm w)) =ᶠ[𝓝 (χ v)] id := by
      filter_upwards [χ.open_target.mem_nhds ht] with w hw
      exact χ.right_inv hw
    have hdχ' : HasFDerivAt χ (fderiv ℝ χ v) (χ.symm (χ v)) := by
      simpa only [χ.left_inv hvχ] using hdχ
    exact ((hdχ'.comp (χ v) hdι).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (χ v))
  have hfun : (fun w => fullNormal s hbar GN G hG hGc ((p,e),w))=χ := funext (fun w => (hχH w).symm)
  have hder : ((fderiv ℝ (fullNormal s hbar GN G hG hGc) ((p,e),v)).comp
      (ContinuousLinearMap.inr ℝ (P6674.Family × ℝ) E)) = fderiv ℝ χ v := by
    have hc := (fullNormal_C2 s hbar GN G hG hGc).contDiffAt (x := ((p,e),v))
      ((isOpen_lt continuous_fst.snd.abs continuous_const).mem_nhds he)
    exact (((hc.differentiableAt (by norm_num)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right (p,e) v)).congr_of_eventuallyEq
        (Eventually.of_forall (fun w => (congrFun hfun w).symm))).unique hdχ
  rw [hder]
  constructor
  · intro x y hxy
    have h := congrArg (fderiv ℝ χ.symm (χ v)) hxy
    simpa only [← ContinuousLinearMap.comp_apply,hleft,ContinuousLinearMap.id_apply] using h
  · intro y
    refine ⟨fderiv ℝ χ.symm (χ v) y,?_⟩
    exact congrArg (fun L : E →L[ℝ] E => L y) hright

def fixedNormal (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (z : ℝ × E) : E := fullNormal s hbar GN G hG hGc ((p,z.1),z.2)

theorem fixedNormal_C2 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) :
    ContDiffOn ℝ 2 (fixedNormal s hbar GN G hG hGc p) (sourceStrip s hbar GN) := by
  have hA : ContDiff ℝ 2 (fun z : ℝ × E => ((p,z.1),z.2)) := by fun_prop
  exact (fullNormal_C2 s hbar GN G hG hGc).comp hA.contDiffOn (fun _ hz => hz)

theorem fixedNormal_vertical_bijective (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (v : E) (hv : v∈Metric.ball 0 (2*ρ)) :
    Function.Bijective ((fderiv ℝ (fixedNormal s hbar GN G hG hGc p) (e,v)).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) := by
  have hcF := (fullNormal_C2 s hbar GN G hG hGc).contDiffAt (x := ((p,e),v))
    ((isOpen_lt continuous_fst.snd.abs continuous_const).mem_nhds he)
  have hc := (fixedNormal_C2 s hbar GN G hG hGc p).contDiffAt (x := (e,v))
    ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)
  have h1 := (hcF.differentiableAt (by norm_num)).hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right (p,e) v)
  have h2 := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right e v)
  have hd := h2.unique h1
  rw [hd]
  exact normal_vertical_bijective s hbar GN G hG hGc p e ρ he hchart v hv

theorem actual_pushTest_C1_compact (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (ρ : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U ×ˢ Metric.ball 0 (2*ρ)) :
    ContDiff ℝ 1 (pushTest (fixedNormal s hbar GN G hG hGc p) U (Metric.ball 0 (2*ρ)) φ) ∧
      HasCompactSupport (pushTest (fixedNormal s hbar GN G hG hGc p) U (Metric.ball 0 (2*ρ)) φ) := by
  apply pushTest_C1_compact _ U hU _ Metric.isOpen_ball
    ((fixedNormal_C2 s hbar GN G hG hGc p).mono (fun z hz => hUs z.1 hz.1))
  · intro e he
    obtain ⟨χ,hsrc,hχH,_⟩ := hchart e he
    have hχfun : (χ : E → E) = fun v => fixedNormal s hbar GN G hG hGc p (e,v) :=
      funext hχH
    rw [← hχfun]
    simpa only [hsrc] using χ.injOn
  · intro e he v hv
    exact fixedNormal_vertical_bijective s hbar GN G hG hGc p e ρ (hUs e he) (hchart e he) v hv
  · exact hφ
  · exact hφc
  · exact hφU

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/NativeChartVolume.fragment.lean -/

/-! P6680 SOURCE ONLY. Append after JointNativeChart and the eight frozen
P6675 fragments. Required import MeasureTheory.Function.Jacobian.
The original physical4-volume is the LEFT side of the change-of-variables
law, and the full derivative of the SAME actual chi supplies its Jacobian.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651

theorem density_congruence (A : Matrix (Fin 4) (Fin 4) ℝ) (D : E →L[ℝ] E) :
    Real.sqrt |(P6675.ChartLapse.pulledMatrix A D).det| =
      Real.sqrt |A.det| * |D.det| := by
  rw [P6675.ChartLapse.pulledMatrix,Matrix.det_submatrix_equiv_self,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  have hd : (P6675.ChartLapse.derivativeMatrix D).det=D.det :=
    LinearMap.det_toMatrix' D.toLinearMap
  rw [hd]
  have he : |D.det*A.det*D.det| = |A.det| * (D.det)^2 := by
    rw [abs_mul,abs_mul,← sq_abs D.det]
    ring
  rw [he,Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq_eq_abs]

/-- True native4-volume change of variables; no finite total mass premise.
The test vanishes off the original chi target, not off a substitute region. -/
theorem physicalReadout_chart (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (F : ℝ × E → ℝ) (χ : OpenPartialHomeomorph E E) (hχ : ContDiff ℝ 2 χ)
    (hzero : ∀ x∉χ.target,F (e,x)=0) :
    physicalReadout s hbar GN F e =
      ∫ v in χ.source,
        Real.sqrt |(P6675.ChartLapse.pulledMatrix
          (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v)).det| * F (e,χ v) := by
  rw [physicalReadout_eq_density_integral]
  have hrestrict : (∫ x in χ.target,rho s hbar GN (e,x)*F (e,x)) =
      ∫ x,rho s hbar GN (e,x)*F (e,x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero x hx,mul_zero]
  rw [← hrestrict]
  rw [integral_target_eq_integral_abs_det_fderiv_smul volume
    (fun v _ => (hχ.differentiable (by norm_num) v).hasFDerivAt)]
  apply integral_congr_ae
  exact ae_of_all _ fun v => by
    dsimp only
    rw [density_congruence]
    simp only [rho,P6639.density,C4NativeMetricReconstruction.volumeDensity,smul_eq_mul]
    ring

def numericalLapse (M : P6675.Lapse.M4) : ℝ :=
  Real.sqrt (-(P6675.ChartLapse.a M -
    P6675.ChartLapse.b M ⬝ᵥ ((P6675.ChartLapse.spatial M)⁻¹ *ᵥ P6675.ChartLapse.b M)))

theorem numericalLapse_eq (M : P6675.Lapse.M4) [Invertible (P6675.ChartLapse.spatial M)] :
    numericalLapse M = P6675.Lapse.lapse (P6675.ChartLapse.a M)
      (P6675.ChartLapse.b M) (P6675.ChartLapse.spatial M) := by
  simp only [numericalLapse,P6675.Lapse.lapse,P6675.Lapse.schur,P6675.Lapse.shift,
    Matrix.invOf_eq_nonsing_inv]

def actualMatrix (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (z : ℝ × E) : P6675.Lapse.M4 :=
  P6675.ChartLapse.pulledMatrix
    (P6639.actualField s hbar GN z.1 (fullNormal s hbar GN G hG hGc ((p,z.1),z.2)))
    (fderiv ℝ (fun v => fullNormal s hbar GN G hG hGc ((p,z.1),v)) z.2)
def actualLapse (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (z : ℝ × E) : ℝ := numericalLapse (actualMatrix s hbar GN G hG hGc p z)
def spatialDensity (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (z : ℝ × E) : ℝ :=
  Real.sqrt (P6675.ChartLapse.spatial (actualMatrix s hbar GN G hG hGc p z)).det

/-- Actual lapse correction on the SAME selected chi, including mixed
time/spatial entries and full Dchi. The fixed physical source is unchanged. -/
theorem actual_density_over_lapse (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ)
    (he : |e|≤ P6639.sourceInterval s hbar GN)
    (hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (v : E) (hv : ‖v‖≤ρ) (hρ : 0<ρ) :
    0< actualLapse s hbar GN G hG hGc p (e,v) ∧
      Real.sqrt |(actualMatrix s hbar GN G hG hGc p (e,v)).det| /
        actualLapse s hbar GN G hG hGc p (e,v) =
          spatialDensity s hbar GN G hG hGc p (e,v) := by
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hchart
  have hvχ : v∈χ.source := by
    rw [hsrc,Metric.mem_ball,dist_zero_right]
    linarith
  have hχfun : (χ : E → E)=fun w => fullNormal s hbar GN G hG hGc ((p,e),w) := funext hχH
  have hp := fun w hw => (hspace v hv w hw).2
  obtain ⟨hγ,hn,hu,ho,hd,hproper,hvol⟩ :=
    P6675.ChartLapse.actual_normal_chart_lapse s hbar GN G hG hGc (P6674.atSource p e)
      he χ hχC hι hχH v hvχ hp
  letI := hγ
  have hM : P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN e (χ v))
      (fderiv ℝ χ v) = actualMatrix s hbar GN G hG hGc p (e,v) := by
    simp only [actualMatrix,hχfun,fullNormal,P6674.atSource]
  rw [← numericalLapse_eq] at hn hvol
  simp only [P6674.atSource] at hn hvol
  rw [hM] at hn hvol
  exact ⟨hn,hvol⟩

/-- Pointwise native4-volume equality for an actual lapse-weighted physical
test. The pullback profile is k/N, where k is an ordinary coordinate test.
This theorem derives the induced3-density readout rather than defining it. -/
theorem actual_lapse_weighted_physical_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ)
    (he : |e|≤ P6639.sourceInterval s hbar GN)
    (hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (U : Set ℝ) (heU : e∈U) (k : ℝ × E → ℝ)
    (hks : ∀ v,ρ<‖v‖ → k (e,v)=0) :
    let H : ℝ × E → E := fun z => fullNormal s hbar GN G hG hGc ((p,z.1),z.2)
    let B : Set E := Metric.ball 0 (2*ρ)
    let φ := fun z => k z / actualLapse s hbar GN G hG hGc p z
    physicalReadout s hbar GN (pushTest H U B φ) e =
      ∫ v, k (e,v)*spatialDensity s hbar GN G hG hGc p (e,v) := by
  dsimp only
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hchart
  have hχfun : (χ : E → E)=fun w => fullNormal s hbar GN G hG hGc ((p,e),w) := funext hχH
  have hzero : ∀ x∉χ.target,
      pushTest (fun z => fullNormal s hbar GN G hG hGc ((p,z.1),z.2)) U
        (Metric.ball 0 (2*ρ)) (fun z => k z/actualLapse s hbar GN G hG hGc p z) (e,x)=0 := by
    intro x hx
    unfold pushTest
    split_ifs with hex
    · obtain ⟨v,hv,hvx⟩ := hex.2
      apply False.elim
      apply hx
      change fullNormal s hbar GN G hG hGc ((p,e),v)=x at hvx
      rw [← hvx,← congrFun hχfun v]
      exact χ.map_source (hsrc.symm ▸ hv)
    · rfl
  rw [physicalReadout_chart s hbar GN e _ χ hχC hzero]
  have hpull (v : E) (hv : v∈χ.source) :
      pushTest (fun z => fullNormal s hbar GN G hG hGc ((p,z.1),z.2)) U
        (Metric.ball 0 (2*ρ)) (fun z => k z/actualLapse s hbar GN G hG hGc p z) (e,χ v)=
          k (e,v)/actualLapse s hbar GN G hG hGc p (e,v) := by
    rw [hχfun]
    apply pushTest_pullback _ U _ _ e heU
    · simpa only [hsrc,hχfun] using χ.injOn
    · exact hsrc ▸ hv
  have hpoint (v : E) (hv : v∈χ.source) :
      Real.sqrt |(P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN e (χ v))
        (fderiv ℝ χ v)).det| *
          pushTest (fun z => fullNormal s hbar GN G hG hGc ((p,z.1),z.2)) U
            (Metric.ball 0 (2*ρ)) (fun z => k z/actualLapse s hbar GN G hG hGc p z) (e,χ v)=
              k (e,v)*spatialDensity s hbar GN G hG hGc p (e,v) := by
    rw [hpull v hv]
    by_cases hvr : ‖v‖≤ρ
    · have hvol := (actual_density_over_lapse s hbar GN G hG hGc p e ρ he
        ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ v hvr hρ).2
      have hM : P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN e (χ v))
          (fderiv ℝ χ v)=actualMatrix s hbar GN G hG hGc p (e,v) := by
        simp only [actualMatrix,hχfun]
      rw [hM]
      rw [div_eq_mul_inv] at hvol ⊢
      nlinarith [congrArg (fun a : ℝ => k (e,v)*a) hvol]
    · rw [hks v (lt_of_not_ge hvr),zero_div,mul_zero,zero_mul]
  rw [setIntegral_congr_fun χ.open_source.measurableSet hpoint]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  rw [hsrc,Metric.mem_ball,dist_zero_right] at hv
  rw [hks v (by linarith [le_of_not_gt hv]),zero_mul]

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/ActualLapseTest.fragment.lean -/

/-! P6680 SOURCE ONLY. Append after NativeChartVolume.
Actual C1 applicability of lapse-weighted tests. Only C2 of the SAME normal
family and C1 of the original radius branch are used; no C3 or R'' gate.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651

theorem actualMatrix_C1At (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (z : ℝ × E) (hz : |z.1|< P6639.sourceInterval s hbar GN)
    (i j : P6675.Lapse.I) :
    ContDiffAt ℝ 1 (fun w => actualMatrix s hbar GN G hG hGc p w i j) z := by
  let H := fixedNormal s hbar GN G hG hGc p
  let D : ℝ × E → E →L[ℝ] E := fun w =>
    (fderiv ℝ H w).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hO : IsOpen (sourceStrip s hbar GN) := isOpen_lt continuous_fst.abs continuous_const
  have hH := fixedNormal_C2 s hbar GN G hG hGc p
  have hD : ContDiffOn ℝ 1 D (sourceStrip s hbar GN) :=
    (hH.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞)+1≤2)).clm_comp contDiffOn_const
  have hdeq (w : ℝ × E) (hw : w∈sourceStrip s hbar GN) :
      fderiv ℝ (fun v => fullNormal s hbar GN G hG hGc ((p,w.1),v)) w.2 = D w := by
    have hwc : ContDiffAt ℝ 2 H w := hH.contDiffAt (hO.mem_nhds hw)
    have houter : HasFDerivAt H (fderiv ℝ H w) w :=
      (hwc.differentiableAt (by norm_num)).hasFDerivAt
    have hinner : HasFDerivAt (fun v : E => (w.1,v))
        (ContinuousLinearMap.inr ℝ ℝ E) w.2 := hasFDerivAt_prodMk_right w.1 w.2
    have hd := houter.comp w.2 hinner
    exact hd.fderiv
  have hEntry (a b : Fin 4) : ContDiffAt ℝ 1
      (fun w => P6675.ChartLapse.derivativeMatrix (D w) a b) z := by
    simpa only [P6675.ChartLapse.derivativeMatrix,LinearMap.toMatrix'_apply] using
      (contDiffAt_apply ℝ ℝ a (D z (Pi.single b 1))).comp z
        (((hD.contDiffAt (hO.mem_nhds hz)).clm_apply contDiffAt_const))
  have hA (a b : Fin 4) : ContDiffAt ℝ 1
      (fun w => P6639.actualField s hbar GN w.1 (H w) a b) z := by
    simp only [P6639.actualField,P6619.family,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact contDiffAt_const.add (contDiffAt_fst.mul
      (((P6614.actual_metric_smooth s hbar GN _ _).of_le (by simp)).contDiffAt.comp z
        (P6619.chart.symm.contDiff.contDiffAt.comp z
          ((hH.contDiffAt (hO.mem_nhds hz)).of_le (by norm_num)))))
  have hc : ContDiffAt ℝ 1 (fun w =>
      P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN w.1 (H w)) (D w) i j) z := by
    simp only [P6675.ChartLapse.pulledMatrix,Matrix.submatrix_apply,
      Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffAt.sum (fun b _ => (ContDiffAt.sum (fun a _ =>
      (hEntry a (P6675.ChartLapse.index i)).mul (hA a b))).mul
        (hEntry b (P6675.ChartLapse.index j)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hz] with w hw
  simp only [actualMatrix,hdeq w hw,H,fixedNormal]

section LapseRegularity
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem numericalLapse_C1At (M : Z → P6675.Lapse.M4) (z : Z)
    (hM : ∀ i j,ContDiffAt ℝ 1 (fun w => M w i j) z)
    (hdet : (P6675.ChartLapse.spatial (M z)).det≠0) (hN : 0< numericalLapse (M z)) :
    ContDiffAt ℝ 1 (fun w => numericalLapse (M w)) z := by
  let γ : Z → P6675.Lapse.M3 := fun w => P6675.ChartLapse.spatial (M w)
  have hγ (i j : Fin 3) : ContDiffAt ℝ 1 (fun w => γ w i j) z := hM _ _
  have hd : ContDiffAt ℝ 1 (fun w => (γ w).det) z := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum (fun σ _ => contDiffAt_const.mul
      (contDiffAt_prod (fun i _ => hγ (σ i) i)))
  have hAdj (i j : Fin 3) : ContDiffAt ℝ 1 (fun w => (γ w).adjugate i j) z := by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_three,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',
        Matrix.cons_val_one,Matrix.cons_val_two] <;> fun_prop
  have hInv (i j : Fin 3) : ContDiffAt ℝ 1 (fun w => (γ w)⁻¹ i j) z := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact (hd.inv hdet).mul (hAdj i j)
  have hσ : ContDiffAt ℝ 1 (fun w =>
      -(P6675.ChartLapse.a (M w)-P6675.ChartLapse.b (M w) ⬝ᵥ
        ((γ w)⁻¹ *ᵥ P6675.ChartLapse.b (M w)))) z := by
    simp only [P6675.ChartLapse.a,P6675.ChartLapse.b,dotProduct,Matrix.mulVec]
    exact ((hM _ _).sub (ContDiffAt.sum (fun i _ =>
      (hM _ _).mul (ContDiffAt.sum (fun j _ => (hInv i j).mul (hM _ _)))))).neg
  exact hσ.sqrt (Real.sqrt_pos.mp hN).ne'

end LapseRegularity

/-- C1 of the ACTUAL physical lapse, derived from the earned normal chart
and actual spatial positivity at the point. It is never a supplied field. -/
theorem actualLapse_C1At (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (ρ : ℝ) (hρ : 0<ρ) (z : ℝ × E)
    (hz : |z.1|< P6639.sourceInterval s hbar GN) (hv : ‖z.2‖<ρ)
    (hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p z.1)) :
    ContDiffAt ℝ 1 (actualLapse s hbar GN G hG hGc p) z := by
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hchart
  have hvχ : z.2∈χ.source := by rw [hsrc,Metric.mem_ball,dist_zero_right];linarith
  obtain ⟨hγ,hn,hu,ho,hd,hproper,hvol⟩ :=
    P6675.ChartLapse.actual_normal_chart_lapse s hbar GN G hG hGc (P6674.atSource p z.1)
      hz.le χ hχC hι hχH z.2 hvχ (fun w hw => (hspace z.2 hv.le w hw).2)
  simp only [P6674.atSource] at hγ hn
  letI := hγ
  have hχfun : (χ : E → E)=fun w => fullNormal s hbar GN G hG hGc ((p,z.1),w) := funext hχH
  have hM : P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN z.1 (χ z.2))
      (fderiv ℝ χ z.2)=actualMatrix s hbar GN G hG hGc p z := by
    simp only [actualMatrix,hχfun]
  have hdet := (Matrix.isUnit_det_of_invertible
    (P6675.ChartLapse.spatial (P6675.ChartLapse.pulledMatrix
      (P6639.actualField s hbar GN z.1 (χ z.2)) (fderiv ℝ χ z.2)))).ne_zero
  rw [hM] at hdet
  exact numericalLapse_C1At (actualMatrix s hbar GN G hG hGc p) z
    (actualMatrix_C1At s hbar GN G hG hGc p z hz) hdet
      (actual_density_over_lapse s hbar GN G hG hGc p z.1 ρ hz.le
        ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ z.2 hv.le hρ).1

/-- An actual compact coordinate test divided by the earned physical lapse
is C1 and compact on the ENTIRE source/coordinate carrier. Outside its
compact support it is identically zero, so no false global N>0 is needed. -/
theorem actual_lapse_profile_C1_compact (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (ρ : ℝ) (hρ : 0<ρ) (U : Set ℝ)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (k : ℝ × E → ℝ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (hks : tsupport k ⊆ U ×ˢ Metric.ball 0 ρ) :
    ContDiff ℝ 1 (fun z => k z/actualLapse s hbar GN G hG hGc p z) ∧
      HasCompactSupport (fun z => k z/actualLapse s hbar GN G hG hGc p z) ∧
      tsupport (fun z => k z/actualLapse s hbar GN G hG hGc p z) ⊆ tsupport k := by
  have hs : tsupport (fun z => k z/actualLapse s hbar GN G hG hGc p z) ⊆ tsupport k := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    apply subset_closure
    exact fun hn => hz (by simpa only [hn,zero_div])
  refine ⟨?_,hkc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈tsupport k
  · have hzu := hks hz
    have hv : ‖z.2‖<ρ := by simpa using hzu.2
    exact hk.contDiffAt.div (actualLapse_C1At s hbar GN G hG hGc p ρ hρ z
      (hUs z.1 hzu.1) hv (hchart z.1 hzu.1))
        (actual_density_over_lapse s hbar GN G hG hGc p z.1 ρ (hUs z.1 hzu.1).le
          (hchart z.1 hzu.1) z.2 hv.le hρ).1.ne'
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport k |>.isOpen_compl.mem_nhds hz] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw,zero_div]

theorem spatialDensity_C1At (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (ρ : ℝ) (hρ : 0<ρ) (z : ℝ × E)
    (hz : |z.1|< P6639.sourceInterval s hbar GN) (hv : ‖z.2‖<ρ)
    (hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p z.1)) :
    ContDiffAt ℝ 1 (spatialDensity s hbar GN G hG hGc p) z := by
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hchart
  have hχfun : (χ : E → E)=fun w => fullNormal s hbar GN G hG hGc ((p,z.1),w) := funext hχH
  have hM : P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN z.1 (χ z.2))
      (fderiv ℝ χ z.2)=actualMatrix s hbar GN G hG hGc p z := by
    simp only [actualMatrix,hχfun]
  have hpos := P6675.ChartLapse.spatial_posDef _
    (P6675.ChartLapse.actual_pulled_symmetric s hbar GN z.1 hz.le (χ z.2) (fderiv ℝ χ z.2))
    (P6675.ChartLapse.actual_spatial_pulled_positive s hbar GN G hG hGc
      (P6674.atSource p z.1) χ hχH z.2 (fun w hw => (hspace z.2 hv.le w hw).2))
  have hdpos := hpos.det_pos
  rw [hM] at hdpos
  have hd : ContDiffAt ℝ 1 (fun w =>
      (P6675.ChartLapse.spatial (actualMatrix s hbar GN G hG hGc p w)).det) z := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum (fun σ _ => contDiffAt_const.mul
      (contDiffAt_prod (fun i _ => actualMatrix_C1At s hbar GN G hG hGc p z hz _ _)))
  exact hd.sqrt hdpos.ne'

/-- Consumed actual endpoint: original finite native readout, genuine
physical4-volume, SAME chi change of variables, earned physical lapse, and
the full first source derivative of the induced coordinate-density readout.
k is an ordinary compact C1 smooth test on the actual admitted tube. -/
theorem actual_native_lapse_firstJet_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (ρ : ℝ) (hρ : 0<ρ) (U : Set ℝ) (hU : IsOpen U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (k : ℝ × E → ℝ) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (hks : tsupport k ⊆ U ×ˢ Metric.ball 0 ρ) (e : ℝ) (he : e∈U) :
    let φ := fun z => k z/actualLapse s hbar GN G hG hGc p z
    let F := pushTest (fixedNormal s hbar GN G hG hGc p) U (Metric.ball 0 (2*ρ)) φ
    let V := fun a => ∫ v,k (a,v)*spatialDensity s hbar GN G hG hGc p (a,v)
    Tendsto (fun n => (nativeReadout s hbar GN F n e,deriv (nativeReadout s hbar GN F n) e))
      atTop (𝓝 (V e,deriv V e)) := by
  dsimp only
  let φ := fun z => k z/actualLapse s hbar GN G hG hGc p z
  let F := pushTest (fixedNormal s hbar GN G hG hGc p) U (Metric.ball 0 (2*ρ)) φ
  let V := fun a => ∫ v,k (a,v)*spatialDensity s hbar GN G hG hGc p (a,v)
  obtain ⟨hφ,hφc,hφs⟩ := actual_lapse_profile_C1_compact s hbar GN G hG hGc p ρ hρ U hUs hchart k hk hkc hks
  have hφB : tsupport φ ⊆ U ×ˢ Metric.ball 0 (2*ρ) := by
    intro z hz
    have h := hks (hφs hz)
    exact ⟨h.1,Metric.mem_ball.mpr ((Metric.mem_ball.mp h.2).trans (by linarith))⟩
  obtain ⟨hF,hFc⟩ := actual_pushTest_C1_compact s hbar GN G hG hGc p ρ U hU hUs hchart
    φ hφ hφc hφB
  have heq (a : ℝ) (ha : a∈U) : physicalReadout s hbar GN F a=V a := by
    apply actual_lapse_weighted_physical_return s hbar GN G hG hGc p a ρ hρ
      (hUs a ha).le (hchart a ha) U ha k
    intro v hv
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have h := hks hs
    exact (not_lt_of_ge hv.le) (by simpa using h.2)
  have hger : physicalReadout s hbar GN F =ᶠ[𝓝 e] V := by
    filter_upwards [hU.mem_nhds he] with a ha
    exact heq a ha
  have hlim := nativeReadout_jet_return s hbar GN F hF hFc e (hUs e he)
  rw [heq e he,hger.deriv_eq] at hlim
  exact hlim

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/RescaledSourceJet.fragment.lean -/

/-! P6680 SOURCE ONLY. The ONE compact C1 integration law used for time
tubes, moving-radius volume and boundary shells. It consumes actual density
regularity, never a supplied tube/jet limit. Additional imports:
Calculus.BumpFunction.Normed and MeasureTheory.Integral.Prod.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680

def unitBump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def bump : ℝ → ℝ := unitBump.normed volume
theorem bump_smooth : ContDiff ℝ ∞ bump := unitBump.contDiff_normed
theorem bump_nonnegative (a : ℝ) : 0≤ bump a := unitBump.nonneg_normed a
theorem bump_even (a : ℝ) : bump (-a)=bump a := unitBump.normed_neg a
theorem bump_mass : (∫ a,bump a)=1 := unitBump.integral_normed
theorem bump_support : tsupport bump=Icc (-1 : ℝ) 1 := by
  change tsupport (unitBump.normed volume)=Icc (-1 : ℝ) 1
  rw [unitBump.tsupport_normed_eq]
  ext a
  simp only [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
  rfl
theorem bump_mass_on : (∫ a in Icc (-1 : ℝ) 1,bump a)=1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact bump_mass
  · intro a ha
    exact image_eq_zero_of_notMem_tsupport (bump_support.symm ▸ ha)

section CompactRescaling
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

def rescaled (A : ℝ × (ℝ × Z) → ℝ) (μ : Measure Z) (D : Set Z) (p : ℝ × ℝ) : ℝ :=
  ∫ q in Icc (-1 : ℝ) 1 ×ˢ D, bump q.1 * A (p.1,(p.2*q.1,q.2)) ∂volume.prod μ

/-- Local C1 of the rescaled actual compact-density readout. The density
can be local on its actual positive-domain set. This includes the full
source/shape/Jacobian product derivative with no second radius derivative. -/
theorem rescaled_C1At (A : ℝ × (ℝ × Z) → ℝ)
    (O : Set (ℝ × (ℝ × Z))) (hO : IsOpen O) (hA : ContDiffOn ℝ 1 A O)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] (D : Set Z) (hD : IsCompact D)
    (e : ℝ) (hbase : ∀ z∈D,(e,(0,z))∈O) :
    ContDiffAt ℝ 1 (rescaled A μ D) (e,0) := by
  let L : ((ℝ × ℝ) × (ℝ × Z)) → ℝ × (ℝ × Z) :=
    fun w => (w.1.1,(w.1.2*w.2.1,w.2.2))
  let Ω := L ⁻¹' O
  have hL : ContDiff ℝ 1 L := by unfold L;fun_prop
  have hΩ : IsOpen Ω := hO.preimage hL.continuous
  have hρ : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × (ℝ × Z) =>
      bump w.2.1*A (L w)) Ω :=
    ((bump_smooth.of_le (by simp)).comp (contDiff_snd.fst)).contDiffOn.mul
      (hA.comp hL.contDiffOn (fun _ hz => hz))
  apply P6658Geometry.local_compact_density_integral_C1 _ Ω hΩ hρ (volume.prod μ)
    (Icc (-1 : ℝ) 1 ×ˢ D) (isCompact_Icc.prod hD) (e,0)
  intro q hq
  simpa only [Ω,mem_preimage,L,zero_mul] using hbase q.2 hq.2

/-- VALUE and FIRST SOURCE DERIVATIVE converge together as width tends
to zero. This is ordinary continuity of the earned C1 compact integral;
neither a Lipschitz source derivative nor C3/R'' is used. -/
theorem rescaled_firstJet_limit (A : ℝ × (ℝ × Z) → ℝ)
    (O : Set (ℝ × (ℝ × Z))) (hO : IsOpen O) (hA : ContDiffOn ℝ 1 A O)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] (D : Set Z) (hD : IsCompact D)
    (e : ℝ) (hbase : ∀ z∈D,(e,(0,z))∈O) :
    Tendsto (fun δ : ℝ => (rescaled A μ D (e,δ),
      deriv (fun a => rescaled A μ D (a,δ)) e)) (𝓝 (0 : ℝ))
      (𝓝 (rescaled A μ D (e,0),deriv (fun a => rescaled A μ D (a,0)) e)) := by
  let T := rescaled A μ D
  have hT := rescaled_C1At A O hO hA μ D hD e hbase
  have hDcont : ContinuousAt (fun p => fderiv ℝ T p (1,0)) (e,0) :=
    (hT.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hev : ∀ᶠ δ : ℝ in 𝓝 0,
      deriv (fun a => T (a,δ)) e=fderiv ℝ T (e,δ) (1,0) := by
    have hne : ∀ᶠ p in 𝓝 (e,(0:ℝ)),ContDiffAt ℝ 1 T p := hT.eventually (by norm_num)
    have heval : ContinuousAt (fun δ : ℝ => (e,δ)) 0 :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [heval.preimage_mem_nhds hne] with δ hδ
    change ContDiffAt ℝ 1 T (e,δ) at hδ
    have hd : HasFDerivAt T (fderiv ℝ T (e,δ)) (e,δ) :=
      (hδ.differentiableAt (by norm_num)).hasFDerivAt
    simpa only [Function.comp_def,id_eq] using
      (hd.comp_hasDerivAt e ((hasDerivAt_id e).prodMk (hasDerivAt_const e δ))).deriv
  have hzero : deriv (fun a => T (a,0)) e=fderiv ℝ T (e,0) (1,0) := by
    have hd : HasFDerivAt T (fderiv ℝ T (e,0)) (e,0) :=
      (hT.differentiableAt (by norm_num)).hasFDerivAt
    simpa only [Function.comp_def,id_eq] using
      (hd.comp_hasDerivAt e ((hasDerivAt_id e).prodMk (hasDerivAt_const e (0 : ℝ)))).deriv
  have hlim : Tendsto (fun δ : ℝ => (T (e,δ),fderiv ℝ T (e,δ) (1,0))) (𝓝 0)
      (𝓝 (T (e,0),fderiv ℝ T (e,0) (1,0))) :=
    (hT.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).prodMk_nhds
      (hDcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id))
  have heq : (fun δ : ℝ => (T (e,δ),fderiv ℝ T (e,δ) (1,0))) =ᶠ[𝓝 0]
      (fun δ : ℝ => (T (e,δ),deriv (fun a => T (a,δ)) e)) :=
    hev.mono (fun δ hδ => Prod.ext rfl hδ.symm)
  have hfinal := (tendsto_congr' heq).mp hlim
  simpa only [← hzero] using hfinal

/-- Actual bump normalization identifies the zero-width compact readout.
The product measure is the real volume/product region used after rescaling. -/
theorem rescaled_zero (A : ℝ × (ℝ × Z) → ℝ) (μ : Measure Z)
    (D : Set Z) (hD : IsCompact D) [IsFiniteMeasureOnCompacts μ]
    (e : ℝ) (hc : ContinuousOn (fun z => A (e,(0,z))) D) :
    rescaled A μ D (e,0)=∫ z in D,A (e,(0,z)) ∂μ := by
  simpa only [rescaled,zero_mul,bump_mass_on,one_mul] using
    (setIntegral_prod_mul (μ := volume) (ν := μ) bump
      (fun z => A (e,(0,z))) (Icc (-1 : ℝ) 1) D)

end CompactRescaling
end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/SpatialMollifier.fragment.lean -/

/-! P6680 SOURCE ONLY. Actual smooth fixed-width tests for the moving ball.
The sharp unit ball is smoothed BEFORE native sampling, and returned only
AFTER the native finite limit. All spatial kernels have earned unit mass.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
abbrev Space := P6674.Space
def spatialBump : ContDiffBump (0 : Space) := ⟨1/2,1,by norm_num,by norm_num⟩
def eta : Space → ℝ := spatialBump.normed volume
theorem eta_smooth : ContDiff ℝ ∞ eta := spatialBump.contDiff_normed
theorem eta_nonnegative (z : Space) : 0≤ eta z := spatialBump.nonneg_normed z
theorem eta_mass : (∫ z,eta z)=1 := spatialBump.integral_normed
theorem eta_support : tsupport eta=Metric.closedBall (0 : Space) 1 := spatialBump.tsupport_normed_eq
theorem eta_mass_on : (∫ z in Metric.closedBall (0 : Space) 1,eta z)=1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact eta_mass
  · intro z hz
    exact image_eq_zero_of_notMem_tsupport (eta_support.symm ▸ hz)

def mollifiedBall (σ : ℝ) (z : Space) : ℝ :=
  ∫ y in Metric.closedBall (0 : Space) 1, (σ^3)⁻¹ * eta (σ⁻¹ • (z-y))

theorem mollifiedBall_C1 (σ : ℝ) : ContDiff ℝ 1 (mollifiedBall σ) := by
  have harg : ContDiff ℝ 1 (fun p : Space × Space => σ⁻¹ • (p.1-p.2)) := by fun_prop
  exact P6658Geometry.compact_density_integral_C1
    (fun p : Space × Space => (σ^3)⁻¹*eta (σ⁻¹ • (p.1-p.2)))
    (contDiff_const.mul ((eta_smooth.of_le (by simp)).comp harg))
    volume (Metric.closedBall (0 : Space) 1) (isCompact_closedBall _ _)

theorem mollifiedBall_zero (σ : ℝ) (hσ : 0<σ) (z : Space) (hz : 1+σ<‖z‖) :
    mollifiedBall σ z=0 := by
  rw [mollifiedBall]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
  have hy' : ‖y‖≤1 := by simpa using hy
  have hdist : σ<‖z-y‖ := by
    have hn := norm_add_le (z-y) y
    rw [sub_add_cancel] at hn
    linarith
  have hout : σ⁻¹ • (z-y)∉tsupport eta := by
    rw [eta_support,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hσ)]
    exact not_le.mpr ((one_lt_inv_mul₀ hσ).mpr hdist)
  simp only [image_eq_zero_of_notMem_tsupport hout,mul_zero,Pi.zero_apply]

theorem mollifiedBall_compact (σ : ℝ) (hσ : 0<σ) : HasCompactSupport (mollifiedBall σ) := by
  apply (isCompact_closedBall (0 : Space) (1+σ)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra hn
  exact hz (mollifiedBall_zero σ hσ z (lt_of_not_ge (by simpa using hn)))

/-- The actual affine Jacobian is sigma^3. This identity is valid for
arbitrary scalar C and uses translation invariance plus Haar dilation. -/
theorem spatial_kernel_substitution (σ : ℝ) (hσ : 0<σ) (C : Space → ℝ) (y : Space) :
    (∫ z,(σ^3)⁻¹*eta (σ⁻¹ • (z-y))*C z)=
      ∫ a,eta a*C (y+σ•a) := by
  let f : Space → ℝ := fun z => (σ^3)⁻¹*eta (σ⁻¹•z)*C (z+y)
  have ht : (∫ z,(σ^3)⁻¹*eta (σ⁻¹ • (z-y))*C z)=∫ z,f z := by
    simpa only [f,sub_add_cancel] using integral_sub_right_eq_self f y
  rw [ht]
  have hd := Measure.integral_comp_smul (volume : Measure Space) f σ
  have hdim : Module.finrank ℝ Space=3 := by simp [Space,P6674.Space,P6658.Space,C2GlobalSphere.E3]
  rw [hdim,abs_of_pos (inv_pos.mpr (pow_pos hσ 3)),smul_eq_mul] at hd
  have hinner : (fun a => f (σ•a)) = fun a => (σ^3)⁻¹*(eta a*C (y+σ•a)) := by
    funext a
    simp only [f,smul_smul,inv_mul_cancel₀ hσ.ne',one_smul,add_comm]
    ring
  rw [hinner,integral_const_mul] at hd
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 hσ.ne')) hd.symm

/-- Exact fixed-width smooth-ball readout. It returns to the original ball
indicator through fixed compact translations, before taking any limit. -/
theorem mollifiedBall_pairing (σ : ℝ) (hσ : 0<σ) (C : Space → ℝ) (hC : Continuous C) :
    (∫ z,mollifiedBall σ z*C z)=
      ∫ a in Metric.closedBall (0 : Space) 1,
        eta a*(∫ y in Metric.closedBall (0 : Space) 1,C (y+σ•a)) := by
  let B : Set Space := Metric.closedBall 0 1
  let D : Set Space := Metric.closedBall 0 (1+σ)
  let K : Space × Space → ℝ := fun p => (σ^3)⁻¹*eta (σ⁻¹•(p.1-p.2))*C p.1
  have hK : Continuous K := by
    exact (continuous_const.mul (eta_smooth.continuous.comp
      (continuous_const.smul (continuous_fst.sub continuous_snd)))).mul (hC.comp continuous_fst)
  have hi : IntegrableOn K (D ×ˢ B) :=
    hK.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hout (z y : Space) (hz : z∉D) (hy : y∈B) : K (z,y)=0 := by
    have hzn : 1+σ<‖z‖ := lt_of_not_ge (by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz)
    have hyn : ‖y‖≤1 := by simpa only [B,Metric.mem_closedBall,dist_zero_right] using hy
    have hn := norm_add_le (z-y) y
    rw [sub_add_cancel] at hn
    have hη : eta (σ⁻¹•(z-y))=0 := by
      apply image_eq_zero_of_notMem_tsupport
      rw [eta_support,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hσ)]
      exact not_le.mpr ((one_lt_inv_mul₀ hσ).mpr (by linarith))
    simp only [K,hη,mul_zero,zero_mul]
  have hswap : (∫ z,∫ y in B,K (z,y)) = ∫ y in B,∫ z,K (z,y) := by
    have hleft : (∫ z in D,∫ y in B,K (z,y))=∫ z,∫ y in B,K (z,y) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact integral_eq_zero_of_ae ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono
        (fun y hy => hout z y hz hy))
    have hi' : Integrable K ((volume.restrict D).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact hi
    rw [← hleft,integral_integral_swap hi']
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hout z y hz hy)
  calc
    (∫ z,mollifiedBall σ z*C z) = ∫ z,∫ y in B,K (z,y) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by
        change (∫ y in B,(σ^3)⁻¹*eta (σ⁻¹ • (z-y)))*C z =
          ∫ y in B,((σ^3)⁻¹*eta (σ⁻¹ • (z-y)))*C z
        rw [integral_mul_const])
    _ = ∫ y in B,∫ a,eta a*C (y+σ•a) := by
      rw [hswap]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => spatial_kernel_substitution σ hσ C y)
    _ = ∫ y in B,∫ a in B,eta a*C (y+σ•a) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun a ha => by
          have hz : eta a=0 := image_eq_zero_of_notMem_tsupport
            (show a∉tsupport eta from eta_support.symm ▸ ha)
          simp only [hz,zero_mul])).symm)
    _ = ∫ a in B,eta a*(∫ y in B,C (y+σ•a)) := by
      have hci : IntegrableOn (fun p : Space × Space => eta p.2*C (p.1+σ•p.2)) (B ×ˢ B) :=
        ((eta_smooth.continuous.comp continuous_snd).mul
          (hC.comp (continuous_fst.add (continuous_const.smul continuous_snd)))).continuousOn.integrableOn_compact
            ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      have hci' : Integrable (fun p : Space × Space => eta p.2*C (p.1+σ•p.2))
          ((volume.restrict B).prod (volume.restrict B)) := by
        rw [Measure.prod_restrict]
        exact hci
      rw [integral_integral_swap hci']
      apply integral_congr_ae
      exact ae_of_all _ (fun a => integral_const_mul _ _)

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/SameRadiusGerm.fragment.lean -/

/-! P6680 SOURCE ONLY. Earn one original-label source collar from the
ACCEPTED P6677 joint C1 SAME radius branch. The extension below agrees with
that radius near zero; it is used only to make global compact native tests.
No new physical radius root or smaller label/radius family is selected.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680

theorem same_radius_compact_collar (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (ε ρ : ℝ) (hε : 0<ε) (hρ : 0<ρ)
    (R : P6674.Label × ℝ → ℝ) (hR : ContDiffOn ℝ 1 R (N ×ˢ Ioo (-ε) ε))
    (hR0 : ∀ q∈N,R (q,0)=q.2) (hr : ∀ q∈J,0< q.2 ∧ q.2<ρ) :
    ∃ δ l m : ℝ,0<δ ∧ δ<ε ∧ 0 < l ∧ l < m ∧ m < ρ ∧
      ∀ q∈J,∀ e : ℝ,|e|≤δ → l < R (q,e) ∧ R (q,e) < m := by
  by_cases hne : J.Nonempty
  · obtain ⟨qlo,hqlo,hlo⟩ := hJ.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨qhi,hqhi,hhi⟩ := hJ.exists_isMaxOn hne continuous_snd.continuousOn
    let l := qlo.2/2
    let m := (qhi.2+ρ)/2
    have hl : 0 < l := half_pos (hr qlo hqlo).1
    have hm : m < ρ := by dsimp [m];linarith [(hr qhi hqhi).2]
    have hlm : l < m := by
      have hmin : qlo.2 ≤ qhi.2 := hlo hqhi
      dsimp [l,m]
      linarith [(hr qlo hqlo).1,(hr qhi hqhi).2]
    let O : Set (P6674.Label × ℝ) :=
      {z | z∈N ×ˢ Ioo (-ε) ε ∧ l < R z ∧ R z< m}
    have hO : IsOpen O := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hc := (hR.contDiffAt ((hN.prod isOpen_Ioo).mem_nhds hz.1)).continuousAt
      filter_upwards [(hN.prod isOpen_Ioo).mem_nhds hz.1,
        hc.eventually (Ioi_mem_nhds hz.2.1),hc.eventually (Iio_mem_nhds hz.2.2)] with w hw hlw hmw
      exact ⟨hw,hlw,hmw⟩
    have hJ0 : J ×ˢ ({(0 : ℝ)} : Set ℝ)⊆O := by
      rintro ⟨q,e⟩ ⟨hq,he⟩
      rcases Set.mem_singleton_iff.mp he with rfl
      refine ⟨⟨hJN hq,by constructor <;> linarith⟩,?_,?_⟩
      · rw [hR0 q (hJN hq)]
        have hh : qlo.2 ≤ q.2 := hlo hq
        dsimp [l]
        linarith [(hr qlo hqlo).1]
      · rw [hR0 q (hJN hq)]
        have hh : q.2 ≤ qhi.2 := hhi hq
        dsimp [m]
        linarith [(hr qhi hqhi).2]
    obtain ⟨V,W,hVo,hWo,hJV,h0W,hVW⟩ := generalized_tube_lemma hJ isCompact_singleton hO hJ0
    obtain ⟨a,ha,haW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds (h0W (show (0 : ℝ)∈({0} : Set ℝ) from by simp)))
    let δ := min (a/2) (ε/2)
    have hδ : 0<δ := lt_min (half_pos ha) (half_pos hε)
    refine ⟨δ,l,m,hδ,by dsimp [δ];linarith [min_le_right (a/2) (ε/2)],hl,hlm,hm,?_⟩
    intro q hq e he
    have heW : e∈W := haW (Metric.mem_ball.mpr (by
      rw [Real.dist_eq,sub_zero]
      exact he.trans_lt (by dsimp [δ];linarith [min_le_left (a/2) (ε/2)])))
    exact (hVW ⟨hJV hq,heW⟩).2
  · refine ⟨ε/2,ρ/4,ρ/2,half_pos hε,by linarith,by positivity,by linarith,by linarith,?_⟩
    intro q hq
    exact False.elim (hne ⟨q,hq⟩)

def radiusCutoff (δ : ℝ) (hδ : 0<δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ/2,δ,half_pos hδ,by linarith⟩
def radiusExtension (δ : ℝ) (hδ : 0<δ) (R : ℝ → ℝ) (r : ℝ) (e : ℝ) : ℝ :=
  r+radiusCutoff δ hδ e*(R e-r)
def sourceCutoff (δ : ℝ) (hδ : 0<δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ/8,δ/4,by positivity,by linarith⟩

theorem radiusExtension_C1 (δ ε : ℝ) (hδ : 0<δ) (hδε : δ<ε)
    (R : ℝ → ℝ) (hR : ContDiffOn ℝ 1 R (Ioo (-ε) ε)) (r : ℝ) :
    ContDiff ℝ 1 (radiusExtension δ hδ R r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro e
  by_cases he : e∈tsupport (radiusCutoff δ hδ)
  · have heδ : |e|≤δ := by simpa only [ContDiffBump.tsupport_eq,Metric.mem_closedBall,
      Real.dist_eq,sub_zero,radiusCutoff] using he
    exact contDiffAt_const.add ((radiusCutoff δ hδ).contDiff.contDiffAt.mul
      ((hR.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp (heδ.trans_lt hδε)))).sub contDiffAt_const))
  · apply (contDiffAt_const (c := r)).congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport (radiusCutoff δ hδ) |>.isOpen_compl.mem_nhds he] with a ha
    simp only [radiusExtension,image_eq_zero_of_notMem_tsupport ha,zero_mul,add_zero]

theorem radiusExtension_germ (δ : ℝ) (hδ : 0<δ) (R : ℝ → ℝ) (r : ℝ) :
    radiusExtension δ hδ R r =ᶠ[𝓝 (0 : ℝ)] R := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with e he
  have hβ : radiusCutoff δ hδ e=1 :=
    (radiusCutoff δ hδ).one_of_mem_closedBall (Metric.ball_subset_closedBall he)
  simp only [radiusExtension,hβ,one_mul,add_sub_cancel]

theorem radiusExtension_bounds (δ : ℝ) (hδ : 0<δ) (R : ℝ → ℝ) (r l m : ℝ)
    (hr : l< r ∧ r< m) (hR : ∀ e,|e|≤δ → l < R e ∧ R e < m) (e : ℝ) :
    l< radiusExtension δ hδ R r e ∧ radiusExtension δ hδ R r e< m := by
  by_cases he : e∈tsupport (radiusCutoff δ hδ)
  · have heδ : |e|≤δ := by simpa only [ContDiffBump.tsupport_eq,Metric.mem_closedBall,
      Real.dist_eq,sub_zero,radiusCutoff] using he
    have hβ0 : 0 ≤ radiusCutoff δ hδ e := (radiusCutoff δ hδ).nonneg
    have hβ1 : radiusCutoff δ hδ e ≤ 1 := (radiusCutoff δ hδ).le_one
    have hRe := hR e heδ
    by_cases hβz : radiusCutoff δ hδ e=0
    · simp only [radiusExtension,hβz,zero_mul,add_zero];exact hr
    · have hβp : 0< radiusCutoff δ hδ e := lt_of_le_of_ne hβ0 (Ne.symm hβz)
      have hlo := mul_pos hβp (sub_pos.mpr hRe.1)
      have hhi := mul_pos hβp (sub_pos.mpr hRe.2)
      have hlo' := mul_nonneg (sub_nonneg.mpr hβ1) (sub_nonneg.mpr hr.1.le)
      have hhi' := mul_nonneg (sub_nonneg.mpr hβ1) (sub_nonneg.mpr hr.2.le)
      dsimp only [radiusExtension]
      constructor <;> nlinarith
  · simp only [radiusExtension,image_eq_zero_of_notMem_tsupport he,zero_mul,add_zero]
    exact hr

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/MovingBallTube.fragment.lean -/

/-! P6680 SOURCE ONLY. Actual SAME-R thin tube: finite native first,
then positive time/spatial smoothing widths. The moving map's full R^3
Jacobian and its first source derivative are retained explicitly.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651 P6658Geometry

def merge : (ℝ × Space) ≃L[ℝ] E :=
  (show (ℝ × Space) ≃ₗ[ℝ] E from
    { toFun := fun p => Fin.cons p.1 (fun i => p.2 i)
      invFun := fun v => (v 0,WithLp.toLp 2 (fun i => v i.succ))
      left_inv := by intro p;ext i <;> rfl
      right_inv := by intro v;ext i;exact Fin.cases rfl (fun _ => rfl) i
      map_add' := by intro p q;ext i;exact Fin.cases rfl (fun _ => rfl) i
      map_smul' := by intro a p;ext i;exact Fin.cases rfl (fun _ => rfl) i }).toContinuousLinearEquiv

theorem merge_measurePreserving : MeasurePreserving merge (volume.prod volume) volume := by
  have hsplit := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hprod := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 3))
  have hinv : MeasurePreserving merge.toHomeomorph.toMeasurableEquiv.symm volume (volume.prod volume) := by
    convert hprod.comp hsplit using 1
  exact hinv.symm

theorem integral_merge (f : E → ℝ) : (∫ v,f v)=∫ p : ℝ × Space,f (merge p) :=
  (merge_measurePreserving.integral_comp merge.toHomeomorph.toMeasurableEquiv.measurableEmbedding f).symm

theorem merge_norm_le (τ : ℝ) (z : Space) : ‖merge (τ,z)‖≤ max |τ| ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_max_left _ _
  · exact (PiLp.norm_apply_le z j).trans (le_max_right _ _)

def tubeProfile (α R : ℝ → ℝ) (δ σ : ℝ) (z : ℝ × E) : ℝ :=
  α z.1 * δ⁻¹ * bump ((merge.symm z.2).1/δ) *
    mollifiedBall σ ((R z.1)⁻¹ • (merge.symm z.2).2)

/-- Actual smooth native test at fixed widths. RadiusExtension provides
the global C1 R used here and agrees with the SAME physical radius on the
source cutoff. The only quantitative margins are ordinary compact-domain
margins earned from P6677, not target tube/volume fields. -/
theorem tubeProfile_C1_compact (α R : ℝ → ℝ)
    (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α)
    (hR : ContDiff ℝ 1 R) (l m δ σ ρ : ℝ)
    (hl : 0 < l) (hRm : ∀ e,l < R e ∧ R e < m)
    (hδ : 0<δ) (hσ : 0<σ) (hδρ : δ<ρ) (hmρ : m*(1+σ)<ρ) :
    ContDiff ℝ 1 (tubeProfile α R δ σ) ∧
      HasCompactSupport (tubeProfile α R δ σ) ∧
      tsupport (tubeProfile α R δ σ) ⊆ tsupport α ×ˢ Metric.ball 0 ρ := by
  have hRne (e : ℝ) : R e≠0 := ((hRm e).1.trans' hl).ne'
  have hc : ContDiff ℝ 1 (tubeProfile α R δ σ) := by
    unfold tubeProfile
    exact (((hα.comp contDiff_fst).mul contDiff_const).mul
      ((bump_smooth.of_le (by simp)).comp
        (((merge.symm.contDiff.comp contDiff_snd).fst).div_const δ))).mul
          ((mollifiedBall_C1 σ).comp
            (((hR.comp contDiff_fst).inv (fun z => hRne z.1)).smul
              ((merge.symm.contDiff.comp contDiff_snd).snd)))
  let d := max δ (m*(1+σ))
  have hdρ : d<ρ := max_lt hδρ hmρ
  have hs : support (tubeProfile α R δ σ) ⊆
      tsupport α ×ˢ Metric.closedBall (0 : E) d := by
    intro z hz
    have hαz : α z.1≠0 := by intro h;exact hz (by simp only [tubeProfile,h,zero_mul])
    have hbz : bump ((merge.symm z.2).1/δ)≠0 := by
      intro h;exact hz (by simp only [tubeProfile,h,mul_zero,zero_mul])
    have hβz : mollifiedBall σ ((R z.1)⁻¹•(merge.symm z.2).2)≠0 := by
      intro h;exact hz (by simp only [tubeProfile,h,mul_zero])
    have ht : |(merge.symm z.2).1|≤δ := by
      have h : ((merge.symm z.2).1/δ)∈tsupport bump := subset_closure hbz
      rw [bump_support,mem_Icc] at h
      have hh : |(merge.symm z.2).1/δ|≤1 := abs_le.mpr h
      rw [abs_div,abs_of_pos hδ] at hh
      simpa only [one_mul] using (div_le_iff₀ hδ).mp hh
    have hzR : ‖(merge.symm z.2).2‖≤ m*(1+σ) := by
      have hu : ‖(R z.1)⁻¹•(merge.symm z.2).2‖≤1+σ :=
        le_of_not_gt (fun h => hβz (mollifiedBall_zero σ hσ _ h))
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ((hRm z.1).1.trans' hl))] at hu
      have hmul := mul_le_mul_of_nonneg_left hu ((hRm z.1).1.trans' hl).le
      have hzbound : ‖(merge.symm z.2).2‖≤ R z.1*(1+σ) := by
        simpa only [← mul_assoc,mul_inv_cancel₀ (hRne z.1),one_mul] using hmul
      exact hzbound.trans (mul_le_mul_of_nonneg_right (hRm z.1).2.le (by linarith))
    refine ⟨subset_closure hαz,?_⟩
    have hn := merge_norm_le (merge.symm z.2).1 (merge.symm z.2).2
    rw [merge.apply_symm_apply] at hn
    exact Metric.mem_closedBall.mpr (by
      simpa only [dist_zero_right] using hn.trans (max_le (ht.trans (le_max_left _ _))
        (hzR.trans (le_max_right _ _))))
  have hK := hαc.prod (isCompact_closedBall (0 : E) d)
  have hts := closure_minimal hs hK.isClosed
  refine ⟨hc,hK.of_isClosed_subset (isClosed_tsupport _) hts,?_⟩
  intro z hz
  have h := hts hz
  exact ⟨h.1,Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h.2).trans_lt hdρ)⟩

def movingDensity (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (R : ℝ → ℝ) (z : ℝ × (ℝ × Space)) : ℝ :=
  (R z.1)^3 * spatialDensity s hbar GN G hG hGc p (z.1,merge (z.2.1,R z.1•z.2.2))

def compactTube (A : ℝ × (ℝ × Space) → ℝ) (α : ℝ → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  ∫ q in (Icc (-1 : ℝ) 1 ×ˢ
      (Metric.closedBall (0 : Space) 1 ×ˢ Metric.closedBall (0 : Space) 1)),
    α z.1*bump q.1*eta q.2.1*A (z.1,(z.2.1*q.1,q.2.2+z.2.2•q.2.1))
      ∂volume.prod (volume.prod volume)

/-- Exact time/spatial/Jacobian rescaling of the actual coordinate profile.
R^3 is retained, so equality as a source family retains the full shape term. -/
theorem tubeProfile_rescaling (α R : ℝ → ℝ) (δ σ : ℝ) (hδ : 0<δ) (hσ : 0<σ)
    (A : ℝ × E → ℝ) (e : ℝ) (hA : Continuous (fun v => A (e,v))) (hR : 0< R e) :
    (∫ v,tubeProfile α R δ σ (e,v)*A (e,v))=
      compactTube (fun z => (R z.1)^3*A (z.1,merge (z.2.1,R z.1•z.2.2))) α (e,(δ,σ)) := by
  rw [integral_merge]
  have hi : Integrable (fun z : ℝ × Space => tubeProfile α R δ σ (e,merge z)*A (e,merge z))
      ((volume : Measure ℝ).prod (volume : Measure Space)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have harg : Continuous (fun z : ℝ × Space => (R e)⁻¹ • z.2) := by fun_prop
      simp only [tubeProfile,merge.symm_apply_apply]
      exact (((continuous_const.mul continuous_const).mul
        (bump_smooth.continuous.comp (continuous_fst.div_const δ))).mul
          ((mollifiedBall_C1 σ).continuous.comp harg)).mul (hA.comp merge.continuous)
    · have hb : HasCompactSupport bump := by
        change IsCompact (tsupport bump)
        rw [bump_support]
        exact isCompact_Icc
      have ht : HasCompactSupport (fun τ : ℝ => bump (τ/δ)) := by
        have hcomp := hb.comp_homeomorph (Homeomorph.mulLeft₀ δ⁻¹ (inv_ne_zero hδ.ne'))
        change HasCompactSupport (fun τ : ℝ => bump (δ⁻¹*τ)) at hcomp
        simpa only [div_eq_mul_inv,mul_comm] using hcomp
      have hs : HasCompactSupport (fun z : Space => mollifiedBall σ ((R e)⁻¹•z)) :=
        (mollifiedBall_compact σ hσ).comp_homeomorph
          (Homeomorph.smul (Units.mk0 ((R e)⁻¹) (inv_ne_zero hR.ne')))
      apply (ht.prod hs).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (ht.prod hs).isClosed
      intro z hz
      have htne : bump (z.1/δ)≠0 := by
        intro h
        apply hz
        simp only [tubeProfile,merge.symm_apply_apply,h,mul_zero,zero_mul]
      have hsne : mollifiedBall σ ((R e)⁻¹•z.2)≠0 := by
        intro h
        apply hz
        simp only [tubeProfile,merge.symm_apply_apply,h,mul_zero,zero_mul]
      exact ⟨subset_closure htne,subset_closure hsne⟩
  change (∫ z : ℝ × Space,tubeProfile α R δ σ (e,merge z)*A (e,merge z)
    ∂(volume : Measure ℝ).prod (volume : Measure Space)) = _
  rw [integral_prod _ hi]
  simp only [tubeProfile,merge.symm_apply_apply]
  have hspace (τ : ℝ) :
      (∫ z,mollifiedBall σ ((R e)⁻¹•z)*A (e,merge (τ,z)))=
        (R e)^3*(∫ a in Metric.closedBall (0 : Space) 1,eta a*
          (∫ y in Metric.closedBall (0 : Space) 1,A (e,merge (τ,R e•(y+σ•a))))) := by
    have hd := Measure.integral_comp_smul (volume : Measure Space)
      (fun z => mollifiedBall σ ((R e)⁻¹•z)*A (e,merge (τ,z))) (R e)
    have hdim : Module.finrank ℝ Space=3 := by
      simp [Space,P6674.Space,P6658.Space,C2GlobalSphere.E3]
    simp only [hdim,smul_smul,inv_mul_cancel₀ hR.ne',one_smul,
      abs_of_pos (inv_pos.mpr (pow_pos hR 3)),smul_eq_mul] at hd
    have hp := mollifiedBall_pairing σ hσ (fun z => A (e,merge (τ,R e•z)))
      (hA.comp (merge.continuous.comp
        (continuous_const.prodMk (continuous_const.smul continuous_id))))
    rw [hp] at hd
    have hm := congrArg (fun z : ℝ => (R e)^3*z) hd
    simpa only [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 3 hR.ne'),one_mul] using hm.symm
  simp_rw [mul_assoc,integral_const_mul,hspace]
  have htime (B : ℝ → ℝ) :
      δ⁻¹*(∫ τ,bump (τ/δ)*B τ)=∫ a in Icc (-1 : ℝ) 1,bump a*B (δ*a) := by
    let f : ℝ → ℝ := fun τ => bump (τ/δ)*B τ
    have ht := Measure.integral_comp_mul_left f δ
    have hdiv (a : ℝ) : δ*a/δ=a := by field_simp [hδ.ne']
    simp only [f,hdiv,abs_of_pos (inv_pos.mpr hδ),smul_eq_mul] at ht
    calc
      δ⁻¹*(∫ τ,bump (τ/δ)*B τ) = ∫ a,bump a*B (δ*a) := ht.symm
      _ = ∫ a in Icc (-1 : ℝ) 1,bump a*B (δ*a) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro a ha
        have hz : bump a=0 := image_eq_zero_of_notMem_tsupport
          (by simpa only [bump_support] using ha)
        simp only [hz,zero_mul]
  let Bset : Set Space := Metric.closedBall 0 1
  let K : ℝ × (Space × Space) → ℝ := fun q =>
    α e*(bump q.1*((R e)^3*(eta q.2.1*
      A (e,merge (δ*q.1,R e•(q.2.2+σ•q.2.1))))))
  have harg : Continuous (fun q : ℝ × (Space × Space) =>
      merge (δ*q.1,R e•(q.2.2+σ•q.2.1))) := by
    exact merge.continuous.comp (by fun_prop)
  have hK : Continuous K :=
    continuous_const.mul ((bump_smooth.continuous.comp continuous_fst).mul
      (continuous_const.mul ((eta_smooth.continuous.comp continuous_snd.fst).mul
        (hA.comp harg))))
  have hKi : Integrable K
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod
        ((volume.restrict Bset).prod (volume.restrict Bset))) := by
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact hK.continuousOn.integrableOn_compact
      (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hKinner (a : ℝ) : Integrable (fun p : Space × Space => K (a,p))
      ((volume.restrict Bset).prod (volume.restrict Bset)) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (fun p : Space × Space => K (a,p)) :=
      hK.comp ((continuous_const (y := a)).prodMk continuous_id)
    exact hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hRhs :
      compactTube (fun z => (R z.1)^3*A (z.1,merge (z.2.1,R z.1•z.2.2))) α (e,(δ,σ)) =
        α e*(∫ a in Icc (-1 : ℝ) 1,bump a*((R e)^3*
          ∫ x in Bset,eta x*∫ y in Bset,A (e,merge (δ*a,R e•(y+σ•x))))) := by
    rw [compactTube]
    calc
      _ = ∫ q in (Icc (-1 : ℝ) 1 ×ˢ (Bset ×ˢ Bset)),K q
          ∂volume.prod (volume.prod volume) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun q => by dsimp only [K];ring)
      _ = _ := by
        rw [← Measure.prod_restrict,← Measure.prod_restrict,integral_prod _ hKi]
        have hinner_eq (a : ℝ) :
            (∫ p : Space × Space,K (a,p)
              ∂(volume.restrict Bset).prod (volume.restrict Bset)) =
                ∫ x in Bset,∫ y in Bset,K (a,(x,y)) :=
          integral_prod _ (hKinner a)
        simp_rw [hinner_eq]
        simp only [K]
        simp_rw [integral_const_mul]
  rw [hRhs]
  exact congrArg (fun z : ℝ => α e*z) (htime (fun τ => (R e)^3*
    ∫ a in Bset,eta a*∫ y in Bset,A (e,merge (τ,R e•(y+σ•a)))))

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/CompactTubeEndpoint.fragment.lean -/

/-! P6680 SOURCE ONLY. The value/first-source-jet endpoint for BOTH widths
is the SAME fixed-domain actual moving-ball volume, with no second R jet.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651 P6658Geometry

theorem compactTube_C1At (A : ℝ × (ℝ × Space) → ℝ)
    (O : Set (ℝ × (ℝ × Space))) (hO : IsOpen O) (hA : ContDiffOn ℝ 1 A O)
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α) (e : ℝ)
    (hbase : ∀ y∈Metric.closedBall (0 : Space) 1,(e,(0,y))∈O) :
    ContDiffAt ℝ 1 (compactTube A α) (e,(0,0)) := by
  let L : (ℝ × (ℝ × ℝ)) × (ℝ × (Space × Space)) → ℝ × (ℝ × Space) :=
    fun w => (w.1.1,(w.1.2.1*w.2.1,w.2.2.2+w.1.2.2•w.2.2.1))
  let Ω := L ⁻¹' O
  have hL : ContDiff ℝ 1 L := by unfold L;fun_prop
  have hΩ : IsOpen Ω := hO.preimage hL.continuous
  have hρ : ContDiffOn ℝ 1 (fun w =>
      α w.1.1*bump w.2.1*eta w.2.2.1*A (L w)) Ω := by
    exact ((((hα.comp contDiff_fst.fst).mul
      ((bump_smooth.of_le (by simp)).comp contDiff_snd.fst)).mul
        ((eta_smooth.of_le (by simp)).comp contDiff_snd.snd.fst)).contDiffOn).mul
          (hA.comp hL.contDiffOn (fun _ hz => hz))
  apply P6658Geometry.local_compact_density_integral_C1 _ Ω hΩ hρ
    (volume.prod (volume.prod volume))
    (Icc (-1 : ℝ) 1 ×ˢ (Metric.closedBall (0 : Space) 1 ×ˢ Metric.closedBall (0 : Space) 1))
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))) (e,(0,0))
  intro q hq
  simpa only [Ω,mem_preimage,L,zero_mul,zero_smul,add_zero] using hbase q.2.2 hq.2.2

theorem compactTube_zero (A : ℝ × (ℝ × Space) → ℝ) (α : ℝ → ℝ) (e : ℝ)
    (hA : ContinuousOn (fun y => A (e,(0,y))) (Metric.closedBall (0 : Space) 1)) :
    compactTube A α (e,(0,0))=α e*(∫ y in Metric.closedBall (0 : Space) 1,A (e,(0,y))) := by
  simp only [compactTube,zero_mul,zero_smul,add_zero]
  simp_rw [mul_assoc]
  rw [integral_const_mul,
    setIntegral_prod_mul bump (fun p : Space × Space => eta p.1*A (e,(0,p.2)))
      (Icc (-1 : ℝ) 1) (Metric.closedBall (0 : Space) 1 ×ˢ Metric.closedBall (0 : Space) 1),
    setIntegral_prod_mul eta (fun y : Space => A (e,(0,y)))
      (Metric.closedBall (0 : Space) 1) (Metric.closedBall (0 : Space) 1),
    bump_mass_on,eta_mass_on,one_mul,one_mul]

/-- The TWO smoothing widths are removed together only after the finite
native limit. Compact C1 is enough for the FIRST source derivative. -/
theorem compactTube_firstJet_limit (A : ℝ × (ℝ × Space) → ℝ)
    (O : Set (ℝ × (ℝ × Space))) (hO : IsOpen O) (hA : ContDiffOn ℝ 1 A O)
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α) (e : ℝ)
    (hbase : ∀ y∈Metric.closedBall (0 : Space) 1,(e,(0,y))∈O) :
    Tendsto (fun w : ℝ × ℝ => (compactTube A α (e,w),
      deriv (fun a => compactTube A α (a,w)) e)) (𝓝 (0,0))
      (𝓝 (compactTube A α (e,(0,0)),deriv (fun a => compactTube A α (a,(0,0))) e)) := by
  let T := compactTube A α
  have hc := compactTube_C1At A O hO hA α hα e hbase
  have hdc : ContinuousAt (fun p => fderiv ℝ T p (1,0)) (e,(0,0)) :=
    (hc.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have heq : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,0),
      deriv (fun a => T (a,w)) e=fderiv ℝ T (e,w) (1,0) := by
    have hlocal : ∀ᶠ p in 𝓝 (e,((0:ℝ),0)),ContDiffAt ℝ 1 T p := hc.eventually (by norm_num)
    have heval : ContinuousAt (fun w : ℝ × ℝ => (e,w)) (0,0) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [heval.preimage_mem_nhds hlocal] with w hw
    change ContDiffAt ℝ 1 T (e,w) at hw
    have hd : HasFDerivAt T (fderiv ℝ T (e,w)) (e,w) :=
      (hw.differentiableAt (by norm_num)).hasFDerivAt
    simpa only [Function.comp_def,id_eq] using
      (hd.comp_hasDerivAt e ((hasDerivAt_id e).prodMk (hasDerivAt_const e w))).deriv
  have h0 : deriv (fun a => T (a,(0,0))) e=fderiv ℝ T (e,(0,0)) (1,0) := by
    have hd : HasFDerivAt T (fderiv ℝ T (e,(0,0))) (e,(0,0)) :=
      (hc.differentiableAt (by norm_num)).hasFDerivAt
    simpa only [Function.comp_def,id_eq] using
      (hd.comp_hasDerivAt e ((hasDerivAt_id e).prodMk (hasDerivAt_const e ((0:ℝ),0)))).deriv
  have ht : Tendsto (fun w : ℝ × ℝ => (T (e,w),fderiv ℝ T (e,w) (1,0))) (𝓝 (0,0))
      (𝓝 (T (e,(0,0)),fderiv ℝ T (e,(0,0)) (1,0))) :=
    (hc.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).prodMk_nhds
      (hdc.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id))
  have hpair : (fun w : ℝ × ℝ => (T (e,w),fderiv ℝ T (e,w) (1,0))) =ᶠ[𝓝 (0,0)]
      (fun w : ℝ × ℝ => (T (e,w),deriv (fun a => T (a,w)) e)) :=
    heq.mono (fun w hw => Prod.ext rfl hw.symm)
  have hfinal := (tendsto_congr' hpair).mp ht
  simpa only [← h0] using hfinal

def movingDomain (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (R : ℝ → ℝ) (ρ : ℝ) (U : Set ℝ) : Set (ℝ × (ℝ × Space)) :=
  {z | z.1∈U ∧ ‖merge (z.2.1,R z.1•z.2.2)‖<ρ}

theorem movingDensity_C1 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (R : ℝ → ℝ) (hR : ContDiff ℝ 1 R)
    (ρ : ℝ) (hρ : 0<ρ) (U : Set ℝ) (hU : IsOpen U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) :
    IsOpen (movingDomain s hbar GN R ρ U) ∧
      ContDiffOn ℝ 1 (movingDensity s hbar GN G hG hGc p R) (movingDomain s hbar GN R ρ U) := by
  let L : ℝ × (ℝ × Space) → ℝ × E := fun z => (z.1,merge (z.2.1,R z.1•z.2.2))
  have hL : ContDiff ℝ 1 L := by unfold L;fun_prop
  have hO : IsOpen (movingDomain s hbar GN R ρ U) :=
    (hU.preimage continuous_fst).inter (isOpen_lt ((hL.continuous.snd).norm) continuous_const)
  refine ⟨hO,hO.contDiffOn_iff.2 ?_⟩
  intro z hz
  exact ((hR.contDiffAt.comp z contDiffAt_fst).pow 3).mul
    ((spatialDensity_C1At s hbar GN G hG hGc p ρ hρ (L z)
      (hUs z.1 hz.1) hz.2 (hchart z.1 hz.1)).comp z hL.contDiffAt)

/-- Exact literal return of the zero-time spatial determinant to the
accepted P6677 joint Gram, in its original Coord/EuclideanSpace basis. -/
theorem spatialDensity_zero_actual (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e : ℝ) (he : |e|< P6639.sourceInterval s hbar GN) (y : Space) :
    spatialDensity s hbar GN G hG hGc p (e,merge (0,y)) =
      Real.sqrt (P6674.jointGram s hbar GN G hG hGc ((p,e),y)).det := by
  have hI : merge (0,y)=P6656.euclideanSpatialInsertion y := by ext i;exact Fin.cases rfl (fun _ => rfl) i
  rw [spatialDensity,hI]
  congr 2
  rw [P6674.jointGram_actual s hbar GN G hG hGc p e he y]
  ext i j
  have hC := (P6674.normalEmbedding_C2 s hbar GN G hG hGc p).contDiffAt (x := (e,y))
    ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)
  have hd := (hC.differentiableAt (by norm_num)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right e y)
  let x0 := fullNormal s hbar GN G hG hGc ((p,e),P6656.euclideanSpatialInsertion y)
  let D : E →L[ℝ] E := fderiv ℝ
    (fun v => fullNormal s hbar GN G hG hGc ((p,e),v)) (P6656.euclideanSpatialInsertion y)
  have hd0 : HasFDerivAt (fun v => fullNormal s hbar GN G hG hGc ((p,e),v)) D
      (P6656.euclideanSpatialInsertion y) :=
    (P6656.normalExp_hasFDerivAt s hbar GN G hG hGc (P6674.atSource p e)
      (P6656.euclideanSpatialInsertion y)).differentiableAt.hasFDerivAt
  have hN := hd0.comp y P6656.euclideanSpatialInsertion.hasFDerivAt
  have hNC := P6619.chart.symm.hasFDerivAt.comp y hN
  have hJ := hd.unique hNC
  have hbasis (k : Fin 3) :
      P6656.euclideanSpatialInsertion (P6658.spatialBasis k) =
        P6656.spatialInsertion (Pi.single k 1) := by
    rfl
  have hV (k : Fin 3) :
      spatialJacobian (P6674.normalEmbedding s hbar GN G hG hGc p) (e,y) k =
        P6619.chart.symm (D (P6656.spatialInsertion (Pi.single k 1))) := by
    have hv := congrArg (fun L : Space →L[ℝ] Coord => L (P6658.spatialBasis k)) hJ
    simpa only [spatialJacobian,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply,hbasis] using hv
  change (P6675.ChartLapse.spatial
      (P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN e x0) D)) i j =
    Matrix.toBilin' (P6619.family (P6614.metric s hbar GN) e
      (P6674.normalEmbedding s hbar GN G hG hGc p (e,y)))
        (spatialJacobian (P6674.normalEmbedding s hbar GN G hG hGc p) (e,y) i)
        (spatialJacobian (P6674.normalEmbedding s hbar GN G hG hGc p) (e,y) j)
  rw [← Matrix.toBilin'_single
    (P6675.ChartLapse.spatial
      (P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN e x0) D)) i j,
    P6675.ChartLapse.spatial_pulled_pair,
    ← P6651.actualLowering_raw,P6674.lowering_bilinear_adapter,hV i,hV j]
  rfl


theorem compactTube_zero_original_volume (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (R α : ℝ → ℝ) (e : ℝ)
    (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : ContinuousOn (fun y => movingDensity s hbar GN G hG hGc q.1 R (e,(0,y)))
      (Metric.closedBall (0 : Space) 1)) :
    compactTube (movingDensity s hbar GN G hG hGc q.1 R) α (e,(0,0))=
      α e*P6674.compactVolume s hbar GN G hG hGc ((q,e),R e) := by
  rw [compactTube_zero _ α e hc,P6674.compactVolume]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    simp only [movingDensity,spatialDensity_zero_actual s hbar GN G hG hGc q.1 e he])

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/ActualNativeTubeEndpoint.fragment.lean -/

/-! P6680 SOURCE ONLY. Consumed original endpoint, not a coordinate-only
surrogate: every fixed positive width uses the original P6639 native cell
sum, then the SAME actual physical4-volume, then its earned lapse correction.
The accepted SAME-R fixed-volume identity is an INPUT already proved by
P6677; no native4-volume, quadrature, lapse or tube limit is a supplied field.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651 P6658Geometry

theorem spatialDensity_fixed_continuous (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e : ℝ) (he : |e|< P6639.sourceInterval s hbar GN) :
    Continuous (fun v => spatialDensity s hbar GN G hG hGc p (e,v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hd : ContDiffAt ℝ 1 (fun z : ℝ × E =>
      (P6675.ChartLapse.spatial (actualMatrix s hbar GN G hG hGc p z)).det) (e,v) := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum (fun σ _ => contDiffAt_const.mul
      (contDiffAt_prod (fun i _ => actualMatrix_C1At s hbar GN G hG hGc p (e,v) he _ _)))
  exact hd.continuousAt.sqrt.comp (continuous_const.prodMk continuous_id).continuousAt

def nativeTubeTest (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (ρ : ℝ) (U : Set ℝ) (α R : ℝ → ℝ) (δ σ : ℝ) : ℝ × E → ℝ :=
  pushTest (fixedNormal s hbar GN G hG hGc p) U (Metric.ball 0 (2*ρ))
    (fun z => tubeProfile α R δ σ z/actualLapse s hbar GN G hG hGc p z)

def originalVolume (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (R : ℝ → ℝ) (e : ℝ) : ℝ :=
  gramVolume (actualGram (P6614.metric s hbar GN)
    (P6658Geometry.radiusEmbedding (P6674.normalEmbedding s hbar GN G hG hGc q.1) R q.2)) q.2 e
def referenceVolume (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) : ℝ :=
  gramVolume (actualGram (P6614.metric s hbar GN)
    (P6674.normalEmbedding s hbar GN G hG hGc q.1)) q.2 0

/-- Original V2.C4 / P6609 §5 finite-first, widths-second VALUE and FIRST
physical-source-derivative return. q is arbitrary in the original compact
label family. R0 is its already constructed SAME P6677 branch; R is only its
global test extension, equal on a source germ. Alpha equals one on that germ.
All source/shape/Jacobian factors are carried by movingDensity and the
actual native test; the entire original cells/sites remain in nativeReadout.
-/
theorem actual_native_tube_volume_firstJet
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (hr : 0< q.2) (ρ : ℝ) (hρ : 0<ρ)
    (U : Set ℝ) (hU : IsOpen U) (h0U : (0 : ℝ)∈U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (R0 : ℝ → ℝ) (hR0 : ContDiffOn ℝ 1 R0 U)
    (hfixed : ∀ᶠ e in 𝓝 (0 : ℝ),originalVolume s hbar GN G hG hGc q R0 e=
      referenceVolume s hbar GN G hG hGc q)
    (R : ℝ → ℝ) (hR : ContDiff ℝ 1 R) (hRR : R =ᶠ[𝓝 (0 : ℝ)] R0)
    (l m : ℝ) (hl : 0 < l) (hmρ : m < ρ) (hRm : ∀ e,l < R e ∧ R e < m)
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α)
    (hαU : tsupport α⊆U) (hα1 : α =ᶠ[𝓝 (0 : ℝ)] fun _ => 1) :
    let A := movingDensity s hbar GN G hG hGc q.1 R
    let T := compactTube A α
    (∀ δ σ : ℝ,0<δ → δ<ρ → 0<σ → m*(1+σ)<ρ →
      Tendsto (fun n =>
        (nativeReadout s hbar GN (nativeTubeTest s hbar GN G hG hGc q.1 ρ U α R δ σ) n 0,
          deriv (nativeReadout s hbar GN (nativeTubeTest s hbar GN G hG hGc q.1 ρ U α R δ σ) n) 0))
          atTop (𝓝 (T (0,(δ,σ)),deriv (fun e => T (e,(δ,σ))) 0))) ∧
      Tendsto (fun w : ℝ × ℝ => (T (0,w),deriv (fun e => T (e,w)) 0)) (𝓝 (0,0))
        (𝓝 (referenceVolume s hbar GN G hG hGc q,0)) := by
  dsimp only
  let A := movingDensity s hbar GN G hG hGc q.1 R
  let T := compactTube A α
  let O := movingDomain s hbar GN R ρ U
  obtain ⟨hO,hAc⟩ := movingDensity_C1 s hbar GN G hG hGc q.1 R hR ρ hρ U hU hUs hchart
  have hbase (e : ℝ) (he : e∈U) (y : Space) (hy : y∈Metric.closedBall 0 1) :
      (e,(0,y))∈O := by
    refine ⟨he,?_⟩
    have hn := merge_norm_le (0 : ℝ) (R e•y)
    have hy' : ‖y‖≤1 := by simpa using hy
    have hRp : 0< R e := hl.trans (hRm e).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hRp] at hn
    exact hn.trans_lt (max_lt (by simpa using hρ)
      ((mul_le_of_le_one_right hRp.le hy').trans_lt ((hRm e).2.trans hmρ)))
  have hAz (e : ℝ) (he : e∈U) :
      ContinuousOn (fun y => A (e,(0,y))) (Metric.closedBall (0 : Space) 1) := by
    intro y hy
    have hcont : ContinuousAt A (e,(0,y)) :=
      (hAc.contDiffAt (hO.mem_nhds (hbase e he y hy))).continuousAt
    have heval : ContinuousAt (fun z : Space => (e,((0 : ℝ),z))) y :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
    exact (ContinuousAt.comp (f := fun z : Space => (e,((0 : ℝ),z)))
      (x := y) hcont heval).continuousWithinAt
  have hW : (fun e => P6674.compactVolume s hbar GN G hG hGc ((q,e),R e)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => referenceVolume s hbar GN G hG hGc q := by
    filter_upwards [hfixed,hRR,hU.mem_nhds h0U] with e hf hrr he
    rw [hrr,← P6674.compactVolume_physical s hbar GN G hG hGc q R0 e hr (hUs e he)
      (hR0.contDiffAt (hU.mem_nhds he)) (by rw [← hrr];exact (hl.trans (hRm e).1).le)]
    exact hf
  have hT0 : (fun e => T (e,(0,0))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => referenceVolume s hbar GN G hG hGc q := by
    filter_upwards [hW,hα1,hU.mem_nhds h0U] with e hw hαe he
    dsimp only [T,A]
    rw [compactTube_zero_original_volume s hbar GN G hG hGc q R α e (hUs e he) (hAz e he),
      hαe,one_mul,hw]
  constructor
  · intro δ σ hδ hδρ hσ hσρ
    obtain ⟨hk,hkc,hks⟩ := tubeProfile_C1_compact α R hα hαc hR l m δ σ ρ hl hRm
      hδ hσ hδρ hσρ
    have hksU : tsupport (tubeProfile α R δ σ)⊆U ×ˢ Metric.ball 0 ρ :=
      fun z hz => ⟨hαU (hks hz).1,(hks hz).2⟩
    have hn := actual_native_lapse_firstJet_return s hbar GN G hG hGc q.1 ρ hρ U hU hUs hchart
      (tubeProfile α R δ σ) hk hkc hksU 0 h0U
    have heq : (fun e => ∫ v,tubeProfile α R δ σ (e,v)*
        spatialDensity s hbar GN G hG hGc q.1 (e,v)) =ᶠ[𝓝 (0 : ℝ)]
          fun e => T (e,(δ,σ)) := by
      filter_upwards [hU.mem_nhds h0U] with e he
      exact tubeProfile_rescaling α R δ σ hδ hσ
        (spatialDensity s hbar GN G hG hGc q.1) e
        (spatialDensity_fixed_continuous s hbar GN G hG hGc q.1 e (hUs e he))
        (hl.trans (hRm e).1)
    simpa only [nativeTubeTest,heq.self_of_nhds,heq.deriv_eq] using hn
  · have ht := compactTube_firstJet_limit A O hO hAc α hα 0 (hbase 0 h0U)
    have hv0 : compactTube A α (0,(0,0)) = referenceVolume s hbar GN G hG hGc q :=
      hT0.self_of_nhds
    have hd0 : deriv (fun e => compactTube A α (e,(0,0))) 0 = 0 := by
      simpa only [deriv_const] using hT0.deriv_eq
    rw [hv0,hd0] at ht
    exact ht

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/SelectedBranchReturn.fragment.lean -/

/-! P6680 SOURCE ONLY. Final SAME-selected-branch adapter. All geometric
inputs below are literal outputs of the accepted P6677 compact normal ball
theorem; the source collar/test extension is now constructed, not supplied.
No second existential G, chart or physical volume root is selected.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651

def TubeReturn (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (ρ m : ℝ) (U : Set ℝ) (α R : ℝ → ℝ) : Prop :=
  let A := movingDensity s hbar GN G hG hGc q.1 R
  let T := compactTube A α
  (∀ δ σ : ℝ,0<δ → δ<ρ → 0<σ → m*(1+σ)<ρ →
    Tendsto (fun n =>
      (nativeReadout s hbar GN (nativeTubeTest s hbar GN G hG hGc q.1 ρ U α R δ σ) n 0,
        deriv (nativeReadout s hbar GN (nativeTubeTest s hbar GN G hG hGc q.1 ρ U α R δ σ) n) 0))
      atTop (𝓝 (T (0,(δ,σ)),deriv (fun e => T (e,(δ,σ))) 0))) ∧
    Tendsto (fun w : ℝ × ℝ => (T (0,w),deriv (fun e => T (e,w)) 0)) (𝓝 (0,0))
      (𝓝 (referenceVolume s hbar GN G hG hGc q,0))

/-- The native return for EVERY original compact label, from the SAME
already selected G/rho/R0. Native cells and all finite sites remain literal
P6639 data. TubeReturn is a conclusion proved here, never a premise field.
The fixed-volume premise is exactly the accepted induced-volume conclusion,
not a native4-volume or tube assumption. -/
theorem same_selected_branch_native_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (ε : ℝ) (hε : 0<ε)
    (hεs : ε≤ P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e,|e|≤ P6639.sourceInterval s hbar GN →
      P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (hr : ∀ q∈J,0< q.2 ∧ q.2<ρ)
    (R0 : P6674.Label × ℝ → ℝ) (hR0 : ContDiffOn ℝ 1 R0 (N ×ˢ Ioo (-ε) ε))
    (hR00 : ∀ q∈N,R0 (q,0)=q.2)
    (hfixed : ∀ q∈J,∀ e∈Ioo (-ε) ε,
      originalVolume s hbar GN G hG hGc q (fun a => R0 (q,a)) e=
        referenceVolume s hbar GN G hG hGc q) :
    ∃ (δ l m : ℝ) (hδ : 0<δ),δ<ε ∧ 0 < l ∧ l < m ∧ m < ρ ∧
      ∀ q∈J,
        (∀ e,l< radiusExtension δ hδ (fun a => R0 (q,a)) q.2 e ∧
          radiusExtension δ hδ (fun a => R0 (q,a)) q.2 e< m) ∧
        TubeReturn s hbar GN G hG hGc q ρ m (Ioo (-ε) ε)
          (sourceCutoff δ hδ) (radiusExtension δ hδ (fun e => R0 (q,e)) q.2) := by
  obtain ⟨δ,l,m,hδ,hδε,hl,hlm,hmρ,hcollar⟩ :=
    same_radius_compact_collar J N hJ hN hJN ε ρ hε hρ R0 hR0 hR00 hr
  refine ⟨δ,l,m,hδ,hδε,hl,hlm,hmρ,?_⟩
  intro q hq
  let Rq : ℝ → ℝ := fun e => R0 (q,e)
  let R := radiusExtension δ hδ Rq q.2
  let α : ℝ → ℝ := sourceCutoff δ hδ
  have hRq : ContDiffOn ℝ 1 Rq (Ioo (-ε) ε) :=
    hR0.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun e he => ⟨hJN hq,he⟩)
  have hR : ContDiff ℝ 1 R := radiusExtension_C1 δ ε hδ hδε Rq hRq q.2
  have hRbounds (e : ℝ) : l < R e ∧ R e < m := by
    apply radiusExtension_bounds δ hδ Rq q.2 l m
    · simpa only [Rq,hR00 q (hJN hq)] using hcollar q hq 0 (by simp [hδ.le])
    · exact hcollar q hq
  have hαC : ContDiff ℝ 1 α := (sourceCutoff δ hδ).contDiff
  have hαc : HasCompactSupport α := (sourceCutoff δ hδ).hasCompactSupport
  have hαU : tsupport α⊆Ioo (-ε) ε := by
    intro e he
    have heδ : |e|≤δ/4 := by
      simpa only [α,ContDiffBump.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero,
        sourceCutoff] using he
    exact abs_lt.mp (heδ.trans_lt (by linarith))
  have hα1 : α =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0<δ/8 by positivity)] with e he
    exact (sourceCutoff δ hδ).one_of_mem_closedBall (Metric.ball_subset_closedBall he)
  refine ⟨hRbounds,?_⟩
  apply actual_native_tube_volume_firstJet s hbar GN G hG hGc q (hr q hq).1 ρ hρ
    (Ioo (-ε) ε) isOpen_Ioo (by constructor <;> linarith)
    (fun e he => (abs_lt.mpr he).trans_le hεs)
    (fun e he => hchart q hq e ((abs_lt.mpr he).trans_le hεs).le)
    Rq hRq ?_ R hR (radiusExtension_germ δ hδ Rq q.2) l m hl hmρ hRbounds
      α hαC hαc hαU hα1
  filter_upwards [Ioo_mem_nhds (by linarith : -ε<(0 : ℝ)) hε] with e he
  exact hfixed q hq e he

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/CompactUniformNative.fragment.lean -/

/-! P6680 SOURCE ONLY. Compact-uniform original native sampler return.
This is part of the SAME endpoint: one stage N is chosen BEFORE every
original compact center/frame/radius label. No uniform native limit is a
record input. Applicability is joint continuity of the TWO actual compact
test columns, earned by the relative parametric inverse argument below.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680

section UniformSampler
variable {P : Type*} [MetricSpace P] [CompactSpace P]

/-- Uniform continuity on ONE actual compact parameter/coordinate product
earns one N for all labels. a is the actual density or its source derivative;
F is the actual test value or first source derivative at source zero. -/
theorem sampled_product_uniform (a : E → ℝ) (ha : Continuous a)
    (F : P × E → ℝ) (hF : Continuous F) (r : ℝ)
    (hs : ∀ p x,r<‖x‖ → F (p,x)=0) :
    ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,∀ p : P,
      |(∫ x in P6639.stage n,a x*F (p,P6639.sampler n x))-
        (∫ x,a x*F (p,x))|<ε := by
  intro ε hε
  let R := max r 0
  let C : Set E := Metric.closedBall 0 (R+2)
  let W : Set E := Metric.closedBall 0 (R+3)
  have hCc : IsCompact C := isCompact_closedBall _ _
  have hWc : IsCompact W := isCompact_closedBall _ _
  let ν : Measure E := volume.restrict C
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using (hCc.measure_lt_top (μ := volume))⟩
  obtain ⟨A,hA⟩ := hCc.exists_bound_of_continuousOn ha.continuousOn
  let M := max A 0
  let B := M*volume.real C
  have hB : 0≤ B := mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
  let η := ε/(1+B)
  have hη : 0<η := div_pos hε (by linarith)
  have hu : UniformContinuousOn F ((univ : Set P) ×ˢ W) :=
    (isCompact_univ.prod hWc).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨d,hd,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  have htail : ∀ᶠ n : ℕ in atTop,
      C⊆P6639.stage n ∧ P6639.mesh n< min 1 d := by
    filter_upwards [eventually_ball_in_stage (R+2),
      native_mesh_tendsto.eventually (gt_mem_nhds
        (show (0 : ℝ)< min 1 d from lt_min (by norm_num) hd))] with n hn hm
    exact ⟨hn,hm⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp htail
  refine ⟨N,?_⟩
  intro n hn p
  have hnc := (hN n hn).1
  have hnm := (hN n hn).2
  have hlocal : (∫ x in P6639.stage n,a x*F (p,P6639.sampler n x))=
      ∫ x in C,a x*F (p,P6639.sampler n x) := by
    rw [← integral_indicator (s := P6639.stage n)
      (show MeasurableSet (P6639.stage n) from Metric.isClosed_closedBall.measurableSet),
      ← integral_indicator (s := C) hCc.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      by_cases hxC : x∈C
      · simp only [indicator_of_mem hxC,indicator_of_mem (hnc hxC)]
      · by_cases hxs : x∈P6639.stage n
        · have hz : F (p,P6639.sampler n x)=0 := by
            apply hs
            by_contra hq
            have hq' : ‖P6639.sampler n x‖≤ r := le_of_not_gt hq
            have hdist := P6639.sampler_close n x hxs
            have ht := norm_add_le (x-P6639.sampler n x) (P6639.sampler n x)
            rw [sub_add_cancel,norm_sub_rev] at ht
            apply hxC
            have hxnorm : ‖x‖≤ R+2 := by dsimp [R];linarith [lt_of_lt_of_le hnm (min_le_left 1 d),le_max_left r 0]
            simpa only [C,Metric.mem_closedBall,dist_zero_right] using hxnorm
          simp only [indicator_of_mem hxs,indicator_of_notMem hxC,hz,mul_zero]
        · simp only [indicator_of_notMem hxs,indicator_of_notMem hxC])
  have htarget : (∫ x in C,a x*F (p,x))=∫ x,a x*F (p,x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hs p x (by
      have hh : R+2<‖x‖ := lt_of_not_ge (by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx)
      dsimp [R] at hh
      linarith [le_max_left r 0]),mul_zero]
  have hclose (x : E) (hx : x∈C) : |F (p,P6639.sampler n x)-F (p,x)|<η := by
    have hxnorm : ‖x‖≤ R+2 := by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx
    have hdist := P6639.sampler_close n x (hnc hx)
    have hqnorm : ‖P6639.sampler n x‖≤ R+3 := by
      have ht := norm_add_le (P6639.sampler n x-x) x
      rw [sub_add_cancel] at ht
      linarith [lt_of_lt_of_le hnm (min_le_left 1 d)]
    exact hmod (p,P6639.sampler n x) ⟨mem_univ _,by simpa only [W,Metric.mem_closedBall,dist_zero_right] using hqnorm⟩
      (p,x) ⟨mem_univ _,by simpa only [W,Metric.mem_closedBall,dist_zero_right] using hxnorm.trans (by linarith)⟩
      (by simpa only [Prod.dist_eq,dist_self,dist_eq_norm,
        max_eq_right (norm_nonneg (P6639.sampler n x-x))] using
        hdist.trans_lt (lt_of_lt_of_le hnm (min_le_right 1 d)))
  have hmeas : AEStronglyMeasurable (fun x => a x*F (p,P6639.sampler n x)) volume :=
    (ha.measurable.mul
      (((hF.comp ((continuous_const (y := p)).prodMk continuous_id)).measurable).comp
        (P6639.sampler n).measurable)).aestronglyMeasurable
  obtain ⟨K,hK⟩ := (isCompact_univ.prod hWc).exists_bound_of_continuousOn hF.continuousOn
  have hi1 : IntegrableOn (fun x => a x*F (p,P6639.sampler n x)) C := by
    apply Measure.integrableOn_of_bounded hCc.measure_lt_top.ne hmeas
    filter_upwards [ae_restrict_mem hCc.measurableSet] with x hx
    have hxnorm : ‖x‖≤ R+2 := by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx
    have hdist := P6639.sampler_close n x (hnc hx)
    have hqn : ‖P6639.sampler n x‖≤ R+3 := by
      have ht := norm_add_le (P6639.sampler n x-x) x
      rw [sub_add_cancel] at ht
      linarith [lt_of_lt_of_le hnm (min_le_left 1 d)]
    rw [norm_mul]
    exact mul_le_mul ((hA x hx).trans (le_max_left _ _))
      ((hK _ ⟨mem_univ _,by simpa only [W,Metric.mem_closedBall,dist_zero_right] using hqn⟩).trans
        (le_max_left K 0)) (norm_nonneg _) (le_max_right _ _)
  have hi0 : IntegrableOn (fun x => a x*F (p,x)) C :=
    (ha.mul (hF.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact hCc
  rw [hlocal,← htarget,← integral_sub hi1 hi0]
  have hb : ∀ᵐ x ∂ν,‖a x*F (p,P6639.sampler n x)-a x*F (p,x)‖≤ M*η := by
    filter_upwards [ae_restrict_mem hCc.measurableSet] with x hx
    rw [← mul_sub,norm_mul]
    exact mul_le_mul ((hA x hx).trans (le_max_left _ _))
      (by simpa only [Real.norm_eq_abs] using (hclose x hx).le) (norm_nonneg _) (le_max_right _ _)
  have hi := norm_integral_le_of_norm_le_const (μ := ν) hb
  have hstrict : (M*η)*volume.real C<ε := by
    have hden : 0<1+B := by linarith
    calc
      (M*η)*volume.real C = η*B := by dsimp only [B];ring
      _ < η*(1+B) := mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε := div_mul_cancel₀ ε hden.ne' 
  have hle : |∫ x in C,a x*F (p,P6639.sampler n x)-a x*F (p,x)| ≤
      (M*η)*volume.real C := by
    simpa only [Real.norm_eq_abs,ν,measureReal_restrict_apply_univ] using hi
  exact hle.trans_lt hstrict

private theorem sampled_product_integrable (a b : E → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hbc : HasCompactSupport b) (n : ℕ) :
    IntegrableOn (fun x => a x*b (P6639.sampler n x)) (P6639.stage n) := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : E) ((n : ℝ)+10)).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B,hB⟩ := hbc.exists_bound_of_continuousOn hb.continuousOn
  apply Measure.integrableOn_of_bounded (isCompact_closedBall (0 : E) ((n : ℝ)+10)).measure_lt_top.ne
    (ha.measurable.mul (hb.measurable.comp (P6639.sampler n).measurable)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
  rw [norm_mul]
  have hbx : ‖b (P6639.sampler n x)‖ ≤ max B 0 := by
    by_cases hz : b (P6639.sampler n x)=0
    · simpa only [hz,norm_zero] using (le_max_right B 0)
    · exact (hB _ (subset_closure hz)).trans (le_max_left B 0)
  exact mul_le_mul ((hA x hx).trans (le_max_left A 0)) hbx
    (norm_nonneg _) (le_max_right A 0)

/-- One N BEFORE every compact label, for both original native value and
first physical-source derivative. The hypotheses are joint compact-test
regularity, NOT convergence or a target-valued native readout field. -/
theorem nativeReadout_compact_uniform_firstJet
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (F : P → ℝ × E → ℝ) (hF : ∀ p,ContDiff ℝ 1 (F p))
    (hFc : ∀ p,HasCompactSupport (F p))
    (hF0 : Continuous (fun z : P × E => F z.1 (0,z.2)))
    (hF1 : Continuous (fun z : P × E => sourcePartial (F z.1) (0,z.2)))
    (r : ℝ) (hs0 : ∀ p x,r<‖x‖ → F p (0,x)=0)
    (hs1 : ∀ p x,r<‖x‖ → sourcePartial (F p) (0,x)=0) :
    ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n≥N,∀ p : P,
      |nativeReadout s hbar GN (F p) n 0-physicalReadout s hbar GN (F p) 0|<ε ∧
      |deriv (nativeReadout s hbar GN (F p) n) 0-
        deriv (physicalReadout s hbar GN (F p)) 0|<ε := by
  intro ε hε
  have he : |(0 : ℝ)|< P6639.sourceInterval s hbar GN := by
    simpa using P6639.sourceInterval_positive s hbar GN
  have hr0 : Continuous (fun x => rho s hbar GN (0,x)) :=
    (rho_continuous s hbar GN).comp (continuous_const.prodMk continuous_id)
  have hr1 : Continuous (fun x => sourcePartial (rho s hbar GN) (0,x)) :=
    continuous_iff_continuousAt.mpr (fun x =>
      ((rhoPartial_continuousOn s hbar GN).continuousAt
        ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)).comp
          (continuous_const.prodMk continuous_id).continuousAt)
  obtain ⟨N0,hN0⟩ := sampled_product_uniform _ hr0 _ hF0 r hs0 ε hε
  obtain ⟨N1,hN1⟩ := sampled_product_uniform _ hr1 _ hF0 r hs0 (ε/2) (half_pos hε)
  obtain ⟨N2,hN2⟩ := sampled_product_uniform _ hr0 _ hF1 r hs1 (ε/2) (half_pos hε)
  refine ⟨max N0 (max N1 N2),?_⟩
  intro n hn p
  have hn0 := (le_max_left N0 (max N1 N2)).trans hn
  have hn1 := (le_max_left N1 N2).trans ((le_max_right N0 (max N1 N2)).trans hn)
  have hn2 := (le_max_right N1 N2).trans ((le_max_right N0 (max N1 N2)).trans hn)
  have hb0 := hN0 n hn0 p
  have hb1 := hN1 n hn1 p
  have hb2 := hN2 n hn2 p
  have h0c := fixedSource_compact (F p) (hFc p) 0
  have h1c := fixedSource_compact _ (sourcePartial_compact (F p) (hFc p)) 0
  have h0cont : Continuous (fun x : E => F p (0,x)) :=
    hF0.comp ((continuous_const (y := p)).prodMk continuous_id)
  have h1cont : Continuous (fun x : E => sourcePartial (F p) (0,x)) :=
    hF1.comp ((continuous_const (y := p)).prodMk continuous_id)
  have hi1 := sampled_product_integrable _ _ hr1 h0cont h0c n
  have hi2 := sampled_product_integrable _ _ hr0 h1cont h1c n
  have hj1 : Integrable
      (fun x : E => sourcePartial (rho s hbar GN) (0,x)*F p (0,x)) volume :=
    (hr1.mul h0cont).integrable_of_hasCompactSupport h0c.mul_left
  have hj2 : Integrable
      (fun x : E => rho s hbar GN (0,x)*sourcePartial (F p) (0,x)) volume :=
    (hr0.mul h1cont).integrable_of_hasCompactSupport h1c.mul_left
  have hdp := physicalReadout_hasDerivAt s hbar GN (F p) (hF p)
    (Prod.snd '' tsupport (F p)) ((hFc p).image continuous_snd) 0 he
      (Eventually.of_forall (fun a x hx => by
        by_contra hz
        exact hx ⟨(a,x),subset_closure hz,rfl⟩))
  refine ⟨?_,?_⟩
  · simpa only [nativeReadout_eq_sampled_integral s hbar GN (F p) (hF p).continuous,
      physicalReadout_eq_density_integral] using hb0
  · rw [(nativeReadout_hasDerivAt s hbar GN (F p) (hF p) n 0 he).deriv,hdp.deriv,
      sampledJet,physicalJet,integral_add hi1 hi2,integral_add hj1 hj2]
    have htri := norm_add_le
      ((∫ x in P6639.stage n,sourcePartial (rho s hbar GN) (0,x)*F p (0,P6639.sampler n x))-
        ∫ x,sourcePartial (rho s hbar GN) (0,x)*F p (0,x))
      ((∫ x in P6639.stage n,rho s hbar GN (0,x)*sourcePartial (F p) (0,P6639.sampler n x))-
        ∫ x,rho s hbar GN (0,x)*sourcePartial (F p) (0,x))
    simp only [Real.norm_eq_abs] at htri
    convert lt_of_le_of_lt htri (add_lt_add hb1 hb2) using 1 <;> congr 1 <;> ring

end UniformSampler
end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/JointProfileRegularity.fragment.lean -/

/-! P6680 SOURCE ONLY. The joint label/source applicability needed by the
compact-uniform native estimate. C2 full normalExp gives C1 of its actual
Gram in ALL labels, with no source derivative of order two for R.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651

def labelNormal (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (P6674.Label × ℝ) × E) : E := fullNormal s hbar GN G hG hGc ((z.1.1.1,z.1.2),z.2)
def labelMatrix (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (P6674.Label × ℝ) × E) : P6675.Lapse.M4 :=
  actualMatrix s hbar GN G hG hGc z.1.1.1 (z.1.2,z.2)

theorem labelNormal_C2 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ContDiffOn ℝ 2 (labelNormal s hbar GN G hG hGc)
      {z | |z.1.2|< P6639.sourceInterval s hbar GN} := by
  exact (fullNormal_C2 s hbar GN G hG hGc).comp
    (contDiff_fst.fst.fst.prodMk contDiff_fst.snd |>.prodMk contDiff_snd).contDiffOn
      (fun _ hz => hz)

theorem labelMatrix_C1At (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (P6674.Label × ℝ) × E) (hz : |z.1.2|< P6639.sourceInterval s hbar GN)
    (i j : P6675.Lapse.I) :
    ContDiffAt ℝ 1 (fun w => labelMatrix s hbar GN G hG hGc w i j) z := by
  let H := labelNormal s hbar GN G hG hGc
  let O : Set ((P6674.Label × ℝ) × E) := {w | |w.1.2|< P6639.sourceInterval s hbar GN}
  have hO : IsOpen O := isOpen_lt continuous_fst.snd.abs continuous_const
  have hH := labelNormal_C2 s hbar GN G hG hGc
  let D : (P6674.Label × ℝ) × E → E →L[ℝ] E := fun w =>
    (fderiv ℝ H w).comp (ContinuousLinearMap.inr ℝ (P6674.Label × ℝ) E)
  have hD : ContDiffOn ℝ 1 D O :=
    (hH.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞)+1≤2)).clm_comp contDiffOn_const
  have hdeq (w : (P6674.Label × ℝ) × E) (hw : w∈O) :
      fderiv ℝ (fun v => fullNormal s hbar GN G hG hGc ((w.1.1.1,w.1.2),v)) w.2=D w := by
    have houter : HasFDerivAt H (fderiv ℝ H w) w :=
      ((hH.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hinner : HasFDerivAt (fun v : E => (w.1,v))
        (ContinuousLinearMap.inr ℝ (P6674.Label × ℝ) E) w.2 :=
      hasFDerivAt_prodMk_right w.1 w.2
    exact (houter.comp w.2 hinner).fderiv
  have hEntry (a b : Fin 4) : ContDiffAt ℝ 1
      (fun w => P6675.ChartLapse.derivativeMatrix (D w) a b) z := by
    simpa only [P6675.ChartLapse.derivativeMatrix,LinearMap.toMatrix'_apply] using
      (contDiffAt_apply ℝ ℝ a (D z (Pi.single b 1))).comp z
        ((hD.contDiffAt (hO.mem_nhds hz)).clm_apply
          (contDiffAt_const (c := (Pi.single b 1 : E))))
  have hA (a b : Fin 4) : ContDiffAt ℝ 1
      (fun w => P6639.actualField s hbar GN w.1.2 (H w) a b) z := by
    simp only [P6639.actualField,P6619.family,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact contDiffAt_const.add (contDiffAt_fst.snd.mul
      (((P6614.actual_metric_smooth s hbar GN _ _).of_le (by simp)).contDiffAt.comp z
        (P6619.chart.symm.contDiff.contDiffAt.comp z
          ((hH.contDiffAt (hO.mem_nhds hz)).of_le (by norm_num)))))
  have hc : ContDiffAt ℝ 1 (fun w =>
      P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN w.1.2 (H w)) (D w) i j) z := by
    simp only [P6675.ChartLapse.pulledMatrix,Matrix.submatrix_apply,
      Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffAt.sum (fun b _ => (ContDiffAt.sum (fun a _ =>
      (hEntry a (P6675.ChartLapse.index i)).mul (hA a b))).mul
        (hEntry b (P6675.ChartLapse.index j)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hz] with w hw
  simp only [labelMatrix,actualMatrix,hdeq w hw,H,labelNormal]


theorem labelLapse_C1At (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (e ρ : ℝ) (hρ : 0<ρ)
    (he : |e|< P6639.sourceInterval s hbar GN) (v : E) (hv : ‖v‖<ρ)
    (hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e)) :
    ContDiffAt ℝ 1 (fun z : (P6674.Label × ℝ) × E =>
      actualLapse s hbar GN G hG hGc z.1.1.1 (z.1.2,z.2)) ((q,e),v) := by
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hchart
  have hvχ : v∈χ.source := by rw [hsrc,Metric.mem_ball,dist_zero_right];linarith
  obtain ⟨hγ,hn,hu,ho,hd,hproper,hvol⟩ :=
    P6675.ChartLapse.actual_normal_chart_lapse s hbar GN G hG hGc (P6674.atSource q.1 e)
      he.le χ hχC hι hχH v hvχ (fun w hw => (hspace v hv.le w hw).2)
  letI : Invertible
      (P6675.ChartLapse.spatial (P6675.ChartLapse.pulledMatrix
        (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v))) := hγ
  have hχfun : (χ : E → E)=fun w => fullNormal s hbar GN G hG hGc ((q.1,e),w) := funext hχH
  have hM : P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v)=
      labelMatrix s hbar GN G hG hGc ((q,e),v) := by simp only [labelMatrix,actualMatrix,hχfun]
  have hdet := (Matrix.isUnit_det_of_invertible
    (P6675.ChartLapse.spatial (P6675.ChartLapse.pulledMatrix
      (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v)))).ne_zero
  rw [hM] at hdet
  exact numericalLapse_C1At _ ((q,e),v) (labelMatrix_C1At s hbar GN G hG hGc _ he) hdet
    (actual_density_over_lapse s hbar GN G hG hGc q.1 e ρ he.le
      ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ v hv.le hρ).1

theorem radiusExtension_joint_C1At (δ ε : ℝ) (hδ : 0<δ) (hδε : δ<ε)
    (N : Set P6674.Label) (hN : IsOpen N)
    (R0 : P6674.Label × ℝ → ℝ) (hR0 : ContDiffOn ℝ 1 R0 (N ×ˢ Ioo (-ε) ε))
    (q : P6674.Label) (hq : q∈N) (e : ℝ) :
    ContDiffAt ℝ 1 (fun z : P6674.Label × ℝ =>
      radiusExtension δ hδ (fun a => R0 (z.1,a)) z.1.2 z.2) (q,e) := by
  by_cases he : e∈tsupport (radiusCutoff δ hδ)
  · have heδ : |e|≤δ := by simpa only [ContDiffBump.tsupport_eq,Metric.mem_closedBall,
      Real.dist_eq,sub_zero,radiusCutoff] using he
    exact contDiffAt_fst.snd.add (((radiusCutoff δ hδ).contDiff.contDiffAt.comp _ contDiffAt_snd).mul
      ((hR0.contDiffAt ((hN.prod isOpen_Ioo).mem_nhds
        ⟨hq,abs_lt.mp (heδ.trans_lt hδε)⟩)).sub contDiffAt_fst.snd))
  · apply contDiffAt_fst.snd.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt.preimage_mem_nhds
      (isClosed_tsupport (radiusCutoff δ hδ) |>.isOpen_compl.mem_nhds he))] with z hz
    simp only [radiusExtension,image_eq_zero_of_notMem_tsupport hz,zero_mul,add_zero]

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/RelativeNativeColumns.fragment.lean -/

/-! P6680 SOURCE ONLY. Relative joint regularity on the ORIGINAL compact
label set. Injectivity is used only for those labels; no new open-family
global chart hypothesis is introduced. The local extension is constructed
by the parametric inverse theorem, so first source jets vary continuously.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680

section RelativeColumns
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def relativePush (H : (P × ℝ) × E → E) (U : Set ℝ) (B : Set E)
    (φ : (P × ℝ) × E → ℝ) (q : P) : ℝ × E → ℝ :=
  pushTest (fun z => H ((q,z.1),z.2)) U B (fun z => φ ((q,z.1),z.2))

/-- Local C1 physical extension on the original label set. The zero case
uses the compact physical support; the nonzero case uses actual inversion.
This is a regularity conclusion, not a native limit or supplied family law. -/
theorem relativePush_local_C1 (H : (P × ℝ) × E → E) (U : Set ℝ) (hU : IsOpen U)
    (B : Set E) (hB : IsOpen B) (J : Set P) (hJ : IsCompact J)
    (K : Set (ℝ × E)) (hK : IsCompact K) (hKU : K⊆U ×ˢ B)
    (hH : ContDiffOn ℝ 2 H {z | z.1.2∈U})
    (hi : ∀ q∈J,∀ e∈U,InjOn (fun v => H ((q,e),v)) B)
    (hD : ∀ q∈J,∀ e∈U,∀ v∈B,Function.Bijective
      ((fderiv ℝ H ((q,e),v)).comp (ContinuousLinearMap.inr ℝ (P × ℝ) E)))
    (φ : (P × ℝ) × E → ℝ)
    (hφ : ∀ q∈J,∀ z∈K,ContDiffAt ℝ 1 φ ((q,z.1),z.2))
    (hφs : ∀ q∈J,∀ z∉K,φ ((q,z.1),z.2)=0)
    (q : P) (hq : q∈J) (e : ℝ) (x : E) :
    ∃ (g : (P × ℝ) × E → ℝ) (V : Set ((P × ℝ) × E)),IsOpen V ∧ ((q,e),x)∈V ∧
      ContDiffOn ℝ 1 g V ∧
      ∀ z∈V,z.1.1∈J → relativePush H U B φ z.1.1 (z.1.2,z.2)=g z := by
  let Ψ : P × (ℝ × E) → (P × ℝ) × E := fun z => ((z.1,z.2.1),H ((z.1,z.2.1),z.2.2))
  let M := Ψ '' (J ×ˢ K)
  have hM : IsCompact M := (hJ.prod hK).image_of_continuousOn
    (continuousOn_fst.prodMk continuousOn_snd.fst |>.prodMk
      (hH.continuousOn.comp (by fun_prop) (fun z hz => (hKU hz.2).1)))
  have hzero (z : (P × ℝ) × E) (hz : z∉M) (hzJ : z.1.1∈J) :
      relativePush H U B φ z.1.1 (z.1.2,z.2)=0 := by
    unfold relativePush pushTest
    split_ifs with hex
    · obtain ⟨v,hv,hvx⟩ := hex.2
      have hinv : chartInverse (fun w => H ((z.1.1,w.1),w.2)) B (z.1.2,z.2)=v := by
        simpa only [hvx] using
          chartInverse_left (fun w : ℝ × E => H ((z.1.1,w.1),w.2)) B z.1.2
            (hi z.1.1 hzJ z.1.2 hex.1) v hv
      rw [hinv]
      apply hφs _ hzJ
      intro hvK
      exact hz ⟨(z.1.1,(z.1.2,v)),⟨hzJ,hvK⟩,by simp only [Ψ,hvx]⟩
    · rfl
  by_cases hzM : ((q,e),x)∈M
  · obtain ⟨⟨p,a,v⟩,⟨hp,hav⟩,himage⟩ := hzM
    have hpq : p=q := congrArg (fun z => z.1.1) himage
    have hae : a=e := congrArg (fun z => z.1.2) himage
    subst p
    subst a
    have hvx : H ((q,e),v)=x := congrArg Prod.snd himage
    have heU := (hKU hav).1
    have hvB := (hKU hav).2
    let F : (((P × ℝ) × E) × E) → E := fun z => H (z.1.1,z.2)-z.1.2
    have hHC : ContDiffAt ℝ 2 H ((q,e),v) := hH.contDiffAt
      ((hU.preimage continuous_fst.snd).mem_nhds
        (show ((q,e),v)∈{z : (P × ℝ) × E | z.1.2∈U} from heU))
    have harg : ContDiffAt ℝ 2
        (fun z : (((P × ℝ) × E) × E) => (z.1.1,z.2)) (((q,e),x),v) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    have hFC : ContDiffAt ℝ 2 F (((q,e),x),v) :=
      (hHC.comp (((q,e),x),v) harg).sub contDiffAt_fst.snd
    let L := fderiv ℝ F (((q,e),x),v)
    have hd := (hFC.differentiableAt (by norm_num)).hasFDerivAt
    have hDv : L.comp (ContinuousLinearMap.inr ℝ ((P × ℝ) × E) E)=
        (fderiv ℝ H ((q,e),v)).comp (ContinuousLinearMap.inr ℝ (P × ℝ) E) := by
      exact (hd.comp v (hasFDerivAt_prodMk_right ((q,e),x) v)).unique
        ((((hHC.differentiableAt (by norm_num)).hasFDerivAt.comp v
          (hasFDerivAt_prodMk_right (q,e) v)).sub_const x))
    have him : IsContDiffImplicitAt 2 F L (((q,e),x),v) :=
      ⟨hd,hFC,by rw [hDv];exact hD q hq e heU v hvB,by norm_num⟩
    have hφ0 : him.implicitFunction ((q,e),x)=v :=
      him.eventually_implicitFunction_apply_eq.self_of_nhds rfl
    let g := fun z => φ (z.1,him.implicitFunction z)
    have hI : ContDiffAt ℝ 1 him.implicitFunction ((q,e),x) :=
      him.contDiffAt_implicitFunction.of_le (by norm_num)
    have hgraph : ContDiffAt ℝ 1
        (fun z : (P × ℝ) × E => (z.1,him.implicitFunction z)) ((q,e),x) :=
      contDiffAt_fst.prodMk hI
    have hφC : ContDiffAt ℝ 1 φ ((q,e),him.implicitFunction ((q,e),x)) := by
      rw [hφ0]
      exact hφ q hq (e,v) hav
    have hg : ContDiffAt ℝ 1 g ((q,e),x) := hφC.comp ((q,e),x) hgraph
    have hev : ∀ᶠ z in 𝓝 ((q,e),x), z.1.2∈U ∧ him.implicitFunction z∈B ∧
        H (z.1,him.implicitFunction z)=z.2 := by
      filter_upwards [(hU.preimage continuous_fst.snd).mem_nhds heU,
        him.contDiffAt_implicitFunction.continuousAt.eventually
          (hB.mem_nhds (by rw [hφ0];exact hvB)),him.apply_implicitFunction] with z hzU hzB hzF
      refine ⟨hzU,hzB,?_⟩
      have hbase : F (((q,e),x),v)=0 := by simp only [F,hvx,sub_self]
      rw [hbase] at hzF
      exact sub_eq_zero.mp hzF
    obtain ⟨V,hV,hVo,hzV⟩ :=
      eventually_nhds_iff.mp (hev.and (hg.eventually (by simp)))
    refine ⟨g,V,hVo,hzV,hVo.contDiffOn_iff.2 (fun z hz => (hV z hz).2),?_⟩
    intro z hz hzJ
    have hvz := (hV z hz).1
    unfold relativePush pushTest
    rw [dif_pos ⟨hvz.1,him.implicitFunction z,hvz.2.1,hvz.2.2⟩]
    have hinv := chartInverse_left (fun w => H ((z.1.1,w.1),w.2)) B z.1.2
      (hi _ hzJ _ hvz.1) (him.implicitFunction z) hvz.2.1
    simpa only [hvz.2.2] using congrArg (fun v => φ (z.1,v)) hinv
  · exact ⟨fun _ => 0,Mᶜ,hM.isClosed.isOpen_compl,hzM,contDiffOn_const,
      fun z hz hzJ => hzero z hz hzJ⟩

/-- The TWO columns needed for one-N native first-jet control are jointly
continuous on the original compact labels. This conclusion follows from
local C1 extensions; it is not an assumed strong/uniform family statement. -/
theorem relativePush_columns (H : (P × ℝ) × E → E) (U : Set ℝ) (hU : IsOpen U)
    (B : Set E) (hB : IsOpen B) (J : Set P) (hJ : IsCompact J)
    (K : Set (ℝ × E)) (hK : IsCompact K) (hKU : K⊆U ×ˢ B)
    (hH : ContDiffOn ℝ 2 H {z | z.1.2∈U})
    (hi : ∀ q∈J,∀ e∈U,InjOn (fun v => H ((q,e),v)) B)
    (hD : ∀ q∈J,∀ e∈U,∀ v∈B,Function.Bijective
      ((fderiv ℝ H ((q,e),v)).comp (ContinuousLinearMap.inr ℝ (P × ℝ) E)))
    (φ : (P × ℝ) × E → ℝ)
    (hφ : ∀ q∈J,∀ z∈K,ContDiffAt ℝ 1 φ ((q,z.1),z.2))
    (hφs : ∀ q∈J,∀ z∉K,φ ((q,z.1),z.2)=0) :
    ContinuousOn (fun z : P × E => relativePush H U B φ z.1 (0,z.2)) (J ×ˢ univ) ∧
      ContinuousOn (fun z : P × E => sourcePartial (relativePush H U B φ z.1) (0,z.2)) (J ×ˢ univ) := by
  have hloc (q : P) (hq : q∈J) (x : E) :=
    relativePush_local_C1 H U hU B hB J hJ K hK hKU hH hi hD φ hφ hφs q hq 0 x
  let embed : P × E → (P × ℝ) × E := fun w => ((w.1,0),w.2)
  have hembed : Continuous embed := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  constructor
  · intro z hz
    obtain ⟨g,V,hVo,hzV,hg,heq⟩ := hloc z.1 hz.1 z.2
    have hc : ContinuousAt (fun w : P × E => g (embed w)) z :=
      ContinuousAt.comp (f := embed) (x := z)
        (hg.contDiffAt (hVo.mem_nhds hzV)).continuousAt hembed.continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (heq (embed z) hzV hz.1)
    have hVwithin : ∀ᶠ w : P × E in 𝓝[J ×ˢ univ] z,embed w∈V :=
      nhdsWithin_le_nhds ((hVo.preimage hembed).mem_nhds hzV)
    filter_upwards [hVwithin,self_mem_nhdsWithin] with w hw hwJ
    exact heq (embed w) hw hwJ.1
  · intro z hz
    obtain ⟨g,V,hVo,hzV,hg,heq⟩ := hloc z.1 hz.1 z.2
    let d : (P × ℝ) × E := ((0,1),0)
    have hc : ContinuousAt (fun w => fderiv ℝ g w d) (embed z) :=
      ((hg.contDiffAt (hVo.mem_nhds hzV)).continuousAt_fderiv (by norm_num)).clm_apply
        (continuousAt_const (y := d))
    have hc' : ContinuousAt (fun w : P × E => fderiv ℝ g (embed w) d) z :=
      ContinuousAt.comp (f := embed) (x := z) hc hembed.continuousAt
    have heqD (w : P × E) (hw : embed w∈V) (hwJ : w.1∈J) :
        sourcePartial (relativePush H U B φ w.1) (0,w.2)=fderiv ℝ g (embed w) d := by
      have hev : relativePush H U B φ w.1 =ᶠ[𝓝 ((0 : ℝ),w.2)]
          (fun p => g ((w.1,p.1),p.2)) := by
        filter_upwards [((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousAt.preimage_mem_nhds
          (hVo.mem_nhds hw)] with p hp
        exact heq ((w.1,p.1),p.2) hp hwJ
      have hA : HasFDerivAt (fun p : ℝ × E => ((w.1,p.1),p.2))
          (((0 : (ℝ × E) →L[ℝ] P).prod (ContinuousLinearMap.fst ℝ ℝ E)).prod
            (ContinuousLinearMap.snd ℝ ℝ E)) (0,w.2) := by fun_prop
      have hFder := ((((hg.contDiffAt (hVo.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt.comp
        (0,w.2) hA).congr_of_eventuallyEq hev)
      rw [sourcePartial,hFder.fderiv]
      rfl
    refine hc'.continuousWithinAt.congr_of_eventuallyEq ?_ (heqD z hzV hz.1)
    have hVwithin : ∀ᶠ w : P × E in 𝓝[J ×ˢ univ] z,embed w∈V :=
      nhdsWithin_le_nhds ((hVo.preimage hembed).mem_nhds hzV)
    filter_upwards [hVwithin,self_mem_nhdsWithin] with w hw hwJ
    exact heqD w hw hwJ.1

end RelativeColumns
end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/UniformSelectedBranch.fragment.lean -/

/-! P6680 SOURCE ONLY. Compact-uniform finite-stage clause of the SAME
selected-branch endpoint. One N is earned BEFORE all q in J, in BOTH source
jet components. No joint-continuity/native-limit premise is supplied.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651

private theorem nativeReadout_compactSubset_uniform_firstJet
    {P : Type*} [MetricSpace P] (J : Set P) (hJ : IsCompact J)
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (F : P → ℝ × E → ℝ)
    (hF : ∀ q∈J,ContDiff ℝ 1 (F q)) (hFc : ∀ q∈J,HasCompactSupport (F q))
    (hF0 : ContinuousOn (fun z : P × E => F z.1 (0,z.2)) (J ×ˢ univ))
    (hF1 : ContinuousOn (fun z : P × E => sourcePartial (F z.1) (0,z.2)) (J ×ˢ univ))
    (r : ℝ) (hzero : ∀ q∈J,∀ x : E,r<‖x‖ → ∀ e : ℝ,F q (e,x)=0) :
    ∀ η : ℝ,0<η → ∃ n0 : ℕ,∀ n≥n0,∀ q∈J,
      |nativeReadout s hbar GN (F q) n 0-physicalReadout s hbar GN (F q) 0|<η ∧
      |deriv (nativeReadout s hbar GN (F q) n) 0-
        deriv (physicalReadout s hbar GN (F q)) 0|<η := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have h0cont : Continuous (fun z : J × E => F z.1.1 (0,z.2)) :=
    hF0.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.2,mem_univ _⟩)
  have h1cont : Continuous (fun z : J × E => sourcePartial (F z.1.1) (0,z.2)) :=
    hF1.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun z => ⟨z.1.2,mem_univ _⟩)
  have hz1 (q : J) (x : E) (hx : r<‖x‖) : sourcePartial (F q.1) (0,x)=0 := by
    have hd := (((hF q.1 q.2).differentiable_one (0,x)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)))
    exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall (fun e => hzero q.1 q.2 x hx e)))
  intro η hη
  obtain ⟨n0,hn0⟩ := nativeReadout_compact_uniform_firstJet s hbar GN (fun q : J => F q.1)
    (fun q => hF q.1 q.2) (fun q => hFc q.1 q.2) h0cont h1cont r
    (fun q x hx => hzero q.1 q.2 x hx 0) hz1 η hη
  exact ⟨n0,fun n hn q hq => hn0 n hn ⟨q,hq⟩⟩

theorem labelNormal_vertical_bijective (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (v : E) (hv : v∈Metric.ball 0 (2*ρ)) :
    Function.Bijective ((fderiv ℝ (labelNormal s hbar GN G hG hGc) ((q,e),v)).comp
      (ContinuousLinearMap.inr ℝ (P6674.Label × ℝ) E)) := by
  have hC := (labelNormal_C2 s hbar GN G hG hGc).contDiffAt (x := ((q,e),v))
    ((isOpen_lt continuous_fst.snd.abs continuous_const).mem_nhds he)
  have hF := (fixedNormal_C2 s hbar GN G hG hGc q.1).contDiffAt (x := (e,v))
    ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)
  have h1 := (hC.differentiableAt (by norm_num)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right (q,e) v)
  have h2 := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right e v)
  rw [h1.unique h2]
  exact fixedNormal_vertical_bijective s hbar GN G hG hGc q.1 e ρ he hc v hv

/-- Uniform part of P6609 (4.2)--(4.3), on the literal lapse-weighted
SAME-R tube tests. δs is the source collar already constructed in
same_radius_compact_collar; δ and σ are the FIXED positive smooth widths.
The accepted R0 branch is retained on the source cutoff by radiusExtension.
-/
theorem same_selected_branch_native_uniform_firstJet
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (εs δs : ℝ) (hεs : 0<εs)
    (hδs : 0<δs) (hδsε : δs<εs) (hεa : εs≤ P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e,|e|≤ P6639.sourceInterval s hbar GN →
      P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (R0 : P6674.Label × ℝ → ℝ) (hR0 : ContDiffOn ℝ 1 R0 (N ×ˢ Ioo (-εs) εs))
    (l m : ℝ) (hl : 0 < l) (hmρ : m < ρ)
    (hRm : ∀ q∈J,∀ e,l< radiusExtension δs hδs (fun a => R0 (q,a)) q.2 e ∧
      radiusExtension δs hδs (fun a => R0 (q,a)) q.2 e< m)
    (δ σ : ℝ) (hδ : 0<δ) (hδρ : δ<ρ) (hσ : 0<σ) (hσρ : m*(1+σ)<ρ) :
    let U := Ioo (-εs) εs
    let α : ℝ → ℝ := sourceCutoff δs hδs
    let R := fun q => radiusExtension δs hδs (fun e => R0 (q,e)) q.2
    let F := fun q => nativeTubeTest s hbar GN G hG hGc q.1 ρ U α (R q) δ σ
    ∀ η : ℝ,0<η → ∃ n0 : ℕ,∀ n≥n0,∀ q∈J,
      |nativeReadout s hbar GN (F q) n 0-physicalReadout s hbar GN (F q) 0|<η ∧
      |deriv (nativeReadout s hbar GN (F q) n) 0-
        deriv (physicalReadout s hbar GN (F q)) 0|<η := by
  dsimp only
  let U := Ioo (-εs) εs
  let α : ℝ → ℝ := sourceCutoff δs hδs
  let R := fun q => radiusExtension δs hδs (fun e => R0 (q,e)) q.2
  let H := labelNormal s hbar GN G hG hGc
  let φ : (P6674.Label × ℝ) × E → ℝ := fun z =>
    tubeProfile α (R z.1.1) δ σ (z.1.2,z.2)/actualLapse s hbar GN G hG hGc z.1.1.1 (z.1.2,z.2)
  let F := fun q => relativePush H U (Metric.ball 0 (2*ρ)) φ q
  let d := max δ (m*(1+σ))
  let b := (d+ρ)/2
  have hdρ : d<ρ := max_lt hδρ hσρ
  have hdb : d< b := by dsimp [b];linarith
  have hbρ : b<ρ := by dsimp [b];linarith
  have hδb : δ< b := (le_max_left _ _).trans_lt hdb
  have hσb : m*(1+σ)< b := (le_max_right _ _).trans_lt hdb
  let K : Set (ℝ × E) := tsupport α ×ˢ Metric.closedBall 0 b
  have hK : IsCompact K := (sourceCutoff δs hδs).hasCompactSupport.prod (isCompact_closedBall _ _)
  have hαU : tsupport α⊆U := by
    intro e he
    have heδ : |e|≤δs/4 := by simpa only [α,ContDiffBump.tsupport_eq,Metric.mem_closedBall,
      Real.dist_eq,sub_zero,sourceCutoff] using he
    exact abs_lt.mp (heδ.trans_lt (by linarith))
  have hUs (e : ℝ) (he : e∈U) : |e|< P6639.sourceInterval s hbar GN :=
    (abs_lt.mpr he).trans_le hεa
  have hKU : K⊆U ×ˢ Metric.ball 0 (2*ρ) := by
    intro z hz
    exact ⟨hαU hz.1,Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.2).trans_lt (by linarith))⟩
  have hRc (q : P6674.Label) (hq : q∈J) : ContDiff ℝ 1 (R q) :=
    radiusExtension_C1 δs εs hδs hδsε _
      (hR0.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun e he => ⟨hJN hq,he⟩)) q.2
  have hφs (q : P6674.Label) (hq : q∈J) (z : ℝ × E) (hz : z∉K) : φ ((q,z.1),z.2)=0 := by
    have hprof := (tubeProfile_C1_compact α (R q) (sourceCutoff δs hδs).contDiff
      (sourceCutoff δs hδs).hasCompactSupport (hRc q hq) l m δ σ b hl (hRm q hq) hδ hσ hδb hσb).2.2
    have hzts : z∉tsupport (tubeProfile α (R q) δ σ) := by
      intro h
      have hh := hprof h
      exact hz ⟨hh.1,Metric.ball_subset_closedBall hh.2⟩
    simp only [φ,image_eq_zero_of_notMem_tsupport hzts,zero_div]
  have hφc (q : P6674.Label) (hq : q∈J) (z : ℝ × E) (hz : z∈K) :
      ContDiffAt ℝ 1 φ ((q,z.1),z.2) := by
    have heU := hαU hz.1
    have hvρ : ‖z.2‖<ρ := (show ‖z.2‖≤ b by simpa using hz.2).trans_lt hbρ
    have hRjoint := radiusExtension_joint_C1At δs εs hδs hδsε N hN R0 hR0 q (hJN hq) z.1
    have hRne : R q z.1≠0 := (hl.trans (hRm q hq z.1).1).ne'
    have hRlift : ContDiffAt ℝ 1
        (fun w : (P6674.Label × ℝ) × E => R w.1.1 w.1.2) ((q,z.1),z.2) :=
      hRjoint.comp ((q,z.1),z.2) contDiffAt_fst
    have hk : ContDiffAt ℝ 1 (fun w : (P6674.Label × ℝ) × E =>
        tubeProfile α (R w.1.1) δ σ (w.1.2,w.2)) ((q,z.1),z.2) := by
      unfold tubeProfile
      exact (((((sourceCutoff δs hδs).contDiff.contDiffAt.comp _ contDiffAt_fst.snd).mul
        contDiffAt_const).mul ((bump_smooth.of_le (by simp)).contDiffAt.comp _
          (((merge.symm.contDiff.contDiffAt.comp _ contDiffAt_snd).fst).div_const δ))).mul
            ((mollifiedBall_C1 σ).contDiffAt.comp _
              ((hRlift.inv hRne).smul
                ((merge.symm.contDiff.contDiffAt.comp _ contDiffAt_snd).snd))))
    exact hk.div (labelLapse_C1At s hbar GN G hG hGc q z.1 ρ hρ (hUs z.1 heU) z.2 hvρ
      (hchart q hq z.1 (hUs z.1 heU).le))
        (actual_density_over_lapse s hbar GN G hG hGc q.1 z.1 ρ (hUs z.1 heU).le
          (hchart q hq z.1 (hUs z.1 heU).le) z.2 hvρ.le hρ).1.ne'
  have hH : ContDiffOn ℝ 2 H {z | z.1.2∈U} :=
    (labelNormal_C2 s hbar GN G hG hGc).mono (fun z hz => hUs z.1.2 hz)
  have hi (q : P6674.Label) (hq : q∈J) (e : ℝ) (he : e∈U) :
      InjOn (fun v => H ((q,e),v)) (Metric.ball 0 (2*ρ)) := by
    obtain ⟨χ,hsrc,hχH,_⟩ := hchart q hq e (hUs e he).le
    change InjOn (P6656.normalExp s hbar GN G hG hGc (P6674.atSource q.1 e))
      (Metric.ball 0 (2*ρ))
    have hχfun : (χ : E → E)=P6656.normalExp s hbar GN G hG hGc (P6674.atSource q.1 e) :=
      funext hχH
    rw [← hχfun]
    simpa only [hsrc] using χ.injOn
  have hD (q : P6674.Label) (hq : q∈J) (e : ℝ) (he : e∈U) (v : E)
      (hv : v∈Metric.ball 0 (2*ρ)) : Function.Bijective
        ((fderiv ℝ H ((q,e),v)).comp (ContinuousLinearMap.inr ℝ (P6674.Label × ℝ) E)) :=
    labelNormal_vertical_bijective s hbar GN G hG hGc q e ρ
      (hUs e he) (hchart q hq e (hUs e he).le) v hv
  obtain ⟨hF0,hF1⟩ := relativePush_columns H U isOpen_Ioo _ Metric.isOpen_ball J hJ K hK hKU hH hi hD φ hφc hφs
  have hEach (q : P6674.Label) (hq : q∈J) : ContDiff ℝ 1 (F q) ∧ HasCompactSupport (F q) := by
    obtain ⟨hk,hkc,hks⟩ := tubeProfile_C1_compact α (R q) (sourceCutoff δs hδs).contDiff
      (sourceCutoff δs hδs).hasCompactSupport (hRc q hq) l m δ σ ρ hl (hRm q hq) hδ hσ hδρ hσρ
    have hksU : tsupport (tubeProfile α (R q) δ σ)⊆U ×ˢ Metric.ball 0 ρ :=
      fun z hz => ⟨hαU (hks hz).1,(hks hz).2⟩
    obtain ⟨hpc,hpcomp,hpts⟩ := actual_lapse_profile_C1_compact s hbar GN G hG hGc q.1 ρ hρ U hUs
      (fun e he => hchart q hq e (hUs e he).le) _ hk hkc hksU
    exact actual_pushTest_C1_compact s hbar GN G hG hGc q.1 ρ U isOpen_Ioo hUs
      (fun e he => hchart q hq e (hUs e he).le) _ hpc hpcomp
        (fun z hz => ⟨(hksU (hpts hz)).1,Metric.mem_ball.mpr
          ((Metric.mem_ball.mp (hksU (hpts hz)).2).trans (by linarith))⟩)
  let M : Set E := (fun z : P6674.Label × (ℝ × E) => H ((z.1,z.2.1),z.2.2)) '' (J ×ˢ K)
  have hM : IsCompact M := (hJ.prod hK).image_of_continuousOn
    (hH.continuousOn.comp (by fun_prop) (fun z hz => (hKU hz.2).1))
  obtain ⟨r,hr⟩ := hM.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hzero (q : P6674.Label) (hq : q∈J) (x : E) (hx : r<‖x‖) (e : ℝ) : F q (e,x)=0 := by
    unfold F relativePush pushTest
    split_ifs with hex
    · obtain ⟨v,hv,hvx⟩ := hex.2
      have hinv := chartInverse_left (fun w => H ((q,w.1),w.2)) _ e (hi q hq e hex.1) v hv
      rw [hvx] at hinv
      rw [hinv]
      apply hφs q hq
      intro hzK
      have hxM : x∈M := ⟨(q,(e,v)),⟨hq,hzK⟩,hvx⟩
      exact not_le_of_gt hx (hr x hxM)
    · rfl
  exact nativeReadout_compactSubset_uniform_firstJet J hJ s hbar GN F
    (fun q hq => (hEach q hq).1) (fun q hq => (hEach q hq).2)
    hF0 hF1 r hzero

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6680_c4_actual_native_tube_source_jet_return/FullNativeTubeReturn.fragment.lean -/

/-! P6680 SOURCE ONLY. FINAL consumed endpoint, including ONE native stage
before ALL original compact labels. The same fixed widths and same chosen
G/rho/R0 occur in the physical4-volume identification and the induced-volume
source-jet return. No convergence hypothesis is supplied to this constructor.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6680
open C2AmbientLorentzChartConnection P6651

def CompactUniformTubeReturn (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ m : ℝ) (U : Set ℝ) (J : Set P6674.Label) (α : ℝ → ℝ) (R : P6674.Label → ℝ → ℝ) : Prop :=
  let F := fun q δ σ => nativeTubeTest s hbar GN G hG hGc q.1 ρ U α (R q) δ σ
  let T := fun q => compactTube (movingDensity s hbar GN G hG hGc q.1 (R q)) α
  (∀ δ σ : ℝ,0<δ → δ<ρ → 0<σ → m*(1+σ)<ρ →
    ∀ η : ℝ,0<η → ∃ n0 : ℕ,∀ n≥n0,∀ q∈J,
      |nativeReadout s hbar GN (F q δ σ) n 0-T q (0,(δ,σ))|<η ∧
      |deriv (nativeReadout s hbar GN (F q δ σ) n) 0-deriv (fun e => T q (e,(δ,σ))) 0|<η) ∧
    ∀ q∈J,Tendsto (fun w : ℝ × ℝ => (T q (0,w),deriv (fun e => T q (e,w)) 0)) (𝓝 (0,0))
      (𝓝 (referenceVolume s hbar GN G hG hGc q,0))

/-- Full SAME selected native4-volume -> induced3-volume return, VALUE
AND FIRST SOURCE DERIVATIVE. All hypotheses below are the accepted P6677
geometric payload; common source margins, actual test regularity, native
quadrature, physical change of variables, lapse and both limits are earned.
-/
theorem same_selected_branch_full_native_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (ε : ℝ) (hε : 0<ε)
    (hεs : ε≤ P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e,|e|≤ P6639.sourceInterval s hbar GN →
      P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (hr : ∀ q∈J,0< q.2 ∧ q.2<ρ)
    (R0 : P6674.Label × ℝ → ℝ) (hR0 : ContDiffOn ℝ 1 R0 (N ×ˢ Ioo (-ε) ε))
    (hR00 : ∀ q∈N,R0 (q,0)=q.2)
    (hfixed : ∀ q∈J,∀ e∈Ioo (-ε) ε,
      originalVolume s hbar GN G hG hGc q (fun a => R0 (q,a)) e=
        referenceVolume s hbar GN G hG hGc q) :
    ∃ (δs l m : ℝ) (hδs : 0<δs),δs<ε ∧ 0 < l ∧ l < m ∧ m < ρ ∧
      CompactUniformTubeReturn s hbar GN G hG hGc ρ m (Ioo (-ε) ε) J
        (sourceCutoff δs hδs)
        (fun q => radiusExtension δs hδs (fun e => R0 (q,e)) q.2) := by
  obtain ⟨δs,l,m,hδs,hδsε,hl,hlm,hmρ,hret⟩ :=
    same_selected_branch_native_return s hbar GN G hG hGc ρ hρ J N hJ hN hJN ε hε hεs
      hchart hr R0 hR0 hR00 hfixed
  refine ⟨δs,l,m,hδs,hδsε,hl,hlm,hmρ,?_⟩
  let U := Ioo (-ε) ε
  let α : ℝ → ℝ := sourceCutoff δs hδs
  let R := fun q => radiusExtension δs hδs (fun e => R0 (q,e)) q.2
  let F := fun q δ σ => nativeTubeTest s hbar GN G hG hGc q.1 ρ U α (R q) δ σ
  let T := fun q => compactTube (movingDensity s hbar GN G hG hGc q.1 (R q)) α
  constructor
  · intro δ σ hδ hδρ hσ hσρ
    have huniform := same_selected_branch_native_uniform_firstJet s hbar GN G hG hGc ρ hρ
      J N hJ hN hJN ε δs hε hδs hδsε hεs hchart R0 hR0 l m hl hmρ
        (fun q hq => (hret q hq).1) δ σ hδ hδρ hσ hσρ
    have htargets (q : P6674.Label) (hq : q∈J) :
        (T q (0,(δ,σ)),deriv (fun e => T q (e,(δ,σ))) 0)=
          (physicalReadout s hbar GN (F q δ σ) 0,deriv (physicalReadout s hbar GN (F q δ σ)) 0) := by
      have hpoint := (hret q hq).2.1 δ σ hδ hδρ hσ hσρ
      have hphys : Tendsto (fun n => (nativeReadout s hbar GN (F q δ σ) n 0,
          deriv (nativeReadout s hbar GN (F q δ σ) n) 0)) atTop
          (𝓝 (physicalReadout s hbar GN (F q δ σ) 0,deriv (physicalReadout s hbar GN (F q δ σ)) 0)) := by
        apply Metric.tendsto_atTop.2
        intro η hη
        obtain ⟨n0,hn0⟩ := huniform η hη
        refine ⟨n0,?_⟩
        intro n hn
        have h := hn0 n hn q hq
        simpa only [Prod.dist_eq,Real.dist_eq] using max_lt h.1 h.2
      exact tendsto_nhds_unique hpoint hphys
    intro η hη
    obtain ⟨n0,hn0⟩ := huniform η hη
    refine ⟨n0,?_⟩
    intro n hn q hq
    have h := hn0 n hn q hq
    have he0 : T q (0,(δ,σ))=physicalReadout s hbar GN (F q δ σ) 0 :=
      congrArg Prod.fst (htargets q hq)
    have he1 : deriv (fun e => T q (e,(δ,σ))) 0=
        deriv (physicalReadout s hbar GN (F q δ σ)) 0 :=
      congrArg Prod.snd (htargets q hq)
    rw [← he0,← he1] at h
    exact h
  · exact fun q hq => (hret q hq).2.2

end SixBirdsQGGR.Continuum.P6680
end


/- Frozen input: p6683_c4_actual_native_boundary_return/ActualGaussArea.fragment.lean -/

/-! P6683 SOURCE ONLY. Append after frozen P6675/P6680. ROOT alone compiles.
Actual Gauss -> unit spatial signed-radius gradient -> literal cofactor area.
No g-normalization, orthogonality, area or shell identity is an input field.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

abbrev Space := P6674.Space
abbrev M3 := P6674.M3
abbrev V3 := Fin 3 → ℝ

theorem spatialJacobian_actual (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e : ℝ) (he : |e|< P6639.sourceInterval s hbar GN) (z : Space) (i : Fin 3) :
    spatialJacobian (P6674.normalEmbedding s hbar GN G hG hGc p) (e,z) i =
      P6619.chart.symm
        (fderiv ℝ (P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e))
          (P6656.euclideanSpatialInsertion z) (P6656.euclideanSpatialInsertion (P6658.spatialBasis i))) := by
  have hC := (P6674.normalEmbedding_C2 s hbar GN G hG hGc p).contDiffAt (x := (e,z))
    ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds he)
  have h1 := (hC.differentiableAt (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right e z)
  have h2 := P6619.chart.symm.hasFDerivAt.comp z
    (((P6656.normalExp_C2 s hbar GN G hG hGc (P6674.atSource p e)).differentiable
      (by norm_num) (P6656.euclideanSpatialInsertion z)).hasFDerivAt.comp z
        P6656.euclideanSpatialInsertion.hasFDerivAt)
  have hd := congrArg (fun L : Space →L[ℝ] P6614.Coord => L (P6658.spatialBasis i)) (h1.unique h2)
  simpa only [spatialJacobian,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using hd

theorem normalGram_pair (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e : ℝ) (he : |e|< P6639.sourceInterval s hbar GN) (z u w : Space) :
    (P6674.jointGram s hbar GN G hG hGc ((p,e),z)).toBilin' (fun i => u i) (fun i => w i) =
      P6675.spatialPullback (P6675.physicalMetric s hbar GN e)
        (P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e)) z u w := by
  have hentry (i j : Fin 3) : P6674.jointGram s hbar GN G hG hGc ((p,e),z) i j =
      P6675.spatialPullback (P6675.physicalMetric s hbar GN e)
        (P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e)) z
          (P6658.spatialBasis i) (P6658.spatialBasis j) := by
    rw [P6674.jointGram_actual s hbar GN G hG hGc p e he z]
    simp only [actualGram,spatialJacobian_actual s hbar GN G hG hGc p e he z]
    dsimp only [P6674.normalEmbedding]
    rw [← P6674.lowering_bilinear_adapter]
    rfl
  have hu : u=∑ i,u i•P6658.spatialBasis i := by
    ext j
    simp [P6658.spatialBasis,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,Pi.single_apply]
  have hw : w=∑ i,w i•P6658.spatialBasis i := by
    ext j
    simp [P6658.spatialBasis,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,Pi.single_apply]
  rw [Matrix.toBilin'_apply]
  conv_rhs => rw [hu,hw]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hentry]
  ring

/-- SAME chart Gauss law from the earned ordinary geodesic/frame data.
No extra reference-Lorentz assumption is needed: the actual frame pairing
is already an earned part of NormalChartAt, not a desired radial pairing. -/
theorem normalChartAt_spatial_gauss (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (z : Space) (hz : ‖z‖<ρ) (w : Space) :
    (P6674.jointGram s hbar GN G hG hGc ((p,e),z)).toBilin' (fun i => z i) (fun i => w i)=
      inner ℝ z w := by
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hc
  let H := P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e)
  have hfun : (χ : E → E)=H := funext hχH
  have hH0 : H 0=p.1.2 := by rw [← hfun];exact hcenter
  have hD : HasFDerivAt H (P6656.physicalFrame s hbar GN (P6674.atSource p e)) 0 := by
    rw [← hfun];exact hD0
  have hgeo := P6675.actual_normalExp_radial_ODE s hbar GN G hG hGc (P6674.atSource p e) he.le ρ hODE
  have hv : P6656.euclideanSpatialInsertion z∈Metric.ball (0 : E) ρ := by
    simpa only [Metric.mem_ball,dist_zero_right] using (P6675.spatialInsertion_bound z).trans_lt hz
  have h := P6675.radial_gauss_C2 (P6675.physicalMetric s hbar GN e)
    (P6675.physicalMetric_C1 s hbar GN e) (P6675.physicalMetric_symmetric s hbar GN e he.le)
    (P6675.physicalMetric_invertible s hbar GN e he.le) H
    (P6656.normalExp_C2 s hbar GN G hG hGc (P6674.atSource p e)) p.1.2
    (P6656.physicalFrame s hbar GN (P6674.atSource p e)) hH0 hD.fderiv ρ hgeo
      (P6656.euclideanSpatialInsertion z) hv (P6656.euclideanSpatialInsertion w)
  rw [normalGram_pair s hbar GN G hG hGc p e he]
  exact h.trans ((hpair _ _).trans (P6675.eta_spatialInsertion z w))

/-- The unit radial vector is the metric dual of the actual signed-radius
covector. This is the spatial gradient factor needed by the boundary shell,
not ambient Lorentzian separation or a global distance minimization field. -/
theorem actual_signed_radius_unit (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (z : Space) (hz : ‖z‖<ρ) (hz0 : z≠0) :
    let γ := P6674.jointGram s hbar GN G hG hGc ((p,e),z)
    γ.toBilin' (fun i => (‖z‖⁻¹•z) i) (fun i => (‖z‖⁻¹•z) i)=1 ∧
      ∀ w : Space,γ.toBilin' (fun i => (‖z‖⁻¹•z) i) (fun i => w i)=
        ‖z‖⁻¹*inner ℝ z w := by
  have hn := norm_ne_zero_iff.mpr hz0
  have hg := normalChartAt_spatial_gauss s hbar GN G hG hGc p e ρ he hc z hz
  have hcoords (a : ℝ) (v : Space) :
      (fun i => (a•v) i)=a•(fun i => v i) := by
    funext i
    rfl
  constructor
  · simp only [hcoords,map_smul,LinearMap.smul_apply,smul_eq_mul,hg,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [hn]
  · intro w
    simp only [hcoords,map_smul,LinearMap.smul_apply,smul_eq_mul,hg]

theorem cofactor_of_radial_pair (γ : M3) (n : V3)
    (hn : n ⬝ᵥ n=1) (hpair : ∀ w : V3,γ.toBilin' n w=n ⬝ᵥ w) :
    γ.adjugate.toBilin' n n=γ.det := by
  have h := hpair (γ.adjugate*ᵥn)
  rw [Matrix.toBilin'_apply',Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,hn,smul_eq_mul,mul_one] at h
  simpa only [Matrix.toBilin'_apply'] using h.symm

theorem actual_radial_cofactor (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ r : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (hr : 0< r) (hrρ : r<ρ) (n : Space) (hn : ‖n‖=1) :
    (P6674.jointGram s hbar GN G hG hGc ((p,e),r•n)).adjugate.toBilin'
      (fun i => n i) (fun i => n i)=
        (P6674.jointGram s hbar GN G hG hGc ((p,e),r•n)).det := by
  apply cofactor_of_radial_pair
  · change inner ℝ n n=1
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
  · intro w
    let W : Space := WithLp.toLp 2 w
    have hz : ‖r•n‖<ρ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one];exact hrρ
    have h := normalChartAt_spatial_gauss s hbar GN G hG hGc p e ρ he hc (r•n) hz W
    have hcoords : (fun i => (r•n) i)=r•(fun i => n i) := by
      funext i
      rfl
    simp only [hcoords,map_smul,LinearMap.smul_apply,smul_eq_mul,real_inner_smul_left] at h
    have hp := mul_left_cancel₀ hr.ne' h
    simpa [W,PiLp.inner_apply,dotProduct,mul_comm] using hp

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/SameAreaReturn.fragment.lean -/

/-! P6683 SOURCE ONLY. The radial density returns to the existing induced
cofactor/tangent-Gram area of the SAME radius-dilated normal embedding.
The area is never defined by a shell integral, entropy or an arbitrary source.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

def originalArea (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (R : ℝ → ℝ) (e : ℝ) : ℝ :=
  gramArea (actualGram (P6614.metric s hbar GN)
    (radiusEmbedding (P6674.normalEmbedding s hbar GN G hG hGc q.1) R q.2)) q.2 e

/-- The derivative of the signed spatial radial defining function. Together
with actual_signed_radius_unit this earns |grad_gamma signedRadius|=1.
The origin is excluded by the common positive lower radius of the shell. -/
theorem signed_radius_hasFDerivAt (z : Space) (hz : z≠0) (r : ℝ) :
    HasFDerivAt (fun y : Space => ‖y‖-r) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have hs := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  have he : (fun y : Space => Real.sqrt (‖y‖^2))=fun y => ‖y‖ := by
    funext y
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg y)]
  rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z)] at hs
  convert hs.sub_const r using 1
  ext w
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [hn]
  <;> ring

/-- Literal SAME-R induced area, through actual Gauss and adjugate. The
squared radius Jacobian is derived from the accepted radius-dilated Gram.
The angular measure is exactly referenceSphereMeasure 1 / the original
accepted sphere surface measure; it is not normalized to mass one. -/
theorem originalArea_radial_density (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (R : ℝ → ℝ) (hR : ContDiffAt ℝ 1 R e) (hr : 0< q.2)
    (hRe : 0< R e) (hRρ : R e<ρ) :
    originalArea s hbar GN G hG hGc q R e =
      (R e)^2 * ∫ n in Metric.sphere (0 : Space) 1,
        spatialDensity s hbar GN G hG hGc q.1 (e,merge (0,R e•n)) ∂referenceSphereMeasure 1 := by
  rw [originalArea,gramArea,
    reference_sphere_integral q.2 hr,
    reference_sphere_integral 1 (by norm_num)]
  simp only [one_smul]
  have hpoint (n : P6658.Sphere) :
      q.2^2 * gramAreaDensity
        (actualGram (P6614.metric s hbar GN)
          (radiusEmbedding (P6674.normalEmbedding s hbar GN G hG hGc q.1) R q.2)) q.2 (e,q.2•(n : Space)) =
      (R e)^2 * spatialDensity s hbar GN G hG hGc q.1 (e,merge (0,R e•(n : Space))) := by
    have hn : ‖(n : Space)‖=1 := by simpa using n.property
    have hco := actual_radial_cofactor s hbar GN G hG hGc q.1 e ρ (R e) he hc hRe hRρ n hn
    have hnvec : (fun i => (q.2•(n : Space)) i/q.2)=fun i => n.1 i := by
      funext i
      simp only [PiLp.smul_apply,smul_eq_mul]
      field_simp [hr.ne']
    rw [gramAreaDensity,hnvec,
      P6674.normal_dilated_Gram s hbar GN G hG hGc q.1 R q.2 e he hR]
    simp only [radiusGram,smul_smul]
    rw [show (R e/q.2)*q.2=R e from div_mul_cancel₀ _ hr.ne']
    rw [Matrix.adjugate_smul]
    simp only [Fintype.card_fin,Nat.reduceSub,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [← P6674.jointGram_actual s hbar GN G hG hGc q.1 e he (R e•(n : Space)),hco]
    rw [Real.sqrt_mul (sq_nonneg ((R e/q.2)^2)),Real.sqrt_sq_eq_abs,
      abs_of_nonneg (sq_nonneg (R e/q.2)),spatialDensity_zero_actual s hbar GN G hG hGc q.1 e he]
    field_simp [hr.ne']
    <;> ring
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hpoint)

theorem originalArea_radius_germ (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (R S : ℝ → ℝ) (hRS : R =ᶠ[𝓝 (0 : ℝ)] S) :
    originalArea s hbar GN G hG hGc q R =ᶠ[𝓝 (0 : ℝ)] originalArea s hbar GN G hG hGc q S := by
  exact P6674.normal_area_radius_germ s hbar GN G hG hGc q.1 R S q.2 hRS

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/NativeShellProfile.fragment.lean -/

/-! P6683 SOURCE ONLY. The actual signed-radial smooth boundary test.
The lower radius bound earns smoothness at the spatial origin; the norm is
never differentiated there. Native tests are made BEFORE either width limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

def shellProfile (α R : ℝ → ℝ) (δ κ : ℝ) (z : ℝ × E) : ℝ :=
  α z.1*δ⁻¹*bump ((merge.symm z.2).1/δ)*κ⁻¹*
    bump ((‖(merge.symm z.2).2‖-R z.1)/κ)
def shellCompact (α : ℝ → ℝ) (δ κ l m : ℝ) : Set (ℝ × E) :=
  tsupport α ×ˢ (merge '' (Icc (-δ) δ ×ˢ
    (Metric.closedBall (0 : Space) (m+κ) ∩ {z : Space | l-κ≤‖z‖})))

theorem shellCompact_isCompact (α : ℝ → ℝ) (hαc : HasCompactSupport α)
    (δ κ l m : ℝ) : IsCompact (shellCompact α δ κ l m) :=
  hαc.prod (((isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)))).image merge.continuous)

theorem shellProfile_support (α R : ℝ → ℝ) (δ κ l m : ℝ)
    (hδ : 0<δ) (hκ : 0<κ) (hR : ∀ e,l < R e ∧ R e < m) :
    tsupport (shellProfile α R δ κ)⊆shellCompact α δ κ l m := by
  apply closure_minimal _ (isClosed_tsupport α |>.prod
    (((isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)))).image merge.continuous).isClosed)
  intro z hz
  have hα : α z.1≠0 := by intro h;exact hz (by simp only [shellProfile,h,zero_mul])
  have ht : bump ((merge.symm z.2).1/δ)≠0 := by intro h;exact hz (by simp only [shellProfile,h,mul_zero,zero_mul])
  have hs : bump ((‖(merge.symm z.2).2‖-R z.1)/κ)≠0 := by intro h;exact hz (by simp only [shellProfile,h,mul_zero])
  have hτ : |(merge.symm z.2).1|≤δ := by
    have h : (merge.symm z.2).1/δ∈tsupport bump := subset_closure ht
    rw [bump_support,mem_Icc] at h
    have hh := abs_le.mpr h
    rw [abs_div,abs_of_pos hδ] at hh
    simpa only [one_mul] using (div_le_iff₀ hδ).mp hh
  have hsp : |‖(merge.symm z.2).2‖-R z.1|≤κ := by
    have h : (‖(merge.symm z.2).2‖-R z.1)/κ∈tsupport bump := subset_closure hs
    rw [bump_support,mem_Icc] at h
    have hh := abs_le.mpr h
    rw [abs_div,abs_of_pos hκ] at hh
    simpa only [one_mul] using (div_le_iff₀ hκ).mp hh
  refine ⟨subset_closure hα,(merge.symm z.2),?_,merge.apply_symm_apply z.2⟩
  refine ⟨abs_le.mp hτ,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    linarith [(abs_le.mp hsp).2,(hR z.1).2]
  · change l-κ≤‖(merge.symm z.2).2‖
    linarith [(abs_le.mp hsp).1,(hR z.1).1]

theorem shellProfile_C1 (α R : ℝ → ℝ) (hα : ContDiff ℝ 1 α) (hR : ContDiff ℝ 1 R)
    (δ κ l : ℝ) (hκ : 0<κ) (hlκ : κ< l) (hRl : ∀ e,l < R e) :
    ContDiff ℝ 1 (shellProfile α R δ κ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : (merge.symm z.2).2=0
  · have harg : (‖(merge.symm z.2).2‖-R z.1)/κ < -1 := by
      rw [hz,norm_zero,zero_sub]
      apply (div_lt_iff₀ hκ).mpr
      linarith [hRl z.1]
    have hc : Continuous (fun w : ℝ × E => (‖(merge.symm w.2).2‖-R w.1)/κ) :=
      (((merge.symm.continuous.comp continuous_snd).snd).norm.sub
        (hR.continuous.comp continuous_fst)).div_const κ
    have hev : shellProfile α R δ κ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds harg)] with w hw
      have hn : (‖(merge.symm w.2).2‖-R w.1)/κ ∉ tsupport bump := by
        rw [bump_support,mem_Icc]
        exact fun h => not_le_of_gt hw h.1
      simp only [shellProfile,image_eq_zero_of_notMem_tsupport hn,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · unfold shellProfile
    exact (((((hα.contDiffAt.comp z contDiffAt_fst).mul contDiffAt_const).mul
      ((bump_smooth.of_le (by simp)).contDiffAt.comp z
        (((merge.symm.contDiff.contDiffAt.comp z contDiffAt_snd).fst).div_const δ))).mul
          contDiffAt_const).mul
            ((bump_smooth.of_le (by simp)).contDiffAt.comp z
              ((((merge.symm.contDiff.contDiffAt.comp z contDiffAt_snd).snd.norm ℝ hz).sub
                (hR.contDiffAt.comp z contDiffAt_fst)).div_const κ)))

theorem shellCompact_admitted (α : ℝ → ℝ) (δ κ l m ρ : ℝ)
    (hδρ : δ<ρ) (hmκ : m+κ<ρ) :
    shellCompact α δ κ l m⊆tsupport α ×ˢ Metric.ball (0 : E) ρ := by
  rintro ⟨a,x⟩ ⟨hzα,v,⟨hτ,hv,hvl⟩,hmerge⟩
  refine ⟨hzα,?_⟩
  rw [← hmerge,Metric.mem_ball,dist_zero_right]
  have hτ' : |v.1|≤δ := abs_le.mpr hτ
  have hv' : ‖v.2‖≤ m+κ := by simpa using hv
  exact (merge_norm_le v.1 v.2).trans_lt (max_lt (hτ'.trans_lt hδρ) (hv'.trans_lt hmκ))

def nativeShellTest (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (ρ : ℝ) (U : Set ℝ) (α R : ℝ → ℝ) (δ κ : ℝ) : ℝ × E → ℝ :=
  pushTest (fixedNormal s hbar GN G hG hGc p) U (Metric.ball 0 (2*ρ))
    (fun z => shellProfile α R δ κ z/actualLapse s hbar GN G hG hGc p z)

def compactShell (A : ℝ × E → ℝ) (α R : ℝ → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  ∫ u in Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) 1),
    α z.1*bump u.1*bump u.2.1*(R z.1+z.2.2*u.2.1)^2 *
      A (z.1,merge (z.2.1*u.1,(R z.1+z.2.2*u.2.1)•u.2.2))
      ∂volume.prod (volume.prod (referenceSphereMeasure 1))

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/ShellRescaling.fragment.lean -/

/-! P6683 SOURCE ONLY. Actual Lebesgue/polar signed-shell substitution.
The original sphere measure and literal r^2 Jacobian are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

theorem signed_shell_substitution (r κ : ℝ) (hκ : 0<κ) (hκr : κ< r)
    (Φ : ℝ → ℝ) (hΦ : Continuous Φ) :
    (∫ t in Ioi (0 : ℝ),κ⁻¹*bump ((t-r)/κ)*Φ t)=
      ∫ a in Icc (-1 : ℝ) 1,bump a*Φ (r+κ*a) := by
  let f : ℝ → ℝ := fun t => κ⁻¹*bump ((t-r)/κ)*Φ t
  have hrestrict : (∫ t in Ioi (0 : ℝ),f t)=∫ t,f t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have ht0 : t≤0 := le_of_not_gt (show ¬0<t from ht)
    have harg : (t-r)/κ < -1 := (div_lt_iff₀ hκ).mpr (by linarith [ht0])
    have hz : (t-r)/κ∉tsupport bump := by rw [bump_support,mem_Icc];exact fun h => not_le_of_gt harg h.1
    simp only [f,image_eq_zero_of_notMem_tsupport hz,mul_zero,zero_mul]
  rw [hrestrict]
  have hd := Measure.integral_comp_mul_left (fun t => f (r+t)) κ
  rw [integral_add_left_eq_self] at hd
  have he : (fun a => f (r+κ*a))=fun a => κ⁻¹*(bump a*Φ (r+κ*a)) := by
    funext a
    simp only [f,add_sub_cancel_left,mul_div_cancel_left₀ _ hκ.ne']
    ring
  rw [he,integral_const_mul,abs_of_pos (inv_pos.mpr hκ),smul_eq_mul] at hd
  have hcancel := mul_left_cancel₀ (inv_ne_zero hκ.ne') hd
  rw [← hcancel]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  have hz : bump a=0 := image_eq_zero_of_notMem_tsupport
    (by simpa only [bump_support] using ha)
  simp only [hz,zero_mul]

theorem spatial_signed_shell_transport (r κ : ℝ) (hκ : 0<κ) (hκr : κ< r)
    (A : Space → ℝ) (hA : Continuous A) :
    (∫ z,κ⁻¹*bump ((‖z‖-r)/κ)*A z)=
      ∫ a in Icc (-1 : ℝ) 1,∫ n in Metric.sphere (0 : Space) 1,
        bump a*(r+κ*a)^2*A ((r+κ*a)•n) ∂referenceSphereMeasure 1 := by
  let f : Space → ℝ := fun z => κ⁻¹*bump ((‖z‖-r)/κ)*A z
  have hfc : Continuous f :=
    (continuous_const.mul (bump_smooth.continuous.comp
      ((continuous_norm.sub continuous_const).div_const κ))).mul hA
  have hfcomp : HasCompactSupport f := by
    apply (isCompact_closedBall (0 : Space) (r+κ)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    by_contra hn
    have hzn : r+κ<‖z‖ := lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hn)
    have harg : 1<(‖z‖-r)/κ := (lt_div_iff₀ hκ).mpr (by linarith)
    have hout : (‖z‖-r)/κ∉tsupport bump := by rw [bump_support,mem_Icc];exact fun h => not_le_of_gt harg h.2
    exact hz (by simp only [f,image_eq_zero_of_notMem_tsupport hout,mul_zero,zero_mul])
  rw [P6658.actual_polar_iterated f (hfc.integrable_of_hasCompactSupport hfcomp)]
  have hrad (n : P6658.Sphere) :
      (∫ t in Ioi (0 : ℝ),t^2*f (t•(n : Space)))=
        ∫ a in Icc (-1 : ℝ) 1,bump a*(r+κ*a)^2*A ((r+κ*a)•(n : Space)) := by
    have hn : ‖(n : Space)‖=1 := by simpa using n.property
    have heq : (∫ t in Ioi (0 : ℝ),t^2*f (t•(n : Space)))=
        ∫ t in Ioi (0 : ℝ),κ⁻¹*bump ((t-r)/κ)*(t^2*A (t•(n : Space))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [f,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<t from ht),hn,mul_one]
      ring
    rw [heq,signed_shell_substitution r κ hκ hκr (fun t => t^2*A (t•(n : Space))) (by fun_prop)]
    apply integral_congr_ae
    exact ae_of_all _ (fun a => by ring)
  simp_rw [hrad]
  have hi : IntegrableOn (fun z : ℝ × P6658.Sphere =>
      bump z.1*(r+κ*z.1)^2*A ((r+κ*z.1)•(z.2 : Space))) (Icc (-1 : ℝ) 1 ×ˢ univ)
      (volume.prod C2GlobalSphereVolume.surface) :=
    (((bump_smooth.continuous.comp continuous_fst).mul
      (by fun_prop)).mul (hA.comp (by fun_prop))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)
  have hiprod : Integrable (fun z : ℝ × P6658.Sphere =>
      bump z.1*(r+κ*z.1)^2*A ((r+κ*z.1)•(z.2 : Space)))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod C2GlobalSphereVolume.surface) := by
    simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] using hi
  rw [← integral_integral_swap hiprod]
  apply setIntegral_congr_fun measurableSet_Icc
  intro a ha
  dsimp only
  rw [reference_sphere_integral 1 (by norm_num)]
  simp only [one_smul]

/-- Exact rescaling of the actual coordinate time/radial shell profile.
R^2 and its later source derivative are literal; no coarea or area output
was assumed to obtain this Lebesgue/polar identity. -/
theorem shellProfile_rescaling (α R : ℝ → ℝ) (δ κ : ℝ) (hδ : 0<δ) (hκ : 0<κ)
    (A : ℝ × E → ℝ) (e : ℝ) (hA : Continuous (fun v => A (e,v))) (hκR : κ< R e) :
    (∫ v,shellProfile α R δ κ (e,v)*A (e,v))=compactShell A α R (e,(δ,κ)) := by
  rw [integral_merge]
  have hτ (τ : ℝ) := spatial_signed_shell_transport (R e) κ hκ hκR
    (fun z => A (e,merge (τ,z)))
      (hA.comp (merge.continuous.comp (continuous_const.prodMk continuous_id)))
  have hi : Integrable
      (fun p : ℝ × Space => shellProfile α R δ κ (e,merge p)*A (e,merge p))
      ((volume : Measure ℝ).prod (volume : Measure Space)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · simp only [shellProfile,merge.symm_apply_apply]
      exact ((((continuous_const.mul continuous_const).mul
        (bump_smooth.continuous.comp (continuous_fst.div_const δ))).mul
          continuous_const).mul
            (bump_smooth.continuous.comp
              ((continuous_snd.norm.sub continuous_const).div_const κ))).mul
                (hA.comp merge.continuous)
    · apply ((isCompact_Icc : IsCompact (Icc (-δ) δ)).prod
        (isCompact_closedBall (0 : Space) (R e+κ))).of_isClosed_subset
        (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_Icc.prod Metric.isClosed_closedBall)
      intro p hp
      have ht : bump (p.1/δ)≠0 := by
        intro hz
        exact hp (by simp only [shellProfile,merge.symm_apply_apply,hz,mul_zero,zero_mul])
      have hs : bump ((‖p.2‖-R e)/κ)≠0 := by
        intro hz
        exact hp (by simp only [shellProfile,merge.symm_apply_apply,hz,mul_zero,zero_mul])
      have htb : p.1/δ∈tsupport bump := subset_closure ht
      have hsb : (‖p.2‖-R e)/κ∈tsupport bump := subset_closure hs
      rw [bump_support,mem_Icc] at htb hsb
      constructor
      · exact ⟨by nlinarith [(le_div_iff₀ hδ).mp htb.1],
          by nlinarith [(div_le_iff₀ hδ).mp htb.2]⟩
      · rw [Metric.mem_closedBall,dist_zero_right]
        nlinarith [(div_le_iff₀ hκ).mp hsb.2]
  change (∫ p : ℝ × Space,shellProfile α R δ κ (e,merge p)*A (e,merge p)
    ∂(volume : Measure ℝ).prod (volume : Measure Space)) = _
  rw [integral_prod _ hi]
  let B : ℝ → ℝ := fun τ =>
    ∫ a in Icc (-1 : ℝ) 1,∫ n in Metric.sphere (0 : Space) 1,
      bump a*(R e+κ*a)^2*A (e,merge (τ,(R e+κ*a)•n)) ∂referenceSphereMeasure 1
  have hspace (τ : ℝ) :
      (∫ z : Space,shellProfile α R δ κ (e,merge (τ,z))*A (e,merge (τ,z)))=
        α e*δ⁻¹*bump (τ/δ)*B τ := by
    have heq : (fun z : Space => shellProfile α R δ κ (e,merge (τ,z))*A (e,merge (τ,z)))=
        fun z => (α e*δ⁻¹*bump (τ/δ))*(κ⁻¹*bump ((‖z‖-R e)/κ)*A (e,merge (τ,z))) := by
      funext z
      simp only [shellProfile,merge.symm_apply_apply]
      ring
    rw [heq,integral_const_mul,hτ τ]
  simp_rw [hspace]
  have htime (C : ℝ → ℝ) :
      δ⁻¹*(∫ τ,bump (τ/δ)*C τ)=∫ a in Icc (-1 : ℝ) 1,bump a*C (δ*a) := by
    let f : ℝ → ℝ := fun τ => bump (τ/δ)*C τ
    have ht := Measure.integral_comp_mul_left f δ
    have hdiv (a : ℝ) : δ*a/δ=a := by field_simp [hδ.ne']
    simp only [f,hdiv,abs_of_pos (inv_pos.mpr hδ),smul_eq_mul] at ht
    calc
      δ⁻¹*(∫ τ,bump (τ/δ)*C τ) = ∫ a,bump a*C (δ*a) := ht.symm
      _ = ∫ a in Icc (-1 : ℝ) 1,bump a*C (δ*a) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro a ha
        have hz : bump a=0 := image_eq_zero_of_notMem_tsupport
          (by simpa only [bump_support] using ha)
        simp only [hz,zero_mul]
  let S : Set Space := Metric.sphere 0 1
  let K : ℝ × (ℝ × Space) → ℝ := fun q =>
    α e*(bump q.1*(bump q.2.1*(R e+κ*q.2.1)^2*
      A (e,merge (δ*q.1,(R e+κ*q.2.1)•q.2.2))))
  have harg : Continuous (fun q : ℝ × (ℝ × Space) =>
      merge (δ*q.1,(R e+κ*q.2.1)•q.2.2)) :=
    merge.continuous.comp (by fun_prop)
  have hK : Continuous K :=
    continuous_const.mul ((bump_smooth.continuous.comp continuous_fst).mul
      (((bump_smooth.continuous.comp continuous_snd.fst).mul (by fun_prop)).mul
        (hA.comp harg)))
  have hKi : Integrable K
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod ((referenceSphereMeasure 1).restrict S))) := by
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact hK.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _)))
  have hKinner (a : ℝ) : Integrable (fun q : ℝ × Space => K (a,q))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod ((referenceSphereMeasure 1).restrict S)) := by
    rw [Measure.prod_restrict]
    exact (hK.comp ((continuous_const (y := a)).prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_sphere _ _))
  have hRhs : compactShell A α R (e,(δ,κ))=
      α e*(∫ a in Icc (-1 : ℝ) 1,bump a*B (δ*a)) := by
    rw [compactShell]
    calc
      _ = ∫ q in Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ S),K q
          ∂volume.prod (volume.prod (referenceSphereMeasure 1)) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun q => by dsimp only [K];ring)
      _ = _ := by
        rw [← Measure.prod_restrict,← Measure.prod_restrict,integral_prod _ hKi]
        have hinner (a : ℝ) :
            (∫ q : ℝ × Space,K (a,q)
              ∂(volume.restrict (Icc (-1 : ℝ) 1)).prod ((referenceSphereMeasure 1).restrict S))=
              ∫ b in Icc (-1 : ℝ) 1,∫ n in S,K (a,(b,n)) ∂referenceSphereMeasure 1 :=
          integral_prod _ (hKinner a)
        simp_rw [hinner]
        simp only [K,B,S]
        simp_rw [integral_const_mul]
  rw [hRhs]
  calc
    (∫ τ,α e*δ⁻¹*bump (τ/δ)*B τ)=α e*(δ⁻¹*(∫ τ,bump (τ/δ)*B τ)) := by
      simp only [mul_assoc,integral_const_mul]
    _ = _ := congrArg (fun z : ℝ => α e*z) (htime B)

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/CompactUniformOuter.fragment.lean -/

/-! P6683 SOURCE ONLY. The ONE compact C1 integration law consumed for
BOTH volume and area outer widths. One width threshold is chosen BEFORE
every original q in J, for the value AND first source derivative.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683

section UniformOuter
variable {P Z W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def compactIntegral (F : (P × (ℝ × W)) × Z → ℝ) (μ : Measure Z) (D : Set Z)
    (a : P × (ℝ × W)) : ℝ := ∫ z in D,F (a,z) ∂μ
def integralDomain (Ω : Set ((P × (ℝ × W)) × Z)) (D : Set Z) : Set (P × (ℝ × W)) :=
  {a | ∀ z∈D,(a,z)∈Ω}

theorem integralDomain_open (Ω : Set ((P × (ℝ × W)) × Z)) (hΩ : IsOpen Ω)
    (D : Set Z) (hD : IsCompact D) : IsOpen (integralDomain Ω D) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have hs : ({a} : Set (P × (ℝ × W))) ×ˢ D⊆Ω := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    rcases Set.mem_singleton_iff.mp hb with rfl
    exact ha z hz
  obtain ⟨U,V,hUo,hVo,haU,hDV,hUV⟩ := generalized_tube_lemma isCompact_singleton hD hΩ hs
  filter_upwards [hUo.mem_nhds (haU (by simp))] with b hb
  exact fun z hz => hUV ⟨hb,hDV hz⟩

theorem compactIntegral_C1 (F : (P × (ℝ × W)) × Z → ℝ)
    (Ω : Set ((P × (ℝ × W)) × Z)) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] (D : Set Z) (hD : IsCompact D) :
    ContDiffOn ℝ 1 (compactIntegral F μ D) (integralDomain Ω D) := by
  apply (integralDomain_open Ω hΩ D hD).contDiffOn_iff.2
  intro a ha
  exact P6658Geometry.local_compact_density_integral_C1 F Ω hΩ hF μ D hD a ha

/-- Compact-uniform OUTER-width convergence, with the exact quantifier
order missing from a merely forall-q collection of limits. No native limit,
uniform jet bound or C2 integral is supplied as a field. -/
theorem compactIntegral_uniform_sourceJet (F : (P × (ℝ × W)) × Z → ℝ)
    (Ω : Set ((P × (ℝ × W)) × Z)) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] (D : Set Z) (hD : IsCompact D)
    (J : Set P) (hJ : IsCompact J)
    (hbase : ∀ q∈J,∀ z∈D,((q,((0 : ℝ),(0 : W))),z)∈Ω) :
    ∀ η : ℝ,0<η → ∃ r : ℝ,0< r ∧ ∀ w : W,‖w‖< r → ∀ q∈J,
      |compactIntegral F μ D (q,(0,w))-compactIntegral F μ D (q,(0,0))|<η ∧
      |deriv (fun e => compactIntegral F μ D (q,(e,w))) 0-
        deriv (fun e => compactIntegral F μ D (q,(e,0))) 0|<η := by
  let T := compactIntegral F μ D
  let O := integralDomain Ω D
  have hO : IsOpen O := integralDomain_open Ω hΩ D hD
  have hT : ContDiffOn ℝ 1 T O := compactIntegral_C1 F Ω hΩ hF μ D hD
  have hJ0 : J ×ˢ ({((0 : ℝ),(0 : W))} : Set (ℝ × W))⊆O := by
    rintro ⟨q,e,w⟩ ⟨hq,hew⟩
    rcases Set.mem_singleton_iff.mp hew with h
    cases h
    exact hbase q hq
  obtain ⟨U,V,hUo,hVo,hJU,h0V,hUV⟩ := generalized_tube_lemma hJ isCompact_singleton hO hJ0
  have hzeroV : ((0 : ℝ),(0 : W))∈V := h0V (by simp)
  obtain ⟨a,ha,haV⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hzeroV)
  let b := a/2
  have hb : 0< b := half_pos ha
  have hlegal (q : P) (hq : q∈J) (w : W) (hw : ‖w‖≤ b) : (q,((0 : ℝ),w))∈O := by
    apply hUV ⟨hJU hq,haV ?_⟩
    simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst,Prod.snd,dist_self,
      dist_zero_right,max_eq_right (norm_nonneg _)]
    exact hw.trans_lt (by dsimp [b];linarith)
  let L : P × W → ℝ × ℝ := fun z =>
    (T (z.1,(0,z.2)),fderiv ℝ T (z.1,(0,z.2)) (0,(1,0)))
  have hL : ContinuousOn L (J ×ˢ Metric.closedBall (0 : W) b) := by
    intro z hz
    have hw : ‖z.2‖≤ b := by simpa using hz.2
    have hc := hT.contDiffAt (hO.mem_nhds (hlegal z.1 hz.1 z.2 hw))
    have hA : Continuous (fun z : P × W => (z.1,((0 : ℝ),z.2))) := by fun_prop
    have hc0 : ContinuousAt T (z.1,((0 : ℝ),z.2)) := hc.continuousAt
    have hc1 : ContinuousAt (fun a : P × (ℝ × W) =>
        fderiv ℝ T a ((0 : P),((1 : ℝ),(0 : W)))) (z.1,((0 : ℝ),z.2)) :=
      (hc.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    have hp : ContinuousAt (fun a : P × (ℝ × W) =>
        (T a,fderiv ℝ T a ((0 : P),((1 : ℝ),(0 : W))))) (z.1,((0 : ℝ),z.2)) :=
      hc0.prodMk hc1
    have hcomp : ContinuousAt L z :=
      hp.comp (f := fun a : P × W => (a.1,((0 : ℝ),a.2))) (x := z) hA.continuousAt
    exact hcomp.continuousWithinAt
  have hcompact := hJ.prod (isCompact_closedBall (0 : W) b)
  have hu := hcompact.uniformContinuousOn_of_continuous hL
  intro η hη
  obtain ⟨c,hc,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  let r := min (b/2) (c/2)
  have hr : 0< r := lt_min (half_pos hb) (half_pos hc)
  refine ⟨r,hr,?_⟩
  intro w hw q hq
  have hwB : ‖w‖≤ b := hw.le.trans (by dsimp [r];linarith [min_le_left (b/2) (c/2)])
  have h0B : ‖(0 : W)‖≤ b := by simpa using hb.le
  have hdist : dist (L (q,w)) (L (q,0))<η := hmod (q,w)
    ⟨hq,by simpa using hwB⟩ (q,0) ⟨hq,by simpa using h0B⟩ (by
      simp only [Prod.dist_eq,Prod.fst,Prod.snd,dist_self,dist_zero_right,
        max_eq_right (norm_nonneg _)]
      exact hw.trans_le (by dsimp [r];linarith [min_le_right (b/2) (c/2)]))
  have hder (u : W) (hu : ‖u‖≤ b) :
      deriv (fun e => T (q,(e,u))) 0=fderiv ℝ T (q,(0,u)) (0,(1,0)) := by
    exact ((((hT.contDiffAt (hO.mem_nhds (hlegal q hq u hu))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) q).prodMk
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u)))).deriv)
  dsimp only [L] at hdist
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,← hder w hwB,← hder 0 h0B] at hdist
  exact max_lt_iff.mp hdist

end UniformOuter
end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/JointActualDensities.fragment.lean -/

/-! P6683 SOURCE ONLY. Actual all-label spatial density regularity, on
the EARNED open positive-Gram domain. No C1/positivity/jet limit is a field.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

def gramDet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (P6674.Label × ℝ) × E) : ℝ :=
  (P6675.ChartLapse.spatial (labelMatrix s hbar GN G hG hGc z)).det
def positiveDomain (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    Set ((P6674.Label × ℝ) × E) :=
  {z | |z.1.2|< P6639.sourceInterval s hbar GN ∧ 0< gramDet s hbar GN G hG hGc z}
def jointDensity (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (P6674.Label × ℝ) × E) : ℝ :=
  spatialDensity s hbar GN G hG hGc z.1.1.1 (z.1.2,z.2)

theorem gramDet_C1At (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (P6674.Label × ℝ) × E) (hz : |z.1.2|< P6639.sourceInterval s hbar GN) :
    ContDiffAt ℝ 1 (gramDet s hbar GN G hG hGc) z := by
  unfold gramDet
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum (fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod (fun i _ => labelMatrix_C1At s hbar GN G hG hGc z hz _ _)))

theorem positiveDomain_open (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    IsOpen (positiveDomain s hbar GN G hG hGc) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [(isOpen_lt continuous_fst.snd.abs continuous_const).mem_nhds hz.1,
    (gramDet_C1At s hbar GN G hG hGc z hz.1).continuousAt.eventually (Ioi_mem_nhds hz.2)]
      with w hw hd
  exact ⟨hw,hd⟩

theorem jointDensity_C1 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ContDiffOn ℝ 1 (jointDensity s hbar GN G hG hGc) (positiveDomain s hbar GN G hG hGc) := by
  apply (positiveDomain_open s hbar GN G hG hGc).contDiffOn_iff.2
  intro z hz
  exact (gramDet_C1At s hbar GN G hG hGc z hz.1).sqrt hz.2.ne'

theorem actual_mem_positiveDomain (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (v : E) (hv : ‖v‖<ρ) : ((q,e),v)∈positiveDomain s hbar GN G hG hGc := by
  obtain ⟨χ,hsrc,hχH,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hc
  have hχfun : (χ : E → E)=fun w => fullNormal s hbar GN G hG hGc ((q.1,e),w) := funext hχH
  have hM : P6675.ChartLapse.pulledMatrix (P6639.actualField s hbar GN e (χ v)) (fderiv ℝ χ v)=
      labelMatrix s hbar GN G hG hGc ((q,e),v) := by simp only [labelMatrix,actualMatrix,hχfun]
  have hp := P6675.ChartLapse.spatial_posDef _
    (P6675.ChartLapse.actual_pulled_symmetric s hbar GN e he.le (χ v) (fderiv ℝ χ v))
    (P6675.ChartLapse.actual_spatial_pulled_positive s hbar GN G hG hGc (P6674.atSource q.1 e)
      χ hχH v (fun w hw => (hspace v hv.le w hw).2))
  have hd := hp.det_pos
  rw [hM] at hd
  exact ⟨he,hd⟩

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/ActualCompactIntegrands.fragment.lean -/

/-! P6683 SOURCE ONLY. BOTH physical rescaled integrands on one actual
positive-Gram domain. Full R^3 / (R+kappa*a)^2 source/shape terms remain.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

abbrev Width := ℝ × ℝ
abbrev Parameter := P6674.Label × (ℝ × Width)
abbrev VolumeKernel := ℝ × (Space × Space)
abbrev AreaKernel := ℝ × (ℝ × Space)
def volumeSet : Set VolumeKernel := Icc (-1 : ℝ) 1 ×ˢ
  (Metric.closedBall (0 : Space) 1 ×ˢ Metric.closedBall (0 : Space) 1)
def areaSet : Set AreaKernel := Icc (-1 : ℝ) 1 ×ˢ
  (Icc (-1 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) 1)
def volumeMeasure : Measure VolumeKernel := volume.prod (volume.prod volume)
def areaMeasure : Measure AreaKernel := volume.prod (volume.prod (referenceSphereMeasure 1))

private instance volumeMeasure_finiteOnCompacts : IsFiniteMeasureOnCompacts volumeMeasure := by
  unfold volumeMeasure
  infer_instance
private instance areaMeasure_finiteOnCompacts : IsFiniteMeasureOnCompacts areaMeasure := by
  unfold areaMeasure
  infer_instance

def volumeMap (R : P6674.Label × ℝ → ℝ) (z : Parameter × VolumeKernel) : (P6674.Label × ℝ) × E :=
  ((z.1.1,z.1.2.1),merge (z.1.2.2.1*z.2.1,
    R (z.1.1,z.1.2.1)•(z.2.2.2+z.1.2.2.2•z.2.2.1)))
def areaMap (R : P6674.Label × ℝ → ℝ) (z : Parameter × AreaKernel) : (P6674.Label × ℝ) × E :=
  ((z.1.1,z.1.2.1),merge (z.1.2.2.1*z.2.1,
    (R (z.1.1,z.1.2.1)+z.1.2.2.2*z.2.2.1)•z.2.2.2))
def profileBase {Z : Type*} (N : Set P6674.Label) (U : Set ℝ) : Set (Parameter × Z) :=
  {z | z.1.1∈N ∧ z.1.2.1∈U}

def volumeIntegrand (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (α : ℝ → ℝ) (R : P6674.Label × ℝ → ℝ) (z : Parameter × VolumeKernel) : ℝ :=
  α z.1.2.1*bump z.2.1*eta z.2.2.1*(R (z.1.1,z.1.2.1))^3*
    jointDensity s hbar GN G hG hGc (volumeMap R z)
def areaIntegrand (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (α : ℝ → ℝ) (R : P6674.Label × ℝ → ℝ) (z : Parameter × AreaKernel) : ℝ :=
  α z.1.2.1*bump z.2.1*bump z.2.2.1*(R (z.1.1,z.1.2.1)+z.1.2.2.2*z.2.2.1)^2*
    jointDensity s hbar GN G hG hGc (areaMap R z)

section PositivePullback
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
theorem positive_pullback_open (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (O : Set Z) (hO : IsOpen O) (L : Z → (P6674.Label × ℝ) × E) (hL : ContDiffOn ℝ 1 L O) :
    IsOpen (O ∩ L ⁻¹' positiveDomain s hbar GN G hG hGc) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [hO.mem_nhds hz.1,((hL.contDiffAt (hO.mem_nhds hz.1)).continuousAt.preimage_mem_nhds
    ((positiveDomain_open s hbar GN G hG hGc).mem_nhds hz.2))] with w hw hwp
  exact ⟨hw,hwp⟩
end PositivePullback

theorem actual_integrands_C1 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (N : Set P6674.Label) (hN : IsOpen N) (U : Set ℝ) (hU : IsOpen U)
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α)
    (R : P6674.Label × ℝ → ℝ) (hR : ContDiffOn ℝ 1 R (N ×ˢ U)) :
    let OV := profileBase N U ∩ (volumeMap R) ⁻¹' positiveDomain s hbar GN G hG hGc
    let OA := profileBase N U ∩ (areaMap R) ⁻¹' positiveDomain s hbar GN G hG hGc
    IsOpen OV ∧ IsOpen OA ∧
      ContDiffOn ℝ 1 (volumeIntegrand s hbar GN G hG hGc α R) OV ∧
      ContDiffOn ℝ 1 (areaIntegrand s hbar GN G hG hGc α R) OA := by
  dsimp only
  have hBV : IsOpen (profileBase (Z := VolumeKernel) N U) :=
    (hN.preimage continuous_fst.fst).inter (hU.preimage continuous_fst.snd.fst)
  have hBA : IsOpen (profileBase (Z := AreaKernel) N U) :=
    (hN.preimage continuous_fst.fst).inter (hU.preimage continuous_fst.snd.fst)
  have hRV : ContDiffOn ℝ 1 (fun z : Parameter × VolumeKernel => R (z.1.1,z.1.2.1)) (profileBase N U) :=
    hR.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst).contDiffOn (fun z hz => hz)
  have hRA : ContDiffOn ℝ 1 (fun z : Parameter × AreaKernel => R (z.1.1,z.1.2.1)) (profileBase N U) :=
    hR.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst).contDiffOn (fun z hz => hz)
  have hVM : ContDiffOn ℝ 1 (volumeMap R) (profileBase N U) := by
    unfold volumeMap
    exact (contDiff_fst.fst.prodMk contDiff_fst.snd.fst).contDiffOn.prodMk
      (merge.contDiff.comp_contDiffOn
        ((contDiff_fst.snd.snd.fst.mul contDiff_snd.fst).contDiffOn.prodMk
          (hRV.smul (contDiff_snd.snd.snd.add (contDiff_fst.snd.snd.snd.smul contDiff_snd.snd.fst)).contDiffOn)))
  have hAM : ContDiffOn ℝ 1 (areaMap R) (profileBase N U) := by
    unfold areaMap
    exact (contDiff_fst.fst.prodMk contDiff_fst.snd.fst).contDiffOn.prodMk
      (merge.contDiff.comp_contDiffOn
        ((contDiff_fst.snd.snd.fst.mul contDiff_snd.fst).contDiffOn.prodMk
          ((hRA.add (contDiff_fst.snd.snd.snd.mul contDiff_snd.snd.fst).contDiffOn).smul contDiffOn_snd.snd.snd)))
  refine ⟨positive_pullback_open s hbar GN G hG hGc _ hBV _ hVM,
    positive_pullback_open s hbar GN G hG hGc _ hBA _ hAM,?_,?_⟩
  · exact (((((hα.comp contDiff_fst.snd.fst).mul
      ((bump_smooth.of_le (by simp)).comp contDiff_snd.fst)).mul
        ((eta_smooth.of_le (by simp)).comp contDiff_snd.snd.fst)).contDiffOn.mul
          ((hRV.pow 3).mono inter_subset_left)).mul
            ((jointDensity_C1 s hbar GN G hG hGc).comp (hVM.mono inter_subset_left) (fun _ hz => hz.2)))
  · exact (((((hα.comp contDiff_fst.snd.fst).mul
      ((bump_smooth.of_le (by simp)).comp contDiff_snd.fst)).mul
        ((bump_smooth.of_le (by simp)).comp contDiff_snd.snd.fst)).contDiffOn.mul
          (((hRA.add (contDiff_fst.snd.snd.snd.mul contDiff_snd.snd.fst).contDiffOn).pow 2).mono inter_subset_left)).mul
            ((jointDensity_C1 s hbar GN G hG hGc).comp (hAM.mono inter_subset_left) (fun _ hz => hz.2)))

theorem volumeIntegral_eq (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (α : ℝ → ℝ) (R : P6674.Label × ℝ → ℝ) (q : P6674.Label) (e : ℝ) (w : Width) :
    compactIntegral (volumeIntegrand s hbar GN G hG hGc α R) volumeMeasure volumeSet (q,(e,w))=
      compactTube (movingDensity s hbar GN G hG hGc q.1 (fun a => R (q,a))) α (e,w) := by
  unfold compactIntegral volumeIntegrand volumeMap jointDensity volumeMeasure volumeSet
    compactTube movingDensity
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by ring)

theorem areaIntegral_eq (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (α : ℝ → ℝ) (R : P6674.Label × ℝ → ℝ) (q : P6674.Label) (e : ℝ) (w : Width) :
    compactIntegral (areaIntegrand s hbar GN G hG hGc α R) areaMeasure areaSet (q,(e,w))=
      compactShell (spatialDensity s hbar GN G hG hGc q.1) α (fun a => R (q,a)) (e,w) := by
  rfl

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/ActualNativeProfileUniform.fragment.lean -/

/-! P6683 SOURCE ONLY. Direct consumed compact-test native law for the
actual boundary profile. Reuses frozen P6680's original sampler/COV/IFT
proofs; no different native weights, auxiliary carrier or limit is supplied.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

def nativeProfile (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (U : Set ℝ) (k : (P6674.Label × ℝ) × E → ℝ) (q : P6674.Label) : ℝ × E → ℝ :=
  relativePush (labelNormal s hbar GN G hG hGc) U (Metric.ball 0 (2*ρ))
    (fun z => k z/actualLapse s hbar GN G hG hGc z.1.1.1 (z.1.2,z.2)) q

/-- One finite native stage BEFORE all original q, for the genuine
physical4-volume and its first source derivative. k's regularity/support
are ordinary compact test data, earned below for the actual signed shell.
-/
theorem actual_native_profile_uniform
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J : Set P6674.Label) (hJ : IsCompact J)
    (U : Set ℝ) (hU : IsOpen U) (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (K : Set (ℝ × E)) (hK : IsCompact K) (hKU : K⊆U ×ˢ Metric.ball (0 : E) ρ)
    (k : (P6674.Label × ℝ) × E → ℝ)
    (hk : ∀ q∈J,ContDiff ℝ 1 (fun z : ℝ × E => k ((q,z.1),z.2)))
    (hks : ∀ q∈J,tsupport (fun z : ℝ × E => k ((q,z.1),z.2))⊆K)
    (hkj : ∀ q∈J,∀ z∈K,ContDiffAt ℝ 1 k ((q,z.1),z.2)) :
    let F := nativeProfile s hbar GN G hG hGc ρ U k
    ∀ η : ℝ,0<η → ∃ n0 : ℕ,∀ n≥n0,∀ q∈J,
      |nativeReadout s hbar GN (F q) n 0-physicalReadout s hbar GN (F q) 0|<η ∧
      |deriv (nativeReadout s hbar GN (F q) n) 0-deriv (physicalReadout s hbar GN (F q)) 0|<η := by
  dsimp only
  let H := labelNormal s hbar GN G hG hGc
  let φ : (P6674.Label × ℝ) × E → ℝ := fun z =>
    k z/actualLapse s hbar GN G hG hGc z.1.1.1 (z.1.2,z.2)
  let F := relativePush H U (Metric.ball 0 (2*ρ)) φ
  have hφ (q : P6674.Label) (hq : q∈J) (z : ℝ × E) (hz : z∈K) : ContDiffAt ℝ 1 φ ((q,z.1),z.2) := by
    have hzu := hKU hz
    have hv : ‖z.2‖<ρ := by simpa using hzu.2
    exact (hkj q hq z hz).div
      (labelLapse_C1At s hbar GN G hG hGc q z.1 ρ hρ (hUs z.1 hzu.1) z.2 hv (hchart q hq z.1 hzu.1))
      (actual_density_over_lapse s hbar GN G hG hGc q.1 z.1 ρ (hUs z.1 hzu.1).le
        (hchart q hq z.1 hzu.1) z.2 hv.le hρ).1.ne'
  have hφs (q : P6674.Label) (hq : q∈J) (z : ℝ × E) (hz : z∉K) : φ ((q,z.1),z.2)=0 := by
    have hzts : z∉tsupport (fun w : ℝ × E => k ((q,w.1),w.2)) := fun h => hz (hks q hq h)
    simp only [φ,image_eq_zero_of_notMem_tsupport hzts,zero_div]
  have hi (q : P6674.Label) (hq : q∈J) (e : ℝ) (he : e∈U) : InjOn (fun v => H ((q,e),v)) (Metric.ball 0 (2*ρ)) := by
    obtain ⟨χ,hsrc,hχH,_⟩ := hchart q hq e he
    change InjOn (P6656.normalExp s hbar GN G hG hGc (P6674.atSource q.1 e))
      (Metric.ball 0 (2*ρ))
    have hχfun : (χ : E → E)=P6656.normalExp s hbar GN G hG hGc (P6674.atSource q.1 e) :=
      funext hχH
    rw [← hχfun]
    simpa only [hsrc] using χ.injOn
  have hD (q : P6674.Label) (hq : q∈J) (e : ℝ) (he : e∈U) (v : E)
      (hv : v∈Metric.ball 0 (2*ρ)) : Function.Bijective
        ((fderiv ℝ H ((q,e),v)).comp (ContinuousLinearMap.inr ℝ (P6674.Label × ℝ) E)) :=
    labelNormal_vertical_bijective s hbar GN G hG hGc q e ρ
      (hUs e he) (hchart q hq e he) v hv
  have hK2 : K⊆U ×ˢ Metric.ball (0 : E) (2*ρ) := by
    intro z hz
    have h := hKU hz
    exact ⟨h.1,Metric.mem_ball.mpr ((Metric.mem_ball.mp h.2).trans (by linarith))⟩
  have hH : ContDiffOn ℝ 2 H {z | z.1.2∈U} :=
    (labelNormal_C2 s hbar GN G hG hGc).mono (fun z hz => hUs z.1.2 hz)
  obtain ⟨hF0,hF1⟩ := relativePush_columns H U hU _ Metric.isOpen_ball J hJ K hK hK2 hH hi hD φ hφ hφs
  have hEach (q : P6674.Label) (hq : q∈J) : ContDiff ℝ 1 (F q) ∧ HasCompactSupport (F q) := by
    have hkc : HasCompactSupport (fun z : ℝ × E => k ((q,z.1),z.2)) := hK.of_isClosed_subset (isClosed_tsupport _) (hks q hq)
    obtain ⟨hp,hpc,hps⟩ := actual_lapse_profile_C1_compact s hbar GN G hG hGc q.1 ρ hρ U hUs
      (hchart q hq) _ (hk q hq) hkc ((hks q hq).trans hKU)
    exact actual_pushTest_C1_compact s hbar GN G hG hGc q.1 ρ U hU hUs (hchart q hq) _ hp hpc
      (fun z hz => hK2 (hks q hq (hps hz)))
  let M : Set E := (fun z : P6674.Label × (ℝ × E) => H ((z.1,z.2.1),z.2.2)) '' (J ×ˢ K)
  have hM : IsCompact M := (hJ.prod hK).image_of_continuousOn
    (hH.continuousOn.comp (by fun_prop) (fun z hz => (hKU hz.2).1))
  obtain ⟨r,hr⟩ := hM.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hzero (q : P6674.Label) (hq : q∈J) (x : E) (hx : r<‖x‖) (e : ℝ) : F q (e,x)=0 := by
    unfold F relativePush pushTest
    split_ifs with hex
    · obtain ⟨v,hv,hvx⟩ := hex.2
      have hinv := chartInverse_left (fun z => H ((q,z.1),z.2)) _ e (hi q hq e hex.1) v hv
      rw [hvx] at hinv
      rw [hinv]
      apply hφs q hq
      intro hzK
      exact not_le_of_gt hx (hr x ⟨(q,(e,v)),⟨hq,hzK⟩,hvx⟩)
    · rfl
  exact P6680.nativeReadout_compactSubset_uniform_firstJet J hJ s hbar GN F
    (fun q hq => (hEach q hq).1) (fun q hq => (hEach q hq).2)
    hF0 hF1 r hzero

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/NativeShellReturn.fragment.lean -/

/-! P6683 SOURCE ONLY. Actual original native finite shell -> genuine
physical4-volume -> SAME chi/full Dchi/lapse -> compact signed radial shell.
Both source-jet components use one stage BEFORE every original q in J.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

theorem native_shell_uniform_firstJet
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (U : Set ℝ) (hU : IsOpen U) (h0U : (0 : ℝ)∈U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (R : P6674.Label × ℝ → ℝ) (hRc : ContDiffOn ℝ 1 R (N ×ˢ U))
    (hRq : ∀ q∈J,ContDiff ℝ 1 (fun e => R (q,e)))
    (l m : ℝ) (hl : 0 < l) (hRm : ∀ q∈J,∀ e,l < R (q,e) ∧ R (q,e) < m)
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) (hαU : tsupport α⊆U)
    (δ κ : ℝ) (hδ : 0<δ) (hδρ : δ<ρ) (hκ : 0<κ) (hκl : κ< l) (hmκρ : m+κ<ρ) :
    let F := fun q => nativeShellTest s hbar GN G hG hGc q.1 ρ U α (fun e => R (q,e)) δ κ
    let T := fun q => compactShell (spatialDensity s hbar GN G hG hGc q.1) α (fun e => R (q,e))
    (∀ q∈J,physicalReadout s hbar GN (F q) =ᶠ[𝓝 (0 : ℝ)] fun e => T q (e,(δ,κ))) ∧
      ∀ η : ℝ,0<η → ∃ n0 : ℕ,∀ n≥n0,∀ q∈J,
        |nativeReadout s hbar GN (F q) n 0-T q (0,(δ,κ))|<η ∧
        |deriv (nativeReadout s hbar GN (F q) n) 0-deriv (fun e => T q (e,(δ,κ))) 0|<η := by
  dsimp only
  let K := shellCompact α δ κ l m
  let k : (P6674.Label × ℝ) × E → ℝ := fun z => shellProfile α (fun e => R (z.1.1,e)) δ κ (z.1.2,z.2)
  let F := fun q => nativeShellTest s hbar GN G hG hGc q.1 ρ U α (fun e => R (q,e)) δ κ
  let T := fun q => compactShell (spatialDensity s hbar GN G hG hGc q.1) α (fun e => R (q,e))
  have hK : IsCompact K := shellCompact_isCompact α hαc δ κ l m
  have hKU : K⊆U ×ˢ Metric.ball (0 : E) ρ := by
    intro z hz
    have h := shellCompact_admitted α δ κ l m ρ hδρ hmκρ hz
    exact ⟨hαU h.1,h.2⟩
  have hk (q : P6674.Label) (hq : q∈J) : ContDiff ℝ 1 (fun z : ℝ × E => k ((q,z.1),z.2)) :=
    shellProfile_C1 α (fun e => R (q,e)) hα (hRq q hq) δ κ l hκ hκl (fun e => (hRm q hq e).1)
  have hks (q : P6674.Label) (hq : q∈J) : tsupport (fun z : ℝ × E => k ((q,z.1),z.2))⊆K :=
    shellProfile_support α (fun e => R (q,e)) δ κ l m hδ hκ (hRm q hq)
  have hkj (q : P6674.Label) (hq : q∈J) (z : ℝ × E) (hz : z∈K) :
      ContDiffAt ℝ 1 k ((q,z.1),z.2) := by
    obtain ⟨hza,v,⟨hτ,hvb,hvl⟩,hvz⟩ := hz
    have hv0 : v.2≠0 := by
      intro hzero
      change l-κ≤‖v.2‖ at hvl
      rw [hzero,norm_zero] at hvl
      linarith
    have hsp0 : (merge.symm z.2).2≠0 := by rw [← hvz,merge.symm_apply_apply];exact hv0
    have heU := hαU hza
    have hRj : ContDiffAt ℝ 1 R (q,z.1) :=
      hRc.contDiffAt ((hN.prod hU).mem_nhds ⟨hJN hq,heU⟩)
    have hspatial : ContDiffAt ℝ 1
        (fun w : (P6674.Label × ℝ) × E => (merge.symm w.2).2) ((q,z.1),z.2) :=
      (merge.symm.contDiff.contDiffAt.comp _ contDiffAt_snd).snd
    have hRlift : ContDiffAt ℝ 1
        (fun w : (P6674.Label × ℝ) × E => R w.1) ((q,z.1),z.2) :=
      hRj.comp (f := fun w : (P6674.Label × ℝ) × E => w.1)
        ((q,z.1),z.2) contDiffAt_fst
    unfold k shellProfile
    exact (((((hα.contDiffAt.comp _ contDiffAt_fst.snd).mul contDiffAt_const).mul
      ((bump_smooth.of_le (by simp)).contDiffAt.comp _
        (((merge.symm.contDiff.contDiffAt.comp _ contDiffAt_snd).fst).div_const δ))).mul
          contDiffAt_const).mul ((bump_smooth.of_le (by simp)).contDiffAt.comp _
            (((hspatial.norm ℝ hsp0).sub hRlift).div_const κ)))
  have hn := actual_native_profile_uniform s hbar GN G hG hGc ρ hρ J hJ U hU hUs hchart K hK hKU k hk hks hkj
  have heq (q : P6674.Label) (hq : q∈J) :
      physicalReadout s hbar GN (F q) =ᶠ[𝓝 (0 : ℝ)] fun e => T q (e,(δ,κ)) := by
    filter_upwards [hU.mem_nhds h0U] with e he
    have hcov := actual_lapse_weighted_physical_return s hbar GN G hG hGc q.1 e ρ hρ
      (hUs e he).le (hchart q hq e he) U he (shellProfile α (fun a => R (q,a)) δ κ) (by
        intro v hv
        apply image_eq_zero_of_notMem_tsupport
        intro hts
        have h := hKU (hks q hq hts)
        exact not_lt_of_ge hv.le (by simpa using h.2))
    exact hcov.trans (shellProfile_rescaling α (fun a => R (q,a)) δ κ hδ hκ
      (spatialDensity s hbar GN G hG hGc q.1) e
        (spatialDensity_fixed_continuous s hbar GN G hG hGc q.1 e (hUs e he))
          (hκl.trans (hRm q hq e).1))
  refine ⟨heq,?_⟩
  intro η hη
  obtain ⟨n0,hn0⟩ := hn η hη
  refine ⟨n0,?_⟩
  intro n hn q hq
  have h : |nativeReadout s hbar GN (F q) n 0-physicalReadout s hbar GN (F q) 0|<η ∧
      |deriv (nativeReadout s hbar GN (F q) n) 0-
        deriv (physicalReadout s hbar GN (F q)) 0|<η := hn0 n hn q hq
  rw [(heq q hq).self_of_nhds,(heq q hq).deriv_eq] at h
  exact h

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/ActualOuterReturn.fragment.lean -/

/-! P6683 SOURCE ONLY. Both outer-width source jets, with one threshold
BEFORE all labels, and exact return of the shell zero width to originalArea.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

theorem compactShell_zero_originalArea (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (α R : ℝ → ℝ) (hR : ContDiffAt ℝ 1 R e) (hr : 0< q.2) (hRe : 0< R e) (hRρ : R e<ρ) :
    compactShell (spatialDensity s hbar GN G hG hGc q.1) α R (e,(0,0))=
      α e*originalArea s hbar GN G hG hGc q R e := by
  rw [compactShell]
  simp only [zero_mul,add_zero]
  calc
    _ = (α e*(R e)^2)*(∫ z in Icc (-1 : ℝ) 1 ×ˢ
        (Icc (-1 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) 1),
          bump z.1*(bump z.2.1*
            spatialDensity s hbar GN G hG hGc q.1 (e,merge (0,R e•z.2.2)))
          ∂volume.prod (volume.prod (referenceSphereMeasure 1))) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by ring)
    _ = α e*originalArea s hbar GN G hG hGc q R e := by
      rw [setIntegral_prod_mul bump
        (fun z : ℝ × Space => bump z.1*
          spatialDensity s hbar GN G hG hGc q.1 (e,merge (0,R e•z.2)))
        (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) 1),
        setIntegral_prod_mul bump
          (fun n : Space => spatialDensity s hbar GN G hG hGc q.1 (e,merge (0,R e•n)))
          (Icc (-1 : ℝ) 1) (Metric.sphere (0 : Space) 1),
        bump_mass_on,one_mul,one_mul,
        originalArea_radial_density s hbar GN G hG hGc q e ρ he hc R hR hr hRe hRρ]
      ring


/-- Geometric zero-width return as a SOURCE GERM. Consequently both the
value and first source derivative equal those of literal SAME-R originalArea.
Alpha and R are test extensions; R0 is the accepted unchanged radius branch.
-/
theorem compactShell_zero_germ (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (ρ : ℝ) (hr : 0< q.2) (U : Set ℝ) (hU : IsOpen U) (h0U : (0 : ℝ)∈U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (R R0 α : ℝ → ℝ) (hR : ContDiff ℝ 1 R) (hRR : R =ᶠ[𝓝 (0 : ℝ)] R0)
    (hRpos : ∀ e,0< R e ∧ R e<ρ) (hα : α =ᶠ[𝓝 (0 : ℝ)] fun _ => 1) :
    (fun e => compactShell (spatialDensity s hbar GN G hG hGc q.1) α R (e,(0,0))) =ᶠ[𝓝 (0 : ℝ)]
      originalArea s hbar GN G hG hGc q R0 := by
  have hareagerm := originalArea_radius_germ s hbar GN G hG hGc q R R0 hRR
  filter_upwards [hU.mem_nhds h0U,hα,hareagerm] with e he hαe ha
  rw [compactShell_zero_originalArea s hbar GN G hG hGc q e ρ (hUs e he) (hchart e he)
    α R hR.contDiffAt hr (hRpos e).1 (hRpos e).2,hαe,one_mul,ha]

theorem actual_outer_uniform_zeroJets
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (U : Set ℝ) (hU : IsOpen U) (h0U : (0 : ℝ)∈U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (R : P6674.Label × ℝ → ℝ) (hR : ContDiffOn ℝ 1 R (N ×ˢ U))
    (m : ℝ) (hmρ : m < ρ) (hR0 : ∀ q∈J,0< R (q,0) ∧ R (q,0)< m)
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α) :
    let TV := fun q => compactTube (movingDensity s hbar GN G hG hGc q.1 (fun e => R (q,e))) α
    let TA := fun q => compactShell (spatialDensity s hbar GN G hG hGc q.1) α (fun e => R (q,e))
    ∀ η : ℝ,0<η → ∃ r : ℝ,0< r ∧ ∀ w : Width,‖w‖< r → ∀ q∈J,
      (|TV q (0,w)-TV q (0,0)|<η ∧
        |deriv (fun e => TV q (e,w)) 0-deriv (fun e => TV q (e,0)) 0|<η) ∧
      (|TA q (0,w)-TA q (0,0)|<η ∧
        |deriv (fun e => TA q (e,w)) 0-deriv (fun e => TA q (e,0)) 0|<η) := by
  dsimp only
  let OV := profileBase (Z := VolumeKernel) N U ∩ (volumeMap R) ⁻¹' positiveDomain s hbar GN G hG hGc
  let OA := profileBase (Z := AreaKernel) N U ∩ (areaMap R) ⁻¹' positiveDomain s hbar GN G hG hGc
  obtain ⟨hOV,hOA,hFV,hFA⟩ := actual_integrands_C1 s hbar GN G hG hGc N hN U hU α hα R hR
  have hbaseV (q : P6674.Label) (hq : q∈J) (z : VolumeKernel) (hz : z∈volumeSet) :
      ((q,((0 : ℝ),((0 : ℝ),0))),z)∈OV := by
    refine ⟨⟨hJN hq,h0U⟩,?_⟩
    have hy : ‖z.2.2‖≤1 := by simpa only [volumeSet,Metric.mem_closedBall,dist_zero_right] using hz.2.2
    have hp := (hR0 q hq).1
    have hv : ‖merge (0,R (q,0)•z.2.2)‖<ρ := by
      have hn := merge_norm_le (0 : ℝ) (R (q,0)•z.2.2)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hn
      exact hn.trans_lt (max_lt (by simpa using hρ)
        ((mul_le_of_le_one_right hp.le hy).trans_lt ((hR0 q hq).2.trans hmρ)))
    simpa only [mem_preimage,volumeMap,zero_mul,zero_smul,add_zero] using
      actual_mem_positiveDomain s hbar GN G hG hGc q 0 ρ (hUs 0 h0U) (hchart q hq 0 h0U) _ hv
  have hbaseA (q : P6674.Label) (hq : q∈J) (z : AreaKernel) (hz : z∈areaSet) :
      ((q,((0 : ℝ),((0 : ℝ),0))),z)∈OA := by
    refine ⟨⟨hJN hq,h0U⟩,?_⟩
    have hn : ‖z.2.2‖=1 := by simpa only [areaSet,Metric.mem_sphere,dist_zero_right] using hz.2.2
    have hp := (hR0 q hq).1
    have hv : ‖merge (0,R (q,0)•z.2.2)‖<ρ := by
      have ht := merge_norm_le (0 : ℝ) (R (q,0)•z.2.2)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hn,mul_one] at ht
      exact ht.trans_lt (max_lt (by simpa using hρ) ((hR0 q hq).2.trans hmρ))
    simpa only [mem_preimage,areaMap,zero_mul,add_zero] using
      actual_mem_positiveDomain s hbar GN G hG hGc q 0 ρ (hUs 0 h0U) (hchart q hq 0 h0U) _ hv
  have hDV : IsCompact volumeSet := isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hDA : IsCompact areaSet := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))
  intro η hη
  obtain ⟨rV,hrV,hV⟩ := compactIntegral_uniform_sourceJet _ OV hOV hFV volumeMeasure volumeSet hDV J hJ hbaseV η hη
  obtain ⟨rA,hrA,hA⟩ := compactIntegral_uniform_sourceJet _ OA hOA hFA areaMeasure areaSet hDA J hJ hbaseA η hη
  refine ⟨min rV rA,lt_min hrV hrA,?_⟩
  intro w hw q hq
  refine ⟨?_,?_⟩
  · simpa only [volumeIntegral_eq] using hV w (hw.trans_le (min_le_left _ _)) q hq
  · simpa only [areaIntegral_eq] using hA w (hw.trans_le (min_le_right _ _)) q hq

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/UniformGeometricTargets.fragment.lean -/

/-! P6683 SOURCE ONLY. Compact-uniform outer-width estimates retargeted
to literal original induced volume and SAME-R gramArea, including the
accepted physical source-area derivative. Pointwise limits identify targets;
uniformity itself is earned independently by the actual compact C1 law.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

def areaDerivative (s : P6614.SpinTwoSource) (hbar GN : ℝ) (q : P6674.Label) : ℝ :=
  -P6658Source.weightedGeometricEinsteinJet s hbar GN
    (P6674.referenceOrigin q.1) (P6674.referenceTime q.1) (P6674.referenceSpace q.1) q.2

theorem actual_uniform_outer_geometric_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (U : Set ℝ) (hU : IsOpen U) (h0U : (0 : ℝ)∈U)
    (hUs : ∀ e∈U,|e|< P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e∈U,P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (R R0 : P6674.Label × ℝ → ℝ) (hR : ContDiffOn ℝ 1 R (N ×ˢ U))
    (hRq : ∀ q∈J,ContDiff ℝ 1 (fun e => R (q,e)))
    (hRR : ∀ q∈J,(fun e => R (q,e)) =ᶠ[𝓝 (0 : ℝ)] fun e => R0 (q,e))
    (l m : ℝ) (hl : 0 < l) (hmρ : m < ρ) (hRm : ∀ q∈J,∀ e,l < R (q,e) ∧ R (q,e) < m)
    (hr : ∀ q∈J,0< q.2)
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α) (hα1 : α =ᶠ[𝓝 (0 : ℝ)] fun _ => 1)
    (hVolume : ∀ q∈J,Tendsto (fun w : Width =>
      (compactTube (movingDensity s hbar GN G hG hGc q.1 (fun e => R (q,e))) α (0,w),
        deriv (fun e => compactTube (movingDensity s hbar GN G hG hGc q.1 (fun a => R (q,a))) α (e,w)) 0))
      (𝓝 (0,0)) (𝓝 (referenceVolume s hbar GN G hG hGc q,0)))
    (hArea : ∀ q∈J,HasDerivAt (originalArea s hbar GN G hG hGc q (fun e => R0 (q,e)))
      (areaDerivative s hbar GN q) 0) :
    let TV := fun q => compactTube (movingDensity s hbar GN G hG hGc q.1 (fun e => R (q,e))) α
    let TA := fun q => compactShell (spatialDensity s hbar GN G hG hGc q.1) α (fun e => R (q,e))
    ∀ η : ℝ,0<η → ∃ r : ℝ,0< r ∧ ∀ w : Width,‖w‖< r → ∀ q∈J,
      (|TV q (0,w)-referenceVolume s hbar GN G hG hGc q|<η ∧
        |deriv (fun e => TV q (e,w)) 0|<η) ∧
      (|TA q (0,w)-originalArea s hbar GN G hG hGc q (fun e => R0 (q,e)) 0|<η ∧
        |deriv (fun e => TA q (e,w)) 0-areaDerivative s hbar GN q|<η) := by
  dsimp only
  let TV := fun q => compactTube (movingDensity s hbar GN G hG hGc q.1 (fun e => R (q,e))) α
  let TA := fun q => compactShell (spatialDensity s hbar GN G hG hGc q.1) α (fun e => R (q,e))
  have hz := actual_outer_uniform_zeroJets s hbar GN G hG hGc ρ hρ J N hJ hN hJN U hU h0U
    hUs hchart R hR m hmρ (fun q hq => ⟨hl.trans (hRm q hq 0).1,(hRm q hq 0).2⟩) α hα
  have hVtarget (q : P6674.Label) (hq : q∈J) :
      (TV q (0,0),deriv (fun e => TV q (e,0)) 0)=(referenceVolume s hbar GN G hG hGc q,0) := by
    have hzero : Tendsto (fun w : Width => (TV q (0,w),deriv (fun e => TV q (e,w)) 0))
        (𝓝 (0,0)) (𝓝 (TV q (0,0),deriv (fun e => TV q (e,0)) 0)) := by
      apply Metric.tendsto_nhds.2
      intro η hη
      obtain ⟨r,hrp,hbound⟩ := hz η hη
      filter_upwards [Metric.ball_mem_nhds (0 : Width) hrp] with w hw
      have h := (hbound w (by simpa only [Metric.mem_ball,dist_zero_right] using hw) q hq).1
      simpa only [Prod.dist_eq,Real.dist_eq] using max_lt h.1 h.2
    exact tendsto_nhds_unique hzero (hVolume q hq)
  have hAtarget (q : P6674.Label) (hq : q∈J) :
      TA q (0,0)=originalArea s hbar GN G hG hGc q (fun e => R0 (q,e)) 0 ∧
      deriv (fun e => TA q (e,0)) 0=areaDerivative s hbar GN q := by
    have heq := compactShell_zero_germ s hbar GN G hG hGc q ρ (hr q hq) U hU h0U hUs
      (hchart q hq) (fun e => R (q,e)) (fun e => R0 (q,e)) α (hRq q hq) (hRR q hq)
        (fun e => ⟨hl.trans (hRm q hq e).1,(hRm q hq e).2.trans hmρ⟩) hα1
    exact ⟨heq.self_of_nhds,heq.deriv_eq.trans (hArea q hq).deriv⟩
  intro η hη
  obtain ⟨r,hrp,hbound⟩ := hz η hη
  refine ⟨r,hrp,?_⟩
  intro w hw q hq
  have h :
      (|TV q (0,w)-TV q (0,0)|<η ∧
        |deriv (fun e => TV q (e,w)) 0-deriv (fun e => TV q (e,0)) 0|<η) ∧
      (|TA q (0,w)-TA q (0,0)|<η ∧
        |deriv (fun e => TA q (e,w)) 0-deriv (fun e => TA q (e,0)) 0|<η) :=
    hbound w hw q hq
  have hv0 : TV q (0,0)=referenceVolume s hbar GN G hG hGc q :=
    congrArg Prod.fst (hVtarget q hq)
  have hv1 : deriv (fun e => TV q (e,0)) 0=0 :=
    congrArg Prod.snd (hVtarget q hq)
  simpa only [hv0,hv1,(hAtarget q hq).1,(hAtarget q hq).2,sub_zero] using h

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6683_c4_actual_native_boundary_return/FullNativeBoundaryReturn.fragment.lean -/

/-! P6683 SOURCE ONLY, UNCOMPILED. Final consumed original native volume
AND signed-radial boundary return. The first source jet is taken at zero.
The native stage is chosen AFTER the fixed positive widths and BEFORE all
original compact labels. The outer width threshold is also BEFORE all labels.
No convergence, unit-gradient, area-identification or lapse premise occurs.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6683
open C2AmbientLorentzChartConnection P6651 P6658Geometry P6680

def NativeBoundaryUniformReturn (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ l m : ℝ) (U : Set ℝ) (J : Set P6674.Label) (α : ℝ → ℝ)
    (R R0 : P6674.Label × ℝ → ℝ) : Prop :=
  let FV := fun q δ σ => nativeTubeTest s hbar GN G hG hGc q.1 ρ U α (fun e => R (q,e)) δ σ
  let FA := fun q δ κ => nativeShellTest s hbar GN G hG hGc q.1 ρ U α (fun e => R (q,e)) δ κ
  let TV := fun q => compactTube (movingDensity s hbar GN G hG hGc q.1 (fun e => R (q,e))) α
  let TA := fun q => compactShell (spatialDensity s hbar GN G hG hGc q.1) α (fun e => R (q,e))
  (∀ δ σ : ℝ,0<δ → δ<ρ → 0<σ → m*(1+σ)<ρ → ∀ q∈J,
    physicalReadout s hbar GN (FV q δ σ) =ᶠ[𝓝 (0 : ℝ)] fun e => TV q (e,(δ,σ))) ∧
  (∀ δ κ : ℝ,0<δ → δ<ρ → 0<κ → κ< l → m+κ<ρ → ∀ q∈J,
    physicalReadout s hbar GN (FA q δ κ) =ᶠ[𝓝 (0 : ℝ)] fun e => TA q (e,(δ,κ))) ∧
  (∀ δV σ δA κ : ℝ,0<δV → δV<ρ → 0<σ → m*(1+σ)<ρ →
      0<δA → δA<ρ → 0<κ → κ< l → m+κ<ρ →
    ∀ η : ℝ,0<η → ∃ n0 : ℕ,∀ n≥n0,∀ q∈J,
      (|nativeReadout s hbar GN (FV q δV σ) n 0-TV q (0,(δV,σ))|<η ∧
        |deriv (nativeReadout s hbar GN (FV q δV σ) n) 0-
          deriv (fun e => TV q (e,(δV,σ))) 0|<η) ∧
      (|nativeReadout s hbar GN (FA q δA κ) n 0-TA q (0,(δA,κ))|<η ∧
        |deriv (nativeReadout s hbar GN (FA q δA κ) n) 0-
          deriv (fun e => TA q (e,(δA,κ))) 0|<η)) ∧
  (∀ η : ℝ,0<η → ∃ r : ℝ,0< r ∧ ∀ wV wA : Width,‖wV‖< r → ‖wA‖< r → ∀ q∈J,
      (|TV q (0,wV)-referenceVolume s hbar GN G hG hGc q|<η ∧
        |deriv (fun e => TV q (e,wV)) 0|<η) ∧
      (|TA q (0,wA)-originalArea s hbar GN G hG hGc q (fun e => R0 (q,e)) 0|<η ∧
        |deriv (fun e => TA q (e,wA)) 0-areaDerivative s hbar GN q|<η))

/-- SAME selected P6677 chart/radius branch; original compact family J.
The geometric fixed-volume identity and geometric area derivative are the
accepted P6677 outputs, not native readout or width-limit premises. The
constructed source collar retains the exact branch germ, without claiming
that R0 stays below rho on the whole earlier epsilon interval.
-/
theorem same_selected_branch_full_native_boundary_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (J N : Set P6674.Label) (hJ : IsCompact J)
    (hN : IsOpen N) (hJN : J⊆N) (ε : ℝ) (hε : 0<ε)
    (hεs : ε≤ P6639.sourceInterval s hbar GN)
    (hchart : ∀ q∈J,∀ e,|e|≤ P6639.sourceInterval s hbar GN →
      P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (hr : ∀ q∈J,0< q.2 ∧ q.2<ρ)
    (R0 : P6674.Label × ℝ → ℝ) (hR0 : ContDiffOn ℝ 1 R0 (N ×ˢ Ioo (-ε) ε))
    (hR00 : ∀ q∈N,R0 (q,0)=q.2)
    (hfixed : ∀ q∈J,∀ e∈Ioo (-ε) ε,
      originalVolume s hbar GN G hG hGc q (fun a => R0 (q,a)) e=
        referenceVolume s hbar GN G hG hGc q)
    (hArea : ∀ q∈J,HasDerivAt (originalArea s hbar GN G hG hGc q (fun e => R0 (q,e)))
      (areaDerivative s hbar GN q) 0) :
    ∃ (δs l m : ℝ) (hδs : 0<δs),δs<ε ∧ 0 < l ∧ l < m ∧ m < ρ ∧
      (∀ q∈J,∀ e,l< radiusExtension δs hδs (fun a => R0 (q,a)) q.2 e ∧
        radiusExtension δs hδs (fun a => R0 (q,a)) q.2 e< m) ∧
      (∀ e : ℝ,|e|≤δs/2 → ∀ q∈J,
        radiusExtension δs hδs (fun a => R0 (q,a)) q.2 e=R0 (q,e)) ∧
      (∀ q∈J,(fun e => radiusExtension δs hδs (fun a => R0 (q,a)) q.2 e)
        =ᶠ[𝓝 (0 : ℝ)] fun e => R0 (q,e)) ∧
      NativeBoundaryUniformReturn s hbar GN G hG hGc ρ l m (Ioo (-ε) ε) J
        (sourceCutoff δs hδs)
        (fun z => radiusExtension δs hδs (fun a => R0 (z.1,a)) z.1.2 z.2) R0 := by
  obtain ⟨δs,l,m,hδs,hδsε,hl,hlm,hmρ,hret⟩ :=
    same_selected_branch_native_return s hbar GN G hG hGc ρ hρ J N hJ hN hJN ε hε hεs
      hchart hr R0 hR0 hR00 hfixed
  let U := Ioo (-ε) ε
  let α : ℝ → ℝ := sourceCutoff δs hδs
  let R : P6674.Label × ℝ → ℝ := fun z => radiusExtension δs hδs (fun a => R0 (z.1,a)) z.1.2 z.2
  let FV := fun q δ σ => nativeTubeTest s hbar GN G hG hGc q.1 ρ U α (fun e => R (q,e)) δ σ
  let TV := fun q => compactTube (movingDensity s hbar GN G hG hGc q.1 (fun e => R (q,e))) α
  have hUs (e : ℝ) (he : e∈U) : |e|< P6639.sourceInterval s hbar GN :=
    (abs_lt.mpr he).trans_le hεs
  have h0U : (0 : ℝ)∈U := by constructor <;> linarith
  have hc := fun q hq e he => hchart q hq e (hUs e he).le
  have hRm : ∀ q∈J,∀ e,l < R (q,e) ∧ R (q,e) < m := fun q hq => (hret q hq).1
  have hRq : ∀ q∈J,ContDiff ℝ 1 (fun e => R (q,e)) := by
    intro q hq
    exact radiusExtension_C1 δs ε hδs hδsε _
      (hR0.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun e he => ⟨hJN hq,he⟩)) q.2
  have hRjoint : ContDiffOn ℝ 1 R (N ×ˢ U) := by
    intro z hz
    exact (radiusExtension_joint_C1At δs ε hδs hδsε N hN R0 hR0 z.1 hz.1 z.2).contDiffWithinAt
  have hRR : ∀ q∈J,(fun e => R (q,e)) =ᶠ[𝓝 (0 : ℝ)] fun e => R0 (q,e) :=
    fun q _ => radiusExtension_germ δs hδs (fun e => R0 (q,e)) q.2
  have hRRuniform (e : ℝ) (he : |e|≤δs/2) (q : P6674.Label) (_hq : q∈J) : R (q,e)=R0 (q,e) := by
    have hβ : radiusCutoff δs hδs e=1 := (radiusCutoff δs hδs).one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,radiusCutoff] using he)
    simp only [R,radiusExtension,hβ,one_mul,add_sub_cancel]
  have hα : ContDiff ℝ 1 α := (sourceCutoff δs hδs).contDiff
  have hαc : HasCompactSupport α := (sourceCutoff δs hδs).hasCompactSupport
  have hαU : tsupport α⊆U := by
    intro e he
    have hb : |e|≤δs/4 := by
      simpa only [α,ContDiffBump.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero,sourceCutoff] using he
    exact abs_lt.mp (hb.trans_lt (by linarith))
  have hα1 : α =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0<δs/8 by positivity)] with e he
    exact (sourceCutoff δs hδs).one_of_mem_closedBall (Metric.ball_subset_closedBall he)
  have hShell := native_shell_uniform_firstJet s hbar GN G hG hGc ρ hρ J N hJ hN hJN U
    isOpen_Ioo h0U hUs hc R hRjoint hRq l m hl hRm α hα hαc hαU
  have hVphys (δ σ : ℝ) (hδ : 0<δ) (hδρ : δ<ρ) (hσ : 0<σ) (hσρ : m*(1+σ)<ρ)
      (q : P6674.Label) (hq : q∈J) :
      physicalReadout s hbar GN (FV q δ σ) =ᶠ[𝓝 (0 : ℝ)] fun e => TV q (e,(δ,σ)) := by
    obtain ⟨_,_,hks⟩ := tubeProfile_C1_compact α (fun e => R (q,e)) hα hαc (hRq q hq)
      l m δ σ ρ hl (hRm q hq) hδ hσ hδρ hσρ
    filter_upwards [isOpen_Ioo.mem_nhds h0U] with e he
    have hcov := actual_lapse_weighted_physical_return s hbar GN G hG hGc q.1 e ρ hρ
      (hUs e he).le (hc q hq e he) U he (tubeProfile α (fun a => R (q,a)) δ σ) (by
        intro v hv
        apply image_eq_zero_of_notMem_tsupport
        intro hts
        exact not_lt_of_ge hv.le (by simpa using (hks hts).2))
    exact hcov.trans (tubeProfile_rescaling α (fun a => R (q,a)) δ σ hδ hσ
      (spatialDensity s hbar GN G hG hGc q.1) e
      (spatialDensity_fixed_continuous s hbar GN G hG hGc q.1 e (hUs e he))
      (hl.trans (hRm q hq e).1))
  have hVstage (δ σ : ℝ) (hδ : 0<δ) (hδρ : δ<ρ) (hσ : 0<σ) (hσρ : m*(1+σ)<ρ) :=
    same_selected_branch_native_uniform_firstJet s hbar GN G hG hGc ρ hρ J N hJ hN hJN
      ε δs hε hδs hδsε hεs hchart R0 hR0 l m hl hmρ hRm δ σ hδ hδρ hσ hσρ
  have hOuter := actual_uniform_outer_geometric_return s hbar GN G hG hGc ρ hρ J N hJ hN hJN U
    isOpen_Ioo h0U hUs hc R R0 hRjoint hRq hRR l m hl hmρ hRm (fun q hq => (hr q hq).1)
      α hα hα1 (fun q hq => (hret q hq).2.2) hArea
  refine ⟨δs,l,m,hδs,hδsε,hl,hlm,hmρ,hRm,hRRuniform,hRR,?_⟩
  change (∀ δ σ,_) ∧ (∀ δ κ,_) ∧ (∀ δV σ δA κ,_) ∧ (∀ η,_)
  refine ⟨hVphys,?_,?_,?_⟩
  · intro δ κ hδ hδρ hκ hκl hmκρ
    exact (hShell δ κ hδ hδρ hκ hκl hmκρ).1
  · intro δV σ δA κ hδV hδVρ hσ hσρ hδA hδAρ hκ hκl hmκρ η hη
    obtain ⟨nV,hnV⟩ := hVstage δV σ hδV hδVρ hσ hσρ η hη
    obtain ⟨nA,hnA⟩ := (hShell δA κ hδA hδAρ hκ hκl hmκρ).2 η hη
    refine ⟨max nV nA,?_⟩
    intro n hn q hq
    have hv := hnV n ((le_max_left _ _).trans hn) q hq
    have heq := hVphys δV σ hδV hδVρ hσ hσρ q hq
    rw [heq.self_of_nhds,heq.deriv_eq] at hv
    exact ⟨hv,hnA n ((le_max_right _ _).trans hn) q hq⟩
  · intro η hη
    obtain ⟨r,hrp,hbound⟩ := hOuter η hη
    exact ⟨r,hrp,fun wV wA hwV hwA q hq => ⟨(hbound wV hwV q hq).1,(hbound wA hwA q hq).2⟩⟩

end SixBirdsQGGR.Continuum.P6683
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/PhysicalPaths.fragment.lean -/

/-! P6686 SOURCE ONLY, UNCOMPILED. Legal physical finite piecewise-C1
paths in the literal local hypersurface. Fields specify curves, ordinary
within-interval derivatives and membership only; no lift/length/distance
comparison is assumed. Arbitrary finite partitions are represented after
the usual affine reparameterization of each nondegenerate piece to [0,1].
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680
abbrev Space := P6674.Space
abbrev E := P6639.E
abbrev I : Set ℝ := Icc 0 1

structure PhysicalPiece (S : Set E) where
  curve : ℝ → E
  velocity : ℝ → E
  continuous_curve : ContinuousOn curve I
  continuous_velocity : ContinuousOn velocity I
  derivative : ∀ t∈I,HasDerivWithinAt curve (velocity t) I t
  legal : ∀ t∈I,curve t∈S

inductive PhysicalPath (S : Set E) : E → E → Type
  | nil (x : E) (hx : x∈S) : PhysicalPath S x x
  | cons {y : E} (c : PhysicalPiece S) (p : PhysicalPath S (c.curve 1) y) :
      PhysicalPath S (c.curve 0) y

def pieceLength (g : E → Metric) {S : Set E} (c : PhysicalPiece S) : ℝ :=
  ∫ t in (0 : ℝ)..1,Real.sqrt (g (c.curve t) (c.velocity t) (c.velocity t))
def pathLength (g : E → Metric) {S : Set E} {x y : E} (p : PhysicalPath S x y) : ℝ := by
  induction p with
  | nil => exact 0
  | cons c p ih => exact pieceLength g c + ih

theorem pieceLength_nonneg (g : E → Metric) {S : Set E} (c : PhysicalPiece S) :
    0≤ pieceLength g c := intervalIntegral.integral_nonneg (by norm_num)
      (fun _ _ => Real.sqrt_nonneg _)
theorem pathLength_nonneg (g : E → Metric) {S : Set E} {x y : E} (p : PhysicalPath S x y) :
    0≤ pathLength g p := by
  induction p with
  | nil => exact le_refl _
  | cons c p ih => exact add_nonneg (pieceLength_nonneg g c) ih

def intrinsicDistance (S : Set E) (g : E → Metric) (x y : E) : ℝ :=
  sInf {L : ℝ | ∃ p : PhysicalPath S x y,pathLength g p=L}
def boundaryDistance (S B : Set E) (g : E → Metric) (x : E) : ℝ :=
  sInf {L : ℝ | ∃ y∈B,∃ p : PhysicalPath S x y,pathLength g p=L}

/-- One structural finite-concatenation/telescoping law, for every finite
number of pieces. No partition enumeration or smoothness at joins. -/
theorem finite_path_radius_bound {S : Set E} (g : E → Metric) (rad : E → ℝ)
    (hpiece : ∀ c : PhysicalPiece S,|rad (c.curve 1)-rad (c.curve 0)|≤ pieceLength g c)
    {x y : E} (p : PhysicalPath S x y) : |rad y-rad x|≤ pathLength g p := by
  induction p with
  | nil => simp only [sub_self,abs_zero,pathLength,le_refl]
  | cons c p ih =>
    calc
      |rad _-rad _|≤|rad _-rad (c.curve 1)|+|rad (c.curve 1)-rad _| := abs_sub_le _ _ _
      _≤ pathLength g p+pieceLength g c := add_le_add ih (hpiece c)
      _=pathLength g (.cons c p) := by simp only [pathLength];ring

def actualEmbedding (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e : ℝ) : Space → E :=
  fun z => P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) (P6656.euclideanSpatialInsertion z)
def actualSheet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) : Set E :=
  actualEmbedding s hbar GN G hG hGc p e '' Metric.ball 0 ρ
def actualBall (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e r : ℝ) : Set E :=
  actualEmbedding s hbar GN G hG hGc p e '' Metric.ball 0 r
def actualSphere (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e r : ℝ) : Set E :=
  actualEmbedding s hbar GN G hG hGc p e '' Metric.sphere 0 r
def actualClosedBall (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e r : ℝ) : Set E :=
  actualEmbedding s hbar GN G hG hGc p e '' Metric.closedBall 0 r

theorem actualEmbedding_original (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e : ℝ) (z : Space) :
    P6619.chart.symm (actualEmbedding s hbar GN G hG hGc p e z)=
      P6674.normalEmbedding s hbar GN G hG hGc p (e,z) := rfl

end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/ArcRadius.fragment.lean -/

/-! P6686 SOURCE ONLY. Absolute arbitrary-endpoint version of the frozen
regularized-radius FTC argument, allowing within derivatives at endpoints.
Every center crossing is legal; no derivative of norm at zero is used. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686

theorem arc_radius_difference_le
    (b : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (c v : ℝ → Space)
    (hc : ContinuousOn c I) (hv : ContinuousOn v I)
    (hd : ∀ t∈I,HasDerivWithinAt c (v t) I t)
    (hs : ∀ t∈I,∀ u w,b (c t) u w=b (c t) w u)
    (hp : ∀ t∈I,∀ u,0≤ b (c t) u u)
    (hG : ∀ t∈I,∀ w,b (c t) (c t) w=inner ℝ (c t) w)
    (hspd : ContinuousOn (fun t => Real.sqrt (b (c t) (v t) (v t))) I) :
    |‖c 1‖-‖c 0‖|≤∫ t in (0 : ℝ)..1,Real.sqrt (b (c t) (v t) (v t)) := by
  have hreg (ε : ℝ) (he : 0<ε) :
      |P6675.regularizedRadius ε (c 1)-P6675.regularizedRadius ε (c 0)|≤
        ∫ t in (0 : ℝ)..1,Real.sqrt (b (c t) (v t) (v t)) := by
    let d : ℝ → ℝ := fun t => inner ℝ (c t) (v t)/P6675.regularizedRadius ε (c t)
    have hr (t : ℝ) : 0< P6675.regularizedRadius ε (c t) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he))
    have hdc : ContinuousOn d I := (hc.inner hv).div
      (Real.continuous_sqrt.comp_continuousOn ((hc.norm.pow 2).add continuousOn_const))
      (fun t _ => (hr t).ne')
    have hder (t : ℝ) (ht : t∈Ioo (0 : ℝ) 1) :
        HasDerivAt (fun a => P6675.regularizedRadius ε (c a)) (d t) t := by
      have hct := (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      exact P6675.regularized_radius_derivative c (v t) t ε he hct
    have hdcu : ContinuousOn d (uIcc (0 : ℝ) 1) := by
      simpa only [I,uIcc_of_le (by norm_num : (0 : ℝ)≤1)] using hdc
    have hspdu : ContinuousOn (fun t => Real.sqrt (b (c t) (v t) (v t))) (uIcc (0 : ℝ) 1) := by
      simpa only [I,uIcc_of_le (by norm_num : (0 : ℝ)≤1)] using hspd
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ)≤1)
      (Real.continuous_sqrt.comp_continuousOn ((hc.norm.pow 2).add continuousOn_const))
      hder hdcu.intervalIntegrable
    have hbound (t : ℝ) (ht : t∈I) : |d t|≤ Real.sqrt (b (c t) (v t) (v t)) := by
      have hplus := P6675.regularized_radial_speed_bound (b (c t)) (hs t ht) (hp t ht)
        (c t) (v t) (hG t ht) ε he
      have hminus := P6675.regularized_radial_speed_bound (b (c t)) (hs t ht) (hp t ht)
        (c t) (-v t) (hG t ht) ε he
      simp only [inner_neg_right,neg_div,map_neg,ContinuousLinearMap.neg_apply,neg_neg] at hminus
      exact abs_le.mpr ⟨by dsimp [d];linarith,hplus⟩
    change (∫ t in (0 : ℝ)..1,d t)=
      P6675.regularizedRadius ε (c 1)-P6675.regularizedRadius ε (c 0) at hFTC
    rw [← hFTC]
    exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num) hdcu.abs.intervalIntegrable
        hspdu.intervalIntegrable hbound)
  have hlim (z : Space) : Tendsto (fun ε : ℝ => P6675.regularizedRadius ε z) (𝓝[>] 0) (𝓝 ‖z‖) := by
    have hcε : Continuous (fun ε : ℝ => Real.sqrt (‖z‖^2+ε^2)) :=
      (continuous_const.add (continuous_id.pow 2)).sqrt
    simpa only [P6675.regularizedRadius,zero_pow (by norm_num : (2 : ℕ)≠0),
      add_zero,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z)] using
        (hcε.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ((hlim (c 1)).sub (hlim (c 0)) |>.abs)
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact hreg ε he

end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/ActualPhysicalLift.fragment.lean -/

/-! P6686 SOURCE ONLY. Physical curve lifting through the SAME actual C2
chart inverse and exact physical/pullback speed equality. No lifted-path
regularity or speed identity is supplied by a path record. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680

def spatialInverse (χ : OpenPartialHomeomorph E E) : E → Space :=
  fun x => (merge.symm (χ.symm x)).2
def liftedVelocity (χ : OpenPartialHomeomorph E E) (c v : ℝ → E) : ℝ → Space :=
  fun t => (merge.symm (fderiv ℝ χ.symm (c t) (v t))).2

theorem insertion_merge (z : Space) : P6656.euclideanSpatialInsertion z=merge (0,z) := by
  ext i
  fin_cases i <;> rfl

section Actual
variable (s : P6614.SpinTwoSource) (hbar GN : ℝ)
  (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
  (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ)
  (χ : OpenPartialHomeomorph E E) (hsrc : χ.source=Metric.ball 0 (2*ρ))
  (hχ : ∀ v,χ v=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) v)
  (hχC : ContDiff ℝ 2 χ) (hι : ContDiffOn ℝ 2 χ.symm χ.target)
include hρ hsrc hχ in
theorem actual_spatial_inverse (z : Space) (hz : ‖z‖<ρ) :
    spatialInverse χ (actualEmbedding s hbar GN G hG hGc p e z)=z ∧
      actualEmbedding s hbar GN G hG hGc p e z∈χ.target := by
  have hv : P6656.euclideanSpatialInsertion z∈χ.source := by
    rw [hsrc,Metric.mem_ball,dist_zero_right]
    exact (P6675.spatialInsertion_bound z).trans_lt (by linarith)
  have hinv := χ.left_inv hv
  rw [hχ] at hinv
  have hcoords := congrArg (fun v : E => (merge.symm v).2) hinv
  exact ⟨by simpa only [spatialInverse,actualEmbedding,insertion_merge,merge.symm_apply_apply] using hcoords,
    by simpa only [actualEmbedding,hχ] using χ.map_source hv⟩

include hρ hsrc hχ in
theorem actual_inverse_reconstruct (x : E) (hx : x∈actualSheet s hbar GN G hG hGc p e ρ) :
    ‖spatialInverse χ x‖<ρ ∧
      actualEmbedding s hbar GN G hG hGc p e (spatialInverse χ x)=x ∧ x∈χ.target := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hz' : ‖z‖<ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  obtain ⟨hi,ht⟩ := actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ z hz'
  exact ⟨by simpa only [hi] using hz',by rw [hi],ht⟩

theorem actualEmbedding_C2 : ContDiff ℝ 2 (actualEmbedding s hbar GN G hG hGc p e) :=
  (P6656.normalExp_C2 s hbar GN G hG hGc (P6674.atSource p e)).comp
    P6656.euclideanSpatialInsertion.contDiff
theorem actualEmbedding_derivative (z w : Space) :
    fderiv ℝ (actualEmbedding s hbar GN G hG hGc p e) z w=
      fderiv ℝ (P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e))
        (P6656.euclideanSpatialInsertion z) (P6656.euclideanSpatialInsertion w) := by
  exact congrArg (fun L : Space →L[ℝ] E => L w)
    (((P6656.normalExp_C2 s hbar GN G hG hGc (P6674.atSource p e)).differentiable
      (by norm_num) _).hasFDerivAt.comp z P6656.euclideanSpatialInsertion.hasFDerivAt).fderiv

include hρ hsrc hχ hι in
theorem actual_piece_lift
    (c : PhysicalPiece (actualSheet s hbar GN G hG hGc p e ρ)) :
    let z := fun t => spatialInverse χ (c.curve t)
    let w := liftedVelocity χ c.curve c.velocity
    ContinuousOn z I ∧ ContinuousOn w I ∧
      (∀ t∈I,HasDerivWithinAt z (w t) I t) ∧
      (∀ t∈I,‖z t‖<ρ) ∧
      (∀ t∈I,actualEmbedding s hbar GN G hG hGc p e (z t)=c.curve t) ∧
      (∀ t∈I,fderiv ℝ (actualEmbedding s hbar GN G hG hGc p e) (z t) (w t)=c.velocity t) := by
  dsimp only
  let z := fun t => spatialInverse χ (c.curve t)
  let w := liftedVelocity χ c.curve c.velocity
  have ht (t : ℝ) (ht : t∈I) := actual_inverse_reconstruct s hbar GN G hG hGc p e ρ hρ
    χ hsrc hχ (c.curve t) (c.legal t ht)
  have hinv (t : ℝ) (h : t∈I) : ContDiffAt ℝ 2 χ.symm (c.curve t) :=
    hι.contDiffAt (χ.open_target.mem_nhds (ht t h).2.2)
  have hz : ContinuousOn z I := by
    intro t h
    exact (merge.symm.continuous.snd.continuousAt.comp_continuousWithinAt
      ((hinv t h).continuousAt.comp_continuousWithinAt (c.continuous_curve t h)))
  have hw : ContinuousOn w I := by
    intro t h
    exact merge.symm.continuous.snd.continuousAt.comp_continuousWithinAt
      ((((hinv t h).continuousAt_fderiv (by norm_num)).comp_continuousWithinAt
        (c.continuous_curve t h)).clm_apply (c.continuous_velocity t h))
  have hd (t : ℝ) (h : t∈I) : HasDerivWithinAt z (w t) I t := by
    exact ((ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt t
      (merge.symm.hasFDerivAt.comp_hasDerivWithinAt t
        (((hinv t h).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t
          (c.derivative t h))))
  refine ⟨hz,hw,hd,fun t h => (ht t h).1,fun t h => (ht t h).2.1,?_⟩
  intro t h
  have hcomp := ((actualEmbedding_C2 s hbar GN G hG hGc p e).differentiable
    (by norm_num) (z t)).hasFDerivAt.comp_hasDerivWithinAt t (hd t h)
  have heq : EqOn (fun a => actualEmbedding s hbar GN G hG hGc p e (z a)) c.curve I :=
    fun a ha => (ht a ha).2.1
  have hphysical : HasDerivWithinAt c.curve
      (fderiv ℝ (actualEmbedding s hbar GN G hG hGc p e) (z t) (w t)) I t :=
    hcomp.congr heq.symm (heq h).symm
  exact (uniqueDiffOn_Icc (by norm_num : (0 : ℝ)<1) t h).eq_deriv I
    hphysical (c.derivative t h)

include hρ hsrc hχ hι in
theorem actual_piece_speed_length
    (c : PhysicalPiece (actualSheet s hbar GN G hG hGc p e ρ)) :
    pieceLength (P6675.physicalMetric s hbar GN e) c=
      ∫ t in (0 : ℝ)..1,Real.sqrt
        (P6675.spatialPullback (P6675.physicalMetric s hbar GN e)
          (P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e))
          (spatialInverse χ (c.curve t)) (liftedVelocity χ c.curve c.velocity t)
          (liftedVelocity χ c.curve c.velocity t)) := by
  have hl := actual_piece_lift s hbar GN G hG hGc p e ρ hρ χ hsrc hχ hι c
  apply intervalIntegral.integral_congr
  intro t ht
  have h : t∈I := by simpa using ht
  dsimp only
  rw [P6675.spatialPullback_apply,
    ← actualEmbedding_derivative s hbar GN G hG hGc p e]
  change Real.sqrt (P6675.physicalMetric s hbar GN e (c.curve t) (c.velocity t) (c.velocity t))=
    Real.sqrt (P6675.physicalMetric s hbar GN e
      (actualEmbedding s hbar GN G hG hGc p e (spatialInverse χ (c.curve t)))
      (fderiv ℝ (actualEmbedding s hbar GN G hG hGc p e) (spatialInverse χ (c.curve t))
        (liftedVelocity χ c.curve c.velocity t))
      (fderiv ℝ (actualEmbedding s hbar GN G hG hGc p e) (spatialInverse χ (c.curve t))
        (liftedVelocity χ c.curve c.velocity t)))
  rw [hl.2.2.2.2.2 t h,hl.2.2.2.2.1 t h]

end Actual
end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/ActualPathBound.fragment.lean -/

/-! P6686 SOURCE ONLY. Actual metric applicability, then every physical
finite piecewise-C1 path. No positive ambient Lorentz norm is introduced. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680

def actualB (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e : ℝ) : Space → Space →L[ℝ] Space →L[ℝ] ℝ :=
  P6675.spatialPullback (P6675.physicalMetric s hbar GN e)
    (P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e))

theorem actual_B_data (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) :
    (∀ z u w,actualB s hbar GN G hG hGc p e z u w=actualB s hbar GN G hG hGc p e z w u) ∧
    (∀ z,‖z‖<ρ → ∀ w,0≤ actualB s hbar GN G hG hGc p e z w w) ∧
    (∀ z,‖z‖<ρ → ∀ w,actualB s hbar GN G hG hGc p e z z w=inner ℝ z w) ∧
    (∀ u w,actualB s hbar GN G hG hGc p e 0 u w=inner ℝ u w) := by
  obtain ⟨χ,hsrc,hχ,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hc
  have hC : (χ : E → E)=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) := funext hχ
  refine ⟨fun z u w => P6675.physicalMetric_symmetric s hbar GN e he.le _ _ _,?_,?_,?_⟩
  · intro z hz w
    by_cases hw : w=0
    · subst w;simp only [map_zero,ContinuousLinearMap.zero_apply];exact le_refl _
    · have hv := hspace (P6656.euclideanSpatialInsertion z)
        ((P6675.spatialInsertion_bound z).trans hz.le) (fun i => w i) (by
          intro h;apply hw;ext i;exact congrFun h i)
      change 0≤ actualLowering s hbar GN
        (e,P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) (P6656.euclideanSpatialInsertion z))
        _ _
      rw [← hχ]
      simpa only [P6656.spatialTangent,
        (P6656.normalExp_hasFDerivAt s hbar GN G hG hGc (P6674.atSource p e) _).fderiv] using hv.2.le
  · intro z hz w
    unfold actualB
    rw [← P6683.normalGram_pair s hbar GN G hG hGc p e he]
    exact P6683.normalChartAt_spatial_gauss s hbar GN G hG hGc p e ρ he
      ⟨χ,hsrc,hχ,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ z hz w
  · intro u w
    have hzero : P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) 0=p.1.2 := by
      rw [← hC];exact hcenter
    have hD : fderiv ℝ (P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e)) 0=
        P6656.physicalFrame s hbar GN (P6674.atSource p e) := by rw [← hC];exact hD0.fderiv
    simp only [actualB,P6675.spatialPullback_apply,map_zero,hD,hzero,P6675.physicalMetric]
    exact (hpair _ _).trans (P6675.eta_spatialInsertion u w)

theorem actual_physical_piece_radius_bound (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (χ : OpenPartialHomeomorph E E) (hsrc : χ.source=Metric.ball 0 (2*ρ))
    (hχ : ∀ v,χ v=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) v)
    (hι : ContDiffOn ℝ 2 χ.symm χ.target)
    (c : PhysicalPiece (actualSheet s hbar GN G hG hGc p e ρ)) :
    |‖spatialInverse χ (c.curve 1)‖-‖spatialInverse χ (c.curve 0)‖|≤
      pieceLength (P6675.physicalMetric s hbar GN e) c := by
  obtain ⟨hzc,hwc,hd,hpath,hrecon,hspeed⟩ := actual_piece_lift s hbar GN G hG hGc p e ρ hρ
    χ hsrc hχ hι c
  obtain ⟨hs,hp,hGauss,hzero⟩ := actual_B_data s hbar GN G hG hGc p e ρ he hc
  have hspd : ContinuousOn (fun t => Real.sqrt (actualB s hbar GN G hG hGc p e
      (spatialInverse χ (c.curve t)) (liftedVelocity χ c.curve c.velocity t)
        (liftedVelocity χ c.curve c.velocity t))) I := by
    have hphys : ContinuousOn (fun t => Real.sqrt (P6675.physicalMetric s hbar GN e
        (c.curve t) (c.velocity t) (c.velocity t))) I :=
      ((((P6675.physicalMetric_C1 s hbar GN e).continuous.comp_continuousOn c.continuous_curve).clm_apply
        c.continuous_velocity).clm_apply c.continuous_velocity).sqrt
    apply hphys.congr
    intro t ht
    simp only [actualB,P6675.spatialPullback_apply,← actualEmbedding_derivative,
      hspeed t ht,hrecon t ht]
    change Real.sqrt (P6675.physicalMetric s hbar GN e
      (actualEmbedding s hbar GN G hG hGc p e (spatialInverse χ (c.curve t)))
      (c.velocity t) (c.velocity t))=
        Real.sqrt (P6675.physicalMetric s hbar GN e (c.curve t) (c.velocity t) (c.velocity t))
    rw [hrecon t ht]
  rw [actual_piece_speed_length s hbar GN G hG hGc p e ρ hρ χ hsrc hχ hι c]
  exact arc_radius_difference_le (actualB s hbar GN G hG hGc p e)
    (fun t => spatialInverse χ (c.curve t)) (liftedVelocity χ c.curve c.velocity)
    hzc hwc hd (fun t _ => hs _)
    (fun t ht => hp _ (hpath t ht)) (fun t ht => hGauss _ (hpath t ht)) hspd

theorem actual_physical_finite_path_radius_bound (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (χ : OpenPartialHomeomorph E E) (hsrc : χ.source=Metric.ball 0 (2*ρ))
    (hχ : ∀ v,χ v=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) v)
    (hι : ContDiffOn ℝ 2 χ.symm χ.target) {x y : E}
    (P : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ) x y) :
    |‖spatialInverse χ y‖-‖spatialInverse χ x‖|≤ pathLength (P6675.physicalMetric s hbar GN e) P :=
  finite_path_radius_bound (P6675.physicalMetric s hbar GN e) (fun z => ‖spatialInverse χ z‖)
    (actual_physical_piece_radius_bound s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι) P

end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/RadialAttainment.fragment.lean -/

/-! P6686 SOURCE ONLY. Constructed physical radial witnesses, center and
annular boundary attainment, on ALL radii below the SAME rho. No rho/2 gate.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680

section Push
variable (s : P6614.SpinTwoSource) (hbar GN : ℝ)
  (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
  (p : P6674.Family) (e ρ : ℝ)
def pushPiece (c v : ℝ → Space) (hd : ∀ t,HasDerivAt c (v t) t) (hv : Continuous v)
    (hlegal : ∀ t∈I,‖c t‖<ρ) : PhysicalPiece (actualSheet s hbar GN G hG hGc p e ρ) where
  curve := fun t => actualEmbedding s hbar GN G hG hGc p e (c t)
  velocity := fun t => fderiv ℝ (actualEmbedding s hbar GN G hG hGc p e) (c t) (v t)
  continuous_curve := (actualEmbedding_C2 s hbar GN G hG hGc p e).continuous.continuousOn.comp
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn (fun _ _ => mem_univ _)
  continuous_velocity :=
    ((((actualEmbedding_C2 s hbar GN G hG hGc p e).fderiv_right (m := 1) (by norm_num)).continuous.comp
      (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt))).clm_apply hv).continuousOn
  derivative := fun t _ => (((actualEmbedding_C2 s hbar GN G hG hGc p e).differentiable
    (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hd t)).hasDerivWithinAt
  legal := fun t ht => ⟨c t,by simpa only [Metric.mem_ball,dist_zero_right] using hlegal t ht,rfl⟩

theorem pushPiece_length (c v : ℝ → Space) (hd : ∀ t,HasDerivAt c (v t) t) (hv : Continuous v)
    (hlegal : ∀ t∈I,‖c t‖<ρ) :
    pieceLength (P6675.physicalMetric s hbar GN e) (pushPiece s hbar GN G hG hGc p e ρ c v hd hv hlegal)=
      ∫ t in (0 : ℝ)..1,Real.sqrt (actualB s hbar GN G hG hGc p e (c t) (v t) (v t)) := by
  unfold pieceLength pushPiece actualB
  simp only [P6675.spatialPullback_apply,← actualEmbedding_derivative]
  rfl

end Push

/-- Every two physical points of the declared local hypersurface have an
actual finite-piece path. Thus no empty-set default in the real infimum is
used for any intrinsic distance on this carrier. This is only a connecting
path; it is not claimed to minimize arbitrary point-to-point distance. -/
theorem actual_path_nonempty (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) {x y : E}
    (hx : x∈actualSheet s hbar GN G hG hGc p e ρ)
    (hy : y∈actualSheet s hbar GN G hG hGc p e ρ) :
    Nonempty (PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ) x y) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  have hz' : ‖z‖<ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hw' : ‖w‖<ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hw
  have hd : ∀ t : ℝ,HasDerivAt (fun a : ℝ => (1-a)•z+a•w) (w-z) t := by
    intro t
    convert (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).smul_const z).add
      ((hasDerivAt_id t).smul_const w) using 1 <;> simp only [zero_sub,one_smul,neg_smul] <;> abel
  have hlegal (t : ℝ) (ht : t∈I) : ‖(1-t)•z+t•w‖<ρ := by
    have hcombo : (1-t)*‖z‖+t*‖w‖<ρ := by
      by_cases ht0 : t=0
      · simpa only [ht0,sub_zero,one_mul,zero_mul,add_zero] using hz'
      have htp : 0< t := lt_of_le_of_ne ht.1 (fun h => ht0 h.symm)
      have hgap := add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hz').le) (mul_pos htp (sub_pos.mpr hw'))
      nlinarith [hgap]
    exact (norm_add_le _ _).trans_lt (by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
        abs_of_nonneg (sub_nonneg.mpr ht.2)] using hcombo)
  let c := pushPiece s hbar GN G hG hGc p e ρ _ _ hd continuous_const hlegal
  have P : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ) (c.curve 0) (c.curve 1) :=
    .cons c (.nil _ (c.legal 1 (by constructor <;> norm_num)))
  refine ⟨?_⟩
  simpa only [c,pushPiece,sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add] using P

theorem center_radial_attainment (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (z : Space) (hz : ‖z‖<ρ) :
    ∃ P : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ)
      (actualEmbedding s hbar GN G hG hGc p e 0) (actualEmbedding s hbar GN G hG hGc p e z),
      pathLength (P6675.physicalMetric s hbar GN e) P=‖z‖ := by
  have hd : ∀ t : ℝ,HasDerivAt (fun a : ℝ => a•z) z t := fun t => by
    simpa only [one_smul] using (hasDerivAt_id t).smul_const z
  have hlegal (t : ℝ) (ht : t∈I) : ‖t•z‖<ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  let c := pushPiece s hbar GN G hG hGc p e ρ (fun t => t•z) (fun _ => z) hd continuous_const hlegal
  let P : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ) (c.curve 0) (c.curve 1) :=
    .cons c (.nil _ (c.legal 1 (by constructor <;> norm_num)))
  have hlen : pathLength (P6675.physicalMetric s hbar GN e) P=‖z‖ := by
    simp only [P,pathLength,add_zero]
    rw [pushPiece_length]
    obtain ⟨hs,hp,hgauss,hzero⟩ := actual_B_data s hbar GN G hG hGc p e ρ he hc
    exact P6675.radial_path_length _ z (fun t ht => hgauss _ (hlegal t ht)) (hzero z z)
  have hresult : ∃ Q : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ)
      (c.curve 0) (c.curve 1),pathLength (P6675.physicalMetric s hbar GN e) Q=‖z‖ :=
    ⟨P,hlen⟩
  have hstart : c.curve 0=actualEmbedding s hbar GN G hG hGc p e 0 := by
    change actualEmbedding s hbar GN G hG hGc p e ((0 : ℝ)•z)=_
    rw [zero_smul]
  have hend : c.curve 1=actualEmbedding s hbar GN G hG hGc p e z := by
    change actualEmbedding s hbar GN G hG hGc p e ((1 : ℝ)•z)=_
    rw [one_smul]
  rw [hstart,hend] at hresult
  exact hresult

def radialBoundaryPoint (z : Space) (r : ℝ) : Space := r•(‖z‖⁻¹•z)

theorem annular_radial_attainment (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ r : ℝ) (hρ : 0<ρ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (hr : 0< r) (hrρ : r<ρ) (z : Space) (hz : ‖z‖<ρ) (hz0 : z≠0) :
    ‖radialBoundaryPoint z r‖=r ∧
      ∃ P : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ)
        (actualEmbedding s hbar GN G hG hGc p e z)
        (actualEmbedding s hbar GN G hG hGc p e (radialBoundaryPoint z r)),
        pathLength (P6675.physicalMetric s hbar GN e) P=|‖z‖-r| := by
  let a := ‖z‖
  let n := a⁻¹•z
  have ha : 0< a := norm_pos_iff.mpr hz0
  have hn : ‖n‖=1 := by simp only [n,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)];exact inv_mul_cancel₀ ha.ne'
  have hanz : a•n=z := by simp only [n,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  let u : ℝ → ℝ := fun t => (1-t)*a+t*r
  have hu (t : ℝ) (ht : t∈I) : 0< u t ∧ u t<ρ := by
    have h1 : 0≤1-t := sub_nonneg.mpr ht.2
    by_cases ht0 : t=0
    · subst t;simpa only [u,sub_zero,one_mul,zero_mul,add_zero] using ⟨ha,hz⟩
    have htp : 0< t := lt_of_le_of_ne ht.1 (fun h => ht0 h.symm)
    have hpos := add_pos_of_nonneg_of_pos (mul_nonneg h1 ha.le) (mul_pos htp hr)
    have hgap := add_pos_of_nonneg_of_pos (mul_nonneg h1 (sub_pos.mpr hz).le)
      (mul_pos htp (sub_pos.mpr hrρ))
    dsimp [u]
    exact ⟨hpos,by nlinarith [hgap]⟩
  have hd : ∀ t,HasDerivAt (fun t => u t•n) ((r-a)•n) t := by
    intro t
    convert ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const a).add
      ((hasDerivAt_id t).mul_const r)).smul_const n using 1 <;> simp only [zero_sub,one_mul] <;> ring
  have hlegal (t : ℝ) (ht : t∈I) : ‖u t•n‖<ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hu t ht).1,hn,mul_one];exact (hu t ht).2
  let c := pushPiece s hbar GN G hG hGc p e ρ (fun t => u t•n) (fun _ => (r-a)•n)
    hd continuous_const hlegal
  let P : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ) (c.curve 0) (c.curve 1) :=
    .cons c (.nil _ (c.legal 1 (by constructor <;> norm_num)))
  obtain ⟨hs,hp,hgauss,hzero⟩ := actual_B_data s hbar GN G hG hGc p e ρ he hc
  have hnn (t : ℝ) (ht : t∈I) : actualB s hbar GN G hG hGc p e (u t•n) n n=1 := by
    have h := hgauss (u t•n) (hlegal t ht) n
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at h
    apply mul_left_cancel₀ (hu t ht).1.ne'
    simpa only [mul_one] using h
  have hlen : pathLength (P6675.physicalMetric s hbar GN e) P=|a-r| := by
    simp only [P,pathLength,add_zero]
    rw [pushPiece_length]
    calc
      _=∫ _t in (0 : ℝ)..1,|r-a| := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
          hnn t (by simpa using ht),mul_one]
        rw [← sq,Real.sqrt_sq_eq_abs]
      _=|a-r| := by simp only [intervalIntegral.integral_const,sub_zero,one_smul,abs_sub_comm]
  refine ⟨?_,?_⟩
  · change ‖r•n‖=r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one]
  · have hstart : c.curve 0=actualEmbedding s hbar GN G hG hGc p e z := by
      change actualEmbedding s hbar GN G hG hGc p e (u 0•n)=_
      simp only [u,sub_zero,one_mul,zero_mul,add_zero,hanz]
    have hend : c.curve 1=actualEmbedding s hbar GN G hG hGc p e (radialBoundaryPoint z r) := by
      change actualEmbedding s hbar GN G hG hGc p e (u 1•n)=_
      simp only [u,sub_self,zero_mul,one_mul,zero_add,radialBoundaryPoint,n,a]
    have hresult : ∃ Q : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ)
        (c.curve 0) (c.curve 1),pathLength (P6675.physicalMetric s hbar GN e) Q=|a-r| :=
      ⟨P,hlen⟩
    rw [hstart,hend] at hresult
    exact hresult

end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/PhysicalDistanceReturn.fragment.lean -/

/-! P6686 SOURCE ONLY. Actual physical path-length infima, not assumed
distance fields. Center distance and boundary distance have constructed
minimizers. The signed distance uses the literal inside/outside ball sign.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680

theorem infimum_of_attained_lower_bound (L : Set ℝ) (a : ℝ) (ha : a∈L)
    (hlo : ∀ b∈L,a≤ b) : sInf L=a :=
  le_antisymm (csInf_le ⟨a,hlo⟩ ha) (le_csInf ⟨a,ha⟩ hlo)

def signedBoundaryDistance (S B inside : Set E) (g : E → Metric) (x : E) : ℝ :=
  if x∈inside then -boundaryDistance S B g x else boundaryDistance S B g x

section Actual
variable (s : P6614.SpinTwoSource) (hbar GN : ℝ)
  (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
  (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ) (he : |e|< P6639.sourceInterval s hbar GN)
  (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
  (χ : OpenPartialHomeomorph E E) (hsrc : χ.source=Metric.ball 0 (2*ρ))
  (hχ : ∀ v,χ v=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) v)
  (hι : ContDiffOn ℝ 2 χ.symm χ.target)

include hρ hsrc hχ in
theorem actual_ball_membership (r : ℝ) (hrρ : r<ρ) (z : Space) (hz : ‖z‖<ρ) :
    actualEmbedding s hbar GN G hG hGc p e z∈actualBall s hbar GN G hG hGc p e r ↔ ‖z‖< r := by
  constructor
  · rintro ⟨w,hw,heq⟩
    have hw' : ‖w‖< r := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    have hiw := (actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ w (hw'.trans hrρ)).1
    have hiz := (actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ z hz).1
    have hwz : w=z := by rw [← hiw,heq,hiz]
    simpa only [hwz] using hw'
  · intro hz';exact ⟨z,by simpa only [Metric.mem_ball,dist_zero_right] using hz',rfl⟩

include hρ he hc hsrc hχ hι in
theorem actual_center_distance (z : Space) (hz : ‖z‖<ρ) :
    intrinsicDistance (actualSheet s hbar GN G hG hGc p e ρ) (P6675.physicalMetric s hbar GN e)
      (actualEmbedding s hbar GN G hG hGc p e 0) (actualEmbedding s hbar GN G hG hGc p e z)=‖z‖ := by
  obtain ⟨P,hP⟩ := center_radial_attainment s hbar GN G hG hGc p e ρ hρ he hc z hz
  unfold intrinsicDistance
  apply infimum_of_attained_lower_bound
    {L : ℝ | ∃ Q : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ)
      (actualEmbedding s hbar GN G hG hGc p e 0) (actualEmbedding s hbar GN G hG hGc p e z),
      pathLength (P6675.physicalMetric s hbar GN e) Q=L} ‖z‖ ⟨P,hP⟩
  rintro L ⟨Q,rfl⟩
  have h := actual_physical_finite_path_radius_bound s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι Q
  rw [(actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ z hz).1,
    (actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ 0 (by simpa using hρ)).1,
    norm_zero,sub_zero,abs_of_nonneg (norm_nonneg z)] at h
  exact h

include hρ he hc hsrc hχ hι in
theorem actual_geodesic_ball (r : ℝ) (hrρ : r<ρ) :
    {x | x∈actualSheet s hbar GN G hG hGc p e ρ ∧
      intrinsicDistance (actualSheet s hbar GN G hG hGc p e ρ) (P6675.physicalMetric s hbar GN e)
        (actualEmbedding s hbar GN G hG hGc p e 0) x< r}=
      actualBall s hbar GN G hG hGc p e r := by
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hd⟩
    have hz' : ‖z‖<ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    exact (actual_ball_membership s hbar GN G hG hGc p e ρ hρ χ hsrc hχ r hrρ z hz').2
      (by simpa only [actual_center_distance s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι z hz'] using hd)
  · rintro ⟨z,hz,rfl⟩
    have hz' : ‖z‖< r := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    refine ⟨⟨z,by simpa only [Metric.mem_ball,dist_zero_right] using hz'.trans hrρ,rfl⟩,?_⟩
    rw [actual_center_distance s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι z (hz'.trans hrρ)]
    exact hz'

include hρ he hc hsrc hχ hι in
theorem actual_boundary_distance (r : ℝ) (hr : 0< r) (hrρ : r<ρ)
    (z : Space) (hz : ‖z‖<ρ) (hz0 : z≠0) :
    boundaryDistance (actualSheet s hbar GN G hG hGc p e ρ)
      (actualSphere s hbar GN G hG hGc p e r) (P6675.physicalMetric s hbar GN e)
      (actualEmbedding s hbar GN G hG hGc p e z)=|‖z‖-r| := by
  obtain ⟨hn,P,hP⟩ := annular_radial_attainment s hbar GN G hG hGc p e ρ r hρ he hc hr hrρ z hz hz0
  unfold boundaryDistance
  apply infimum_of_attained_lower_bound
    {L : ℝ | ∃ y∈actualSphere s hbar GN G hG hGc p e r,
      ∃ Q : PhysicalPath (actualSheet s hbar GN G hG hGc p e ρ)
        (actualEmbedding s hbar GN G hG hGc p e z) y,
        pathLength (P6675.physicalMetric s hbar GN e) Q=L} |‖z‖-r|
    ⟨actualEmbedding s hbar GN G hG hGc p e (radialBoundaryPoint z r),
      ⟨radialBoundaryPoint z r,by simpa only [Metric.mem_sphere,dist_zero_right] using hn,rfl⟩,P,hP⟩
  rintro L ⟨y,⟨w,hw,rfl⟩,Q,rfl⟩
  have hw' : ‖w‖=r := by simpa only [Metric.mem_sphere,dist_zero_right] using hw
  have h := actual_physical_finite_path_radius_bound s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι Q
  rw [(actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ w (by rw [hw'];exact hrρ)).1,
    (actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ z hz).1,hw',abs_sub_comm] at h
  exact h

include hρ he hc hsrc hχ hι in
theorem actual_signed_spatial_distance (r : ℝ) (hr : 0< r) (hrρ : r<ρ)
    (z : Space) (hz : ‖z‖<ρ) (hz0 : z≠0) :
    signedBoundaryDistance (actualSheet s hbar GN G hG hGc p e ρ)
      (actualSphere s hbar GN G hG hGc p e r) (actualBall s hbar GN G hG hGc p e r)
      (P6675.physicalMetric s hbar GN e) (actualEmbedding s hbar GN G hG hGc p e z)=‖z‖-r := by
  unfold signedBoundaryDistance
  rw [actual_boundary_distance s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι r hr hrρ z hz hz0]
  split_ifs with hin
  · have hz' := (actual_ball_membership s hbar GN G hG hGc p e ρ hρ χ hsrc hχ r hrρ z hz).1 hin
    rw [abs_of_neg (sub_neg.mpr hz')];ring
  · have hz' : r≤‖z‖ := le_of_not_gt (fun h => hin
      ((actual_ball_membership s hbar GN G hG hGc p e ρ hρ χ hsrc hχ r hrρ z hz).2 h))
    exact abs_of_nonneg (sub_nonneg.mpr hz')

end Actual
end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/RelativeBoundary.fragment.lean -/

/-! P6686 SOURCE ONLY. Relative topology of the literal physical spatial
hypersurface Sigma. Its ball boundary is NOT an ambient E4 frontier. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680

def relativeBoundary (S B : Set E) : Set E :=
  Subtype.val '' frontier {x : S | (x : E)∈B}

section Actual
variable (s : P6614.SpinTwoSource) (hbar GN : ℝ)
  (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
  (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ)
  (χ : OpenPartialHomeomorph E E) (hsrc : χ.source=Metric.ball 0 (2*ρ))
  (hχ : ∀ v,χ v=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) v)
  (hι : ContDiffOn ℝ 2 χ.symm χ.target)

def actualSheetHomeomorph
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ)
    (χ : OpenPartialHomeomorph E E) (hsrc : χ.source=Metric.ball 0 (2*ρ))
    (hχ : ∀ v,χ v=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) v)
    (hι : ContDiffOn ℝ 2 χ.symm χ.target) :
    Metric.ball (0 : Space) ρ ≃ₜ actualSheet s hbar GN G hG hGc p e ρ := by
  let f : Metric.ball (0 : Space) ρ → actualSheet s hbar GN G hG hGc p e ρ :=
    fun z => ⟨actualEmbedding s hbar GN G hG hGc p e z,⟨z,z.2,rfl⟩⟩
  let g : actualSheet s hbar GN G hG hGc p e ρ → Metric.ball (0 : Space) ρ :=
    fun x => ⟨spatialInverse χ x,by simpa only [Metric.mem_ball,dist_zero_right] using
      (actual_inverse_reconstruct s hbar GN G hG hGc p e ρ hρ χ hsrc hχ x x.2).1⟩
  have hleft : Function.LeftInverse g f := by
    intro z
    apply Subtype.ext
    exact (actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ
      z (by simpa only [Metric.mem_ball,dist_zero_right] using z.2)).1
  have hright : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    exact (actual_inverse_reconstruct s hbar GN G hG hGc p e ρ hρ χ hsrc hχ x x.2).2.1
  have hf : Continuous f :=
    ((actualEmbedding_C2 s hbar GN G hG hGc p e).continuous.comp
      continuous_subtype_val).subtype_mk _
  have hg : Continuous g :=
    (merge.symm.continuous.snd.comp
      (hι.continuousOn.comp_continuous continuous_subtype_val
        (fun x => (actual_inverse_reconstruct s hbar GN G hG hGc p e ρ hρ χ hsrc hχ x x.2).2.2))).subtype_mk _
  exact {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hf
    continuous_invFun := hg }

include hρ hsrc hχ hι in
theorem actual_relative_frontier (r : ℝ) (hr : 0< r) (hrρ : r<ρ) :
    relativeBoundary (actualSheet s hbar GN G hG hGc p e ρ)
      (actualBall s hbar GN G hG hGc p e r)=actualSphere s hbar GN G hG hGc p e r := by
  let H := actualSheetHomeomorph s hbar GN G hG hGc p e ρ hρ χ hsrc hχ hι
  let C : Set (Metric.ball (0 : Space) ρ) := Subtype.val ⁻¹' Metric.ball 0 r
  let B : Set (actualSheet s hbar GN G hG hGc p e ρ) :=
    {x | (x : E)∈actualBall s hbar GN G hG hGc p e r}
  have hpre : H ⁻¹' B=C := by
    ext z
    change actualEmbedding s hbar GN G hG hGc p e (z : Space)∈actualBall s hbar GN G hG hGc p e r ↔
      (z : Space)∈Metric.ball (0 : Space) r
    simpa only [Metric.mem_ball,dist_zero_right] using
      actual_ball_membership s hbar GN G hG hGc p e ρ hρ χ hsrc hχ r hrρ z
        (by simpa only [Metric.mem_ball,dist_zero_right] using z.2)
  have hC : frontier C=Subtype.val ⁻¹' Metric.sphere (0 : Space) r := by
    rw [← Metric.isOpen_ball.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val,frontier_ball (0 : Space) hr.ne']
  have hmem (x : actualSheet s hbar GN G hG hGc p e ρ) :
      x∈frontier B ↔ ‖spatialInverse χ x‖=r := by
    have h := congrArg (fun A : Set (Metric.ball (0 : Space) ρ) => H.symm x∈A) (H.preimage_frontier B)
    rw [hpre,hC] at h
    simp only [Set.mem_preimage,Metric.mem_sphere,dist_zero_right] at h
    rw [H.apply_symm_apply] at h
    have hcoord : ((H.symm x : Metric.ball (0 : Space) ρ) : Space)=spatialInverse χ x := rfl
    rw [hcoord] at h
    exact ⟨fun hx => Eq.mp h hx,fun hx => Eq.mpr h hx⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hyR := (hmem y).1 hy
    exact ⟨spatialInverse χ y,by simpa only [Metric.mem_sphere,dist_zero_right] using hyR,
      (actual_inverse_reconstruct s hbar GN G hG hGc p e ρ hρ χ hsrc hχ y y.2).2.1⟩
  · rintro ⟨z,hz,rfl⟩
    have hzR : ‖z‖=r := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hzρ : ‖z‖<ρ := by rw [hzR];exact hrρ
    let y : actualSheet s hbar GN G hG hGc p e ρ :=
      ⟨actualEmbedding s hbar GN G hG hGc p e z,
        ⟨z,by simpa only [Metric.mem_ball,dist_zero_right] using hzρ,rfl⟩⟩
    refine ⟨y,(hmem y).2 ?_,rfl⟩
    rw [(actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ z hzρ).1]
    exact hzR

end Actual
end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/ClosedOriginalRegion.fragment.lean -/

/-! P6686 SOURCE ONLY. The accepted gramVolume parameter domain is the
CLOSED reference ball. This file makes that literal original-region return
explicit alongside the usual open intrinsic ball; their relative boundaries
are the same actual sphere. No measure-zero replacement is used for the
region identity. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680

section Actual
variable (s : P6614.SpinTwoSource) (hbar GN : ℝ)
  (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
  (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ)
  (χ : OpenPartialHomeomorph E E) (hsrc : χ.source=Metric.ball 0 (2*ρ))
  (hχ : ∀ v,χ v=P6656.normalExp s hbar GN G hG hGc (P6674.atSource p e) v)
  (hι : ContDiffOn ℝ 2 χ.symm χ.target)

include hρ hsrc hχ in
theorem actual_closed_ball_membership (r : ℝ) (hrρ : r<ρ) (z : Space) (hz : ‖z‖<ρ) :
    actualEmbedding s hbar GN G hG hGc p e z∈actualClosedBall s hbar GN G hG hGc p e r ↔ ‖z‖≤ r := by
  constructor
  · rintro ⟨w,hw,heq⟩
    have hw' : ‖w‖≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    have hiw := (actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ w (hw'.trans_lt hrρ)).1
    have hiz := (actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ z hz).1
    have hwz : w=z := by rw [← hiw,heq,hiz]
    simpa only [hwz] using hw'
  · intro hz';exact ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right] using hz',rfl⟩

include hρ hsrc hχ hι in
theorem actual_relative_frontier_closed (r : ℝ) (hr : 0< r) (hrρ : r<ρ) :
    relativeBoundary (actualSheet s hbar GN G hG hGc p e ρ)
      (actualClosedBall s hbar GN G hG hGc p e r)=actualSphere s hbar GN G hG hGc p e r := by
  let H := actualSheetHomeomorph s hbar GN G hG hGc p e ρ hρ χ hsrc hχ hι
  let C : Set (Metric.ball (0 : Space) ρ) := Subtype.val ⁻¹' Metric.closedBall 0 r
  let B : Set (actualSheet s hbar GN G hG hGc p e ρ) :=
    {x | (x : E)∈actualClosedBall s hbar GN G hG hGc p e r}
  have hpre : H ⁻¹' B=C := by
    ext z
    change actualEmbedding s hbar GN G hG hGc p e (z : Space)∈actualClosedBall s hbar GN G hG hGc p e r ↔
      (z : Space)∈Metric.closedBall (0 : Space) r
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      actual_closed_ball_membership s hbar GN G hG hGc p e ρ hρ χ hsrc hχ r hrρ z
        (by simpa only [Metric.mem_ball,dist_zero_right] using z.2)
  have hC : frontier C=Subtype.val ⁻¹' Metric.sphere (0 : Space) r := by
    rw [← Metric.isOpen_ball.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val,frontier_closedBall (0 : Space) hr.ne']
  have hmem (x : actualSheet s hbar GN G hG hGc p e ρ) : x∈frontier B ↔ ‖spatialInverse χ x‖=r := by
    have h := congrArg (fun A : Set (Metric.ball (0 : Space) ρ) => H.symm x∈A) (H.preimage_frontier B)
    rw [hpre,hC] at h
    simp only [Set.mem_preimage,Metric.mem_sphere,dist_zero_right] at h
    rw [H.apply_symm_apply] at h
    have hcoord : ((H.symm x : Metric.ball (0 : Space) ρ) : Space)=spatialInverse χ x := rfl
    rw [hcoord] at h
    exact ⟨fun hx => Eq.mp h hx,fun hx => Eq.mpr h hx⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨spatialInverse χ y,by simpa only [Metric.mem_sphere,dist_zero_right] using (hmem y).1 hy,
      (actual_inverse_reconstruct s hbar GN G hG hGc p e ρ hρ χ hsrc hχ y y.2).2.1⟩
  · rintro ⟨z,hz,rfl⟩
    have hzR : ‖z‖=r := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hzρ : ‖z‖<ρ := by rw [hzR];exact hrρ
    let y : actualSheet s hbar GN G hG hGc p e ρ :=
      ⟨actualEmbedding s hbar GN G hG hGc p e z,
        ⟨z,by simpa only [Metric.mem_ball,dist_zero_right] using hzρ,rfl⟩⟩
    refine ⟨y,(hmem y).2 ?_,rfl⟩
    rw [(actual_spatial_inverse s hbar GN G hG hGc p e ρ hρ χ hsrc hχ z hzρ).1]
    exact hzR

include hρ hsrc hχ hι in
theorem actual_closed_geodesic_ball (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e))
    (r : ℝ) (hrρ : r<ρ) :
    {x | x∈actualSheet s hbar GN G hG hGc p e ρ ∧
      intrinsicDistance (actualSheet s hbar GN G hG hGc p e ρ) (P6675.physicalMetric s hbar GN e)
        (actualEmbedding s hbar GN G hG hGc p e 0) x≤ r}=
      actualClosedBall s hbar GN G hG hGc p e r := by
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hd⟩
    have hz' : ‖z‖<ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    exact (actual_closed_ball_membership s hbar GN G hG hGc p e ρ hρ χ hsrc hχ r hrρ z hz').2
      (by simpa only [actual_center_distance s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι z hz'] using hd)
  · rintro ⟨z,hz,rfl⟩
    have hz' : ‖z‖≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    refine ⟨⟨z,by simpa only [Metric.mem_ball,dist_zero_right] using hz'.trans_lt hrρ,rfl⟩,?_⟩
    rw [actual_center_distance s hbar GN G hG hGc p e ρ hρ he hc χ hsrc hχ hι z (hz'.trans_lt hrρ)]
    exact hz'
end Actual

theorem original_closed_radius_region (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : P6674.Label) (e : ℝ) (R : ℝ → ℝ) (hr0 : 0< q.2) (hr : 0< R e) :
    (fun y : Space => P6658Geometry.radiusEmbedding
      (P6674.normalEmbedding s hbar GN G hG hGc q.1) R q.2 (e,y)) '' Metric.closedBall 0 q.2=
      P6619.chart.symm '' actualClosedBall s hbar GN G hG hGc q.1 e (R e) := by
  have hscale : (fun y : Space => (R e/q.2)•y) '' Metric.closedBall 0 q.2=Metric.closedBall 0 (R e) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hr0)]
      have hy' : ‖y‖≤ q.2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
      have h := mul_le_mul_of_nonneg_left hy' (div_pos hr hr0).le
      simpa only [div_mul_cancel₀ _ hr0.ne'] using h
    · intro hz
      refine ⟨(q.2/R e)•z,?_,?_⟩
      · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr0 hr)]
        have hz' : ‖z‖≤ R e := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
        have h := mul_le_mul_of_nonneg_left hz' (div_pos hr0 hr).le
        simpa only [div_mul_cancel₀ _ hr.ne'] using h
      · simp only [smul_smul]
        field_simp [hr.ne',hr0.ne'] <;> simp only [one_smul]
  rw [actualClosedBall,← hscale,Set.image_image,Set.image_image]
  rfl

end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/AffinePartitionReturn.fragment.lean -/

/-! P6686 SOURCE ONLY. Explicit arbitrary-interval to unit-piece adapter.
Together with finite_path_radius_bound this covers every finite ordered
partition, not merely one chosen partition or globally C1 physical curves.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection

structure IntervalPiece (S : Set E) (a b : ℝ) where
  curve : ℝ → E
  velocity : ℝ → E
  continuous_curve : ContinuousOn curve (Icc a b)
  continuous_velocity : ContinuousOn velocity (Icc a b)
  derivative : ∀ t∈Icc a b,HasDerivWithinAt curve (velocity t) (Icc a b) t
  legal : ∀ t∈Icc a b,curve t∈S

def affinePiece {S : Set E} (a b : ℝ) (hab : a< b) (c : IntervalPiece S a b) : PhysicalPiece S := by
  let φ : ℝ → ℝ := fun t => a+(b-a)*t
  have hmap : MapsTo φ I (Icc a b) := by
    intro t ht
    constructor <;> dsimp [φ] <;> nlinarith [mul_nonneg (sub_pos.mpr hab).le ht.1,
      mul_le_mul_of_nonneg_left ht.2 (sub_pos.mpr hab).le]
  have hφ : Continuous φ := by fun_prop
  have hdφ (t : ℝ) : HasDerivAt φ (b-a) t := by
    simpa only [one_mul,mul_one,zero_add] using (hasDerivAt_const t a).add
      ((hasDerivAt_id t).const_mul (b-a))
  exact {
    curve := fun t => c.curve (φ t)
    velocity := fun t => (b-a)•c.velocity (φ t)
    continuous_curve := c.continuous_curve.comp hφ.continuousOn hmap
    continuous_velocity := continuousOn_const.smul (c.continuous_velocity.comp hφ.continuousOn hmap)
    derivative := fun t ht => by
      simpa only [Function.comp_def,smul_eq_mul,mul_comm] using
        (c.derivative (φ t) (hmap ht)).scomp t (hdφ t).hasDerivWithinAt hmap
    legal := fun t ht => c.legal (φ t) (hmap ht) }

theorem affinePiece_endpoints {S : Set E} (a b : ℝ) (hab : a< b) (c : IntervalPiece S a b) :
    (affinePiece a b hab c).curve 0=c.curve a ∧ (affinePiece a b hab c).curve 1=c.curve b := by
  simp [affinePiece]

/-- Exact physical metric length under the affine change of parameter.
No length comparison or smoothness at partition joins is assumed. -/
theorem affinePiece_length {S : Set E} (a b : ℝ) (hab : a< b) (c : IntervalPiece S a b)
    (g : E → Metric) :
    pieceLength g (affinePiece a b hab c)=
      ∫ t in a..b,Real.sqrt (g (c.curve t) (c.velocity t) (c.velocity t)) := by
  have hδ : 0< b-a := sub_pos.mpr hab
  let f : ℝ → ℝ := fun t => Real.sqrt (g (c.curve t) (c.velocity t) (c.velocity t))
  have hpoint (t : ℝ) : Real.sqrt
      (g (c.curve (a+(b-a)*t)) ((b-a)•c.velocity (a+(b-a)*t)) ((b-a)•c.velocity (a+(b-a)*t)))=
        (b-a)*f (a+(b-a)*t) := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hδ]
  unfold pieceLength
  simp only [affinePiece,hpoint]
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_add f hδ.ne' a (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel] at hsub
  simp_rw [add_comm a] 
  rw [hsub]
  simp only [smul_eq_mul,div_eq_mul_inv,← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul,f]

end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6686_c4_actual_intrinsic_ball_boundary_return/FullIntrinsicReturn.fragment.lean -/

/-! P6686 SOURCE ONLY, UNCOMPILED. The actual local physical identification
consumed by P6609 (5.3) and frozen P6683. No global surface/distance gate,
new chart, new radius, or smaller physical label family is introduced.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.P6686
open C2AmbientLorentzChartConnection P6651 P6680

def LocalIntrinsicReturn (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) : Prop :=
  let H := actualEmbedding s hbar GN G hG hGc p e
  let S := actualSheet s hbar GN G hG hGc p e ρ
  let g := P6675.physicalMetric s hbar GN e
  (∀ z : Space,‖z‖<ρ → intrinsicDistance S g (H 0) (H z)=‖z‖) ∧
  (∀ r : ℝ,0< r → r<ρ →
    {x | x∈S ∧ intrinsicDistance S g (H 0) x< r}=actualBall s hbar GN G hG hGc p e r ∧
    relativeBoundary S (actualBall s hbar GN G hG hGc p e r)=actualSphere s hbar GN G hG hGc p e r ∧
    ∀ z : Space,‖z‖<ρ → z≠0 →
      signedBoundaryDistance S (relativeBoundary S (actualBall s hbar GN G hG hGc p e r))
        (actualBall s hbar GN G hG hGc p e r) g (H z)=‖z‖-r)

/-- Every legal physical finite piecewise-C1 path was quantified in
actual_physical_finite_path_radius_bound. Here its infimum/minimizer and
relative-topological return are assembled for the SAME actual chart.
-/
theorem actual_local_intrinsic_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) :
    LocalIntrinsicReturn s hbar GN G hG hGc p e ρ := by
  obtain ⟨χ,hsrc,hχ,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hc
  have hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e) :=
    ⟨χ,hsrc,hχ,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩
  refine ⟨actual_center_distance s hbar GN G hG hGc p e ρ hρ he hchart χ hsrc hχ hι,?_⟩
  intro r hr hrρ
  have hfront := actual_relative_frontier s hbar GN G hG hGc p e ρ hρ χ hsrc hχ hι r hr hrρ
  refine ⟨actual_geodesic_ball s hbar GN G hG hGc p e ρ hρ he hchart χ hsrc hχ hι r hrρ,hfront,?_⟩
  intro z hz hz0
  rw [hfront]
  exact actual_signed_spatial_distance s hbar GN G hG hGc p e ρ hρ he hchart χ hsrc hχ hι r hr hrρ z hz hz0

def OriginalIntrinsicReturn (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) : Prop :=
  LocalIntrinsicReturn s hbar GN G hG hGc p e ρ ∧
  ∀ r : ℝ,0< r → r<ρ →
    {x | x∈actualSheet s hbar GN G hG hGc p e ρ ∧
      intrinsicDistance (actualSheet s hbar GN G hG hGc p e ρ) (P6675.physicalMetric s hbar GN e)
        (actualEmbedding s hbar GN G hG hGc p e 0) x≤ r}=
      actualClosedBall s hbar GN G hG hGc p e r ∧
    relativeBoundary (actualSheet s hbar GN G hG hGc p e ρ)
      (actualClosedBall s hbar GN G hG hGc p e r)=actualSphere s hbar GN G hG hGc p e r

theorem actual_original_intrinsic_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ) (hρ : 0<ρ) (he : |e|< P6639.sourceInterval s hbar GN)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) :
    OriginalIntrinsicReturn s hbar GN G hG hGc p e ρ := by
  obtain ⟨χ,hsrc,hχ,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩ := hc
  have hchart : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e) :=
    ⟨χ,hsrc,hχ,hcenter,hχC,hι,hD0,hpair,hfuture,hspace,hODE⟩
  refine ⟨actual_local_intrinsic_return s hbar GN G hG hGc p e ρ hρ he hchart,?_⟩
  intro r hr hrρ
  exact ⟨actual_closed_geodesic_ball s hbar GN G hG hGc p e ρ hρ χ hsrc hχ hι he hchart r hrρ,
    actual_relative_frontier_closed s hbar GN G hG hGc p e ρ hρ χ hsrc hχ hι r hr hrρ⟩

theorem actual_center_is_origin (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : P6674.Family) (e ρ : ℝ)
    (hc : P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) :
    actualEmbedding s hbar GN G hG hGc p e 0=p.1.2 := by
  obtain ⟨χ,hsrc,hχ,hcenter,_⟩ := hc
  simpa only [actualEmbedding,map_zero,← hχ] using hcenter

/-- Universal SAME-R0 compact-source-collar consumer. D and its radius
margin are the already earned P6680/P6683 collar, not newly selected here.
For P6683 use its delta_s/2 collar and exact R=R0 equality. All q and every
admitted original r< rho are retained; this theorem chooses no new G/radius.
-/
theorem same_selected_radius_physical_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ D : ℝ) (hρ : 0<ρ) (hD : 0< D) (hDs : D< P6639.sourceInterval s hbar GN)
    (J : Set P6674.Label) (R0 R : P6674.Label × ℝ → ℝ)
    (hrlabel : ∀ q∈J,0< q.2)
    (hchart : ∀ q∈J,∀ e,|e|≤ D →
      P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (hR : ∀ q∈J,∀ e,|e|≤ D → 0< R0 (q,e) ∧ R0 (q,e)<ρ)
    (hRR : ∀ e,|e|≤ D → ∀ q∈J,R (q,e)=R0 (q,e)) :
    ∀ q∈J,∀ e,|e|≤ D →
      OriginalIntrinsicReturn s hbar GN G hG hGc q.1 e ρ ∧
      ((fun y : Space => P6658Geometry.radiusEmbedding
        (P6674.normalEmbedding s hbar GN G hG hGc q.1) (fun t => R0 (q,t)) q.2 (e,y)) ''
          Metric.closedBall 0 q.2=P6619.chart.symm '' actualClosedBall s hbar GN G hG hGc q.1 e (R0 (q,e))) ∧
      ∀ z : Space,‖z‖<ρ → z≠0 →
        signedBoundaryDistance (actualSheet s hbar GN G hG hGc q.1 e ρ)
          (relativeBoundary (actualSheet s hbar GN G hG hGc q.1 e ρ)
            (actualBall s hbar GN G hG hGc q.1 e (R0 (q,e))))
          (actualBall s hbar GN G hG hGc q.1 e (R0 (q,e))) (P6675.physicalMetric s hbar GN e)
          (actualEmbedding s hbar GN G hG hGc q.1 e z)=‖z‖-R (q,e) := by
  intro q hq e he
  have hlocal := actual_original_intrinsic_return s hbar GN G hG hGc q.1 e ρ hρ
    (he.trans_lt hDs) (hchart q hq e he)
  refine ⟨hlocal,original_closed_radius_region s hbar GN G hG hGc q e (fun t => R0 (q,t))
    (hrlabel q hq) (hR q hq e he).1,?_⟩
  intro z hz hz0
  rw [hRR e he q hq]
  exact (hlocal.1.2 (R0 (q,e)) (hR q hq e he).1 (hR q hq e he).2).2.2 z hz hz0

/-- Direct frozen-P6683 output adapter: the common l/R/m bounds and exact
R=R0 on delta_s/2 EARN the needed SAME-R0 source margin. No additional
radius-margin input or new existential source/metric/chart choice remains.
-/
theorem p6683_same_collar_intrinsic_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ δs l m : ℝ) (hρ : 0<ρ) (hδs : 0<δs) (hδss : δs< P6639.sourceInterval s hbar GN)
    (hl : 0 < l) (hmρ : m < ρ) (J : Set P6674.Label) (R0 R : P6674.Label × ℝ → ℝ)
    (hrlabel : ∀ q∈J,0< q.2)
    (hchart : ∀ q∈J,∀ e,|e|≤δs/2 →
      P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource q.1 e))
    (hRm : ∀ q∈J,∀ e,l < R (q,e) ∧ R (q,e) < m)
    (hRR : ∀ e,|e|≤δs/2 → ∀ q∈J,R (q,e)=R0 (q,e)) :
    ∀ q∈J,∀ e,|e|≤δs/2 → OriginalIntrinsicReturn s hbar GN G hG hGc q.1 e ρ ∧
      ∀ z : Space,‖z‖<ρ → z≠0 →
        signedBoundaryDistance (actualSheet s hbar GN G hG hGc q.1 e ρ)
          (relativeBoundary (actualSheet s hbar GN G hG hGc q.1 e ρ)
            (actualBall s hbar GN G hG hGc q.1 e (R0 (q,e))))
          (actualBall s hbar GN G hG hGc q.1 e (R0 (q,e))) (P6675.physicalMetric s hbar GN e)
          (actualEmbedding s hbar GN G hG hGc q.1 e z)=‖z‖-R (q,e) := by
  have hR0 (q : P6674.Label) (hq : q∈J) (e : ℝ) (he : |e|≤δs/2) :
      0< R0 (q,e) ∧ R0 (q,e)<ρ := by
    rw [← hRR e he q hq]
    exact ⟨hl.trans (hRm q hq e).1,(hRm q hq e).2.trans hmρ⟩
  have hfull := same_selected_radius_physical_return s hbar GN G hG hGc ρ (δs/2) hρ
    (half_pos hδs) (by linarith) J R0 R hrlabel hchart hR0 hRR
  intro q hq e he
  exact ⟨(hfull q hq e he).1,(hfull q hq e he).2.2⟩

end SixBirdsQGGR.Continuum.P6686
end


/- Frozen input: p6689_c4_actual_native_physical_geometry_owner/ActualPhysicalGeometryReturn.fragment.lean -/

/-! ROOT SOURCE ONLY. Compose the accepted actual normal-ball construction
with the frozen native volume/area and physical intrinsic-distance returns.
The original physical source, G/rho, compact labels and exact-volume R0
are shared by every returned observable. No desired native limit, distance,
area derivative or source collar is supplied as an input to this theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualNativePhysicalGeometryReturn
open C2AmbientLorentzChartConnection P6651 P6658Geometry

theorem actual_native_physical_geometry_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0< hbar) (hGN : 0< GN)
    (K : Set P6674.Family) (hK : IsCompact K)
    (hL : ∀ p∈K,P6656.FutureLorentz p.2) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0<ρ ∧
      (∀ p∈K,∀ e : ℝ,|e|≤ P6639.sourceInterval s hbar GN →
        P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) ∧
      ∀ J : Set P6674.Label,IsCompact J →
      (∀ q∈J,q.1∈K ∧ 0< q.2 ∧ q.2<ρ) →
      ∃ (N : Set P6674.Label) (ε : ℝ) (R0 : P6674.Label × ℝ → ℝ)
        (δs l m : ℝ) (hδs : 0<δs),
        IsOpen N ∧ J⊆N ∧ 0<ε ∧ ε≤ P6639.sourceInterval s hbar GN ∧
        ContDiffOn ℝ 1 R0 (N ×ˢ Ioo (-ε) ε) ∧
        (∀ q∈N,R0 (q,0)=q.2) ∧
        (∀ q∈J,∀ e∈Ioo (-ε) ε,
          P6680.originalVolume s hbar GN G hG hGc q (fun t => R0 (q,t)) e=
            P6680.referenceVolume s hbar GN G hG hGc q) ∧
        (∀ q∈J,HasDerivAt (P6683.originalArea s hbar GN G hG hGc q (fun t => R0 (q,t)))
          (P6683.areaDerivative s hbar GN q) 0 ∧
          HasDerivAt (fun e => (1/(4*GN*hbar))*
            P6683.originalArea s hbar GN G hG hGc q (fun t => R0 (q,t)) e)
            (-(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
              (P6674.referenceOrigin q.1) (P6674.referenceTime q.1)
                (P6674.referenceSpace q.1) q.2) 0) ∧
        δs<ε ∧ 0 < l ∧ l < m ∧ m < ρ ∧
        P6683.NativeBoundaryUniformReturn s hbar GN G hG hGc ρ l m (Ioo (-ε) ε) J
          (P6680.sourceCutoff δs hδs)
          (fun z => P6680.radiusExtension δs hδs (fun a => R0 (z.1,a)) z.1.2 z.2) R0 ∧
        ∀ q∈J,∀ e : ℝ,|e|≤δs/2 →
          P6686.OriginalIntrinsicReturn s hbar GN G hG hGc q.1 e ρ ∧
          ((fun y : P6674.Space => radiusEmbedding
            (P6674.normalEmbedding s hbar GN G hG hGc q.1) (fun t => R0 (q,t)) q.2 (e,y)) ''
              Metric.closedBall 0 q.2=
            P6619.chart.symm '' P6686.actualClosedBall s hbar GN G hG hGc q.1 e (R0 (q,e))) ∧
          ∀ z : P6674.Space,‖z‖<ρ → z≠0 →
            P6686.signedBoundaryDistance
              (P6686.actualSheet s hbar GN G hG hGc q.1 e ρ)
              (P6686.relativeBoundary (P6686.actualSheet s hbar GN G hG hGc q.1 e ρ)
                (P6686.actualBall s hbar GN G hG hGc q.1 e (R0 (q,e))))
              (P6686.actualBall s hbar GN G hG hGc q.1 e (R0 (q,e)))
              (P6675.physicalMetric s hbar GN e)
              (P6686.actualEmbedding s hbar GN G hG hGc q.1 e z)=‖z‖-R0 (q,e) := by
  obtain ⟨G,hG,hGc,ρ,hρ,hchart,hspace,hbranches⟩ :=
    P6674.actual_compact_normal_ball_return s hbar GN hhbar hGN K hK hL
  refine ⟨G,hG,hGc,ρ,hρ,hchart,?_⟩
  intro J hJ hJK
  obtain ⟨N,ε,δ,R0,hN,hJN,hε,hεs,hδ,hδle,hR0,hR00,hfixed,hvolumeJet,harea⟩ :=
    hbranches J hJ hJK
  have hc (q : P6674.Label) (hq : q∈J) (e : ℝ)
      (he : |e|≤ P6639.sourceInterval s hbar GN) := hchart q.1 (hJK q hq).1 e he
  have hr (q : P6674.Label) (hq : q∈J) : 0< q.2 ∧ q.2<ρ := (hJK q hq).2
  have hv (q : P6674.Label) (hq : q∈J) (e : ℝ) (he : e∈Ioo (-ε) ε) :
      P6680.originalVolume s hbar GN G hG hGc q (fun t => R0 (q,t)) e=
        P6680.referenceVolume s hbar GN G hG hGc q :=
    (hfixed q hq e he).2.2.2
  have ha (q : P6674.Label) (hq : q∈J) :
      HasDerivAt (P6683.originalArea s hbar GN G hG hGc q (fun t => R0 (q,t)))
        (P6683.areaDerivative s hbar GN q) 0 := by
    simpa only [P6683.originalArea,P6683.areaDerivative] using (harea q hq).1
  obtain ⟨δs,l,m,hδs,hδsε,hl,hlm,hmρ,hRm,hRR,hgerm,hnative⟩ :=
    P6683.same_selected_branch_full_native_boundary_return s hbar GN G hG hGc ρ hρ
      J N hJ hN hJN ε hε hεs hc hr R0 hR0 hR00 hv ha
  let R : P6674.Label × ℝ → ℝ := fun z =>
    P6680.radiusExtension δs hδs (fun a => R0 (z.1,a)) z.1.2 z.2
  have hRbound (q : P6674.Label) (hq : q∈J) (e : ℝ) (he : |e|≤δs/2) :
      0< R0 (q,e) ∧ R0 (q,e)<ρ := by
    rw [← hRR e he q hq]
    exact ⟨hl.trans (hRm q hq e).1,(hRm q hq e).2.trans hmρ⟩
  have hcollar : δs/2< P6639.sourceInterval s hbar GN := by
    linarith [hδsε.trans_le hεs]
  have hphysical := P6686.same_selected_radius_physical_return s hbar GN G hG hGc
    ρ (δs/2) hρ (half_pos hδs) hcollar J R0 R (fun q hq => (hr q hq).1)
      (fun q hq e he => hc q hq e (he.trans hcollar.le)) hRbound hRR
  refine ⟨N,ε,R0,δs,l,m,hδs,hN,hJN,hε,hεs,hR0,hR00,hv,?_,hδsε,hl,hlm,hmρ,hnative,?_⟩
  · intro q hq
    refine ⟨ha q hq,?_⟩
    simpa only [P6683.originalArea] using (harea q hq).2
  · intro q hq e he
    obtain ⟨hlocal,hregion,hsigned⟩ := hphysical q hq e he
    refine ⟨hlocal,hregion,?_⟩
    intro z hz hz0
    simpa only [R,hRR e he q hq] using hsigned z hz hz0

end SixBirdsQGGR.Continuum.ActualNativePhysicalGeometryReturn
end

