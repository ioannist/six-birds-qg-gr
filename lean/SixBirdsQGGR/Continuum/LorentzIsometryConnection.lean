import SixBirdsQGGR.Continuum.LorentzChartConnection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
P5280 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.

Actual connection naturality for an analytic local isometry between arbitrary
analytic symmetric nondegenerate real four-dimensional chart metrics.
P5273 LorentzChartConnection is an explicitly SOURCE-ONLY, uncompiled and
uncounted dependency; root must qualify its owner before this consumer.

No derivative inverse, Hessian-symmetry endpoint, differentiated isometry,
connection transformation, or target-bearing transport record is assumed.
All whole-neighborhood metric equality inputs refer to the actual fderiv.
Riemann/scalar naturality and physical ambient applicability remain unpaid.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2LorentzIsometryConnection
open C2AmbientLorentzChartConnection

private theorem metricField_fderiv (m : E4 → Metric) (B C : E4 → E4)
    (x u : E4) (hm : DifferentiableAt ℝ m x)
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x) :
    fderiv ℝ (fun y => m y (B y) (C y)) x u =
      metricDerivative m x u (B x) (C x) + m x (fderiv ℝ B x u) (C x) +
        m x (B x) (fderiv ℝ C x u) := by
  have hd := (hm.hasFDerivAt.clm_apply hB.hasFDerivAt).clm_apply hC.hasFDerivAt
  rw [hd.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  change m x (B x) (fderiv ℝ C x u) +
      (m x (fderiv ℝ B x u) (C x) + metricDerivative m x u (B x) (C x)) = _
  ring

private theorem derivative_apply_const (F : E4 → E4 →L[ℝ] E4)
    (x u v : E4) (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => F y v) x u = fderiv ℝ F x u v := by
  have hd := hF.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [hd.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]

/-- Isometry and actual source-metric nondegeneracy earn invertibility of
the actual derivative; the finite ranks are literally equal, both E4. -/
theorem isometry_derivative_isInvertible (g h : E4 → Metric) (T : E4 → E4)
    {U : Set E4}
    (hndg : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (hiso : ∀ x ∈ U, ∀ v w : E4,
      g x v w = h (T x) (fderiv ℝ T x v) (fderiv ℝ T x w))
    (x : E4) (hx : x ∈ U) : (fderiv ℝ T x).IsInvertible := by
  have hi : Injective (fderiv ℝ T x) := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hndg x hx (v - w)
    intro z
    have hn : fderiv ℝ T x (v - w) = 0 := by
      rw [map_sub,hvw,sub_self]
    calc
      g x (v - w) z = h (T x) (fderiv ℝ T x (v - w)) (fderiv ℝ T x z) :=
        hiso x hx (v - w) z
      _ = h (T x) 0 (fderiv ℝ T x z) :=
        congrArg (fun a : E4 => h (T x) a (fderiv ℝ T x z)) hn
      _ = 0 := by
        simp (config := {congrConsts := false}) only [map_zero,ContinuousLinearMap.zero_apply]
  have hb : Bijective (fderiv ℝ T x) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ T x).toLinearMap hb).toContinuousLinearEquiv, rfl⟩

/-- Differentiate the actual neighborhood metric pullback equality. The two
Hessian terms are actual derivatives of the two independently moving slots. -/
theorem metricDerivative_pullback (g h : E4 → Metric) (T : E4 → E4)
    {U V : Set E4} (hU : IsOpen U) (hV : IsOpen V)
    (hg : ContDiffOn ℝ ω g U) (hh : ContDiffOn ℝ ω h V)
    (hT : ContDiffOn ℝ ω T U) (hmap : MapsTo T U V)
    (hiso : ∀ x ∈ U, ∀ v w : E4,
      g x v w = h (T x) (fderiv ℝ T x v) (fderiv ℝ T x w))
    (x : E4) (hx : x ∈ U) (u v w : E4) :
    metricDerivative g x u v w =
      metricDerivative h (T x) (fderiv ℝ T x u) (fderiv ℝ T x v) (fderiv ℝ T x w) +
        h (T x) (fderiv ℝ (fderiv ℝ T) x u v) (fderiv ℝ T x w) +
        h (T x) (fderiv ℝ T x v) (fderiv ℝ (fderiv ℝ T) x u w) := by
  have hgD := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hhD := (hh.contDiffAt (hV.mem_nhds (hmap hx))).differentiableAt (by simp)
  have hTa : ContDiffAt ℝ ω T x := hT.contDiffAt (hU.mem_nhds hx)
  have hTD : DifferentiableAt ℝ T x := hTa.differentiableAt (by simp)
  have hDD : DifferentiableAt ℝ (fderiv ℝ T) x :=
    (hTa.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ (fun y => fderiv ℝ T y v) x :=
    hDD.clm_apply (differentiableAt_const v)
  have hC : DifferentiableAt ℝ (fun y => fderiv ℝ T y w) x :=
    hDD.clm_apply (differentiableAt_const w)
  have hcomp : DifferentiableAt ℝ (fun y => h (T y)) x := hhD.comp x hTD
  have hchain : fderiv ℝ (fun y => h (T y)) x =
      (fderiv ℝ h (T x)).comp (fderiv ℝ T x) :=
    (hhD.hasFDerivAt.comp x hTD.hasFDerivAt).fderiv
  have he : (fun y => g y v w) =ᶠ[𝓝 x]
      (fun y => h (T y) (fderiv ℝ T y v) (fderiv ℝ T y w)) := by
    apply Filter.Eventually.mono (hU.mem_nhds hx)
    intro y hy
    exact hiso y hy v w
  have hleft : fderiv ℝ (fun y => g y v w) x u = metricDerivative g x u v w := by
    simpa (config := {congrConsts := false}) only [fderiv_const_apply, ContinuousLinearMap.zero_apply, map_zero, add_zero] using
      metricField_fderiv g (fun _ => v) (fun _ => w) x u hgD
        (differentiableAt_const v) (differentiableAt_const w)
  have hright :
      fderiv ℝ (fun y => h (T y) (fderiv ℝ T y v) (fderiv ℝ T y w)) x u =
        metricDerivative h (T x) (fderiv ℝ T x u) (fderiv ℝ T x v) (fderiv ℝ T x w) +
          h (T x) (fderiv ℝ (fderiv ℝ T) x u v) (fderiv ℝ T x w) +
          h (T x) (fderiv ℝ T x v) (fderiv ℝ (fderiv ℝ T) x u w) := by
    have hp := metricField_fderiv (fun y => h (T y))
      (fun y => fderiv ℝ T y v) (fun y => fderiv ℝ T y w) x u hcomp hB hC
    dsimp only [metricDerivative] at hp ⊢
    rw [hchain, ContinuousLinearMap.comp_apply,
      derivative_apply_const (fderiv ℝ T) x u v hDD,
      derivative_apply_const (fderiv ℝ T) x u w hDD] at hp
    exact hp
  exact hleft.symm.trans ((congrArg (fun L : E4 →L[ℝ] ℝ => L u) he.fderiv_eq).trans hright)

/-- Actual pulled coefficient, continuously bilinear from its construction.
No field of inverses or desired transformation is supplied as input. -/
private def pulledCoefficient (h : E4 → Metric) (T : E4 → E4) (x : E4) : Connection :=
  (ContinuousLinearMap.compL ℝ E4 E4 E4 (fderiv ℝ T x).inverse).comp
    (fderiv ℝ (fderiv ℝ T) x +
      (Gamma h (T x)).bilinearComp (fderiv ℝ T x) (fderiv ℝ T x))

private theorem pulledCoefficient_push (h : E4 → Metric) (T : E4 → E4) (x : E4)
    (hD : (fderiv ℝ T x).IsInvertible) (u v : E4) :
    fderiv ℝ T x (pulledCoefficient h T x u v) =
      fderiv ℝ (fderiv ℝ T) x u v +
        Gamma h (T x) (fderiv ℝ T x u) (fderiv ℝ T x v) := by
  change fderiv ℝ T x ((fderiv ℝ T x).inverse
    (fderiv ℝ (fderiv ℝ T) x u v +
      Gamma h (T x) (fderiv ℝ T x u) (fderiv ℝ T x v))) = _
  exact hD.self_apply_inverse _

/-- Full actual connection transformation law. The actual Hessian symmetry,
metric derivative pullback, inverse and compatibility of the constructed
pulled coefficient are earned before applying the source-metric uniqueness
theorem. Every vector of the literal real four-dimensional carrier is retained. -/
theorem Gamma_transport (g h : E4 → Metric) (T : E4 → E4)
    {U V : Set E4} (hU : IsOpen U) (hV : IsOpen V)
    (hg : ContDiffOn ℝ ω g U) (hh : ContDiffOn ℝ ω h V)
    (hT : ContDiffOn ℝ ω T U)
    (hsg : ∀ x ∈ U, ∀ v w : E4, g x v w = g x w v)
    (hsh : ∀ y ∈ V, ∀ v w : E4, h y v w = h y w v)
    (hndg : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (hndh : ∀ y ∈ V, ∀ v : E4, (∀ w : E4, h y v w = 0) → v = 0)
    (hmap : MapsTo T U V)
    (hiso : ∀ x ∈ U, ∀ v w : E4,
      g x v w = h (T x) (fderiv ℝ T x v) (fderiv ℝ T x w))
    (x : E4) (hx : x ∈ U) (u v : E4) :
    fderiv ℝ T x (Gamma g x u v) = fderiv ℝ (fderiv ℝ T) x u v +
      Gamma h (T x) (fderiv ℝ T x u) (fderiv ℝ T x v) := by
  have hD := isometry_derivative_isInvertible g h T hndg hiso x hx
  have hTa : ContDiffAt ℝ ω T x := hT.contDiffAt (hU.mem_nhds hx)
  have hAT : ∀ a b : E4,
      pulledCoefficient h T x a b = pulledCoefficient h T x b a := by
    intro a b
    change (fderiv ℝ T x).inverse
        (fderiv ℝ (fderiv ℝ T) x a b +
          Gamma h (T x) (fderiv ℝ T x a) (fderiv ℝ T x b)) =
      (fderiv ℝ T x).inverse
        (fderiv ℝ (fderiv ℝ T) x b a +
          Gamma h (T x) (fderiv ℝ T x b) (fderiv ℝ T x a))
    rw [hTa.isSymmSndFDerivAt_of_omega.eq a b,
      Gamma_torsion_free h hV hh hsh (T x) (hmap hx)
        (fderiv ℝ T x a) (fderiv ℝ T x b)]
  have hAM : ∀ a b c : E4,
      metricDerivative g x a b c =
        g x (pulledCoefficient h T x a b) c + g x b (pulledCoefficient h T x a c) := by
    intro a b c
    have hp := metricDerivative_pullback g h T hU hV hg hh hT hmap hiso x hx a b c
    rw [Gamma_metric_compatible h hV hh hsh hndh (T x) (hmap hx)
      (fderiv ℝ T x a) (fderiv ℝ T x b) (fderiv ℝ T x c)] at hp
    rw [hiso x hx (pulledCoefficient h T x a b) c,
      hiso x hx b (pulledCoefficient h T x a c),
      pulledCoefficient_push h T x hD a b, pulledCoefficient_push h T x hD a c]
    simp (config := {congrConsts := false}) only [map_add, ContinuousLinearMap.add_apply]
    linarith [hp]
  have hA : pulledCoefficient h T x = Gamma g x :=
    Gamma_unique g hsg hndg x hx (pulledCoefficient h T x) hAT hAM
  rw [← hA]
  exact pulledCoefficient_push h T x hD u v

end SixBirdsQGGR.Continuum.C2LorentzIsometryConnection
end
