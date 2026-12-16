import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
P5273 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.

An arbitrary real analytic, symmetric, nondegenerate chart metric on an
arbitrary open subset of the literal real four-dimensional coordinate model.
Indefinite metrics are allowed: no positive-definite or inner-product metric
hypothesis occurs. The actual continuous-linear inverse of metric lowering
and the actual Frechet derivative construct the Christoffel coefficient field.

SOURCE ONLY: root owns compilation and exported-axiom qualification. This
packet does not prove isometric-extension naturality, Riemann/scalar transport,
finite causal exit, Carter applicability, physical maximality, or full C2.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2AmbientLorentzChartConnection

abbrev E4 := Fin 4 → ℝ
abbrev Covector := E4 →L[ℝ] ℝ
abbrev Metric := E4 →L[ℝ] E4 →L[ℝ] ℝ
abbrev MetricJet := E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ
abbrev Connection := E4 →L[ℝ] E4 →L[ℝ] E4

-- Cache the existing standard operator norms one layer at a time. These
-- reducible local instances add no metric, hypothesis or resource option.
private abbrev covectorNormedGroup : NormedAddCommGroup Covector := inferInstance
attribute [local instance] covectorNormedGroup
private abbrev covectorNormedSpace : NormedSpace ℝ Covector := inferInstance
attribute [local instance] covectorNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

/-- The metric itself is the actual lowering operator into the continuous
dual. It is not a matrix encoding or an independently supplied inverse. -/
def lowering (g : E4 → Metric) (x : E4) : E4 →L[ℝ] Covector := g x

/-- The genuine Frechet derivative of the given nested-CLM-valued metric. -/
def metricDerivative (g : E4 → Metric) (x : E4) : MetricJet := fderiv ℝ g x

private def flipMetric : Metric →L[ℝ] Metric :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private def flipJet : MetricJet →L[ℝ] MetricJet :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 Covector).toContinuousLinearEquiv.toContinuousLinearMap

/-- Actual first-kind Koszul covector, continuously bilinear in u,v.
The final permutation sends (u,v,w) to Dg(w)(u,v). -/
def firstKind (g : E4 → Metric) (x : E4) : MetricJet :=
  (2 : ℝ)⁻¹ • (metricDerivative g x + (metricDerivative g x).flip -
    flipMetric.comp (metricDerivative g x).flip)

/-- Actual Christoffel coefficient field, continuously bilinear in both
vector slots. Its inverse is the actual inverse of the given lowering map. -/
def Gamma (g : E4 → Metric) (x : E4) : Connection :=
  (ContinuousLinearMap.compL ℝ E4 Covector E4 (lowering g x).inverse).comp
    (firstKind g x)

private theorem firstKind_apply (g : E4 → Metric) (x u v w : E4) :
    firstKind g x u v w =
      (metricDerivative g x u v w + metricDerivative g x v u w -
        metricDerivative g x w u v) / 2 := by
  change (2 : ℝ)⁻¹ * (metricDerivative g x u v w + metricDerivative g x v u w -
    metricDerivative g x w u v) = _
  ring

/-- Pointwise nondegeneracy earns the actual lowering inverse through finite
dual rank. Symmetry and positivity are unnecessary for this linear algebra. -/
theorem lowering_isInvertible (g : E4 → Metric) {U : Set E4}
    (hnd : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (x : E4) (hx : x ∈ U) : (lowering g x).IsInvertible := by
  have hi : Injective (lowering g x) := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hnd x hx (v - w)
    intro z
    have hz : lowering g x (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    change lowering g x (v - w) z = 0
    rw [hz]
    rfl
  have hd : Module.finrank ℝ E4 = Module.finrank ℝ Covector := by
    calc
      Module.finrank ℝ E4 = Module.finrank ℝ (Module.Dual ℝ E4) :=
        (Subspace.dual_finrank_eq).symm
      _ = Module.finrank ℝ Covector :=
        (LinearMap.toContinuousLinearMap : (E4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Covector).finrank_eq
  have hb : Bijective (lowering g x) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (lowering g x).toLinearMap hb).toContinuousLinearEquiv, rfl⟩

/-- Analytic inverse regularity is derived, not assumed. The exact map-inverse
calculus applies between E4 and its distinct continuous-dual carrier. -/
theorem inverse_lowering_contDiffAt (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hnd : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (x : E4) (hx : x ∈ U) :
    ContDiffAt ℝ ω (fun y => (lowering g y).inverse) x :=
  (lowering_isInvertible g hnd x hx).contDiffAt_map_inverse.comp x
    (hg.contDiffAt (hU.mem_nhds hx))

/-- Analyticity of the actual continuous-bilinear vector-valued coefficient
field at every point of the arbitrary open chart region. -/
theorem Gamma_contDiffAt (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hnd : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (x : E4) (hx : x ∈ U) : ContDiffAt ℝ ω (Gamma g) x := by
  have hD : ContDiffAt ℝ ω (metricDerivative g) x :=
    (hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)
  have hF : ContDiffAt ℝ ω (fun y => (metricDerivative g y).flip) x :=
    flipJet.contDiff.contDiffAt.comp x hD
  have hR : ContDiffAt ℝ ω
      (fun y => flipMetric.comp (metricDerivative g y).flip) x :=
    contDiffAt_const.clm_comp hF
  have hK : ContDiffAt ℝ ω (firstKind g) x :=
    ((hD.add hF).sub hR).const_smul ((2 : ℝ)⁻¹)
  have hI := inverse_lowering_contDiffAt g hU hg hnd x hx
  have hP : ContDiffAt ℝ ω
      (fun y => ContinuousLinearMap.compL ℝ E4 Covector E4 (lowering g y).inverse) x :=
    by
      let L : (Covector →L[ℝ] E4) →L[ℝ] (Metric →L[ℝ] (E4 →L[ℝ] E4)) :=
        ContinuousLinearMap.compL ℝ E4 Covector E4
      have hL : ContDiff ℝ ω L := by
        exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ω)
          (E := Covector →L[ℝ] E4) (F := Metric →L[ℝ] (E4 →L[ℝ] E4)) (f := L)
      exact hL.contDiffAt.comp x hI
  exact hP.clm_comp hK

private theorem metricDerivative_symmetric (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hs : ∀ x ∈ U, ∀ v w : E4, g x v w = g x w v)
    (x : E4) (hx : x ∈ U) (u v w : E4) :
    metricDerivative g x u v w = metricDerivative g x u w v := by
  have he : (fun y => flipMetric (g y)) =ᶠ[𝓝 x] g := by
    apply Filter.Eventually.mono (hU.mem_nhds hx)
    intro y hy
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact hs y hy b a
  have hd : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hc : HasFDerivAt (fun y => flipMetric (g y))
      (flipMetric.comp (metricDerivative g x)) x :=
    flipMetric.hasFDerivAt.comp x hd.hasFDerivAt
  have hh : flipMetric.comp (metricDerivative g x) = metricDerivative g x :=
    hc.fderiv.symm.trans he.fderiv_eq
  exact (congrArg (fun T : MetricJet => T u v w) hh).symm

/-- Exact first-kind pairing of the constructed coefficient against every
test vector, with the actual Frechet metric derivative. -/
theorem Gamma_pairing (g : E4 → Metric) {U : Set E4}
    (hnd : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (x : E4) (hx : x ∈ U) (u v w : E4) :
    g x (Gamma g x u v) w =
      (metricDerivative g x u v w + metricDerivative g x v u w -
        metricDerivative g x w u v) / 2 := by
  have h := (lowering_isInvertible g hnd x hx).self_apply_inverse (firstKind g x u v)
  have hh : g x (Gamma g x u v) w = firstKind g x u v w :=
    congrArg (fun f : Covector => f w) h
  exact hh.trans (firstKind_apply g x u v w)

/-- Lower-vector-slot symmetry, hence the coordinate torsion-free property. -/
theorem Gamma_torsion_free (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hs : ∀ x ∈ U, ∀ v w : E4, g x v w = g x w v)
    (x : E4) (hx : x ∈ U) (u v : E4) :
    Gamma g x u v = Gamma g x v u := by
  change (lowering g x).inverse (firstKind g x u v) =
    (lowering g x).inverse (firstKind g x v u)
  apply congrArg ((lowering g x).inverse)
  apply ContinuousLinearMap.ext
  intro w
  rw [firstKind_apply, firstKind_apply, metricDerivative_symmetric g hU hg hs x hx w u v]
  ring

/-- Actual metric compatibility on every vector triple. No desired derivative
identity is supplied as input: it follows from the Koszul construction. -/
theorem Gamma_metric_compatible (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hs : ∀ x ∈ U, ∀ v w : E4, g x v w = g x w v)
    (hnd : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (x : E4) (hx : x ∈ U) (u v w : E4) :
    metricDerivative g x u v w =
      g x (Gamma g x u v) w + g x v (Gamma g x u w) := by
  rw [Gamma_pairing g hnd x hx u v w, hs x hx v (Gamma g x u w),
    Gamma_pairing g hnd x hx u w v, metricDerivative_symmetric g hU hg hs x hx u w v]
  ring

/-- Uniqueness among arbitrary continuous-bilinear competitors, assuming only
lower-slot symmetry and actual metric compatibility. This is pointwise at
every x in U and therefore applies to arbitrary competing coefficient fields. -/
theorem Gamma_unique (g : E4 → Metric) {U : Set E4}
    (hs : ∀ x ∈ U, ∀ v w : E4, g x v w = g x w v)
    (hnd : ∀ x ∈ U, ∀ v : E4, (∀ w : E4, g x v w = 0) → v = 0)
    (x : E4) (hx : x ∈ U) (A : Connection)
    (hT : ∀ u v : E4, A u v = A v u)
    (hM : ∀ u v w : E4, metricDerivative g x u v w = g x (A u v) w + g x v (A u w)) :
    A = Gamma g x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  apply (lowering_isInvertible g hnd x hx).injective
  apply ContinuousLinearMap.ext
  intro w
  change g x (A u v) w = g x (Gamma g x u v) w
  rw [Gamma_pairing g hnd x hx u v w]
  have h1 := hM u v w
  have h2 := hM v u w
  have h3 := hM w u v
  rw [hs x hx v (A u w)] at h1
  rw [hT v u, hs x hx u (A v w)] at h2
  rw [hT w u, hT w v, hs x hx u (A v w)] at h3
  linarith

end SixBirdsQGGR.Continuum.C2AmbientLorentzChartConnection
end
