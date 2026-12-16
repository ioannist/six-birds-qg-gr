import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.GlobalSphereKruskal
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
P6543 CONSTRUCTION CANDIDATE, NOT COMPILED OR QUALIFIED.
Original milestone V2.C3.BRACKETS. ROOT owns all compiler/axiom checks.

The metric is the ACTUAL GlobalSphereKruskal coordinatePairing, in its
original (U,V,w1,w2) coordinates. tau=(1,1,0,0) is partial_T for
U=T-X,V=T+X. The finite carrier retains BOTH point and all three tangents.
The normal and its derivative are constructed; no derivative/HDA premise.
No complete C3, operator/domain, refinement or physical claim is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualNativeNormalVariation
open C2GlobalSphere

abbrev E := StereoCoordinates
abbrev S := Fin 3 → ℝ
abbrev Cov := E →L[ℝ] ℝ
abbrev Metric := E →L[ℝ] Cov
abbrev MetricJet := E →L[ℝ] Metric
abbrev Connection := E →L[ℝ] E →L[ℝ] E
abbrev SourceCov := S →L[ℝ] ℝ
abbrev SourceMetric := S →L[ℝ] SourceCov
abbrev Jet := E × (S →L[ℝ] E)

private abbrev covNormedGroup : NormedAddCommGroup Cov := inferInstance
attribute [local instance] covNormedGroup
private abbrev covNormedSpace : NormedSpace ℝ Cov := inferInstance
attribute [local instance] covNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace
private abbrev sourceCovNormedGroup : NormedAddCommGroup SourceCov := inferInstance
attribute [local instance] sourceCovNormedGroup
private abbrev sourceCovNormedSpace : NormedSpace ℝ SourceCov := inferInstance
attribute [local instance] sourceCovNormedSpace

def coordU : E →L[ℝ] ℝ := (angleProj 0).comp (ContinuousLinearMap.fst ℝ E2 E2)
def coordV : E →L[ℝ] ℝ := (angleProj 1).comp (ContinuousLinearMap.fst ℝ E2 E2)
def angular : E →L[ℝ] E2 := ContinuousLinearMap.snd ℝ E2 E2
def nullForm : Metric := coordU.smulRight coordV + coordV.smulRight coordU
def angularForm : Metric := (((innerSL ℝ).comp angular).flip.comp angular).flip

/-- Fixed metric, evaluated at the moving image point. -/
def metric (M : ℝ) (hM : 0 < M) (z : E) : Metric :=
  (-coordinateC M hM z) • nullForm +
    ((coordinateRadius M hM z)^2 * (16/(‖z.2‖^2+4)^2)) • angularForm

theorem metric_apply (M : ℝ) (hM : 0 < M) (z u v : E) :
    metric M hM z u v = coordinatePairing M hM z u v := by
  rfl

theorem metric_symmetric (M : ℝ) (hM : 0 < M) (z u v : E) :
    metric M hM z u v = metric M hM z v u := by
  rw [metric_apply, metric_apply]
  delta coordinatePairing
  rw [real_inner_comm u.2 v.2]
  ring

/-- The full nested-CLM metric is smooth, not only selected components. -/
theorem metric_smooth (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (metric M hM) coordinateDomain := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  simpa (config := {congrConsts := false}) only [metric_apply] using coordinatePairing_smooth M hM u v

/-- This is the existing actual FullTarget pairing in every sphere chart. -/
theorem actual_metric_return (M : ℝ) (hM : 0 < M) (p : Sphere) (z u v : E) :
    productPairing M hM (z.1,(chart p).symm z.2)
      (u.1,inverseTangentMap p z.2 u.2)
      (v.1,inverseTangentMap p z.2 v.2) = metric M hM z u v := by
  rw [product_coordinate_metric_return, metric_apply]

private def toE2 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
def txToNullBase : E2 →L[ℝ] E2 :=
  toE2.comp (ContinuousLinearMap.pi (fun i =>
    ![angleProj 0-angleProj 1,angleProj 0+angleProj 1] i))
def nullToTxBase : E2 →L[ℝ] E2 :=
  toE2.comp (ContinuousLinearMap.pi (fun i =>
    ![(2:ℝ)⁻¹ • (angleProj 0+angleProj 1),
      (2:ℝ)⁻¹ • (angleProj 1-angleProj 0)] i))
def txToNull : E →L[ℝ] E := txToNullBase.prodMap (ContinuousLinearMap.id ℝ E2)
def nullToTx : E →L[ℝ] E := nullToTxBase.prodMap (ContinuousLinearMap.id ℝ E2)

theorem txToNull_apply (z : E) :
    txToNull z = (WithLp.toLp 2 ![z.1 0-z.1 1,z.1 0+z.1 1],z.2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl

theorem nullToTx_apply (z : E) :
    nullToTx z = (WithLp.toLp 2 ![(z.1 0+z.1 1)/2,(z.1 1-z.1 0)/2],z.2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [nullToTx,nullToTxBase,toE2,angleProj,smul_eq_mul,div_eq_mul_inv] <;> ring
  · rfl

theorem tx_null_inverse (z : E) : nullToTx (txToNull z) = z := by
  simp (config := {congrConsts := false}) only [nullToTx_apply,txToNull_apply]
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) <;> ring
  · rfl

theorem null_tx_inverse (z : E) : txToNull (nullToTx z) = z := by
  simp (config := {congrConsts := false}) only [txToNull_apply,nullToTx_apply]
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) <;> ring
  · rfl

/-- The actual native null domain is precisely T²-X²<1 after this fixed
coordinate adapter. No moving-metric pushforward is used. -/
theorem tx_domain_iff (z : E) :
    txToNull z ∈ coordinateDomain ↔ z.1 0 ^ 2-z.1 1 ^ 2 < 1 := by
  rw [txToNull_apply]
  change (z.1 0-z.1 1)*(z.1 0+z.1 1)<1 ↔ z.1 0^2-z.1 1^2<1
  constructor <;> intro h <;> nlinarith

/-- Exactly the written metric (1.1), with L²=2C and the owner's scale2
sphere factor. The map acts on point AND test tangent coordinates solely
to express the SAME fixed native tensor in another fixed chart. -/
theorem tx_metric_formula (M : ℝ) (hM : 0 < M) (z u v : E) :
    metric M hM (txToNull z) (txToNull u) (txToNull v) =
      (2*coordinateC M hM (txToNull z)) * (-u.1 0*v.1 0+u.1 1*v.1 1) +
        (coordinateRadius M hM (txToNull z))^2 *
          (16/(‖z.2‖^2+4)^2) * inner ℝ u.2 v.2 := by
  rw [metric_apply]
  change -coordinateC M hM (txToNull z) *
      ((u.1 0-u.1 1) * (v.1 0+v.1 1) + (u.1 0+u.1 1) * (v.1 0-v.1 1)) +
      (coordinateRadius M hM (txToNull z))^2 * (16/(‖z.2‖^2+4)^2) * inner ℝ u.2 v.2 = _
  ring

def tau : E := (WithLp.toLp 2 ![1,1],0)

theorem tau_timelike (M : ℝ) (hM : 0 < M) (z : E)
    (hz : z ∈ coordinateDomain) : metric M hM z tau tau < 0 := by
  have hC := coordinateC_positive M hM hz
  rw [metric_apply]
  delta coordinatePairing
  simp (config := {congrConsts := false}) [tau]
  linarith

/-- Actual bilinear metric nondegeneracy, tested against both null basis
vectors and the actual angular component; no signature is an assumed field. -/
theorem metric_nondegenerate (M : ℝ) (hM : 0 < M) (z : E)
    (hz : z ∈ coordinateDomain) (u : E)
    (hu : ∀ v : E, metric M hM z u v = 0) : u = 0 := by
  have hC := ne_of_gt (coordinateC_positive M hM hz)
  have hU := hu (WithLp.toLp 2 ![0,1],0)
  have hV := hu (WithLp.toLp 2 ![1,0],0)
  rw [metric_apply] at hU hV
  delta coordinatePairing at hU hV
  have hu0 : u.1 0 = 0 := by
    have he : -coordinateC M hM z * u.1 0 = 0 := by
      simpa (config := {congrConsts := false}) [ ] using hU
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hC)
  have hu1 : u.1 1 = 0 := by
    have he : -coordinateC M hM z * u.1 1 = 0 := by
      simpa (config := {congrConsts := false}) [ ] using hV
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hC)
  have hA := hu (0,u.2)
  rw [metric_apply] at hA
  delta coordinatePairing at hA
  have hk : 0 < (coordinateRadius M hM z)^2 * (16/(‖z.2‖^2+4)^2) :=
    mul_pos (sq_pos_of_pos (coordinateRadius_positive M hM hz))
      (stereo_round_coefficient_positive z.2)
  have hn : ‖u.2‖^2 = 0 := by
    have he : ((coordinateRadius M hM z)^2 * (16/(‖z.2‖^2+4)^2)) * ‖u.2‖^2 = 0 := by
      simpa (config := {congrConsts := false}) [real_inner_self_eq_norm_sq] using hA
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hk)
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [hu0,hu1]
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- Point plus the entire source derivative, with no Fourier dimension. -/
def Spacelike (M : ℝ) (hM : 0 < M) (j : Jet) : Prop :=
  j.1 ∈ coordinateDomain ∧ ∀ s : S, s ≠ 0 → 0 < metric M hM j.1 (j.2 s) (j.2 s)

def gram (M : ℝ) (hM : 0 < M) (j : Jet) : SourceMetric :=
  (((metric M hM j.1).comp j.2).flip.comp j.2).flip
def timeCovector (M : ℝ) (hM : 0 < M) (j : Jet) : SourceCov :=
  (metric M hM j.1 tau).comp j.2
def tangentProjection (M : ℝ) (hM : 0 < M) (j : Jet) : E :=
  j.2 ((gram M hM j).inverse (timeCovector M hM j))
def timePerp (M : ℝ) (hM : 0 < M) (j : Jet) : E :=
  tau - tangentProjection M hM j
def normalScale (M : ℝ) (hM : 0 < M) (j : Jet) : ℝ :=
  Real.sqrt (-metric M hM j.1 (timePerp M hM j) (timePerp M hM j))
def normal (M : ℝ) (hM : 0 < M) (j : Jet) : E :=
  (normalScale M hM j)⁻¹ • timePerp M hM j

@[simp] theorem gram_apply (M : ℝ) (hM : 0 < M) (j : Jet) (u v : S) :
    gram M hM j u v = metric M hM j.1 (j.2 u) (j.2 v) := rfl

theorem gram_isInvertible (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) : (gram M hM j).IsInvertible := by
  have hzero : ∀ s : S, gram M hM j s = 0 → s = 0 := by
    intro s hs
    by_contra hne
    have hpos := hj.2 s hne
    have he := congrArg (fun L : SourceCov => L s) hs
    simp (config := {congrConsts := false}) only [gram_apply, ContinuousLinearMap.zero_apply] at he
    linarith
  have hi : Injective (gram M hM j) := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hzero (u-v)
    rw [map_sub,huv,sub_self]
  have hd : Module.finrank ℝ S = Module.finrank ℝ SourceCov := by
    calc
      Module.finrank ℝ S = Module.finrank ℝ (Module.Dual ℝ S) :=
        (Subspace.dual_finrank_eq).symm
      _ = Module.finrank ℝ SourceCov :=
        (LinearMap.toContinuousLinearMap : (S →ₗ[ℝ] ℝ) ≃ₗ[ℝ] SourceCov).finrank_eq
  have hb : Bijective (gram M hM j) :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (gram M hM j).toLinearMap hb).toContinuousLinearEquiv,rfl⟩

theorem timePerp_orthogonal (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) (s : S) :
    metric M hM j.1 (timePerp M hM j) (j.2 s) = 0 := by
  have he := congrArg (fun L : SourceCov => L s)
    ((gram_isInvertible M hM j hj).self_apply_inverse (timeCovector M hM j))
  change metric M hM j.1 (tangentProjection M hM j) (j.2 s) =
    metric M hM j.1 tau (j.2 s) at he
  simp (config := {congrConsts := false}) only [timePerp,map_sub,ContinuousLinearMap.sub_apply,he,sub_self]

theorem timePerp_pairing_tau (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) :
    metric M hM j.1 (timePerp M hM j) tau =
      metric M hM j.1 (timePerp M hM j) (timePerp M hM j) := by
  have he := timePerp_orthogonal M hM j hj
    ((gram M hM j).inverse (timeCovector M hM j))
  change metric M hM j.1 (timePerp M hM j) (tangentProjection M hM j) = 0 at he
  calc
    _ = metric M hM j.1 (timePerp M hM j) tau -
        metric M hM j.1 (timePerp M hM j) (tangentProjection M hM j) := by rw [he,sub_zero]
    _ = metric M hM j.1 (timePerp M hM j) (tau-tangentProjection M hM j) :=
      (map_sub (metric M hM j.1 (timePerp M hM j)) tau (tangentProjection M hM j)).symm
    _ = _ := rfl

theorem timePerp_norm (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) :
    metric M hM j.1 (timePerp M hM j) (timePerp M hM j) =
      metric M hM j.1 tau tau -
        metric M hM j.1 (tangentProjection M hM j) (tangentProjection M hM j) := by
  have ho := timePerp_orthogonal M hM j hj
    ((gram M hM j).inverse (timeCovector M hM j))
  change metric M hM j.1 (timePerp M hM j) (tangentProjection M hM j) = 0 at ho
  simp (config := {congrConsts := false}) only [timePerp,map_sub,ContinuousLinearMap.sub_apply] at ho ⊢
  rw [metric_symmetric M hM j.1 (tangentProjection M hM j) tau]
  linarith

theorem timePerp_timelike (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) :
    metric M hM j.1 (timePerp M hM j) (timePerp M hM j) < 0 := by
  have hp : 0 ≤ metric M hM j.1 (tangentProjection M hM j) (tangentProjection M hM j) := by
    let s := (gram M hM j).inverse (timeCovector M hM j)
    change 0 ≤ metric M hM j.1 (j.2 s) (j.2 s)
    by_cases hs : s = 0
    · simp (config := {congrConsts := false}) only [hs,map_zero,ContinuousLinearMap.zero_apply,le_refl]
    · exact (hj.2 s hs).le
  rw [timePerp_norm M hM j hj]
  linarith [tau_timelike M hM j.1 hj.1]

theorem normalScale_positive (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) : 0 < normalScale M hM j :=
  Real.sqrt_pos.mpr (neg_pos.mpr (timePerp_timelike M hM j hj))

theorem normalScale_sq (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) :
    normalScale M hM j ^ 2 = -metric M hM j.1 (timePerp M hM j) (timePerp M hM j) :=
  Real.sq_sqrt (neg_nonneg.mpr (timePerp_timelike M hM j hj).le)

theorem normal_unit (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) : metric M hM j.1 (normal M hM j) (normal M hM j) = -1 := by
  have hs := ne_of_gt (normalScale_positive M hM j hj)
  have hsq := normalScale_sq M hM j hj
  simp (config := {congrConsts := false}) only [normal,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [hs]
  nlinarith

theorem normal_orthogonal (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) (s : S) :
    metric M hM j.1 (normal M hM j) (j.2 s) = 0 := by
  simp (config := {congrConsts := false}) only [normal,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    timePerp_orthogonal M hM j hj s,mul_zero]

/-- Future relative to the actual timelike coordinate-time direction. -/
theorem normal_future (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) : metric M hM j.1 (normal M hM j) tau < 0 := by
  simp (config := {congrConsts := false}) only [normal,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [timePerp_pairing_tau M hM j hj]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (normalScale_positive M hM j hj))
    (timePerp_timelike M hM j hj)

def nativeJetDomain : Set Jet := {j | j.1 ∈ coordinateDomain}
theorem nativeJetDomain_open : IsOpen nativeJetDomain :=
  coordinateDomain_open.preimage continuous_fst

theorem gram_smooth (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (gram M hM) nativeJetDomain := by
  have hg : ContDiffOn ℝ ∞ (fun j : Jet => metric M hM j.1) nativeJetDomain :=
    (metric_smooth M hM).comp contDiff_fst.contDiffOn (fun _ hj => hj)
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  have hu : ContDiffOn ℝ ∞ (fun j : Jet => j.2 u) nativeJetDomain :=
    contDiff_snd.contDiffOn.clm_apply contDiffOn_const
  have hv : ContDiffOn ℝ ∞ (fun j : Jet => j.2 v) nativeJetDomain :=
    contDiff_snd.contDiffOn.clm_apply contDiffOn_const
  exact (hg.clm_apply hu).clm_apply hv

/-- Inverse and positive sqrt are differentiated at the constructed normal.
No supplied normal differentiability or derivative formula is used. -/
theorem normal_smoothAt (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) : ContDiffAt ℝ ∞ (normal M hM) j := by
  have hg : ContDiffAt ℝ ∞ (fun k : Jet => metric M hM k.1) j :=
    ((metric_smooth M hM).contDiffAt (coordinateDomain_open.mem_nhds hj.1)).comp j
      contDiff_fst.contDiffAt
  have hq := (gram_smooth M hM).contDiffAt (nativeJetDomain_open.mem_nhds hj.1)
  have hi : ContDiffAt ℝ ∞ (fun k : Jet => (gram M hM k).inverse) j :=
    (gram_isInvertible M hM j hj).contDiffAt_map_inverse.comp j hq
  have hb : ContDiffAt ℝ ∞ (timeCovector M hM) j :=
    (hg.clm_apply contDiffAt_const).clm_comp contDiff_snd.contDiffAt
  have hp : ContDiffAt ℝ ∞ (timePerp M hM) j :=
    contDiffAt_const.sub (contDiff_snd.contDiffAt.clm_apply (hi.clm_apply hb))
  have hd : ContDiffAt ℝ ∞ (fun k : Jet =>
      -metric M hM k.1 (timePerp M hM k) (timePerp M hM k)) j :=
    ((hg.clm_apply hp).clm_apply hp).neg
  have hs : ContDiffAt ℝ ∞ (normalScale M hM) j :=
    hd.sqrt (ne_of_gt (neg_pos.mpr (timePerp_timelike M hM j hj)))
  exact (hs.inv (ne_of_gt (normalScale_positive M hM j hj))).smul hp

theorem normal_hasFDerivAt (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) :
    HasFDerivAt (normal M hM) (fderiv ℝ (normal M hM) j) j :=
  ((normal_smoothAt M hM j hj).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt

/- The following constructs the native Levi-Civita coefficients directly
from the actual native metric and its actual Frechet derivative. -/
def metricDerivative (M : ℝ) (hM : 0 < M) (z : E) : MetricJet :=
  fderiv ℝ (metric M hM) z
private def flipMetric : Metric →L[ℝ] Metric :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
def firstKind (M : ℝ) (hM : 0 < M) (z : E) : MetricJet :=
  (2 : ℝ)⁻¹ • (metricDerivative M hM z + (metricDerivative M hM z).flip -
    flipMetric.comp (metricDerivative M hM z).flip)
def Gamma (M : ℝ) (hM : 0 < M) (z : E) : Connection :=
  (ContinuousLinearMap.compL ℝ E Cov E (metric M hM z).inverse).comp
    (firstKind M hM z)

theorem metric_isInvertible (M : ℝ) (hM : 0 < M) (z : E)
    (hz : z ∈ coordinateDomain) : (metric M hM z).IsInvertible := by
  have hi : Injective (metric M hM z) := by
    intro u v huv
    apply sub_eq_zero.mp
    apply metric_nondegenerate M hM z hz (u-v)
    intro w
    have he : metric M hM z (u-v) = 0 := by rw [map_sub,huv,sub_self]
    exact congrArg (fun L : Cov => L w) he
  have hd : Module.finrank ℝ E = Module.finrank ℝ Cov := by
    calc
      Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) :=
        (Subspace.dual_finrank_eq).symm
      _ = Module.finrank ℝ Cov :=
        (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Cov).finrank_eq
  have hb : Bijective (metric M hM z) :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (metric M hM z).toLinearMap hb).toContinuousLinearEquiv,rfl⟩

private theorem firstKind_apply (M : ℝ) (hM : 0 < M) (z u v w : E) :
    firstKind M hM z u v w =
      (metricDerivative M hM z u v w + metricDerivative M hM z v u w -
        metricDerivative M hM z w u v) / 2 := by
  change (2 : ℝ)⁻¹ * (metricDerivative M hM z u v w + metricDerivative M hM z v u w -
    metricDerivative M hM z w u v) = _
  ring

theorem Gamma_pairing (M : ℝ) (hM : 0 < M) (z : E)
    (hz : z ∈ coordinateDomain) (u v w : E) :
    metric M hM z (Gamma M hM z u v) w =
      (metricDerivative M hM z u v w + metricDerivative M hM z v u w -
        metricDerivative M hM z w u v) / 2 := by
  have he := (metric_isInvertible M hM z hz).self_apply_inverse (firstKind M hM z u v)
  have hh : metric M hM z (Gamma M hM z u v) w = firstKind M hM z u v w :=
    congrArg (fun L : Cov => L w) he
  exact hh.trans (firstKind_apply M hM z u v w)

theorem metricDerivative_symmetric (M : ℝ) (hM : 0 < M) (z : E)
    (hz : z ∈ coordinateDomain) (u v w : E) :
    metricDerivative M hM z u v w = metricDerivative M hM z u w v := by
  have he : (fun y => flipMetric (metric M hM y)) =ᶠ[𝓝 z] metric M hM := by
    filter_upwards [] with y
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact metric_symmetric M hM y b a
  have hd := ((metric_smooth M hM).contDiffAt (coordinateDomain_open.mem_nhds hz)).differentiableAt
    (by simp (config := {congrConsts := false}))
  have hc := flipMetric.hasFDerivAt.comp z hd.hasFDerivAt
  have hh : flipMetric.comp (metricDerivative M hM z) = metricDerivative M hM z :=
    hc.fderiv.symm.trans he.fderiv_eq
  exact (congrArg (fun T : MetricJet => T u v w) hh).symm

theorem Gamma_torsion_free (M : ℝ) (hM : 0 < M) (z : E)
    (hz : z ∈ coordinateDomain) (u v : E) : Gamma M hM z u v = Gamma M hM z v u := by
  change (metric M hM z).inverse (firstKind M hM z u v) =
    (metric M hM z).inverse (firstKind M hM z v u)
  apply congrArg ((metric M hM z).inverse)
  apply ContinuousLinearMap.ext
  intro w
  rw [firstKind_apply,firstKind_apply,metricDerivative_symmetric M hM z hz w u v]
  ring

theorem Gamma_metric_compatible (M : ℝ) (hM : 0 < M) (z : E)
    (hz : z ∈ coordinateDomain) (u v w : E) :
    metricDerivative M hM z u v w =
      metric M hM z (Gamma M hM z u v) w +
        metric M hM z v (Gamma M hM z u w) := by
  rw [Gamma_pairing M hM z hz u v w,
    metric_symmetric M hM z v (Gamma M hM z u w),Gamma_pairing M hM z hz u w v,
    metricDerivative_symmetric M hM z hz u w v]
  ring

/-- The constructed normal plus all three actual tangents span the actual
four-dimensional ambient tangent. This is derived, not a completeness field. -/
theorem normal_tangent_decomposition (M : ℝ) (hM : 0 < M) (j : Jet)
    (hj : Spacelike M hM j) (w : E) :
    ∃ s : S, ∃ c : ℝ, j.2 s + c • normal M hM j = w := by
  let F : (S × ℝ) →ₗ[ℝ] E :=
    { toFun := fun x => j.2 x.1 + x.2 • normal M hM j
      map_add' := by intro x y; simp (config := {congrConsts := false}) only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; module
      map_smul' := by
        intro a x
        change j.2 (a • x.1) + (a*x.2) • normal M hM j = a • (j.2 x.1 + x.2 • normal M hM j)
        rw [map_smul,smul_add,smul_smul] }
  have hzero : ∀ x : S × ℝ, F x = 0 → x = 0 := by
    intro x hx
    have hc : x.2 = 0 := by
      have he := congrArg (fun v => metric M hM j.1 v (normal M hM j)) hx
      have ho : metric M hM j.1 (j.2 x.1) (normal M hM j) = 0 := by
        rw [metric_symmetric,normal_orthogonal M hM j hj]
      change metric M hM j.1 (j.2 x.1 + x.2 • normal M hM j) (normal M hM j) =
        metric M hM j.1 0 (normal M hM j) at he
      rw [map_zero,ContinuousLinearMap.zero_apply] at he
      simp (config := {congrConsts := false}) only [map_add,ContinuousLinearMap.add_apply,map_smul,ContinuousLinearMap.smul_apply,
        smul_eq_mul,ho,normal_unit M hM j hj] at he
      linarith
    have hs : x.1 = 0 := by
      have hv : j.2 x.1 = 0 := by
        change j.2 x.1 + x.2 • normal M hM j = 0 at hx
        simpa (config := {congrConsts := false}) only [hc,zero_smul,add_zero] using hx
      by_contra hne
      have hp := hj.2 x.1 hne
      rw [hv,map_zero] at hp
      exact (lt_irrefl 0) hp
    exact Prod.ext hs hc
  have hi : Injective F := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hzero (u-v)
    rw [map_sub,huv,sub_self]
  have hd : Module.finrank ℝ (S × ℝ) = Module.finrank ℝ E := by
    simp (config := {congrConsts := false}) [S,E,StereoCoordinates,E2,Module.finrank_prod]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi w
  exact ⟨x.1,x.2,hx⟩

section ActualFiniteFamilies
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The actual finite-family chain rule, earned from the explicit normal. -/
theorem family_normal_hasFDerivAt (M : ℝ) (hM : 0 < M) (J : P → Jet)
    (a : P) (J' : P →L[ℝ] Jet) (hJ : HasFDerivAt J J' a)
    (ha : Spacelike M hM (J a)) :
    HasFDerivAt (fun b => normal M hM (J b))
      ((fderiv ℝ (normal M hM) (J a)).comp J') a :=
  (normal_hasFDerivAt M hM (J a) ha).comp a hJ

/-- Differentiated unit identity with the MOVING fixed metric. -/
theorem differentiated_unit (M : ℝ) (hM : 0 < M) (J : P → Jet)
    (a : P) (J' : P →L[ℝ] Jet) (hJ : HasFDerivAt J J' a)
    (ha : Spacelike M hM (J a)) (hnear : ∀ᶠ b in 𝓝 a, Spacelike M hM (J b)) (h : P) :
    metricDerivative M hM (J a).1 (J' h).1 (normal M hM (J a)) (normal M hM (J a)) +
      metric M hM (J a).1 ((fderiv ℝ (normal M hM) (J a)) (J' h)) (normal M hM (J a)) +
      metric M hM (J a).1 (normal M hM (J a)) ((fderiv ℝ (normal M hM) (J a)) (J' h)) = 0 := by
  have hg := (((metric_smooth M hM).contDiffAt (coordinateDomain_open.mem_nhds ha.1)).differentiableAt
    (by simp (config := {congrConsts := false}))).hasFDerivAt.comp a hJ.fst
  have hn := family_normal_hasFDerivAt M hM J a J' hJ ha
  have hp := (hg.clm_apply hn).clm_apply hn
  have he : (fun b => metric M hM (J b).1 (normal M hM (J b)) (normal M hM (J b))) =ᶠ[𝓝 a]
      (fun _ => (-1 : ℝ)) := hnear.mono (fun b hb => normal_unit M hM (J b) hb)
  have hz := hp.unique ((hasFDerivAt_const (-1 : ℝ) a).congr_of_eventuallyEq he)
  have hv := congrArg (fun L : P →L[ℝ] ℝ => L h) hz
  change metric M hM (J a).1 (normal M hM (J a)) ((fderiv ℝ (normal M hM) (J a)) (J' h)) +
    (metric M hM (J a).1 ((fderiv ℝ (normal M hM) (J a)) (J' h)) (normal M hM (J a)) +
      metricDerivative M hM (J a).1 (J' h).1 (normal M hM (J a)) (normal M hM (J a))) = 0 at hv
  linarith

/-- Differentiated orthogonality, retaining every tangent variation. -/
theorem differentiated_orthogonality (M : ℝ) (hM : 0 < M) (J : P → Jet)
    (a : P) (J' : P →L[ℝ] Jet) (hJ : HasFDerivAt J J' a)
    (ha : Spacelike M hM (J a)) (hnear : ∀ᶠ b in 𝓝 a, Spacelike M hM (J b))
    (h : P) (s : S) :
    metricDerivative M hM (J a).1 (J' h).1 (normal M hM (J a)) ((J a).2 s) +
      metric M hM (J a).1 ((fderiv ℝ (normal M hM) (J a)) (J' h)) ((J a).2 s) +
      metric M hM (J a).1 (normal M hM (J a)) ((J' h).2 s) = 0 := by
  have hg := (((metric_smooth M hM).contDiffAt (coordinateDomain_open.mem_nhds ha.1)).differentiableAt
    (by simp (config := {congrConsts := false}))).hasFDerivAt.comp a hJ.fst
  have hn := family_normal_hasFDerivAt M hM J a J' hJ ha
  have ht := hJ.snd.clm_apply (hasFDerivAt_const s a)
  have hp := (hg.clm_apply hn).clm_apply ht
  have he : (fun b => metric M hM (J b).1 (normal M hM (J b)) ((J b).2 s)) =ᶠ[𝓝 a]
      (fun _ => (0 : ℝ)) := hnear.mono (fun b hb => normal_orthogonal M hM (J b) hb s)
  have hz := hp.unique ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq he)
  have hv := congrArg (fun L : P →L[ℝ] ℝ => L h) hz
  change metric M hM (J a).1 (normal M hM (J a)) ((J a).2 0 + (J' h).2 s) +
    (metric M hM (J a).1 ((fderiv ℝ (normal M hM) (J a)) (J' h)) ((J a).2 s) +
      metricDerivative M hM (J a).1 (J' h).1 (normal M hM (J a)) ((J a).2 s)) = 0 at hv
  rw [map_zero,zero_add] at hv
  linarith

def variationCovector (M : ℝ) (hM : 0 < M) (j dj : Jet) : SourceCov :=
  (metric M hM j.1 (normal M hM j)).comp (dj.2 + (Gamma M hM j.1 dj.1).comp j.2)

/-- ONE actual native law for EVERY differentiable finite smooth family of
spacelike three-frames. For embedding jets dj=(h,Dh), this is exactly (3.2).
The only neighborhood premise is ordinary local spacelikeness of the given
family, not any derivative, covariant normal identity or bracket identity. -/
theorem actual_normal_variation (M : ℝ) (hM : 0 < M) (J : P → Jet)
    (a : P) (J' : P →L[ℝ] Jet) (hJ : HasFDerivAt J J' a)
    (ha : Spacelike M hM (J a)) (hnear : ∀ᶠ b in 𝓝 a, Spacelike M hM (J b)) (h : P) :
    (fderiv ℝ (normal M hM) (J a)) (J' h) =
      -(J a).2 ((gram M hM (J a)).inverse (variationCovector M hM (J a) (J' h))) -
        Gamma M hM (J a).1 (J' h).1 (normal M hM (J a)) := by
  let j := J a
  let dj := J' h
  let n := normal M hM j
  let dn := (fderiv ℝ (normal M hM) j) dj
  let W := dn + Gamma M hM j.1 dj.1 n
  have hWn : metric M hM j.1 W n = 0 := by
    have hu := differentiated_unit M hM J a J' hJ ha hnear h
    rw [Gamma_metric_compatible M hM j.1 ha.1 dj.1 n n] at hu
    rw [metric_symmetric M hM j.1 n dn,
      metric_symmetric M hM j.1 n (Gamma M hM j.1 dj.1 n)] at hu
    change metric M hM j.1 (dn + Gamma M hM j.1 dj.1 n) n = 0
    simp (config := {congrConsts := false}) only [map_add,ContinuousLinearMap.add_apply]
    linarith
  have hWe (s : S) : metric M hM j.1 W (j.2 s) = -variationCovector M hM j dj s := by
    have ho := differentiated_orthogonality M hM J a J' hJ ha hnear h s
    rw [Gamma_metric_compatible M hM j.1 ha.1 dj.1 n (j.2 s)] at ho
    change metric M hM j.1 (dn + Gamma M hM j.1 dj.1 n) (j.2 s) =
      -metric M hM j.1 n (dj.2 s + Gamma M hM j.1 dj.1 (j.2 s))
    simp (config := {congrConsts := false}) only [map_add,ContinuousLinearMap.add_apply]
    linarith
  obtain ⟨s,c,hw⟩ := normal_tangent_decomposition M hM j ha W
  have hc : c = 0 := by
    have he := congrArg (fun w => metric M hM j.1 w n) hw
    have ho : metric M hM j.1 (j.2 s) n = 0 := by
      rw [metric_symmetric,normal_orthogonal M hM j ha]
    change metric M hM j.1 (j.2 s+c • n) n = metric M hM j.1 W n at he
    rw [map_add,ContinuousLinearMap.add_apply,map_smul,ContinuousLinearMap.smul_apply] at he
    change metric M hM j.1 (j.2 s) n + c * metric M hM j.1 n n = metric M hM j.1 W n at he
    rw [ho,show metric M hM j.1 n n = -1 from normal_unit M hM j ha,hWn] at he
    linarith
  have hs : j.2 s = W := by simpa (config := {congrConsts := false}) only [hc,zero_smul,add_zero] using hw
  have hq : gram M hM j s = -variationCovector M hM j dj := by
    ext v
    simpa (config := {congrConsts := false}) only [gram_apply,hs,ContinuousLinearMap.neg_apply] using hWe v
  have hcoeff : s = -(gram M hM j).inverse (variationCovector M hM j dj) := by
    have he := congrArg ((gram M hM j).inverse) hq
    simpa (config := {congrConsts := false}) only [(gram_isInvertible M hM j ha).inverse_apply_self,map_neg] using he
  have hW : W = -j.2 ((gram M hM j).inverse (variationCovector M hM j dj)) := by
    rw [← hs,hcoeff,map_neg]
  change dn = -j.2 ((gram M hM j).inverse (variationCovector M hM j dj)) -
    Gamma M hM j.1 dj.1 n
  change dn + Gamma M hM j.1 dj.1 n = _ at hW
  exact eq_sub_of_add_eq hW

end ActualFiniteFamilies

section ActualEmbeddingAdapter
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual partial source derivative of an arbitrary joint smooth embedding
family, not an independently provided tangent array. -/
def embeddingJet (F : P × S → E) (a : P) (x : S) : Jet :=
  (F (a,x),(fderiv ℝ F (a,x)).comp (ContinuousLinearMap.inr ℝ P S))

theorem embeddingJet_actual_source_derivative (F : P × S → E)
    (hF : ContDiff ℝ ∞ F) (a : P) (x : S) :
    (embeddingJet F a x).2 = fderiv ℝ (fun y => F (a,y)) x := by
  have hpair : HasFDerivAt (fun y : S => (a,y)) (ContinuousLinearMap.inr ℝ P S) x := by
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.inr] using
      (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  exact ((hF.differentiable (by simp (config := {congrConsts := false})) (a,x)).hasFDerivAt.comp x hpair).fderiv.symm

theorem embeddingJet_parameter_smooth (F : P × S → E)
    (hF : ContDiff ℝ ∞ F) (x : S) :
    ContDiff ℝ ∞ (fun a => embeddingJet F a x) := by
  have hpair : ContDiff ℝ ∞ (fun a : P => (a,x)) := contDiff_id.prodMk contDiff_const
  have hval := hF.comp hpair
  have hd : ContDiff ℝ ∞ (fun a : P => fderiv ℝ F (a,x)) :=
    (hF.fderiv_right (by simp (config := {congrConsts := false}))).comp hpair
  exact hval.prodMk (hd.clm_comp contDiff_const)

theorem embeddingJet_parameter_value (F : P × S → E)
    (hF : ContDiff ℝ ∞ F) (a : P) (x : S) (h : P) :
    (fderiv ℝ (fun b => embeddingJet F b x) a h).1 =
      fderiv ℝ F (a,x) (h,0) := by
  have hpair : HasFDerivAt (fun b : P => (b,x)) (ContinuousLinearMap.inl ℝ P S) a := by
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.inl] using
      (hasFDerivAt_id a).prodMk (hasFDerivAt_const x a)
  have hJ := ((embeddingJet_parameter_smooth F hF x).differentiable (by simp (config := {congrConsts := false})) a).hasFDerivAt
  have hleft : HasFDerivAt (fun b : P => F (b,x))
      ((ContinuousLinearMap.fst ℝ E (S →L[ℝ] E)).comp (fderiv ℝ (fun b => embeddingJet F b x) a)) a := hJ.fst
  have hright := (hF.differentiable (by simp (config := {congrConsts := false})) (a,x)).hasFDerivAt.comp a hpair
  have he := hleft.unique hright
  have hv := congrArg (fun L : P →L[ℝ] E => L h) he
  change (fderiv ℝ (fun b => embeddingJet F b x) a h).1 =
    fderiv ℝ F (a,x) (h,0) at hv
  exact hv

/-- The actual parameter derivative of the ACTUAL source tangent is D_x h.
Schwarz is applied to the given smooth embedding F itself, never supplied
as a normal/HDA input. This pays the finite-jet-to-embedding mixed bridge. -/
theorem embeddingJet_parameter_tangent (F : P × S → E)
    (hF : ContDiff ℝ ∞ F) (a : P) (x : S) (h : P) (s : S) :
    (fderiv ℝ (fun b => embeddingJet F b x) a h).2 s =
      fderiv ℝ (fun y => fderiv ℝ F (a,y) (h,0)) x s := by
  have hp : HasFDerivAt (fun b : P => (b,x)) (ContinuousLinearMap.inl ℝ P S) a := by
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.inl] using
      (hasFDerivAt_id a).prodMk (hasFDerivAt_const x a)
  have hx : HasFDerivAt (fun y : S => (a,y)) (ContinuousLinearMap.inr ℝ P S) x := by
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.inr] using
      (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp (config := {congrConsts := false}))
  have hd := (hfd.differentiable (by simp (config := {congrConsts := false})) (a,x)).hasFDerivAt
  have hJ := ((embeddingJet_parameter_smooth F hF x).differentiable (by simp (config := {congrConsts := false})) a).hasFDerivAt
  have hleft := hJ.snd.clm_apply (hasFDerivAt_const s a)
  have hright := (hd.comp a hp).clm_apply (hasFDerivAt_const ((0:P),s) a)
  have he := hleft.unique hright
  have hv := congrArg (fun L : P →L[ℝ] E => L h) he
  have hparam : (fderiv ℝ (fun b => embeddingJet F b x) a h).2 s =
      fderiv ℝ (fderiv ℝ F) (a,x) (h,0) (0,s) := by
    change (embeddingJet F a x).2 0 + (fderiv ℝ (fun b => embeddingJet F b x) a h).2 s =
      fderiv ℝ F (a,x) 0 + fderiv ℝ (fderiv ℝ F) (a,x) (h,0) (0,s) at hv
    simpa (config := {congrConsts := false}) only [map_zero,zero_add] using hv
  have hsource := (hd.comp x hx).clm_apply (hasFDerivAt_const (h,(0:S)) x)
  calc
    _ = fderiv ℝ (fderiv ℝ F) (a,x) (h,0) (0,s) := hparam
    _ = fderiv ℝ (fderiv ℝ F) (a,x) (0,s) (h,0) :=
      (hF.contDiffAt.isSymmSndFDerivAt (by simpa (config := {congrConsts := false}) only [minSmoothness_of_isRCLikeNormedField] using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))).eq (h,0) (0,s)
    _ = _ := by
      simpa (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply,ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.zero_apply,map_zero,zero_add,Function.comp_apply] using
          (congrArg (fun L : S →L[ℝ] E => L s) hsource.fderiv).symm

/-- Readout in the actual parameter derivative. This is a direct instance of
the ONE finite-jet law, with e=actual D_x F. No Fourier/lapse/cutoff cases. -/
theorem actual_embedding_normal_variation (M : ℝ) (hM : 0 < M)
    (F : P × S → E) (hF : ContDiff ℝ ∞ F) (a : P) (x : S)
    (ha : Spacelike M hM (embeddingJet F a x))
    (hnear : ∀ᶠ b in 𝓝 a, Spacelike M hM (embeddingJet F b x)) (h : P) :
    fderiv ℝ (fun b => normal M hM (embeddingJet F b x)) a h =
      -(embeddingJet F a x).2 ((gram M hM (embeddingJet F a x)).inverse
        (variationCovector M hM (embeddingJet F a x)
          (fderiv ℝ (fun b => embeddingJet F b x) a h))) -
        Gamma M hM (F (a,x))
          (fderiv ℝ (fun b => embeddingJet F b x) a h).1
          (normal M hM (embeddingJet F a x)) := by
  have hJ := ((embeddingJet_parameter_smooth F hF x).differentiable (by simp (config := {congrConsts := false})) a).hasFDerivAt
  rw [(family_normal_hasFDerivAt M hM (fun b => embeddingJet F b x) a _ hJ ha).fderiv]
  exact actual_normal_variation M hM (fun b => embeddingJet F b x) a _ hJ ha hnear h

end ActualEmbeddingAdapter
end SixBirdsQGGR.Continuum.ActualNativeNormalVariation
end
