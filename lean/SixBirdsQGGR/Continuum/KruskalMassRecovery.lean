import SixBirdsQGGR.Continuum.KruskalCausalBridges
import SixBirdsQGGR.Continuum.GlobalSphereVolume

/-!
P4896 SOURCE ONLY, uncompiled and unaudited. Original V2.C2.FAMILY.
Six Birds leverage layer: independent actual homogeneous-family laws, earned
finite-positive raw-volume applicability, and an explicit scale/metric return.

Carrier is the fixed dimensionless FullTarget = UV<1 × ENTIRE actual Sphere.
Every mass parameter is real and strictly positive. Actual radial inverse,
metric coefficient 16, metric/future cone/native finite-arc reachability, and
actual spacetime volume are retained. Metric scales M² and volume scales M⁴.
The future cone/reachability are unchanged; the ACTUAL UNIT ORIENTATION VECTOR
is mass-dependent and is NOT asserted equal across masses.

The observation control is native causal relation + normalized actual finite
probe measure. It loses scale. Adding the actual RAW probe volume recovers
mass and the metric WITHIN this declared one-parameter family. No generic
causal-set/action-scalar reconstruction, quantum/joint, Kerr, evaporation,
full C2 completion or acceptance is claimed. No other packet is imported.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace SixBirdsQGGR.Continuum.C2KruskalMassRecovery
open C2GlobalSphere C2GlobalSphereVolume

theorem oneMass_pos : (0 : ℝ) < 1 := by norm_num
theorem twoMass_pos : (0 : ℝ) < 2 := by norm_num

/- Independent algebra/inverse law: it holds before selecting any probe. -/
theorem radialF_scaling (M r : ℝ) (hM : 0 < M) :
    C2Kruskal.radialF M (M * r) = C2Kruskal.radialF 1 r := by
  have hq : M * r / (2 * M) = r / (2 * 1) := by
    field_simp [ne_of_gt hM]
    <;> ring
  simp (config := {congrConsts := false}) only [C2Kruskal.radialF, hq]

theorem radius_pos_all (M : ℝ) (hM : 0 < M) (s : ℝ) :
    0 < C2Kruskal.radius M hM s := by
  by_cases hs : s < 1
  · exact (C2Kruskal.radius_spec M hM hs).1
  · simp (config := {congrConsts := false}) only [C2Kruskal.radius, dif_neg hs]
    positivity

/-- Actual inverse uniqueness proves the law on s<1. The existing 2*M fallback
also obeys it outside the native domain; that branch is not silently changed. -/
theorem radius_scaling (M : ℝ) (hM : 0 < M) (s : ℝ) :
    C2Kruskal.radius M hM s = M * C2Kruskal.radius 1 oneMass_pos s := by
  by_cases hs : s < 1
  · apply C2Kruskal.radius_unique M hM hs
      (mul_pos hM (C2Kruskal.radius_spec 1 oneMass_pos hs).1)
    rw [radialF_scaling M _ hM]
    exact (C2Kruskal.radius_spec 1 oneMass_pos hs).2
  · simp (config := {congrConsts := false}) only [C2Kruskal.radius, dif_neg hs]
    ring

theorem radiusUV_scaling (M : ℝ) (hM : 0 < M) (uv : E2) :
    radiusUV M hM uv = M * radiusUV 1 oneMass_pos uv :=
  radius_scaling M hM _

theorem productRadius_scaling (M : ℝ) (hM : 0 < M) (x : ProductSpace) :
    productRadius M hM x = M * productRadius 1 oneMass_pos x :=
  radius_scaling M hM _

/-- Exact source coefficient is 16, retained in the homogeneous law. -/
theorem coefficient_homogeneous (M r : ℝ) (hM : 0 < M) (hr : r ≠ 0) :
    16 * M^3 / (M*r) * Real.exp (-(M*r)/(2*M)) =
      M^2 * (16 * (1:ℝ)^3 / r * Real.exp (-r/(2*1))) := by
  have hq : -(M*r)/(2*M) = -r/(2*1) := by
    field_simp [ne_of_gt hM]
    <;> ring
  rw [hq]
  field_simp [ne_of_gt hM, hr]
  <;> ring

theorem cUV_scaling (M : ℝ) (hM : 0 < M) (uv : E2) :
    cUV M hM uv = M^2 * cUV 1 oneMass_pos uv := by
  unfold cUV
  rw [radiusUV_scaling M hM uv]
  exact coefficient_homogeneous M _ hM
    (ne_of_gt (radius_pos_all 1 oneMass_pos _))

theorem productC_scaling (M : ℝ) (hM : 0 < M) (x : ProductSpace) :
    productC M hM x = M^2 * productC 1 oneMass_pos x :=
  cUV_scaling M hM x.1

theorem metric_scaling (M : ℝ) (hM : 0 < M) (x : ProductSpace) (u v : Fiber x) :
    productPairing M hM x u v = M^2 * productPairing 1 oneMass_pos x u v := by
  unfold productPairing
  rw [productC_scaling M hM x, productRadius_scaling M hM x]
  ring

/-- The actual source UNIT ORIENTATION is not constant in M. Its coefficient
depends on M²; the future sheet, rather than this normalized vector, is shared. -/
theorem orientation_formula (M : ℝ) (hM : 0 < M) (x : ProductSpace) :
    productOrientation M hM x = (angles 1 (1/(2*productC M hM x)), 0) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [productOrientation, productFrame, angles]
  · simp (config := {congrConsts := false}) [productOrientation, productFrame, perpendicularPart]

theorem future_iff_metric_and_signs (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (u : Fiber x) :
    ProductFuture M hM x u ↔
      productPairing M hM x u u ≤ 0 ∧ 0 ≤ u.1 0 ∧ 0 ≤ u.1 1 := by
  constructor
  · intro hu
    have hs := productFuture_null_coordinates M hM x hx u hu
    exact ⟨hu.1, hs.1, hs.2⟩
  · rintro ⟨hg, hU, hV⟩
    refine ⟨hg, ?_⟩
    rw [productPairing_orientation M hM x hx u]
    have hp := mul_nonneg (productC_positive M hM hx).le hV
    linarith

theorem future_unit_iff (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (u : Fiber x) :
    ProductFuture M hM x u ↔ ProductFuture 1 oneMass_pos x u := by
  rw [future_iff_metric_and_signs M hM x hx u,
    future_iff_metric_and_signs 1 oneMass_pos x hx u, metric_scaling]
  have hg : M^2 * productPairing 1 oneMass_pos x u u ≤ 0 ↔
      productPairing 1 oneMass_pos x u u ≤ 0 := by
    simpa (config := {congrConsts := false}) using (mul_le_mul_iff_right₀ (sq_pos_of_pos hM) :
      M^2 * productPairing 1 oneMass_pos x u u ≤ M^2 * 0 ↔
        productPairing 1 oneMass_pos x u u ≤ 0)
  rw [hg]

theorem future_mass_iff (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (x : ProductSpace) (hx : x ∈ productDomain) (u : Fiber x) :
    ProductFuture M hM x u ↔ ProductFuture N hN x u :=
  (future_unit_iff M hM x hx u).trans (future_unit_iff N hN x hx u).symm

theorem actual_orientation_in_common_future (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (x : ProductSpace) (hx : x ∈ productDomain) :
    ProductFuture N hN x (productOrientation M hM x) :=
  (future_mass_iff M N hM hN x hx _).mp (productOrientation_future M hM x hx)

def remassArc {M : ℝ} {hM : 0 < M} (N : ℝ) (hN : 0 < N)
    (c : NativeFutureArc M hM) : NativeFutureArc N hN where
  curve := c.curve
  velocity := c.velocity
  inside := c.inside
  derivativeU := c.derivativeU
  derivativeV := c.derivativeV
  derivativeAngular := c.derivativeAngular
  future := fun t ht => (future_mass_iff M N hM hN (c.curve t) (c.inside t ht) _).mp (c.future t ht)

theorem nativeArcStep_mass_iff (M N : ℝ) (hM : 0 < M) (hN : 0 < N) (x y : FullTarget) :
    NativeArcStep M hM x y ↔ NativeArcStep N hN x y := by
  constructor
  · rintro ⟨c, h0, h1⟩
    exact ⟨remassArc N hN c, h0, h1⟩
  · rintro ⟨c, h0, h1⟩
    exact ⟨remassArc M hM c, h0, h1⟩

theorem nativeCausal_mass_iff (M N : ℝ) (hM : 0 < M) (hN : 0 < N) (x y : FullTarget) :
    NativeCausal M hM x y ↔ NativeCausal N hN x y := by
  constructor
  · exact Relation.ReflTransGen.mono (fun a b h => (nativeArcStep_mass_iff M N hM hN a b).mp h)
  · exact Relation.ReflTransGen.mono (fun a b h => (nativeArcStep_mass_iff M N hM hN a b).mpr h)

def rawDensity (M : ℝ) (hM : 0 < M) (uv : E2) : ℝ :=
  cUV M hM uv * (radiusUV M hM uv)^2

theorem rawDensity_scaling (M : ℝ) (hM : 0 < M) (uv : E2) :
    rawDensity M hM uv = M^4 * rawDensity 1 oneMass_pos uv := by
  unfold rawDensity
  rw [cUV_scaling, radiusUV_scaling]
  ring

def massFactor (M : ℝ) : ℝ≥0∞ := ENNReal.ofReal (M^4)

theorem massFactor_pos (M : ℝ) (hM : 0 < M) : 0 < massFactor M :=
  ENNReal.ofReal_pos.mpr (pow_pos hM 4)

theorem massFactor_lt_top (M : ℝ) : massFactor M < ∞ := ENNReal.ofReal_lt_top

theorem bulkWeight_scaling (M : ℝ) (hM : 0 < M) (uv : E2) :
    bulkWeight M hM uv = massFactor M * bulkWeight 1 oneMass_pos uv := by
  classical
  by_cases huv : uv ∈ uvDomain
  · simp (config := {congrConsts := false}) only [bulkWeight, if_pos huv]
    change ENNReal.ofReal (rawDensity M hM uv) =
      ENNReal.ofReal (M^4) * ENNReal.ofReal (rawDensity 1 oneMass_pos uv)
    rw [rawDensity_scaling, ENNReal.ofReal_mul (pow_nonneg hM.le 4)]
  · simp (config := {congrConsts := false}) [bulkWeight, huv]

theorem spacetimeMeasure_scaling (M : ℝ) (hM : 0 < M) :
    spacetimeMeasure M hM = massFactor M • spacetimeMeasure 1 oneMass_pos := by
  unfold spacetimeMeasure
  have hfun : (fun x : ProductSpace => bulkWeight M hM x.1) =
      massFactor M • (fun x : ProductSpace => bulkWeight 1 oneMass_pos x.1) := by
    funext x
    exact bulkWeight_scaling M hM x.1
  rw [hfun]
  exact withDensity_smul _ ((bulkWeight_measurable 1 oneMass_pos).comp measurable_fst)

def nativeMeasure (M : ℝ) (hM : 0 < M) : Measure FullTarget :=
  (spacetimeMeasure M hM).comap (Subtype.val : FullTarget → ProductSpace)

theorem nativeMeasure_scaling (M : ℝ) (hM : 0 < M) :
    nativeMeasure M hM = massFactor M • nativeMeasure 1 oneMass_pos := by
  rw [nativeMeasure, spacetimeMeasure_scaling, Measure.comap_smul]
  rfl

/- Earned applicability: a fixed interior open box with compact native closure.
The actual Euclidean base volume and entire actual sphere surface are retained. -/
def uvProbe : Set E2 := {u | |u 0| < (1/2 : ℝ) ∧ |u 1| < (1/2 : ℝ)}
def uvClosed : Set E2 := {u | ∀ i : Fin 2, |u i| ≤ (1/2 : ℝ)}
def probe : Set ProductSpace := uvProbe ×ˢ (univ : Set Sphere)
def closedProbe : Set ProductSpace := uvClosed ×ˢ (univ : Set Sphere)

theorem uvProbe_open : IsOpen uvProbe :=
  (isOpen_lt (angleProj 0).continuous.abs continuous_const).inter
    (isOpen_lt (angleProj 1).continuous.abs continuous_const)
theorem probe_measurable : MeasurableSet probe := uvProbe_open.measurableSet.prod MeasurableSet.univ

theorem probe_subset_closed : probe ⊆ closedProbe := by
  intro x hx
  refine ⟨?_, mem_univ _⟩
  intro i
  fin_cases i
  · exact hx.1.1.le
  · exact hx.1.2.le

theorem closedProbe_native : closedProbe ⊆ productDomain := by
  intro x hx
  have hab : |x.1 0*x.1 1| ≤ (1/2 : ℝ)*(1/2 : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul (hx.1 0) (hx.1 1) (abs_nonneg _) (by norm_num)
  exact lt_of_le_of_lt ((le_abs_self _).trans hab) (by norm_num)

theorem probe_native : probe ⊆ productDomain := probe_subset_closed.trans closedProbe_native

theorem uvClosed_compact : IsCompact uvClosed := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have he : uvClosed = e.symm '' pi univ (fun _ : Fin 2 => Icc (-(1/2 : ℝ)) (1/2)) := by
    ext u
    constructor
    · intro hu
      refine ⟨e u, ?_, e.symm_apply_apply u⟩
      intro i hi
      exact abs_le.mp (hu i)
    · rintro ⟨v, hv, rfl⟩ i
      exact abs_le.mpr (hv i (mem_univ i))
  rw [he]
  exact (isCompact_univ_pi (fun _ : Fin 2 => isCompact_Icc)).image e.symm.continuous

theorem closedProbe_compact : IsCompact closedProbe := uvClosed_compact.prod isCompact_univ
theorem closedProbe_measurable : MeasurableSet closedProbe := closedProbe_compact.measurableSet
theorem closure_probe_compact : IsCompact (closure probe) :=
  closedProbe_compact.of_isClosed_subset isClosed_closure
    (closure_minimal probe_subset_closed closedProbe_compact.isClosed)
theorem closure_probe_native : closure probe ⊆ productDomain :=
  (closure_minimal probe_subset_closed closedProbe_compact.isClosed).trans closedProbe_native

def baseMeasure : Measure ProductSpace := (volume : Measure E2).prod surface

/-- Positive ACTUAL base volume: Euclidean open-box volume times 4*pi surface.
No rational counting surrogate or assumed positivity field is involved. -/
theorem base_probe_pos : 0 < baseMeasure probe := by
  have huv : 0 < (volume : Measure E2) uvProbe :=
    uvProbe_open.measure_pos _ ⟨0, by norm_num [uvProbe]⟩
  have hs : 0 < surface univ := by
    rw [surface_total_area]
    exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  rw [baseMeasure, probe, Measure.prod_prod]
  exact ENNReal.mul_pos_iff.mpr ⟨huv, hs⟩

theorem unitDensity_continuousOn_closed :
    ContinuousOn (fun x : ProductSpace => rawDensity 1 oneMass_pos x.1) closedProbe := by
  exact ((cUV_continuousOn 1 oneMass_pos).mul
    ((radiusUV_continuousOn 1 oneMass_pos).pow 2)).comp continuous_fst.continuousOn
      (fun _ hx => closedProbe_native hx)

theorem unit_closed_mass_lt_top : spacetimeMeasure 1 oneMass_pos closedProbe < ∞ := by
  obtain ⟨B, hB⟩ := closedProbe_compact.bddAbove_image unitDensity_continuousOn_closed
  have hbase : baseMeasure closedProbe < ∞ := by
    dsimp [baseMeasure]
    exact closedProbe_compact.measure_lt_top
  rw [spacetimeMeasure, withDensity_apply _ closedProbe_measurable]
  calc
    (∫⁻ x in closedProbe, bulkWeight 1 oneMass_pos x.1 ∂baseMeasure) ≤
        ∫⁻ _ in closedProbe, ENNReal.ofReal B ∂baseMeasure := by
      apply lintegral_mono_ae
      exact ae_restrict_of_forall_mem closedProbe_measurable (fun x hx => by
        rw [bulkWeight, if_pos (show x.1 ∈ uvDomain from closedProbe_native hx)]
        exact ENNReal.ofReal_le_ofReal (hB ⟨x, hx, rfl⟩))
    _ = ENNReal.ofReal B * baseMeasure closedProbe := by simp (config := {congrConsts := false})
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbase

theorem unit_probe_mass_lt_top : spacetimeMeasure 1 oneMass_pos probe < ∞ :=
  (measure_mono probe_subset_closed).trans_lt unit_closed_mass_lt_top

theorem unit_bulkWeight_pos {uv : E2} (huv : uv ∈ uvDomain) :
    0 < bulkWeight 1 oneMass_pos uv := by
  have hr := radiusUV_pos 1 oneMass_pos huv
  have hc : 0 < cUV 1 oneMass_pos uv := by
    unfold cUV
    exact mul_pos (div_pos (by norm_num) hr) (Real.exp_pos _)
  rw [bulkWeight, if_pos huv]
  exact ENNReal.ofReal_pos.mpr (mul_pos hc (sq_pos_of_pos hr))

theorem unit_probe_mass_pos : 0 < spacetimeMeasure 1 oneMass_pos probe := by
  rw [spacetimeMeasure, withDensity_apply _ probe_measurable]
  apply (setLIntegral_pos_iff ((bulkWeight_measurable 1 oneMass_pos).comp measurable_fst)).mpr
  have hs : Function.support (fun x : ProductSpace => bulkWeight 1 oneMass_pos x.1) ∩ probe = probe := by
    apply inter_eq_right.mpr
    intro x hx
    exact (unit_bulkWeight_pos (show x.1 ∈ uvDomain from probe_native hx)).ne'
  change 0 < baseMeasure (Function.support
    (fun x : ProductSpace => bulkWeight 1 oneMass_pos x.1) ∩ probe)
  rw [hs]
  exact base_probe_pos

def rawMass (M : ℝ) (hM : 0 < M) : ℝ≥0∞ := spacetimeMeasure M hM probe

theorem rawMass_scaling (M : ℝ) (hM : 0 < M) :
    rawMass M hM = massFactor M * rawMass 1 oneMass_pos := by
  rw [rawMass, spacetimeMeasure_scaling, Measure.smul_apply, smul_eq_mul]
  rfl

theorem rawMass_pos (M : ℝ) (hM : 0 < M) : 0 < rawMass M hM := by
  rw [rawMass_scaling]
  exact ENNReal.mul_pos_iff.mpr ⟨massFactor_pos M hM, unit_probe_mass_pos⟩

theorem rawMass_lt_top (M : ℝ) (hM : 0 < M) : rawMass M hM < ∞ := by
  rw [rawMass_scaling]
  exact ENNReal.mul_lt_top (massFactor_lt_top M) unit_probe_mass_lt_top

theorem rawMass_real_scaling (M : ℝ) (hM : 0 < M) :
    (rawMass M hM).toReal = M^4 * (rawMass 1 oneMass_pos).toReal := by
  rw [rawMass_scaling, ENNReal.toReal_mul, massFactor, ENNReal.toReal_ofReal (pow_nonneg hM.le 4)]

/-- Independent ambient injectivity law: a calibrated positive raw fourth-power
readout separates all strictly positive real scale parameters. -/
theorem positive_fourth_readout_injective (t M N : ℝ) (ht : 0 < t)
    (hM : 0 < M) (hN : 0 < N) : M^4*t = N^4*t ↔ M = N := by
  constructor
  · intro h
    have hp : M^4 = N^4 := mul_right_cancel₀ (ne_of_gt ht) h
    exact (pow_left_inj₀ hM.le hN.le (by norm_num : (4:ℕ) ≠ 0)).mp hp
  · rintro rfl
    rfl

theorem rawMass_eq_iff (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    rawMass M hM = rawMass N hN ↔ M = N := by
  constructor
  · intro h
    have ht : 0 < (rawMass 1 oneMass_pos).toReal :=
      ENNReal.toReal_pos unit_probe_mass_pos.ne' unit_probe_mass_lt_top.ne
    have hreal := congrArg ENNReal.toReal h
    rw [rawMass_real_scaling M hM, rawMass_real_scaling N hN] at hreal
    exact (positive_fourth_readout_injective _ M N ht hM hN).mp hreal
  · rintro rfl
    rfl

theorem spacetimeMeasure_eq_iff (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    spacetimeMeasure M hM = spacetimeMeasure N hN ↔ M = N := by
  constructor
  · intro h
    exact (rawMass_eq_iff M N hM hN).mp (congrArg (fun μ : Measure ProductSpace => μ probe) h)
  · rintro rfl
    rfl

def nativeProbe : Set FullTarget := Subtype.val ⁻¹' probe
theorem nativeProbe_measurable : MeasurableSet nativeProbe :=
  probe_measurable.preimage continuous_subtype_val.measurable

theorem native_probe_mass (M : ℝ) (hM : 0 < M) : nativeMeasure M hM nativeProbe = rawMass M hM := by
  have hprobe : nativeMeasure M hM nativeProbe =
      spacetimeMeasure M hM (Subtype.val '' nativeProbe) :=
    comap_subtype_coe_apply productDomain_open.measurableSet _ _
  rw [hprobe, rawMass]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, probe_native hx⟩, hx, rfl⟩

theorem nativeMeasure_eq_iff (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    nativeMeasure M hM = nativeMeasure N hN ↔ M = N := by
  constructor
  · intro h
    apply (rawMass_eq_iff M N hM hN).mp
    simpa (config := {congrConsts := false}) only [native_probe_mass] using congrArg (fun μ : Measure FullTarget => μ nativeProbe) h
  · rintro rfl
    rfl

/-- Explicit observation-only reconstruction map, calibrated by an earned
finite-positive actual unit-mass probe; its argument is actual RAW volume. -/
def recoverMass (v : ℝ≥0∞) : ℝ :=
  Real.sqrt (Real.sqrt (v.toReal / (rawMass 1 oneMass_pos).toReal))

theorem recoverMass_return (M : ℝ) (hM : 0 < M) : recoverMass (rawMass M hM) = M := by
  have ht : (rawMass 1 oneMass_pos).toReal ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos unit_probe_mass_pos.ne' unit_probe_mass_lt_top.ne)
  have hratio : (rawMass M hM).toReal / (rawMass 1 oneMass_pos).toReal = M^4 := by
    rw [rawMass_real_scaling]
    exact mul_div_cancel_right₀ _ ht
  unfold recoverMass
  rw [hratio, show M^4 = (M^2)^2 by ring, Real.sqrt_sq (sq_nonneg M), Real.sqrt_sq hM.le]

def recoveredMetric (v : ℝ≥0∞) (x : ProductSpace) (u w : Fiber x) : ℝ :=
  (recoverMass v)^2 * productPairing 1 oneMass_pos x u w

theorem recoveredMetric_return (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (u w : Fiber x) :
    recoveredMetric (rawMass M hM) x u w = productPairing M hM x u w := by
  rw [recoveredMetric, recoverMass_return]
  exact (metric_scaling M hM x u w).symm

theorem raw_volume_metric_return (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (h : rawMass M hM = rawMass N hN) :
    ∀ (x : ProductSpace) (u w : Fiber x), productPairing M hM x u w = productPairing N hN x u w := by
  obtain rfl := (rawMass_eq_iff M N hM hN).mp h
  intro x u w
  rfl

/- Independent normalization law: a finite nonzero scalar cancels. Actual
probe finiteness/positivity is proved separately, so the result is probability. -/
theorem normalize_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    ((c • μ) univ)⁻¹ • (c • μ) = (μ univ)⁻¹ • μ := by
  rw [Measure.smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
  congr 1
  calc
    (c⁻¹ * (μ univ)⁻¹) * c = (μ univ)⁻¹ * (c⁻¹*c) := by ac_rfl
    _ = (μ univ)⁻¹ := by rw [ENNReal.inv_mul_cancel hc0 hct, mul_one]

def probeMeasure (M : ℝ) (hM : 0 < M) : Measure FullTarget :=
  (nativeMeasure M hM).restrict nativeProbe

theorem probeMeasure_univ (M : ℝ) (hM : 0 < M) : probeMeasure M hM univ = rawMass M hM := by
  simp (config := {congrConsts := false}) only [probeMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter, native_probe_mass]

instance probeMeasure_finite (M : ℝ) (hM : 0 < M) : IsFiniteMeasure (probeMeasure M hM) where
  measure_univ_lt_top := by rw [probeMeasure_univ]; exact rawMass_lt_top M hM

theorem probeMeasure_scaling (M : ℝ) (hM : 0 < M) :
    probeMeasure M hM = massFactor M • probeMeasure 1 oneMass_pos := by
  rw [probeMeasure, nativeMeasure_scaling, Measure.restrict_smul]
  rfl

def normalizedProbe (M : ℝ) (hM : 0 < M) : Measure FullTarget :=
  (probeMeasure M hM univ)⁻¹ • probeMeasure M hM

instance normalizedProbe_probability (M : ℝ) (hM : 0 < M) :
    IsProbabilityMeasure (normalizedProbe M hM) where
  measure_univ := by
    simp (config := {congrConsts := false}) only [normalizedProbe, Measure.smul_apply, smul_eq_mul, probeMeasure_univ]
    exact ENNReal.inv_mul_cancel (rawMass_pos M hM).ne' (rawMass_lt_top M hM).ne

theorem normalizedProbe_unit (M : ℝ) (hM : 0 < M) :
    normalizedProbe M hM = normalizedProbe 1 oneMass_pos := by
  unfold normalizedProbe
  rw [probeMeasure_scaling M hM]
  exact normalize_smul _ _ (massFactor_pos M hM).ne' (massFactor_lt_top M).ne

theorem normalizedProbe_equal (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    normalizedProbe M hM = normalizedProbe N hN :=
  (normalizedProbe_unit M hM).trans (normalizedProbe_unit N hN).symm

/-- ONE FIXED actual vector at the common bifurcation point. It is normalized
only with M=1; it is not changed when tested against the M=2 metric. -/
def controlPoint : ProductSpace := bifurcationSphere north
theorem controlPoint_native : controlPoint ∈ productDomain := bifurcationSphere_in_domain north
def controlTangent : Fiber controlPoint := productOrientation 1 oneMass_pos controlPoint

theorem control_metric (M : ℝ) (hM : 0 < M) :
    productPairing M hM controlPoint controlTangent controlTangent = -M^2 := by
  rw [metric_scaling]
  have hu : productPairing 1 oneMass_pos controlPoint controlTangent controlTangent = -1 :=
    productOrientation_unit 1 oneMass_pos controlPoint controlPoint_native
  rw [hu]
  ring

theorem control_metric_ne :
    productPairing 1 oneMass_pos controlPoint controlTangent controlTangent ≠
      productPairing 2 twoMass_pos controlPoint controlTangent controlTangent := by
  rw [control_metric, control_metric]
  norm_num

/-- Compact exact split pair: equal native order and equal normalized ACTUAL
probability, but unequal ACTUAL metric and raw volume. -/
theorem order_normalization_loses_scale :
    (∀ x y : FullTarget, NativeCausal 1 oneMass_pos x y ↔ NativeCausal 2 twoMass_pos x y) ∧
    normalizedProbe 1 oneMass_pos = normalizedProbe 2 twoMass_pos ∧
    rawMass 1 oneMass_pos ≠ rawMass 2 twoMass_pos ∧
    productPairing 1 oneMass_pos controlPoint controlTangent controlTangent ≠
      productPairing 2 twoMass_pos controlPoint controlTangent controlTangent := by
  refine ⟨fun x y => nativeCausal_mass_iff 1 2 oneMass_pos twoMass_pos x y,
    normalizedProbe_equal 1 2 oneMass_pos twoMass_pos, ?_, control_metric_ne⟩
  rw [ne_eq, rawMass_eq_iff]
  norm_num

/-- No function of just the actual native relation and normalized probe can
return even this one fixed-vector metric readout throughout the family. -/
theorem fixed_metric_not_descending :
    ¬ ∃ F : (FullTarget → FullTarget → Prop) × Measure FullTarget → ℝ,
      ∀ (M : ℝ) (hM : 0 < M),
        F (NativeCausal M hM, normalizedProbe M hM) =
          productPairing M hM controlPoint controlTangent controlTangent := by
  rintro ⟨F, hF⟩
  have horder : NativeCausal 1 oneMass_pos = NativeCausal 2 twoMass_pos := by
    funext x y
    exact propext (nativeCausal_mass_iff 1 2 oneMass_pos twoMass_pos x y)
  have hobs : (NativeCausal 1 oneMass_pos, normalizedProbe 1 oneMass_pos) =
      (NativeCausal 2 twoMass_pos, normalizedProbe 2 twoMass_pos) := by
    rw [horder, normalizedProbe_equal 1 2 oneMass_pos twoMass_pos]
  exact control_metric_ne ((hF 1 oneMass_pos).symm.trans
    ((congrArg F hobs).trans (hF 2 twoMass_pos)))

end SixBirdsQGGR.Continuum.C2KruskalMassRecovery
end
