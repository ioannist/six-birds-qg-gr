import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.NullMassLossRicci
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix
import SixBirdsQGGR.Continuum.C2GlobalNativeSampling
import SixBirdsQGGR.Continuum.KruskalNativePatches
import SixBirdsQGGR.Continuum.KerrNativeSampling
import SixBirdsQGGR.Continuum.KerrAttachedLorentzianSignature
import SixBirdsQGGR.Continuum.KerrAttachedTimeFlow
import SixBirdsQGGR.Continuum.EvaporatingNativeSampling
import SixBirdsQGGR.Continuum.NativeCausalFamily
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology


/-! P6013 SOURCE ONLY / original V2.C2.FAMILY control F17.
An actual Λ=0 Einstein--Hilbert BULK integral of the actual coordinate
Levi-Civita scalar and determinant density. No GHY, corner, joint, asymptotic,
matter or cosmological term is included. Not a counterclaim about a BDG
boundary-inclusive expected-action theorem. ROOT owns compiler/acceptance. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical Topology BigOperators
namespace SixBirdsQGGR.Continuum.C2ActionMetricControl
open C2NullMassLossRicci

def lower : Coord := ![0,3,Real.pi/4,-Real.pi/4]
def upper : Coord := ![1,5,3*Real.pi/4,Real.pi/4]
def region : Set Coord := Icc lower upper
def probe : Coord := ![1/2,4,Real.pi/2,0]
def basis (i : Fin 4) : Coord := Pi.single i 1

theorem lower_le_upper : lower ≤ upper := by
  intro i
  fin_cases i <;> norm_num [lower,upper]
  all_goals linarith [Real.pi_pos]

theorem region_compact : IsCompact region := isCompact_Icc
theorem region_measurable : MeasurableSet region := measurableSet_Icc

theorem probe_mem_region : probe ∈ region := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [probe,lower,upper] <;> linarith [Real.pi_pos]

theorem region_angles (x : Coord) (hx : x ∈ region) :
    C2GlobalSphere.angles (x 2) (x 3) ∈ C2GlobalSphere.eulerDomain := by
  have h2 : lower 2 ≤ x 2 ∧ x 2 ≤ upper 2 := ⟨hx.1 2,hx.2 2⟩
  have h3 : lower 3 ≤ x 3 ∧ x 3 ≤ upper 3 := ⟨hx.1 3,hx.2 3⟩
  change Real.pi/4 ≤ x 2 ∧ x 2 ≤ 3*Real.pi/4 at h2
  change -Real.pi/4 ≤ x 3 ∧ x 3 ≤ Real.pi/4 at h3
  change (0 < x 2 ∧ x 2 < Real.pi) ∧ (-Real.pi < x 3 ∧ x 3 < Real.pi)
  constructor <;> constructor <;> linarith [Real.pi_pos]

theorem region_physical (x : Coord) (hx : x ∈ region) : x ∈ domain := by
  have hr : (3:ℝ) ≤ x 1 := hx.1 1
  have ha := region_angles x hx
  exact ⟨by linarith,(Real.sin_pos_of_pos_of_lt_pi ha.1.1 ha.1.2).ne'⟩

/-- The compact integration region lies in one injective REGULAR actual
Euler parametrization, with the original r>0 and nonpolar conditions earned. -/
theorem native_parameter_injective : Set.InjOn C2KerrVaidya.EulerPoint region := by
  intro x hx y hy he
  have hr := congrArg Prod.fst he
  have ha := C2GlobalSphere.eulerMap_injective_regular (region_angles x hx)
    (region_angles y hy) (congrArg Prod.snd he)
  ext i
  fin_cases i
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 0) hr
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 1) hr
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 0) ha
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 1) ha

theorem native_tangent_injective (x : Coord) (hx : x ∈ region) :
    Injective (C2KerrVaidya.EulerTangent x) := by
  intro u v huv
  have hr := congrArg Prod.fst huv
  have ha := C2GlobalSphere.eulerDerivative_injective (region_angles x hx) (congrArg Prod.snd huv)
  ext i
  fin_cases i
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 0) hr
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 1) hr
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 0) ha
  · exact congrArg (fun z : C2GlobalSphere.E2 => z 1) ha

theorem region_volume : (volume region).toReal = Real.pi^2/2 := by
  rw [region,Real.volume_Icc_pi_toReal lower_le_upper]
  simp [Fin.prod_univ_succ,lower,upper] <;> ring

theorem region_volume_positive : 0 < volume region := by
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  have h := region_volume
  rw [hz] at h
  norm_num at h
  nlinarith [sq_pos_of_pos Real.pi_pos]

theorem region_volume_finite : volume region < ⊤ := region_compact.measure_lt_top

/-! This determinant is of the ACTUAL metric, not a prescribed radial
surrogate. Neither the determinant nor its density depends on the mass. -/
theorem actual_metric_det (m : ℝ → ℝ) (x : Coord) :
    (metric 1 m x).det = -((x 1)^2*Real.sin (x 2))^2 := by
  simp [metric,Matrix.det_succ_row_zero,Matrix.det_fin_three,Matrix.det_fin_two,
    Fin.sum_univ_succ,Fin.succAbove] <;> ring

def determinantDensity (m : ℝ → ℝ) (x : Coord) : ℝ :=
  Real.sqrt |(metric 1 m x).det|

theorem actual_density_formula (m : ℝ → ℝ) (x : Coord) :
    determinantDensity m x = (x 1)^2*|Real.sin (x 2)| := by
  rw [determinantDensity,actual_metric_det,abs_neg,abs_sq,Real.sqrt_sq_eq_abs,abs_mul,
    abs_of_nonneg (sq_nonneg _)]

theorem actual_density_positive (m : ℝ → ℝ) (x : Coord) (hx : x ∈ region) :
    0 < determinantDensity m x := by
  have hd := region_physical x hx
  rw [actual_density_formula]
  exact mul_pos (sq_pos_of_pos hd.1) (abs_pos.mpr hd.2)

theorem actual_density_continuous (m : ℝ → ℝ) : Continuous (determinantDensity m) := by
  change Continuous (fun x : Coord => determinantDensity m x)
  simp_rw [actual_density_formula]
  fun_prop

theorem actual_density_integrable (m : ℝ → ℝ) : IntegrableOn (determinantDensity m) region :=
  (actual_density_continuous m).continuousOn.integrableOn_compact region_compact

/-- Genuine coordinate Einstein--Hilbert BULK Lagrangian with Λ=0. The scalar
is the imported actual metric-derived Levi-Civita/Riemann contraction. -/
def bulkLagrangian (m : ℝ → ℝ) (x : Coord) : ℝ :=
  scalar 1 m x * determinantDensity m x

/-- Fixed boundary convention: bulk only, c=1, with displayed Newton
constant. No boundary/corner/joint subtraction, matter or cosmological term. -/
def bulkAction (G : ℝ) (m : ℝ → ℝ) : ℝ :=
  (16*Real.pi*G)⁻¹ * ∫ x in region, bulkLagrangian m x ∂volume

theorem bulk_lagrangian_zero (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hx : x ∈ region) : bulkLagrangian m x = 0 := by
  have hd := region_physical x hx
  rw [bulkLagrangian,scalar_zero 1 m hm x (Or.inl rfl) hd.1.ne' hd.2,zero_mul]

theorem bulk_lagrangian_ae_zero (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m) :
    bulkLagrangian m =ᵐ[volume.restrict region] (fun _ => (0:ℝ)) := by
  filter_upwards [ae_restrict_mem region_measurable] with x hx
  exact bulk_lagrangian_zero m hm x hx

theorem bulk_lagrangian_integrable (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m) :
    IntegrableOn (bulkLagrangian m) region :=
  (integrable_zero Coord ℝ (volume.restrict region)).congr
    (bulk_lagrangian_ae_zero m hm).symm

theorem bulk_action_zero (G : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m) : bulkAction G m = 0 := by
  unfold bulkAction
  rw [integral_congr_ae (bulk_lagrangian_ae_zero m hm)]
  simp

/-! A fixed actual native metric readout, at a fixed physical event and
fixed areal-radius gauge. Its clock normalization is paid by the actual
v-r pairing, not by attaching a mass label or desired target coefficient. -/
def nativePair (m : ℝ → ℝ) (i j : Fin 4) : ℝ :=
  signedNative 1 m (C2KerrVaidya.EulerPoint probe)
    (C2KerrVaidya.EulerTangent probe (basis i)) (C2KerrVaidya.EulerTangent probe (basis j))

theorem native_pair_is_actual_coefficient (m : ℝ → ℝ) (i j : Fin 4) :
    nativePair m i j = metric 1 m probe i j := by
  rw [nativePair,metric_native_return]
  simp [basis,Pi.single_apply]

theorem native_clock_radial_normalization (m : ℝ → ℝ) : nativePair m 0 1 = 1 := by
  rw [native_pair_is_actual_coefficient]
  norm_num [metric]

def normalizedMetricReadout (m : ℝ → ℝ) : ℝ := nativePair m 0 0 / (nativePair m 0 1)^2

theorem normalized_readout_formula (m : ℝ → ℝ) :
    normalizedMetricReadout m = m (1/2)/2-1 := by
  rw [normalizedMetricReadout,native_clock_radial_normalization,native_pair_is_actual_coefficient]
  norm_num [metric,probe] <;> ring

def firstMass : ℝ → ℝ := fun _ => 1
def secondMass : ℝ → ℝ := fun _ => 2

theorem first_mass_positive (v : ℝ) : 0 < firstMass v := by norm_num [firstMass]
theorem second_mass_positive (v : ℝ) : 0 < secondMass v := by norm_num [secondMass]
theorem first_mass_regular : ContDiff ℝ 2 firstMass := contDiff_const
theorem second_mass_regular : ContDiff ℝ 2 secondMass := contDiff_const

theorem equal_actual_bulk_action (G : ℝ) : bulkAction G firstMass = bulkAction G secondMass := by
  rw [bulk_action_zero G firstMass first_mass_regular,bulk_action_zero G secondMass second_mass_regular]

theorem first_native_metric_readout : normalizedMetricReadout firstMass = -1/2 := by
  rw [normalized_readout_formula]
  norm_num [firstMass]
theorem second_native_metric_readout : normalizedMetricReadout secondMass = 0 := by
  rw [normalized_readout_formula]
  norm_num [secondMass]

/-- F17 actual-domain split: a positive-volume regular physical region, a
genuine EH bulk integral, two positive C2 histories, and DIFFERENT actual
native fixed-gauge normalized metric readouts at the SAME event. -/
theorem action_metric_split (G : ℝ) :
    bulkAction G firstMass = bulkAction G secondMass ∧
      normalizedMetricReadout firstMass ≠ normalizedMetricReadout secondMass := by
  exact ⟨equal_actual_bulk_action G,by rw [first_native_metric_readout,second_native_metric_readout]; norm_num⟩

theorem metric_not_descending_from_bulk_action (G : ℝ) :
    ¬∃ F : ℝ → ℝ, ∀ m : ℝ → ℝ, ContDiff ℝ 2 m → (∀ v,0 < m v) →
      normalizedMetricReadout m = F (bulkAction G m) := by
  rintro ⟨F,hF⟩
  have h1 := hF firstMass first_mass_regular first_mass_positive
  have h2 := hF secondMass second_mass_regular second_mass_positive
  apply (action_metric_split G).2
  rw [h1,h2,equal_actual_bulk_action]

/-! An actual sequence inside the same positive constant-mass family.
Action convergence is genuine, while even this one fixed metric readout
does not converge. No discrete/BDG action is substituted for EH. -/
def alternatingMass (n : ℕ) : ℝ → ℝ := fun _ => if n%2=0 then 1 else 2
def alternatingReadout (n : ℕ) : ℝ := normalizedMetricReadout (alternatingMass n)

theorem alternating_regular (n : ℕ) : ContDiff ℝ 2 (alternatingMass n) := contDiff_const
theorem alternating_positive (n : ℕ) (v : ℝ) : 0 < alternatingMass n v := by
  unfold alternatingMass
  split_ifs <;> norm_num

theorem alternating_action_converges (G : ℝ) :
    Tendsto (fun n => bulkAction G (alternatingMass n)) atTop (𝓝 0) := by
  simp_rw [bulk_action_zero G _ (alternating_regular _)]
  exact tendsto_const_nhds

theorem even_readout (n : ℕ) : alternatingReadout (2*n) = -1/2 := by
  rw [alternatingReadout,normalized_readout_formula]
  norm_num [alternatingMass,Nat.mul_mod]
theorem odd_readout (n : ℕ) : alternatingReadout (2*n+1) = 0 := by
  rw [alternatingReadout,normalized_readout_formula]
  norm_num [alternatingMass,Nat.add_mod,Nat.mul_mod]

theorem alternating_metric_no_limit (L : ℝ) : ¬Tendsto alternatingReadout atTop (𝓝 L) := by
  intro h
  have he : StrictMono (fun n : ℕ => 2*n) := by intro a b hab; dsimp only; omega
  have ho : StrictMono (fun n : ℕ => 2*n+1) := by intro a b hab; dsimp only; omega
  have hE := h.comp he.tendsto_atTop
  have hO := h.comp ho.tendsto_atTop
  have hEc : (fun n : ℕ => alternatingReadout (2*n)) = fun _ => (-1/2:ℝ) := funext even_readout
  have hOc : (fun n : ℕ => alternatingReadout (2*n+1)) = fun _ => (0:ℝ) := funext odd_readout
  change Tendsto (fun n => alternatingReadout (2*n)) atTop (𝓝 L) at hE
  change Tendsto (fun n => alternatingReadout (2*n+1)) atTop (𝓝 L) at hO
  rw [hEc] at hE
  rw [hOc] at hO
  have h1 : (-1/2:ℝ)=L := tendsto_nhds_unique tendsto_const_nhds hE
  have h2 : (0:ℝ)=L := tendsto_nhds_unique tendsto_const_nhds hO
  linarith

theorem actual_metric_matrices_no_limit (A : Mat) :
    ¬Tendsto (fun n => metric 1 (alternatingMass n) probe) atTop (𝓝 A) := by
  intro h
  have hc : Continuous (fun B : Mat => B 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  have h00 := (hc.tendsto A).comp h
  apply alternating_metric_no_limit (A 0 0)
  have he (n : ℕ) : alternatingReadout n = metric 1 (alternatingMass n) probe 0 0 := by
    rw [alternatingReadout,normalizedMetricReadout,native_clock_radial_normalization,
      native_pair_is_actual_coefficient]
    norm_num
  have hfun : alternatingReadout = (fun n => metric 1 (alternatingMass n) probe 0 0) := funext he
  rw [hfun]
  exact h00

/-- The actual analytic action/metric convergence control with the physical
Newton-constant range explicit. Its sequence remains inside positive smooth
native mass metrics on the same regular, positive-volume chart region. -/
theorem physical_action_convergence_without_metric_return (G : ℝ) (hG : 0 < G) :
    (∀ n v,0 < alternatingMass n v) ∧ (∀ n,ContDiff ℝ 2 (alternatingMass n)) ∧
      Tendsto (fun n => bulkAction G (alternatingMass n)) atTop (𝓝 0) ∧
      ∀ A : Mat, ¬Tendsto (fun n => metric 1 (alternatingMass n) probe) atTop (𝓝 A) :=
  ⟨alternating_positive,alternating_regular,alternating_action_converges G,actual_metric_matrices_no_limit⟩

end SixBirdsQGGR.Continuum.C2ActionMetricControl
end



/-! P6021 SOURCE ONLY / original V2.C2.FAMILY. An actual indexed family,
not a structure assuming a desired limit. All native carriers, samplers,
weights, orders and metric targets below are the existing source objects.
Kerr orders remain intrinsic to the actual temporal contexts. The action
control import is the frozen proposed P6013, pending ROOT acceptance.
No quantum/full-minimum/entropy/dynamics extension is made a FAMILY gate. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory Module
open scoped Classical Topology BigOperators ENNReal NNReal Manifold
namespace SixBirdsQGGR.Continuum.C2CausalFamilyOriginalReturn
open C2GlobalSphere

inductive Subtarget where
  | stationarySchwarzschildKruskal | stationaryRotatingKerr | genuinelyEvaporating
  deriving DecidableEq, Fintype

/-- ONE named admissible parameter family. Rotating Parameters has a≠0;
Schwarzschild is supplied by its OWN positive-mass Kruskal construction. -/
inductive Member where
  | kruskal (M : ℝ) (hM : 0 < M)
  | kerr (P : C2KerrCornerAttachment.Parameters)
  | evaporating (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)

def subtarget : Member → Subtarget
  | .kruskal _ _ => .stationarySchwarzschildKruskal
  | .kerr _ => .stationaryRotatingKerr
  | .evaporating _ _ _ _ => .genuinelyEvaporating

def rotatingExample : C2KerrCornerAttachment.Parameters :=
  ⟨2,1,by norm_num,by norm_num,by norm_num⟩

theorem all_named_subtargets_inhabited (s : Subtarget) : ∃ t : Member,subtarget t=s := by
  cases s
  · exact ⟨.kruskal 1 (by norm_num),rfl⟩
  · exact ⟨.kerr rotatingExample,rfl⟩
  · exact ⟨.evaporating 1 1 (by norm_num) (by norm_num),rfl⟩

def Event : Member → Type
  | .kruskal _ _ => FullTarget
  | .kerr P => C2KerrCornerAttachment.Attached P
  | .evaporating _ _ _ _ => C2EvaporatingNativeSampling.Physical

instance eventMetric (t : Member) : MetricSpace (Event t) := by
  cases t with
  | kruskal M hM => exact inferInstanceAs (MetricSpace FullTarget)
  | kerr P => exact C2KerrNativeSampling.auxiliaryMetric P
  | evaporating μ κ hμ hκ => exact inferInstanceAs (MetricSpace C2EvaporatingNativeSampling.Physical)

instance eventMeasurable (t : Member) : MeasurableSpace (Event t) := by
  cases t with
  | kruskal M hM => exact inferInstanceAs (MeasurableSpace FullTarget)
  | kerr P => exact borel (C2KerrCornerAttachment.Attached P)
  | evaporating μ κ hμ hκ => exact inferInstanceAs (MeasurableSpace C2EvaporatingNativeSampling.Physical)

theorem actual_Kerr_topology (P : C2KerrCornerAttachment.Parameters) :
    (eventMetric (.kerr P)).toUniformSpace.toTopologicalSpace =
      C2KerrCornerAttachment.attachedTopology P := C2KerrNativeSampling.auxiliaryMetric_topology P

def targetMeasure : (t : Member) → Measure (Event t)
  | .kruskal M hM => C2GlobalNativeSampling.nativeMeasure M hM
  | .kerr P => C2KerrNativeGlobalMeasure.nativeVolume P
  | .evaporating _ _ _ _ => C2EvaporatingNativeVolume.physicalVolume

def Label : Member → ℕ → Type
  | .kruskal M hM,n => C2GlobalNativeSampling.Sample M hM n
  | .kerr P,n => C2KerrNativeSampling.Sample P n
  | .evaporating _ _ _ _,n => C2EvaporatingNativeSampling.Sample n

instance labelFinite (t : Member) (n : ℕ) : Fintype (Label t n) := by cases t <;> dsimp only [Label] <;> infer_instance

def site : (t : Member) → (n : ℕ) → Label t n → Event t
  | .kruskal M hM,n => C2GlobalNativeSampling.site M hM n
  | .kerr P,n => C2KerrNativeSampling.site P n
  | .evaporating _ _ _ _,n => C2EvaporatingNativeSampling.site n

def weight : (t : Member) → (n : ℕ) → Label t n → ℝ≥0∞
  | .kruskal M hM,n => C2GlobalNativeSampling.weight M hM n
  | .kerr P,n => C2KerrNativeSampling.weight P n
  | .evaporating _ _ _ _,n => C2EvaporatingNativeSampling.weight n

def stage : (t : Member) → ℕ → Set (Event t)
  | .kruskal _ _,n => C2KruskalExhaustion.targetStage n
  | .kerr P,n => C2KerrNativeSampling.targetStage P n
  | .evaporating _ _ _ _,n => C2EvaporatingNativeSampling.targetStage n

def stageMass : Member → ℕ → ℝ
  | .kruskal M hM,n => C2GlobalNativeSampling.mass M hM n
  | .kerr P,n => C2KerrNativeSampling.mass P n
  | .evaporating _ _ _ _,n => C2EvaporatingNativeSampling.mass n

def mesh : Member → ℕ → ℝ
  | .kruskal M hM,n => C2GlobalNativeSampling.mesh M hM n
  | .kerr P,n => C2KerrNativeSampling.mesh P n
  | .evaporating _ _ _ _,n => C2EvaporatingNativeSampling.mesh n

def sampledMeasure : (t : Member) → ℕ → Measure (Event t)
  | .kruskal M hM,n => C2GlobalNativeSampling.nativeSamples M hM n
  | .kerr P,n => C2KerrNativeSampling.nativeSamples P n
  | .evaporating _ _ _ _,n => C2EvaporatingNativeSampling.nativeSamples n

theorem site_injective (t : Member) (n : ℕ) : Injective (site t n) := by
  cases t with
  | kruskal M hM => exact C2GlobalNativeSampling.site_injective M hM n
  | kerr P => exact C2KerrNativeSampling.site_injective P n
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.site_injective n

theorem full_original_atomic_measure (t : Member) (n : ℕ) :
    sampledMeasure t n = Measure.sum (fun i : Label t n => weight t n i • Measure.dirac (site t n i)) := by
  cases t with
  | kruskal M hM => exact C2GlobalNativeSampling.nativeSamples_atomic M hM n
  | kerr P => exact C2KerrNativeSampling.nativeSamples_atomic P n
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.nativeSamples_atomic n

theorem stage_compact (t : Member) (n : ℕ) : IsCompact (stage t n) := by
  cases t with
  | kruskal M hM => exact C2KruskalExhaustion.targetStage_compact n
  | kerr P => exact C2KerrNativeSampling.targetStage_compact P n
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.targetStage_compact n

theorem stages_compact_cofinal (t : Member) {K : Set (Event t)} (hK : IsCompact K) :
    ∃ n : ℕ,K ⊆ stage t n := by
  cases t with
  | kruskal M hM => exact C2KruskalExhaustion.targetStage_cofinal hK
  | kerr P => exact C2KerrNativeSampling.targetStage_cofinal P hK
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.targetStage_cofinal hK

theorem mesh_scaling (t : Member) (n : ℕ) :
    mesh t n = 1 / (((n:ℝ)+1)*(1+stageMass t n)) := by cases t <;> rfl

theorem mesh_positive (t : Member) (n : ℕ) : 0 < mesh t n := by
  cases t with
  | kruskal M hM => exact C2GlobalNativeSampling.mesh_pos M hM n
  | kerr P => exact C2KerrNativeSampling.mesh_pos P n
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.mesh_pos n

theorem mesh_zero (t : Member) : Tendsto (mesh t) atTop (𝓝 0) := by
  cases t with
  | kruskal M hM => exact C2GlobalNativeSampling.mesh_tendsto_zero M hM
  | kerr P => exact C2KerrNativeSampling.mesh_tendsto_zero P
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.mesh_tendsto_zero

/-! Declared boundary/staging convention: compact cutoff ONLY for sampling.
Reachability is the original full native path protocol (Kruskal/Evap), or
the original designated intrinsic temporal patch protocol (Kerr), not paths
restricted to the compact sample stage. No reflecting boundary is added. -/
inductive BoundaryPolicy where
  | kruskalUVltOne | kerrAttachedRingRemovedLocalTemporal | evaporatingPositiveRadiusAllRealTime
  deriving DecidableEq
def boundaryPolicy : Member → BoundaryPolicy
  | .kruskal _ _ => .kruskalUVltOne
  | .kerr _ => .kerrAttachedRingRemovedLocalTemporal
  | .evaporating _ _ _ _ => .evaporatingPositiveRadiusAllRealTime

abbrev KerrContext (P : C2KerrCornerAttachment.Parameters) :=
  {c : C2KerrAttachedAnalyticAtlas.Piece × (Sphere × C2KerrNativeLocalOrders.Coord) //
    c.2.2 ∈ (C2KerrAllChartLocalConnection.allChart P c.1 c.2.1).target}
def Context : Member → Type
  | .kruskal _ _ => Unit
  | .kerr P => KerrContext P
  | .evaporating _ _ _ _ => Unit

def OrderedEvent : (t : Member) → Context t → Type
  | .kruskal _ _,_ => FullTarget
  | .kerr P,c => C2KerrNativeLocalOrders.LocalCarrier P c.val.1 c.val.2.1 c.val.2.2
  | .evaporating _ _ _ _,_ => C2EvaporatingNativeSampling.Physical
def OrderedLabel : (t : Member) → Context t → ℕ → Type
  | .kruskal M hM,_,n => C2GlobalNativeSampling.Sample M hM n
  | .kerr P,c,n => C2KerrNativeSampling.PatchSample P c.val.1 c.val.2.1 c.val.2.2 n
  | .evaporating _ _ _ _,_,n => C2EvaporatingNativeSampling.Sample n

instance orderedLabelFinite (t : Member) (c : Context t) (n : ℕ) : Fintype (OrderedLabel t c n) := by
  cases t <;> dsimp only [OrderedLabel] <;> infer_instance

def targetOrder : (t : Member) → (c : Context t) → PartialOrder (OrderedEvent t c)
  | .kruskal M hM,_ => nativeCausalOrder M hM
  | .kerr P,c => C2KerrNativeLocalOrders.localOrder P c.val.1 c.val.2.1 c.val.2.2
  | .evaporating μ κ hμ _,_ => C2EvaporatingNativeOrder.physicalOrder μ κ hμ
def finiteOrder : (t : Member) → (c : Context t) → (n : ℕ) → PartialOrder (OrderedLabel t c n)
  | .kruskal M hM,_,n => C2GlobalNativeSampling.sampleOrder M hM n
  | .kerr P,c,n => C2KerrNativeSampling.patchSampleOrder P c.val.1 c.val.2.1 c.val.2.2 n
  | .evaporating μ κ hμ _,_,n => C2EvaporatingNativeSampling.sampleOrder μ κ hμ n

def finiteEmbedding (t : Member) (c : Context t) (n : ℕ) :
    @OrderEmbedding (OrderedLabel t c n) (OrderedEvent t c)
      (finiteOrder t c n).toPreorder.toLE (targetOrder t c).toPreorder.toLE := by
  cases t with
  | kruskal M hM => exact C2GlobalNativeSampling.sampleOrderEmbedding M hM n
  | kerr P => exact C2KerrNativeSampling.patchSampleEmbedding P c.val.1 c.val.2.1 c.val.2.2 n
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.sampleOrderEmbedding μ κ hμ n

theorem original_order_preserved_and_reflected (t : Member) (c : Context t) (n : ℕ)
    (i j : OrderedLabel t c n) :
    @LE.le _ (targetOrder t c).toPreorder.toLE (finiteEmbedding t c n i) (finiteEmbedding t c n j) ↔
      @LE.le _ (finiteOrder t c n).toPreorder.toLE i j := (finiteEmbedding t c n).map_rel_iff'

theorem kerr_actual_contexts_cover (P : C2KerrCornerAttachment.Parameters)
    (z : C2KerrCornerAttachment.Attached P) :
    ∃ c : KerrContext P,z ∈ C2KerrNativeLocalOrders.patch P c.val.1 c.val.2.1 c.val.2.2 := by
  obtain ⟨a,p,u,hu,hz,_⟩ := C2KerrNativeLocalOrders.all_point_local_temporal_cover P z
  exact ⟨⟨(a,p,u),hu⟩,hz⟩

/-! The common measure comparison is the PRODUCT of actual compactly
supported Lipschitz test integrals. No globally finite probability measure
or desired convergence field is substituted for the native measures. -/
def Test (t : Member) := {f : Event t → ℝ // HasCompactSupport f ∧ ∃ L : ℝ≥0,LipschitzWith L f}
abbrev MeasureComparison (t : Member) := Test t → ℝ
def targetMeasureReadout (t : Member) : MeasureComparison t := fun f => ∫ x,f.val x ∂targetMeasure t
def finiteMeasureReadout (t : Member) (n : ℕ) : MeasureComparison t := fun f =>
  ∑ i : Label t n,(weight t n i).toReal*f.val (site t n i)

theorem actual_all_test_return (t : Member) (f : Event t → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hcs : HasCompactSupport f) :
    Integrable f (targetMeasure t) ∧ Tendsto
      (fun n => ∑ i : Label t n,(weight t n i).toReal*f (site t n i)) atTop
      (𝓝 (∫ x,f x ∂targetMeasure t)) := by
  cases t with
  | kruskal M hM => exact C2GlobalNativeSampling.every_compactly_supported_lipschitz_test M hM f L hf hcs
  | kerr P => exact C2KerrNativeSampling.every_compactly_supported_lipschitz_test P f L hf hcs
  | evaporating μ κ hμ hκ => exact C2EvaporatingNativeSampling.every_compactly_supported_lipschitz_test f L hf hcs

theorem family_measure_product_return (t : Member) :
    Tendsto (finiteMeasureReadout t) atTop (𝓝 (targetMeasureReadout t)) := by
  apply tendsto_pi_nhds.mpr
  intro f
  obtain ⟨L,hL⟩ := f.property.2
  exact (actual_all_test_return t f.val L hL f.property.1).2

/-! Specified native metric comparison topologies. Kruskal and Evap use
all actual native full-pair evaluations, pointwise product topology. Kerr
uses the product of compact-spatial uniform ALL16 true-chart coefficients.
These are target/comparison DATA, not an assumed metric-limit field. -/
abbrev KruskalMetricComparison := (x : FullTarget) → Fiber x.val → Fiber x.val → ℝ
abbrev EvaporatingMetricComparison := (x : C2EvaporatingNativeSampling.Physical) →
  Fiber x.val → Fiber x.val → ℝ
abbrev KerrMetricTest (P : C2KerrCornerAttachment.Parameters) :=
  Σ a : C2KerrAttachedAnalyticAtlas.Piece, Σ p : Sphere,
    {K : Set C2KerrNativeDensityTransport.Coord // IsCompact K ∧
      K ⊆ (C2KerrAllChartLocalConnection.allChart P a p).target}
abbrev KerrMetricComparison (P : C2KerrCornerAttachment.Parameters) :=
  (t : KerrMetricTest P) → UniformFun t.2.2.val (Matrix (Fin 4) (Fin 4) ℝ)
def MetricComparison : Member → Type
  | .kruskal _ _ => KruskalMetricComparison
  | .kerr P => KerrMetricComparison P
  | .evaporating _ _ _ _ => EvaporatingMetricComparison
instance metricComparisonTopology (t : Member) : TopologicalSpace (MetricComparison t) := by
  cases t <;> dsimp only [MetricComparison] <;> infer_instance
def metricTarget : (t : Member) → MetricComparison t
  | .kruskal M hM => fun x u v => productPairing M hM x.val u v
  | .kerr P => fun t => UniformFun.ofFun (fun x : t.2.2.val =>
      C2KerrNativeDensityTransport.coefficientMatrix P t.1 t.2.1 x.val)
  | .evaporating μ κ _ _ => fun x u v => C2EvaporatingConformalEnd.physicalMetric μ κ x.val u v

theorem kruskal_actual_dimension (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    finrank ℝ (TangentSpace ProductModel x) = 4 := fullTarget_dimension x

theorem kerr_actual_dimension (P : C2KerrCornerAttachment.Parameters)
    (x : C2KerrCornerAttachment.Attached P) : finrank ℝ (TangentSpace ProductModel x) = 4 := by
  obtain ⟨F,_⟩ := C2KerrAttachedLorentzianSignature.exists_global_lorentz_frame P x
  simpa [C2KerrAttachedLorentzianSignature.Coord] using F.finrank_eq.symm

theorem evaporating_actual_dimension (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (x : Event (.evaporating μ κ hμ hκ)) :
    finrank ℝ (C2EvaporatingConformalEnd.Native x.val) = 4 := by
  change finrank ℝ (E2 × E2)=4
  simp [E2,Module.finrank_prod]

theorem kruskal_actual_Lorentz_and_orientation (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    (fun i j : Fin 4 => productPairing M hM x.val
      (productFrame M hM x.val (stableBasis i)) (productFrame M hM x.val (stableBasis j))) =
        Matrix.diagonal (fun i : Fin 4 => if i=0 then -1 else 1) ∧
      ProductFuture M hM x.val (productOrientation M hM x.val) :=
  ⟨actual_global_Lorentz_Gram M hM x.val x.property,productOrientation_future M hM x.val x.property⟩

theorem kerr_actual_Lorentz_frame (P : C2KerrCornerAttachment.Parameters)
    (z : C2KerrCornerAttachment.Attached P) :
    ∃ F : C2KerrAttachedLorentzianSignature.Coord ≃ₗ[ℝ] TangentSpace ProductModel z,
      ∀ u v,C2KerrAttachedMetric.metric P z (F u) (F v)=
        C2KerrAttachedLorentzianSignature.minkowski u v :=
  C2KerrAttachedLorentzianSignature.exists_global_lorentz_frame P z

theorem kerr_actual_timelike_orientation (P : C2KerrCornerAttachment.Parameters) :
    ∃ T : (z : C2KerrCornerAttachment.Attached P) → TangentSpace ProductModel z,
      Continuous (fun z => (⟨z,T z⟩ : TangentBundle ProductModel (C2KerrCornerAttachment.Attached P))) ∧
      ∀ z,C2KerrAttachedMetric.metric P z (T z) (T z)<0 :=
  C2KerrAttachedGlobalOrientation.exists_continuous_timelike_section P

theorem evaporating_actual_Lorentz_orientation (μ κ : ℝ) (x : C2EvaporatingNativeSampling.Physical)
    (u v : C2KerrVaidya.Null.Coord) :
    C2EvaporatingConformalEnd.physicalMetric μ κ x.val
      (C2EvaporatingConformalEnd.physicalFrame μ κ x.val x.property u)
      (C2EvaporatingConformalEnd.physicalFrame μ κ x.val x.property v) =
        -u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3 ∧
      C2EvaporatingConformalEnd.physicalMetric μ κ x.val
        (C2EvaporatingConformalEnd.physicalOrientation μ κ x.val)
        (C2EvaporatingConformalEnd.physicalOrientation μ κ x.val) = -2 :=
  ⟨C2EvaporatingConformalEnd.physical_Lorentz_frame μ κ x.val x.property u v,
    C2EvaporatingConformalEnd.physical_orientation_timelike μ κ x.val⟩

/-- Schwarzschild/Kruskal has its OWN actual constant-mass EF return. No
rotating a≠0 Parameters value is asserted to specialize to Schwarzschild. -/
theorem kruskal_constant_mass_EF_return (M : ℝ) (hM : 0 < M)
    (x u v : C2Kruskal.Coord) (hx : x ∈ C2Kruskal.efDomain) :
    C2Kruskal.pairing M hM (C2Kruskal.efToK M x)
      (fderiv ℝ (C2Kruskal.efToK M) x u) (fderiv ℝ (C2Kruskal.efToK M) x v) =
        C2LorentzTargets.pairing (fun _ => M) x u v :=
  C2Kruskal.actual_EF_metric_pullback M hM x u v hx

theorem kruskal_stationary_EF_presentation (M τ : ℝ) (x u v : C2Kruskal.Coord) :
    C2LorentzTargets.pairing (fun _ => M) (Function.update x 0 (x 0+τ)) u v =
      C2LorentzTargets.pairing (fun _ => M) x u v := by
  simp [C2LorentzTargets.pairing,C2LorentzTargets.lapse,Function.update_apply]

theorem rotating_Kerr_actual_stationary_flow (P : C2KerrCornerAttachment.Parameters)
    (τ : ℝ) (z : C2KerrCornerAttachment.Attached P)
    (X Y : C2KerrAttachedMetric.GlobalNative P z) :
    C2KerrAttachedMetric.metric P (C2KerrAttachedTimeFlow.flow P τ z)
      (mfderiv ProductModel ProductModel (C2KerrAttachedTimeFlow.flow P τ) z X)
      (mfderiv ProductModel ProductModel (C2KerrAttachedTimeFlow.flow P τ) z Y) =
        C2KerrAttachedMetric.metric P z X Y :=
  C2KerrAttachedTimeFlow.flow_native_metric P τ z X Y

theorem rotating_stationary_generator_timelike (P : C2KerrCornerAttachment.Parameters) :
    ∃ z : C2KerrCornerAttachment.Attached P,C2KerrAttachedMetric.metric P z
      (C2KerrAttachedTimeFlow.generator P z) (C2KerrAttachedTimeFlow.generator P z)<0 :=
  C2KerrAttachedTimeFlow.generator_timelike_somewhere P

/-! The named stationary contexts are declared geometry, not quantum,
capacity/area or maximum-target-coverage assumptions. Overlap is allowed. -/
def kruskalNamedPatch (δ : ℝ) := C2NativePatches.region δ
theorem kruskal_named_cover (δ : ℝ) (hδ : 0 < δ) :
    (⋃ i : C2NativePatches.PatchName,kruskalNamedPatch δ i) = univ :=
  C2NativePatches.region_cover δ hδ

theorem kruskal_named_overlap_retained (δ : ℝ) (hδ : 0 < δ) (p : Sphere) :
    ∃ x : FullTarget,x ∈ C2NativePatches.U_ext ∧ x ∈ C2NativePatches.U_infall δ ∧
      x ∈ C2NativePatches.U_rad ∧ x.val.2=p := C2NativePatches.triple_overlap_all_angles δ hδ p

section KerrContexts
open C2KerrVaidya C2KerrHorizonTransition C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedHausdorff C2KerrAttachedRadius
variable (P : C2KerrCornerAttachment.Parameters)

/-- The SAME physical radius/time data as the accepted stationary consumer.
Only its small geometry portion is ported, to avoid pulling in an unused
late full-minimum owner merely to register the FAMILY contexts. -/
structure KerrObserver where
  receiverRadius : ℝ
  infallRadius : ℝ
  earlyTime : ℝ
  receiver_far : 2*P.M < receiverRadius
  radial_overlap : receiverRadius < infallRadius

def defaultKerrObserver : KerrObserver P :=
  ⟨2*P.M+1,2*P.M+2,0,by linarith,by linarith⟩

def receiverChart : Chart := (false,(0,false))
def kerrPositiveSector : Set (Attached P) := {z | 0 < attachedRadius P z}
def kerrExterior : Set (Attached P) := {z | rp P.M P.a < attachedRadius P z}
def kerrInfall (o : KerrObserver P) : Set (Attached P) :=
  {z | 0 < attachedRadius P z ∧ attachedRadius P z < o.infallRadius}
def receiverCoordinates (o : KerrObserver P) : Set Space :=
  {x | o.receiverRadius < x.1 1 ∧ x.1 0 < o.earlyTime}
def kerrRadiationContext (o : KerrObserver P) : Set (Attached P) :=
  parameter P (.ef receiverChart) '' receiverCoordinates P o

theorem kerr_root_bounds : 0 < rm P.M P.a ∧ rm P.M P.a < rp P.M P.a ∧ rp P.M P.a < 2*P.M := by
  have hp := C2KerrOuterBifurcation.radii_positive P
  have ho := C2KerrOuterBifurcation.radii_order P
  have hs := root_sum P.M P.a
  change 0 < rm P.M P.a ∧ 0 < rp P.M P.a at hp
  change rm P.M P.a < rp P.M P.a at ho
  exact ⟨hp.1,ho,by linarith⟩

theorem receiver_source (o : KerrObserver P) :
    receiverCoordinates P o ⊆ (parameter P (.ef receiverChart)).source := by
  intro x hx
  rw [parameter_source]
  apply regular_of_radius_ne_zero (C2KerrPuncturedCollarEmbeddings.regularParameters P) x
  exact (lt_trans (lt_trans (by linarith [P.hM] : (0:ℝ)<2*P.M) o.receiver_far) hx.1).ne'

theorem kerr_radiation_subset_exterior (o : KerrObserver P) : kerrRadiationContext P o ⊆ kerrExterior P := by
  rintro z ⟨x,hx,rfl⟩
  change rp P.M P.a < attachedRadius P (parameter P (.ef receiverChart) x)
  have hr := radius_parameter_return P (.ef receiverChart) x (receiver_source P o hx)
  change attachedRadius P (parameter P (.ef receiverChart) x)=x.1 1 at hr
  rw [hr]
  exact lt_trans (kerr_root_bounds P).2.2 (lt_trans o.receiver_far hx.1)

theorem kerr_named_positive_cover (o : KerrObserver P) :
    (kerrExterior P ∪ kerrInfall P o) ∪ kerrRadiationContext P o = kerrPositiveSector P := by
  ext z
  constructor
  · rintro ((he | hi) | hr)
    · exact lt_trans (lt_trans (kerr_root_bounds P).1 (kerr_root_bounds P).2.1) he
    · exact hi.1
    · exact lt_trans (lt_trans (kerr_root_bounds P).1 (kerr_root_bounds P).2.1)
        (kerr_radiation_subset_exterior P o hr)
  · intro hz
    by_cases he : rp P.M P.a < attachedRadius P z
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr ⟨hz,lt_of_le_of_lt (le_of_not_gt he)
        (lt_trans (kerr_root_bounds P).2.2 (lt_trans o.receiver_far o.radial_overlap))⟩)

theorem kerr_cover_scope_exact (o : KerrObserver P) (z : Attached P) (hz : attachedRadius P z ≤ 0) :
    z ∉ (kerrExterior P ∪ kerrInfall P o) ∪ kerrRadiationContext P o := by
  rw [kerr_named_positive_cover]
  exact not_lt_of_ge hz
end KerrContexts

/-! Actual model distinction, not constructor inequality alone. The SAME
incoming native spherical clock evaluation sees genuinely varying mass. -/
def sphericalClock (m : ℝ → ℝ) (v : ℝ) : ℝ :=
  C2NullMassLossRicci.signedNative 1 m (angles v 1,north) (angles 1 0,0) (angles 1 0,0)
theorem sphericalClock_formula (m : ℝ → ℝ) (v : ℝ) : sphericalClock m v = 2*m v-1 := by
  simp [sphericalClock,C2NullMassLossRicci.signedNative,C2KerrVaidya.sphericalH,
    C2KerrVaidya.Null.pairing,C2KerrVaidya.Null.L,C2KerrVaidya.Null.N,angles,
    C2GlobalSphere.round,Submodule.coe_zero,inner_zero_left] <;> ring

theorem evaporating_mass_not_constant (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (M : ℝ) :
    C2EvaporatingConformalEnd.mass μ κ ≠ fun _ => M := by
  intro h
  have hn := C2EvaporatingConformalEnd.mass_derivative_negative μ κ 0 hμ hκ
  rw [h] at hn
  simpa using hn

theorem evaporating_native_not_stationary_spherical (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (M : ℝ) :
    ¬∀ v,sphericalClock (C2EvaporatingConformalEnd.mass μ κ) v = sphericalClock (fun _ => M) v := by
  intro h
  apply evaporating_mass_not_constant μ κ hμ hκ M
  funext v
  have hv := h v
  simp only [sphericalClock_formula] at hv
  linarith

/-! Scope: the preceding actual metric comparison proves failure of the
declared normalized spherical time-translation/constant-mass presentation.
It does NOT infer absence of every other timelike Killing field. The
accepted outgoing(-1) no-Killing theorem is not imported across signs. -/

theorem evaporating_clock_is_same_physical_metric (μ κ v : ℝ) :
    sphericalClock (C2EvaporatingConformalEnd.mass μ κ) v =
      C2EvaporatingConformalEnd.physicalMetric μ κ (angles v 1,north) (angles 1 0,0) (angles 1 0,0) :=
  (C2EvaporatingConformalEnd.physicalMetric_signedNative μ κ _ _ _).symm

theorem rotating_parameter_not_Schwarzschild (P : C2KerrCornerAttachment.Parameters) : P.a ≠ 0 := P.ha
theorem subtarget_tags_distinct :
    Subtarget.stationarySchwarzschildKruskal ≠ .genuinelyEvaporating ∧
      Subtarget.stationaryRotatingKerr ≠ .genuinelyEvaporating := by decide

/-! Original controls, at their EXACT admitted scope. The F16 witness is the
literal unscaled two-event source, not a blanket theorem about all posets. -/
theorem nonmanifoldlike_fixed_two_event_control (m : ℝ → ℝ)
    (e : ℕ → Fin 2 → C2ThreeProbes.EFCoord) (w : ℕ → Fin 2 → ℝ) :
    ¬∀ i : Fin 3,Tendsto (fun n => C2ThreeProbes.TwoMoment (e n) (w n) (C2ThreeProbes.angularHat i)) atTop
      (𝓝 (∫ x,C2ThreeProbes.angularHat i x ∂C2BorelVolume.coordinateVolume m)) :=
  C2ConstructionReturn.every_embedding_no_Borel_moment_convergence m e w

theorem actual_EH_bulk_action_is_not_metric_reconstruction (G : ℝ) (hG : 0 < G) :
    Tendsto (fun n => C2ActionMetricControl.bulkAction G (C2ActionMetricControl.alternatingMass n)) atTop (𝓝 0) ∧
      ∀ A : C2NullMassLossRicci.Mat,
        ¬Tendsto (fun n => C2NullMassLossRicci.metric 1 (C2ActionMetricControl.alternatingMass n)
          C2ActionMetricControl.probe) atTop (𝓝 A) :=
  (C2ActionMetricControl.physical_action_convergence_without_metric_return G hG).2.2

end SixBirdsQGGR.Continuum.C2CausalFamilyOriginalReturn
end
