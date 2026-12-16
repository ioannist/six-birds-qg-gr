import SixBirdsQGGR.Continuum.ActualCausalObservationReturn
import SixBirdsQGGR.Continuum.C2NativeLocalizedQuantum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.IntermediateValue

/-!
P6710 SOURCE ONLY. No compiler/tests/axiom audit or original proof credit.
No dependency on unqualified P6709/P6706 or on a Fock/spectral construction.

Independent geometric inputs are positive rectangular widths and two-sided
measure domination. They are instantiated below with the SAME actual physical
metric density, on its EXISTING original source interval and fixed v4 unit.
No inverse/CDF mass, norm, transport or desired entropy is a supplied field.
The cutoff is constructed by IVT, with literal mass/min/shell consequences.
No stronger Haar/Fock/global extension is a prerequisite of this cut theorem.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace ComplexOrder

namespace SixBirdsQGGR.Continuum.P6710
local instance localDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α
open scoped Classical

abbrev E := P6639.E
abbrev Mat := P6639.Mat

/-- Literal P6709 lower definition, kept here so actual cut qualification
does not depend on an entropy/Fock parent. Later adapter is rfl. -/
def actualNativeMeasure (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) : Measure E :=
  ENNReal.ofReal v4⁻¹ • P6639.spacetimeMeasure (P6639.actualField s hbar GN e)
def reservoir (lo hi : E) : Set E := Icc lo hi
def actualCDF (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (lo hi : E) (a : ℝ) : ℝ :=
  (actualNativeMeasure s hbar GN e v4).real (reservoir lo hi ∩ {x | x 1 ≤ a})

/-- Original lawful D3 curve, written as the two ACTUAL event masses p,2q.
Its scalar y is k/n in the separate spectral-protocol application. -/
def massParameter (side : Bool) (y : ℝ) : ℝ :=
  if side then 1/5+2*y else 1/4-2*y
theorem massParameter_margin (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) :
    3/20 ≤ massParameter side y := by
  have h := abs_le.mp hy
  cases side <;> simp only [massParameter,Bool.false_eq_true,if_false,if_true] <;> linarith

def clamp01 (a : ℝ) : ℝ := min 1 (max 0 a)
def ramp (δ r F : ℝ) : ℝ := clamp01 ((r-F)/δ)
def sharp (r F : ℝ) : ℝ := if F ≤ r then 1 else 0
def normalizedRamp (δ r F : ℝ) : ℝ := ramp δ r F/Real.sqrt r
def normalizedSharp (r F : ℝ) : ℝ := sharp r F/Real.sqrt r

theorem scalar_ramp_shell_error {δ r F : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    (normalizedSharp r F-normalizedRamp δ r F)^2 ≤ 
      if r-δ < F ∧ F ≤ r then 1/r else 0 := by
  have hb : 0 ≤ clamp01 ((r-F)/δ) ∧ clamp01 ((r-F)/δ) ≤ 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have he : (normalizedSharp r F-normalizedRamp δ r F)^2=
      (sharp r F-ramp δ r F)^2/r := by
    unfold normalizedSharp normalizedRamp
    rw [← sub_div,div_pow,Real.sq_sqrt hr.le]
  rw [he]
  by_cases hlo : F ≤ r-δ
  · have hq : 1 ≤ (r-F)/δ := (le_div_iff₀ hδ).mpr (by linarith)
    have hg : ramp δ r F=1 := by
      unfold ramp clamp01
      rw [max_eq_right (by linarith),min_eq_left hq]
    simp [sharp,hg,show F ≤ r by linarith,not_lt.mpr hlo]
  by_cases hhi : r < F
  · have hg : ramp δ r F=0 := by
      unfold ramp clamp01
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
      norm_num
    simp [sharp,hg,not_le.mpr hhi]
  have hFr : F ≤ r := le_of_not_gt hhi
  rw [if_pos ⟨lt_of_not_ge hlo,hFr⟩]
  apply div_le_div_of_nonneg_right _ hr.le
  simp only [sharp,if_pos hFr,ramp]
  nlinarith

def actualSharpKernel (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (lo hi : E) (side : Bool) (y : ℝ) (x : E) : ℝ :=
  if x∈reservoir lo hi then normalizedSharp (massParameter side y)
    (actualCDF s hbar GN e v4 lo hi (x 1)) else 0
def actualRampKernel (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (lo hi : E) (side : Bool) (y δ : ℝ) (x : E) : ℝ :=
  if x∈reservoir lo hi then normalizedRamp δ (massParameter side y)
    (actualCDF s hbar GN e v4 lo hi (x 1)) else 0

theorem actual_kernel_shell_error (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (lo hi : E) (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) (δ : ℝ) (hδ : 0 < δ) (x : E) :
    (actualSharpKernel s hbar GN e v4 lo hi side y x-
      actualRampKernel s hbar GN e v4 lo hi side y δ x)^2 ≤ 
      if x∈reservoir lo hi ∧ massParameter side y-δ < actualCDF s hbar GN e v4 lo hi (x 1) ∧
        actualCDF s hbar GN e v4 lo hi (x 1) ≤ massParameter side y
      then 1/massParameter side y else 0 := by
  by_cases hx : x∈reservoir lo hi
  · simp only [actualSharpKernel,actualRampKernel,if_pos hx,hx,true_and]
    exact scalar_ramp_shell_error hδ
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/20) (massParameter_margin side y hy))
  · simp [actualSharpKernel,actualRampKernel,hx]

private abbrev rawMatrixNormedGroup : NormedAddCommGroup Mat :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedGroup
private abbrev rawMatrixNormedSpace : NormedSpace ℝ Mat :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedSpace

section ActualDensity

def densityCarrier : Set Mat := {G | P6639.coefficientMass (G-P6639.flat) ≤ 1/16}
def determinantDensity (G : Mat) : ℝ := Real.sqrt |G.det|

theorem matrix_norm_le_mass (G : Mat) : ‖G‖ ≤ P6639.coefficientMass G := by
  apply (pi_norm_le_iff_of_nonneg (by
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (G i j))))).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg (G a b))))).mpr
  intro j
  change |G i j| ≤ ∑ a,∑ b,|G a b|
  exact (Finset.single_le_sum (fun b _ => abs_nonneg (G i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg (G a b)))
      (Finset.mem_univ i))

theorem densityCarrier_compact : IsCompact densityCarrier := by
  have hc : IsClosed densityCarrier := by
    apply isClosed_le _ continuous_const
    unfold P6639.coefficientMass
    fun_prop
  apply (isCompact_closedBall P6639.flat (1/16 : ℝ)).of_isClosed_subset hc
  intro G hG
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (matrix_norm_le_mass _).trans hG

theorem determinantDensity_continuous : Continuous determinantDensity := by
  exact (continuous_id.matrix_det.abs).sqrt

theorem determinantDensity_pos {G : Mat} (hG : G∈densityCarrier) :
    0 < determinantDensity G := by
  apply Real.sqrt_pos.mpr
  exact abs_pos.mpr (ne_of_lt (P6639.near_matrix_determinant_negative G hG))

/-- Universal numerical margins from a compact matrix carrier; no physical
density bound or CDF mass is installed as an admission field. -/
theorem exists_global_density_margins : ∃ c C : ℝ,0 < c ∧ 0 < C ∧
    ∀ G∈densityCarrier,c ≤ determinantDensity G ∧ determinantDensity G ≤ C := by
  obtain ⟨c,hc,hcl⟩ := densityCarrier_compact.exists_forall_le'
    determinantDensity_continuous.continuousOn (fun G hG => determinantDensity_pos hG)
  have hne : densityCarrier.Nonempty := ⟨P6639.flat,by simp [densityCarrier,P6639.coefficientMass]⟩
  obtain ⟨G,hG,hmax⟩ := densityCarrier_compact.exists_isMaxOn hne
    determinantDensity_continuous.continuousOn
  refine ⟨c,determinantDensity G,hc,determinantDensity_pos hG,?_⟩
  intro A hA
  exact ⟨hcl A hA,hmax hA⟩

def densityLower : ℝ := Classical.choose exists_global_density_margins
def densityUpper : ℝ := Classical.choose (Classical.choose_spec exists_global_density_margins)

theorem global_density_margins : 0 < densityLower ∧ 0 < densityUpper ∧
    ∀ G∈densityCarrier,densityLower ≤ determinantDensity G ∧ determinantDensity G ≤ densityUpper :=
  Classical.choose_spec (Classical.choose_spec exists_global_density_margins)

theorem actual_source_density_margins (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (x : E) :
    densityLower ≤ P6639.density (P6639.actualField s hbar GN e) x ∧
      P6639.density (P6639.actualField s hbar GN e) x ≤ densityUpper := by
  exact global_density_margins.2.2 _
    ((P6639.actual_fourier_coefficient_bounds s hbar GN e he).small x)

/-- Actual four-volume in exactly P6709's fixed v4 convention. -/
theorem actual_measure_domination (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN) :
    ENNReal.ofReal (densityLower/v4) • (volume : Measure E) ≤ actualNativeMeasure s hbar GN e v4 ∧
      actualNativeMeasure s hbar GN e v4 ≤ ENNReal.ofReal (densityUpper/v4) • volume := by
  have hl : volume.withDensity (fun _ : E => ENNReal.ofReal densityLower) ≤ 
      P6639.spacetimeMeasure (P6639.actualField s hbar GN e) := by
    apply withDensity_mono
    exact ae_of_all _ (fun x => ENNReal.ofReal_le_ofReal
      (actual_source_density_margins s hbar GN e he x).1)
  have hu : P6639.spacetimeMeasure (P6639.actualField s hbar GN e) ≤ 
      volume.withDensity (fun _ : E => ENNReal.ofReal densityUpper) := by
    apply withDensity_mono
    exact ae_of_all _ (fun x => ENNReal.ofReal_le_ofReal
      (actual_source_density_margins s hbar GN e he x).2)
  rw [withDensity_const] at hl hu
  constructor
  · have h : ENNReal.ofReal v4⁻¹ •
        (ENNReal.ofReal densityLower • (volume : Measure E))≤
        ENNReal.ofReal v4⁻¹ • P6639.spacetimeMeasure (P6639.actualField s hbar GN e) := by
      intro S
      simpa only [Measure.smul_apply,smul_eq_mul] using
        mul_le_mul_left' (hl S) (ENNReal.ofReal v4⁻¹)
    simpa only [actualNativeMeasure,smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr hv4.le),
      div_eq_mul_inv,mul_comm] using h
  · have h : ENNReal.ofReal v4⁻¹ •
        P6639.spacetimeMeasure (P6639.actualField s hbar GN e)≤
        ENNReal.ofReal v4⁻¹ • (ENNReal.ofReal densityUpper • (volume : Measure E)) := by
      intro S
      simpa only [Measure.smul_apply,smul_eq_mul] using
        mul_le_mul_left' (hu S) (ENNReal.ofReal v4⁻¹)
    simpa only [actualNativeMeasure,smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr hv4.le),
      div_eq_mul_inv,mul_comm] using h

end ActualDensity

structure Box where
  lo : E
  hi : E
  width : ∀ i,lo i < hi i

namespace Box
def carrier (B : Box) : Set E := Icc B.lo B.hi
def sectionVolume (B : Box) : ℝ :=
  (B.hi 0-B.lo 0)*(B.hi 2-B.lo 2)*(B.hi 3-B.lo 3)
def cutoff (B : Box) (a : ℝ) : Set E := B.carrier∩{x | x 1 ≤ a}
def slab (B : Box) (a b : ℝ) : Set E := B.carrier∩{x | a < x 1 ∧ x 1 ≤ b}
def cdf (B : Box) (μ : Measure E) (a : ℝ) : ℝ := μ.real (B.cutoff a)
def mass (B : Box) (μ : Measure E) : ℝ := μ.real B.carrier

theorem sectionVolume_pos (B : Box) : 0 < B.sectionVolume := by
  exact mul_pos (mul_pos (sub_pos.mpr (B.width 0)) (sub_pos.mpr (B.width 2)))
    (sub_pos.mpr (B.width 3))
theorem carrier_measurable (B : Box) : MeasurableSet B.carrier := measurableSet_Icc
theorem cutoff_measurable (B : Box) (a : ℝ) : MeasurableSet (B.cutoff a) :=
  B.carrier_measurable.inter (measurableSet_le (by fun_prop) measurable_const)
theorem slab_measurable (B : Box) (a b : ℝ) : MeasurableSet (B.slab a b) := by
  have hlo : MeasurableSet {x : E | a < x 1} :=
    measurableSet_lt measurable_const (measurable_pi_apply 1)
  have hhi : MeasurableSet {x : E | x 1 ≤ b} :=
    measurableSet_le (measurable_pi_apply 1) measurable_const
  exact B.carrier_measurable.inter (hlo.inter hhi)
theorem cutoff_mono (B : Box) : Monotone B.cutoff := by
  intro a b hab x hx
  exact ⟨hx.1,hx.2.trans hab⟩
theorem cutoff_upper (B : Box) : B.cutoff (B.hi 1)=B.carrier := by
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,h.2 1⟩⟩

theorem carrier_volume_finite (B : Box) : volume B.carrier≠∞ := by
  rw [carrier,Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

theorem carrier_volume (B : Box) : volume.real B.carrier=
    (B.hi 1-B.lo 1)*B.sectionVolume := by
  rw [carrier,measureReal_def,Real.volume_Icc_pi_toReal (fun i => (B.width i).le)]
  simp only [Fin.prod_univ_four,sectionVolume]
  ring

theorem slab_volume (B : Box) (a b : ℝ) (ha : a∈Icc (B.lo 1) (B.hi 1))
    (hb : b∈Icc (B.lo 1) (B.hi 1)) (hab : a ≤ b) :
    volume.real (B.slab a b)=(b-a)*B.sectionVolume := by
  have he : B.slab a b=Set.pi Set.univ (fun i : Fin 4 =>
      if i=1 then Ioc a b else Icc (B.lo i) (B.hi i)) := by
    ext x
    simp only [slab,carrier,mem_inter_iff,mem_Icc,mem_setOf_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · intro hx i
      by_cases hi : i=1
      · subst i; simpa using hx.2
      · simpa only [if_neg hi,mem_Icc] using ⟨hx.1.1 i,hx.1.2 i⟩
    · intro hx
      have h1 : a < x 1 ∧ x 1 ≤ b := by simpa using hx 1
      refine ⟨⟨?_,?_⟩,h1⟩
      · intro i; by_cases hi : i=1
        · subst i; exact ha.1.trans h1.1.le
        · have hxi : B.lo i≤x i ∧ x i≤B.hi i := by simpa [hi] using hx i
          exact hxi.1
      · intro i; by_cases hi : i=1
        · subst i; exact h1.2.trans hb.2
        · have hxi : B.lo i≤x i ∧ x i≤B.hi i := by simpa [hi] using hx i
          exact hxi.2
  rw [he,measureReal_def,volume_pi_pi]
  simp only [ENNReal.toReal_prod]
  simp [Real.volume_Ioc,Real.volume_Icc,ENNReal.toReal_ofReal,
    sub_nonneg.mpr hab,sub_nonneg.mpr (B.width _).le,Fin.prod_univ_four,sectionVolume]
  <;> ring

theorem lower_slice_volume_zero (B : Box) : volume (B.cutoff (B.lo 1))=0 := by
  have he : B.cutoff (B.lo 1)=Icc B.lo (Function.update B.hi 1 (B.lo 1)) := by
    ext x
    simp only [cutoff,carrier,mem_inter_iff,mem_Icc,mem_setOf_eq]
    constructor
    · intro hx
      refine ⟨hx.1.1,?_⟩
      intro i
      by_cases hi : i=1
      · subst i; simpa using hx.2
      · simpa [hi] using hx.1.2 i
    · intro hx
      refine ⟨⟨hx.1,?_⟩,?_⟩
      · intro i; by_cases hi : i=1
        · subst i; exact (show x 1≤B.lo 1 from by simpa using hx.2 1).trans (B.width 1).le
        · simpa [hi] using hx.2 i
      · simpa using hx.2 1
  rw [he,Real.volume_Icc_pi]
  simp [Fin.prod_univ_four]

section Dominated
variable (B : Box) (μ : Measure E) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
  (hl : ENNReal.ofReal c • (volume : Measure E) ≤ μ)
  (hu : μ ≤ ENNReal.ofReal C • volume)

include hu hC in
theorem measure_finite {S : Set E} (hS : S⊆B.carrier) : μ S≠∞ := by
  apply ne_of_lt
  calc
    μ S ≤ (ENNReal.ofReal C • (volume : Measure E)) S := hu S
    _  ≤ ENNReal.ofReal C*volume B.carrier := by
      simpa only [Measure.smul_apply,smul_eq_mul] using
        mul_le_mul_left' (measure_mono hS) (ENNReal.ofReal C)
    _  < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top B.carrier_volume_finite.lt_top

include hl hu hc hC in
theorem measure_bounds {S : Set E} (hS : S⊆B.carrier) :
    c*volume.real S ≤ μ.real S ∧ μ.real S ≤ C*volume.real S := by
  have hμ := measure_finite B μ C hC hu hS
  have hv : volume S≠∞ := (measure_mono hS).trans_lt B.carrier_volume_finite.lt_top |>.ne
  constructor
  · have h := ENNReal.toReal_mono hμ (hl S)
    simpa [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] using h
  · have ht : (ENNReal.ofReal C • (volume : Measure E)) S≠∞ := by
      simp only [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv
    have h := ENNReal.toReal_mono ht (hu S)
    simpa [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] using h

include hl hu hc hC in
theorem cdf_increment (a b : ℝ) (ha : a∈Icc (B.lo 1) (B.hi 1))
    (hb : b∈Icc (B.lo 1) (B.hi 1)) (hab : a ≤ b) :
    c*B.sectionVolume*(b-a) ≤ B.cdf μ b-B.cdf μ a ∧
      B.cdf μ b-B.cdf μ a ≤ C*B.sectionVolume*(b-a) := by
  have hf := measure_finite B μ C hC hu (show B.cutoff b⊆B.carrier from inter_subset_left)
  have hd : B.cutoff b\B.cutoff a=B.slab a b := by ext x; simp [cutoff,slab]; aesop
  have hi : B.cutoff b∩B.cutoff a=B.cutoff a :=
    inter_eq_right.mpr (B.cutoff_mono hab)
  have hsum := measureReal_diff_add_inter (μ := μ) (s := B.cutoff b)
    (B.cutoff_measurable a) hf
  rw [hd,hi] at hsum
  have h := measure_bounds B μ c C hc hC hl hu
    (show B.slab a b⊆B.carrier from inter_subset_left)
  rw [B.slab_volume a b ha hb hab] at h
  change μ.real (B.slab a b)+B.cdf μ a=B.cdf μ b at hsum
  constructor <;> nlinarith [h.1,h.2]

include hl hu hc hC in
theorem cdf_strictMono : StrictMonoOn (B.cdf μ) (Icc (B.lo 1) (B.hi 1)) := by
  intro a ha b hb hab
  have h := (cdf_increment B μ c C hc hC hl hu a b ha hb hab.le).1
  have hp : 0 < c*B.sectionVolume*(b-a) :=
    mul_pos (mul_pos hc B.sectionVolume_pos) (sub_pos.mpr hab)
  linarith

include hl hu hc hC in
theorem cdf_continuousOn : ContinuousOn (B.cdf μ) (Icc (B.lo 1) (B.hi 1)) := by
  have hL : 0 ≤ C*B.sectionVolume := mul_nonneg hC B.sectionVolume_pos.le
  apply (show LipschitzOnWith ⟨C*B.sectionVolume,hL⟩ (B.cdf μ)
    (Icc (B.lo 1) (B.hi 1)) from ?_).continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rcases le_total a b with hab|hba
  · have h := cdf_increment B μ c C hc hC hl hu a b ha hb hab
    have hm := (cdf_strictMono B μ c C hc hC hl hu).monotoneOn ha hb hab
    simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hm)] using h.2
  · have h := cdf_increment B μ c C hc hC hl hu b a hb ha hba
    have hm := (cdf_strictMono B μ c C hc hC hl hu).monotoneOn hb ha hba
    simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr hm)] using h.2

include hu hC in
theorem cdf_lower : B.cdf μ (B.lo 1)=0 := by
  have hμ : μ (B.cutoff (B.lo 1))=0 := by
    apply le_antisymm _ (zero_le _)
    calc
      μ (B.cutoff (B.lo 1)) ≤ (ENNReal.ofReal C • (volume : Measure E)) (B.cutoff (B.lo 1)) := hu _
      _ =0 := by simp [Measure.smul_apply,B.lower_slice_volume_zero]
  simp [cdf,measureReal_def,hμ]

include hu in
theorem coordinate_slice_null (a : ℝ) : μ {x | x∈B.carrier ∧ x 1=a}=0 := by
  have hsub : {x | x∈B.carrier ∧ x 1=a}⊆
      Icc (Function.update B.lo 1 a) (Function.update B.hi 1 a) := by
    intro x hx
    constructor
    · intro i; by_cases hi : i=1
      · subst i; simpa [hx.2]
      · simpa [hi] using hx.1.1 i
    · intro i; by_cases hi : i=1
      · subst i; simpa [hx.2]
      · simpa [hi] using hx.1.2 i
  have hv : volume {x | x∈B.carrier ∧ x 1=a}=0 := by
    apply le_antisymm _ (zero_le _)
    calc
      volume {x | x∈B.carrier ∧ x 1=a} ≤ 
        volume (Icc (Function.update B.lo 1 a) (Function.update B.hi 1 a)) := measure_mono hsub
      _ =0 := by rw [Real.volume_Icc_pi]; simp [Fin.prod_univ_four]
  apply le_antisymm _ (zero_le _)
  calc
    μ {x | x∈B.carrier ∧ x 1=a} ≤ 
      (ENNReal.ofReal C • (volume : Measure E)) {x | x∈B.carrier ∧ x 1=a} := hu _
    _ =0 := by simp [Measure.smul_apply,hv]

theorem cdf_upper : B.cdf μ (B.hi 1)=B.mass μ := by rw [cdf,B.cutoff_upper]; rfl

include hl hu hc hC in
theorem mass_pos : 0 < B.mass μ := by
  have h := (measure_bounds B μ c C hc hC hl hu (Subset.rfl)).1
  rw [B.carrier_volume] at h
  have hp : 0 < c*((B.hi 1-B.lo 1)*B.sectionVolume) :=
    mul_pos hc (mul_pos (sub_pos.mpr (B.width 1)) B.sectionVolume_pos)
  exact hp.trans_le h

include hl hu hc hC in
theorem exists_level (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) :
    ∃ a∈Icc (B.lo 1) (B.hi 1),B.cdf μ a=r := by
  have hmem : r∈Icc (B.cdf μ (B.lo 1)) (B.cdf μ (B.hi 1)) := by
    rwa [cdf_lower B μ C hC hu,cdf_upper B μ]
  exact intermediate_value_Icc (B.width 1).le
    (cdf_continuousOn B μ c C hc hC hl hu) hmem

def level (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) : ℝ :=
  Classical.choose (exists_level B μ c C hc hC hl hu r hr)
theorem level_spec (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) :
    level B μ c C hc hC hl hu r hr∈Icc (B.lo 1) (B.hi 1) ∧
      B.cdf μ (level B μ c C hc hC hl hu r hr)=r :=
  Classical.choose_spec (exists_level B μ c C hc hC hl hu r hr)

def cut (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) : Set E :=
  B.cutoff (level B μ c C hc hC hl hu r hr)

theorem cut_measurable (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) :
    MeasurableSet (cut B μ c C hc hC hl hu r hr) := B.cutoff_measurable _

theorem cut_mass (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) :
    μ.real (cut B μ c C hc hC hl hu r hr)=r := (level_spec B μ c C hc hC hl hu r hr).2

theorem level_mono (r s : ℝ) (hr : r∈Icc 0 (B.mass μ))
    (hs : s∈Icc 0 (B.mass μ)) (hrs : r ≤ s) :
    level B μ c C hc hC hl hu r hr ≤ level B μ c C hc hC hl hu s hs := by
  by_contra h
  have hlt := cdf_strictMono B μ c C hc hC hl hu
    (level_spec B μ c C hc hC hl hu s hs).1
    (level_spec B μ c C hc hC hl hu r hr).1 (lt_of_not_ge h)
  rw [(level_spec B μ c C hc hC hl hu r hr).2,
    (level_spec B μ c C hc hC hl hu s hs).2] at hlt
  linarith

theorem cut_mono (r s : ℝ) (hr : r∈Icc 0 (B.mass μ))
    (hs : s∈Icc 0 (B.mass μ)) (hrs : r ≤ s) :
    cut B μ c C hc hC hl hu r hr⊆cut B μ c C hc hC hl hu s hs :=
  B.cutoff_mono (level_mono B μ c C hc hC hl hu r s hr hs hrs)

theorem cut_inter_mass (r s : ℝ) (hr : r∈Icc 0 (B.mass μ))
    (hs : s∈Icc 0 (B.mass μ)) :
    μ.real (cut B μ c C hc hC hl hu r hr∩cut B μ c C hc hC hl hu s hs)=min r s := by
  rcases le_total r s with h|h
  · rw [inter_eq_left.mpr (cut_mono B μ c C hc hC hl hu r s hr hs h),
      cut_mass,min_eq_left h]
  · rw [inter_eq_right.mpr (cut_mono B μ c C hc hC hl hu s r hs hr h),
      cut_mass,min_eq_right h]

theorem cdf_cut_identity (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) :
    {x | x∈B.carrier ∧ B.cdf μ (x 1) ≤ r}=cut B μ c C hc hC hl hu r hr := by
  ext x
  constructor
  · rintro ⟨hx,hF⟩
    refine ⟨hx,?_⟩
    by_contra h
    have hlt := cdf_strictMono B μ c C hc hC hl hu
      (level_spec B μ c C hc hC hl hu r hr).1 ⟨hx.1 1,hx.2 1⟩ (lt_of_not_ge h)
    rw [(level_spec B μ c C hc hC hl hu r hr).2] at hlt
    linarith
  · rintro ⟨hx,ha⟩
    refine ⟨hx,?_⟩
    have h := (cdf_strictMono B μ c C hc hC hl hu).monotoneOn
      ⟨hx.1 1,hx.2 1⟩ (level_spec B μ c C hc hC hl hu r hr).1 ha
    rwa [(level_spec B μ c C hc hC hl hu r hr).2] at h

include hl hu hc hC in
theorem cdf_pushforward_mass (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) :
    μ.real {x | x∈B.carrier ∧ B.cdf μ (x 1) ≤ r}=r := by
  rw [cdf_cut_identity B μ c C hc hC hl hu r hr,cut_mass]

include hl hu hc hC in
theorem shell_mass (r δ : ℝ) (hr : r∈Icc 0 (B.mass μ)) (hδ : 0 ≤ δ) :
    μ.real {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r} ≤ δ := by
  by_cases hsmall : δ ≤ r
  · have ht : r-δ∈Icc 0 (B.mass μ) := ⟨by linarith,by linarith [hr.2]⟩
    have he : {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r}=
        cut B μ c C hc hC hl hu r hr\cut B μ c C hc hC hl hu (r-δ) ht := by
      rw [← cdf_cut_identity B μ c C hc hC hl hu r hr,
        ← cdf_cut_identity B μ c C hc hC hl hu (r-δ) ht]
      ext x
      simp only [mem_setOf_eq,mem_diff]
      aesop
    rw [he]
    have hm := measureReal_diff_add_inter (μ := μ)
      (s := cut B μ c C hc hC hl hu r hr)
      (cut_measurable B μ c C hc hC hl hu (r-δ) ht)
      (measure_finite B μ C hC hu inter_subset_left)
    rw [inter_eq_right.mpr (cut_mono B μ c C hc hC hl hu (r-δ) r ht hr (by linarith)),
      cut_mass,cut_mass] at hm
    linarith
  · have hsub : {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r}⊆
        {x | x∈B.carrier ∧ B.cdf μ (x 1) ≤ r} := by intro x hx; exact ⟨hx.1,hx.2.2⟩
    have hfinite : μ {x | x∈B.carrier ∧ B.cdf μ (x 1) ≤ r}≠∞ :=
      measure_finite B μ C hC hu (by intro x hx; exact hx.1)
    have hm := measureReal_mono hsub hfinite
    rw [cdf_pushforward_mass B μ c C hc hC hl hu r hr] at hm
    linarith

include hl hu hc hC in
theorem shell_measurable (r δ : ℝ) (hr : r∈Icc 0 (B.mass μ)) (hδ : 0 ≤ δ) :
    MeasurableSet {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r} := by
  by_cases hsmall : δ ≤ r
  · have ht : r-δ∈Icc 0 (B.mass μ) := ⟨by linarith,by linarith [hr.2]⟩
    have he : {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r}=
        cut B μ c C hc hC hl hu r hr\cut B μ c C hc hC hl hu (r-δ) ht := by
      rw [← cdf_cut_identity B μ c C hc hC hl hu r hr,
        ← cdf_cut_identity B μ c C hc hC hl hu (r-δ) ht]
      ext x
      simp only [mem_setOf_eq,mem_diff]
      aesop
    rw [he]
    exact (cut_measurable B μ c C hc hC hl hu r hr).diff
      (cut_measurable B μ c C hc hC hl hu (r-δ) ht)
  · have he : {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r}=
        cut B μ c C hc hC hl hu r hr := by
      rw [← cdf_cut_identity B μ c C hc hC hl hu r hr]
      ext x
      have hn : 0 ≤ B.cdf μ (x 1) := measureReal_nonneg
      simp only [mem_setOf_eq]
      constructor
      · intro hx; exact ⟨hx.1,hx.2.2⟩
      · intro hx; exact ⟨hx.1,by linarith,hx.2⟩
    rw [he]
    exact cut_measurable B μ c C hc hC hl hu r hr

include hl hu hc hC in
theorem shell_mass_exact (r δ : ℝ) (hr : r∈Icc 0 (B.mass μ))
    (hδ : 0 ≤ δ) (hsmall : δ ≤ r) :
    μ.real {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r}=δ := by
  have ht : r-δ∈Icc 0 (B.mass μ) := ⟨by linarith,by linarith [hr.2]⟩
  have he : {x | x∈B.carrier ∧ r-δ < B.cdf μ (x 1) ∧ B.cdf μ (x 1) ≤ r}=
      cut B μ c C hc hC hl hu r hr\cut B μ c C hc hC hl hu (r-δ) ht := by
    rw [← cdf_cut_identity B μ c C hc hC hl hu r hr,
      ← cdf_cut_identity B μ c C hc hC hl hu (r-δ) ht]
    ext x
    simp only [mem_setOf_eq,mem_diff]
    aesop
  rw [he]
  have hm := measureReal_diff_add_inter (μ := μ)
    (s := cut B μ c C hc hC hl hu r hr)
    (cut_measurable B μ c C hc hC hl hu (r-δ) ht)
    (measure_finite B μ C hC hu inter_subset_left)
  rw [inter_eq_right.mpr (cut_mono B μ c C hc hC hl hu (r-δ) r ht hr (by linarith)),
    cut_mass,cut_mass] at hm
  linarith

def raw (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) : Lp ℂ 2 μ :=
  indicatorConstLp 2 (cut_measurable B μ c C hc hC hl hu r hr)
    (measure_finite B μ C hC hu inter_subset_left) (1 : ℂ)

theorem raw_inner (r s : ℝ) (hr : r∈Icc 0 (B.mass μ)) (hs : s∈Icc 0 (B.mass μ)) :
    inner ℂ (raw B μ c C hc hC hl hu r hr) (raw B μ c C hc hC hl hu s hs)=((min r s : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have he : (fun x => inner ℂ (raw B μ c C hc hC hl hu r hr x)
      (raw B μ c C hc hC hl hu s hs x)) =ᵐ[μ]
      (cut B μ c C hc hC hl hu r hr∩cut B μ c C hc hC hl hu s hs).indicator
        (fun _ => (1 : ℂ)) := by
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
      (hs := cut_measurable B μ c C hc hC hl hu r hr)
      (hμs := measure_finite B μ C hC hu inter_subset_left) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (μ := μ) (p := 2)
      (hs := cut_measurable B μ c C hc hC hl hu s hs)
      (hμs := measure_finite B μ C hC hu inter_subset_left) (c := (1 : ℂ))] with x hx hy
    dsimp only [raw]
    rw [hx,hy,C2NativeLocalizedQuantum.indicator_inner]
  rw [integral_congr_ae he,integral_indicator
    ((cut_measurable B μ c C hc hC hl hu r hr).inter
      (cut_measurable B μ c C hc hC hl hu s hs)),integral_const]
  rw [measureReal_restrict_apply_univ,cut_inter_mass B μ c C hc hC hl hu r s hr hs]
  simp [Complex.real_smul]

def mode (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) : Lp ℂ 2 μ :=
  (1/Real.sqrt r : ℂ) • raw B μ c C hc hC hl hu r hr

theorem mode_norm (r : ℝ) (hr : r∈Icc 0 (B.mass μ)) (hrp : 0 < r) :
    ‖mode B μ c C hc hC hl hu r hr‖=1 := by
  have hh := raw_inner B μ c C hc hC hl hu r r hr hr
  rw [min_self,inner_self_eq_norm_sq_to_K] at hh
  have hnorm : ‖raw B μ c C hc hC hl hu r hr‖^2=r := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow] using hh
  have hroot : ‖raw B μ c C hc hC hl hu r hr‖=Real.sqrt r := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hnorm
  rw [mode,norm_smul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg r),hroot]
  exact one_div_mul_cancel (Real.sqrt_pos.mpr hrp).ne'

theorem mode_inner (r s : ℝ) (hr : r∈Icc 0 (B.mass μ)) (hs : s∈Icc 0 (B.mass μ)) :
    inner ℂ (mode B μ c C hc hC hl hu r hr) (mode B μ c C hc hC hl hu s hs)=
      ((min r s/(Real.sqrt r*Real.sqrt s) : ℝ) : ℂ) := by
  rw [mode,mode,inner_smul_left,inner_smul_right,raw_inner]
  simp only [map_div₀,map_one,Complex.conj_ofReal]
  push_cast
  ring

end Dominated
end Box

section ActualReturn

def actualLower (v4 : ℝ) : ℝ := densityLower/v4
def actualUpper (v4 : ℝ) : ℝ := densityUpper/v4

def actualLevel (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) : ℝ :=
  Box.level B (actualNativeMeasure s hbar GN e v4) (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr

def actualCut (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) : Set E :=
  B.cutoff (actualLevel s hbar GN e v4 hv4 he B r hr)

/-- Direct actual-source applicability: no CDF-mass or inverse is supplied. -/
theorem actual_cut_volume (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    (actualNativeMeasure s hbar GN e v4).real (actualCut s hbar GN e v4 hv4 he B r hr)=r :=
  Box.cut_mass B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr

theorem actual_cut_min_kernel (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r t : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4)))
    (ht : t∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    (actualNativeMeasure s hbar GN e v4).real
      (actualCut s hbar GN e v4 hv4 he B r hr∩actualCut s hbar GN e v4 hv4 he B t ht)=min r t :=
  Box.cut_inter_mass B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r t hr ht

/-- Literal P6709 CDF mass, not a distinct CDF with an asserted distribution. -/
theorem actual_cdf_cut_volume (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    (actualNativeMeasure s hbar GN e v4).real
      {x | x∈B.carrier ∧ actualCDF s hbar GN e v4 B.lo B.hi (x 1) ≤ r}=r :=
  Box.cdf_pushforward_mass B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr

theorem actual_cdf_shell_bound (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r δ : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) (hδ : 0 ≤ δ) :
    (actualNativeMeasure s hbar GN e v4).real
      {x | x∈B.carrier ∧ r-δ < actualCDF s hbar GN e v4 B.lo B.hi (x 1) ∧
        actualCDF s hbar GN e v4 B.lo B.hi (x 1) ≤ r} ≤ δ :=
  Box.shell_mass B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r δ hr hδ

theorem actual_cdf_shell_exact (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r δ : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4)))
    (hδ : 0 ≤ δ) (hsmall : δ ≤ r) :
    (actualNativeMeasure s hbar GN e v4).real
      {x | x∈B.carrier ∧ r-δ < actualCDF s hbar GN e v4 B.lo B.hi (x 1) ∧
        actualCDF s hbar GN e v4 B.lo B.hi (x 1) ≤ r}=δ :=
  Box.shell_mass_exact B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r δ hr hδ hsmall

theorem actual_coordinate_slice_null (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (a : ℝ) :
    actualNativeMeasure s hbar GN e v4 {x | x∈B.carrier ∧ x 1=a}=0 :=
  Box.coordinate_slice_null B _ (actualUpper v4)
    (actual_measure_domination s hbar GN e v4 hv4 he).2 a

def actualRaw (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    Lp ℂ 2 (actualNativeMeasure s hbar GN e v4) :=
  Box.raw B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr

theorem actual_raw_ae (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    (actualRaw s hbar GN e v4 hv4 he B r hr : E → ℂ)=ᵐ[actualNativeMeasure s hbar GN e v4]
      (actualCut s hbar GN e v4 hv4 he B r hr).indicator (fun _ => (1 : ℂ)) := by
  exact indicatorConstLp_coeFn (μ := actualNativeMeasure s hbar GN e v4) (p := 2)
    (hs := Box.cut_measurable B _ (actualLower v4) (actualUpper v4)
      (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
      (actual_measure_domination s hbar GN e v4 hv4 he).1
      (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr)
    (hμs := Box.measure_finite B _ (actualUpper v4)
      (div_nonneg global_density_margins.2.1.le hv4.le)
      (actual_measure_domination s hbar GN e v4 hv4 he).2 inter_subset_left)
    (c := (1 : ℂ))

def actualMode (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    Lp ℂ 2 (actualNativeMeasure s hbar GN e v4) :=
  (1/Real.sqrt r : ℂ) • actualRaw s hbar GN e v4 hv4 he B r hr

theorem actual_raw_inner (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r t : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4)))
    (ht : t∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    inner ℂ (actualRaw s hbar GN e v4 hv4 he B r hr)
      (actualRaw s hbar GN e v4 hv4 he B t ht)=((min r t : ℝ) : ℂ) :=
  Box.raw_inner B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r t hr ht

theorem actual_mode_norm (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) (hrp : 0 < r) :
    ‖actualMode s hbar GN e v4 hv4 he B r hr‖=1 :=
  Box.mode_norm B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr hrp

theorem actual_mode_overlap (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box) (r t : ℝ)
    (hr : r∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4)))
    (ht : t∈Icc 0 (B.mass (actualNativeMeasure s hbar GN e v4))) :
    inner ℂ (actualMode s hbar GN e v4 hv4 he B r hr)
      (actualMode s hbar GN e v4 hv4 he B t ht)=
        ((min r t/(Real.sqrt r*Real.sqrt t) : ℝ) : ℂ) :=
  Box.mode_inner B _ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r t hr ht

def reservoirLength (v4 : ℝ) : ℝ := 2*v4/densityLower+1

theorem reservoirLength_gt_one (v4 : ℝ) (hv4 : 0 < v4) : 1 < reservoirLength v4 := by
  unfold reservoirLength
  have h := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hv4) global_density_margins.1
  linarith

/-- Explicit actual P6609 boxes: time and two transverse widths one, first
spatial width L, and spatial separation four. They are fixed throughout e.
The accepted cone bound gives their original incomparability separately. -/
def reservoirBox (side : Bool) (v4 : ℝ) (hv4 : 0 < v4) : Box where
  lo i := if i=1 then (if side then reservoirLength v4+4 else 0) else 0
  hi i := if i=1 then (if side then 2*reservoirLength v4+4 else reservoirLength v4) else 1
  width := by
    intro i
    have hL := reservoirLength_gt_one v4 hv4
    fin_cases i <;> cases side <;> simp <;> linarith

theorem reservoir_volume (side : Bool) (v4 : ℝ) (hv4 : 0 < v4) :
    volume.real (reservoirBox side v4 hv4).carrier=reservoirLength v4 := by
  rw [Box.carrier_volume]
  cases side <;> simp [reservoirBox,Box.sectionVolume] <;> ring

/-- The p/2q inverse range is EARNED once, uniformly in the actual source e.
Both fixed v4 units appear in the density domination and the box-size law. -/
theorem actual_reservoir_mass_gt_two (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN) (side : Bool) :
    2 < (reservoirBox side v4 hv4).mass (actualNativeMeasure s hbar GN e v4) := by
  have hb := (Box.measure_bounds (reservoirBox side v4 hv4)
    (actualNativeMeasure s hbar GN e v4) (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 (Subset.rfl)).1
  rw [reservoir_volume] at hb
  have heq : actualLower v4*reservoirLength v4=2+densityLower/v4 := by
    unfold actualLower reservoirLength
    field_simp [hv4.ne',global_density_margins.1.ne']
    <;> ring
  rw [heq] at hb
  have hp := div_pos global_density_margins.1 hv4
  change 2 < (actualNativeMeasure s hbar GN e v4).real (reservoirBox side v4 hv4).carrier
  linarith

/-- Applies directly to ANY already selected original P6609 box whose size
was chosen from the same earned density margin, without replacing that box. -/
theorem actual_box_mass_gt_two_of_size (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN) (B : Box)
    (hsize : 2 < (densityLower/v4)*(B.hi 1-B.lo 1)*B.sectionVolume) :
    2 < B.mass (actualNativeMeasure s hbar GN e v4) := by
  have hb := (Box.measure_bounds B (actualNativeMeasure s hbar GN e v4)
    (actualLower v4) (actualUpper v4) (div_pos global_density_margins.1 hv4)
    (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 (Subset.rfl)).1
  rw [B.carrier_volume] at hb
  exact hsize.trans_le (by simpa [actualLower,mul_assoc] using hb)

theorem actual_protocol_mass_in_range (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) :
    massParameter side y∈Icc 0
      ((reservoirBox side v4 hv4).mass (actualNativeMeasure s hbar GN e v4)) := by
  have hlow := massParameter_margin side y hy
  have hk := abs_le.mp hy
  have htop := actual_reservoir_mass_gt_two s hbar GN e v4 hv4 he side
  constructor
  · linarith
  · cases side <;> simp only [massParameter,Bool.false_eq_true,if_false,if_true] <;> linarith

/-- BOTH original chart parameters are retained. The controlled y collar
is used only by its quantitative common ramp constant, not by cut existence. -/
theorem actual_chart_masses_in_range (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (p q : ℝ) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) :
    p∈Icc 0 ((reservoirBox false v4 hv4).mass (actualNativeMeasure s hbar GN e v4)) ∧
      2*q∈Icc 0 ((reservoirBox true v4 hv4).mass (actualNativeMeasure s hbar GN e v4)) := by
  have h0 := actual_reservoir_mass_gt_two s hbar GN e v4 hv4 he false
  have h1 := actual_reservoir_mass_gt_two s hbar GN e v4 hv4 he true
  constructor <;> constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]

theorem reservoirs_disjoint (v4 : ℝ) (hv4 : 0 < v4) :
    Disjoint (reservoirBox false v4 hv4).carrier (reservoirBox true v4 hv4).carrier := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx1 := hx.2 1
  have hy1 := hy.1 1
  simp only [reservoirBox] at hx1 hy1
  norm_num at hx1 hy1
  linarith

theorem actual_raw_cross (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (r t : ℝ)
    (hr : r∈Icc 0 ((reservoirBox false v4 hv4).mass (actualNativeMeasure s hbar GN e v4)))
    (ht : t∈Icc 0 ((reservoirBox true v4 hv4).mass (actualNativeMeasure s hbar GN e v4))) :
    inner ℂ (actualRaw s hbar GN e v4 hv4 he (reservoirBox false v4 hv4) r hr)
      (actualRaw s hbar GN e v4 hv4 he (reservoirBox true v4 hv4) t ht)=0 := by
  rw [L2.inner_def]
  have hd : Disjoint (actualCut s hbar GN e v4 hv4 he (reservoirBox false v4 hv4) r hr)
      (actualCut s hbar GN e v4 hv4 he (reservoirBox true v4 hv4) t ht) :=
    (reservoirs_disjoint v4 hv4).mono inter_subset_left inter_subset_left
  apply integral_eq_zero_of_ae
  filter_upwards [actual_raw_ae s hbar GN e v4 hv4 he (reservoirBox false v4 hv4) r hr,
    actual_raw_ae s hbar GN e v4 hv4 he (reservoirBox true v4 hv4) t ht] with x hx hy
  rw [hx,hy,C2NativeLocalizedQuantum.indicator_inner,Set.disjoint_iff_inter_eq_empty.mp hd]
  simp

def actualMarker (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (r t : ℝ)
    (hr : r∈Icc 0 ((reservoirBox false v4 hv4).mass (actualNativeMeasure s hbar GN e v4)))
    (ht : t∈Icc 0 ((reservoirBox true v4 hv4).mass (actualNativeMeasure s hbar GN e v4))) :
    Lp ℂ 2 (actualNativeMeasure s hbar GN e v4) :=
  (1/Real.sqrt (r+t) : ℂ) •
    (actualRaw s hbar GN e v4 hv4 he (reservoirBox false v4 hv4) r hr+
      actualRaw s hbar GN e v4 hv4 he (reservoirBox true v4 hv4) t ht)

theorem actual_marker_overlap (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (r t r' t' : ℝ)
    (hr : r∈Icc 0 ((reservoirBox false v4 hv4).mass (actualNativeMeasure s hbar GN e v4)))
    (ht : t∈Icc 0 ((reservoirBox true v4 hv4).mass (actualNativeMeasure s hbar GN e v4)))
    (hr' : r'∈Icc 0 ((reservoirBox false v4 hv4).mass (actualNativeMeasure s hbar GN e v4)))
    (ht' : t'∈Icc 0 ((reservoirBox true v4 hv4).mass (actualNativeMeasure s hbar GN e v4))) :
    inner ℂ (actualMarker s hbar GN e v4 hv4 he r t hr ht)
      (actualMarker s hbar GN e v4 hv4 he r' t' hr' ht')=
      (((min r r'+min t t')/(Real.sqrt (r+t)*Real.sqrt (r'+t')) : ℝ) : ℂ) := by
  rw [actualMarker,actualMarker,inner_smul_left,inner_smul_right,
    inner_add_left,inner_add_right,inner_add_right,
    actual_raw_inner,actual_raw_inner,actual_raw_cross]
  have hc := actual_raw_cross s hbar GN e v4 hv4 he r' t hr' ht
  have hrev := inner_conj_symm (𝕜 := ℂ)
    (actualRaw s hbar GN e v4 hv4 he (reservoirBox true v4 hv4) t ht)
    (actualRaw s hbar GN e v4 hv4 he (reservoirBox false v4 hv4) r' hr')
  rw [hc] at hrev
  rw [← hrev]
  simp only [map_zero,map_div₀,map_one,Complex.conj_ofReal,add_zero,zero_add]
  push_cast
  ring

theorem actual_marker_norm (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (r t : ℝ) (hrp : 0 < r+t)
    (hr : r∈Icc 0 ((reservoirBox false v4 hv4).mass (actualNativeMeasure s hbar GN e v4)))
    (ht : t∈Icc 0 ((reservoirBox true v4 hv4).mass (actualNativeMeasure s hbar GN e v4))) :
    ‖actualMarker s hbar GN e v4 hv4 he r t hr ht‖=1 := by
  have h := actual_marker_overlap s hbar GN e v4 hv4 he r t r t hr ht hr ht
  rw [min_self,min_self,Real.mul_self_sqrt hrp.le,div_self hrp.ne'] at h
  rw [inner_self_eq_norm_sq_to_K] at h
  have hn : ‖actualMarker s hbar GN e v4 hv4 he r t hr ht‖^2=1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow,Complex.ofReal_one] using h
  nlinarith [norm_nonneg (actualMarker s hbar GN e v4 hv4 he r t hr ht)]

def actualProtocolFiber (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) :
    Lp ℂ 2 (actualNativeMeasure s hbar GN e v4) :=
  actualMode s hbar GN e v4 hv4 he (reservoirBox side v4 hv4) (massParameter side y)
    (actual_protocol_mass_in_range s hbar GN e v4 hv4 he side y hy)

theorem actual_protocol_fiber_norm (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) :
    ‖actualProtocolFiber s hbar GN e v4 hv4 he side y hy‖=1 := by
  apply actual_mode_norm
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/20) (massParameter_margin side y hy)

theorem actual_protocol_volume (y : ℝ) :
    massParameter false y+massParameter true y=9/20 := by
  simp [massParameter]
  ring

def actualProtocolMarker (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (y : ℝ) (hy : |y| ≤ 1/40) :
    Lp ℂ 2 (actualNativeMeasure s hbar GN e v4) :=
  actualMarker s hbar GN e v4 hv4 he (massParameter false y) (massParameter true y)
    (actual_protocol_mass_in_range s hbar GN e v4 hv4 he false y hy)
    (actual_protocol_mass_in_range s hbar GN e v4 hv4 he true y hy)

theorem actual_protocol_marker_norm (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (y : ℝ) (hy : |y| ≤ 1/40) :
    ‖actualProtocolMarker s hbar GN e v4 hv4 he y hy‖=1 := by
  apply actual_marker_norm
  rw [actual_protocol_volume]
  norm_num

theorem actual_ramp_measurable (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (B : Box) (side : Bool) (y δ : ℝ) :
    Measurable (actualRampKernel s hbar GN e v4 B.lo B.hi side y δ) := by
  let μ := actualNativeMeasure s hbar GN e v4
  have hF : ContinuousOn (fun x : E => B.cdf μ (x 1)) B.carrier :=
    (Box.cdf_continuousOn B μ (actualLower v4) (actualUpper v4)
      (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
      (actual_measure_domination s hbar GN e v4 hv4 he).1
      (actual_measure_domination s hbar GN e v4 hv4 he).2).comp
      (continuous_apply 1).continuousOn (fun x hx => ⟨hx.1 1,hx.2 1⟩)
  have hg : ContinuousOn (fun x : E => normalizedRamp δ (massParameter side y)
      (B.cdf μ (x 1))) B.carrier := by
    have hclamp : Continuous clamp01 := by
      unfold clamp01
      exact continuous_const.min (continuous_const.max continuous_id)
    unfold normalizedRamp ramp
    exact (hclamp.comp_continuousOn
      ((continuousOn_const.sub hF).div_const δ)).div_const _
  change Measurable (B.carrier.piecewise
    (fun x => normalizedRamp δ (massParameter side y) (B.cdf μ (x 1))) (fun _ => 0))
  exact hg.measurable_piecewise continuous_const.continuousOn B.carrier_measurable

theorem actual_sharp_measurable (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) :
    Measurable (actualSharpKernel s hbar GN e v4
      (reservoirBox side v4 hv4).lo (reservoirBox side v4 hv4).hi side y) := by
  let B := reservoirBox side v4 hv4
  let μ := actualNativeMeasure s hbar GN e v4
  let r := massParameter side y
  have hr := actual_protocol_mass_in_range s hbar GN e v4 hv4 he side y hy
  have hc := Box.cdf_cut_identity B μ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr
  have hm : MeasurableSet {x | x∈B.carrier ∧ B.cdf μ (x 1) ≤ r} := by
    rw [hc]
    exact Box.cut_measurable B μ _ _ _ _
      (actual_measure_domination s hbar GN e v4 hv4 he).1
      (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr
  have hfun : actualSharpKernel s hbar GN e v4 B.lo B.hi side y=
      {x | x∈B.carrier ∧ B.cdf μ (x 1) ≤ r}.indicator (fun _ => 1/Real.sqrt r) := by
    ext x
    change (if x∈B.carrier then normalizedSharp r (B.cdf μ (x 1)) else 0)=
      {x | x∈B.carrier ∧ B.cdf μ (x 1)≤r}.indicator (fun _ => 1/Real.sqrt r) x
    by_cases hx : x∈B.carrier <;> by_cases hF : B.cdf μ (x 1)≤r <;>
      simp [Set.indicator_apply,normalizedSharp,sharp,hx,hF]
  rw [hfun]
  exact measurable_const.indicator hm

/-- The scalar sharp kernel in the ramp estimate is literally the earned
normalized native L2 fiber, not a second reference function. -/
theorem actual_protocol_fiber_ae (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) :
    (actualProtocolFiber s hbar GN e v4 hv4 he side y hy : E → ℂ)=ᵐ[
      actualNativeMeasure s hbar GN e v4]
      (fun x => (actualSharpKernel s hbar GN e v4 (reservoirBox side v4 hv4).lo
        (reservoirBox side v4 hv4).hi side y x : ℂ)) := by
  let B := reservoirBox side v4 hv4
  let μ := actualNativeMeasure s hbar GN e v4
  let r := massParameter side y
  have hr := actual_protocol_mass_in_range s hbar GN e v4 hv4 he side y hy
  have hc := Box.cdf_cut_identity B μ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r hr
  filter_upwards [Lp.coeFn_smul (1/Real.sqrt r : ℂ)
    (actualRaw s hbar GN e v4 hv4 he B r hr),actual_raw_ae s hbar GN e v4 hv4 he B r hr]
    with x hx hyraw
  change (((1/Real.sqrt r : ℂ) • actualRaw s hbar GN e v4 hv4 he B r hr) x)=_
  rw [hx]
  change (1/Real.sqrt r : ℂ)*(actualRaw s hbar GN e v4 hv4 he B r hr x)=_
  rw [hyraw]
  change (1/Real.sqrt r : ℂ)*
      (actualCut s hbar GN e v4 hv4 he B r hr).indicator (fun _ => (1 : ℂ)) x=
    ((if x∈B.carrier then normalizedSharp r (B.cdf μ (x 1)) else 0 : ℝ) : ℂ)
  have hmem : x∈actualCut s hbar GN e v4 hv4 he B r hr↔
      x∈B.carrier ∧ B.cdf μ (x 1) ≤ r := by
    exact eq_iff_iff.mp (congrArg (fun S : Set E => x∈S) hc.symm)
  by_cases hR : x∈B.carrier <;> by_cases hF : B.cdf μ (x 1) ≤ r <;>
    simp [Set.indicator_apply,hmem,normalizedSharp,sharp,hR,hF]

/-- Literal P6709 ramp return on the ACTUAL new cut. This nonnegative squared
integral is the L2 energy budget; no growing-dimensional entropy continuity
or arbitrary fiber/isometry is used. The closed-cut endpoint is included. -/
theorem actual_ramp_square_budget (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) (δ : ℝ) (hδ : 0 < δ) :
    (∫⁻ x,ENNReal.ofReal ((actualSharpKernel s hbar GN e v4
      (reservoirBox side v4 hv4).lo (reservoirBox side v4 hv4).hi side y x-
      actualRampKernel s hbar GN e v4 (reservoirBox side v4 hv4).lo
        (reservoirBox side v4 hv4).hi side y δ x)^2)
      ∂actualNativeMeasure s hbar GN e v4) ≤ ENNReal.ofReal (δ/massParameter side y) := by
  let B := reservoirBox side v4 hv4
  let μ := actualNativeMeasure s hbar GN e v4
  let r := massParameter side y
  let S : Set E := {x | x∈B.carrier ∧ r-δ < actualCDF s hbar GN e v4 B.lo B.hi (x 1) ∧
    actualCDF s hbar GN e v4 B.lo B.hi (x 1) ≤ r}
  have hr := actual_protocol_mass_in_range s hbar GN e v4 hv4 he side y hy
  have hrp : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/20)
    (massParameter_margin side y hy)
  have hSm : MeasurableSet S := Box.shell_measurable B μ (actualLower v4) (actualUpper v4)
    (div_pos global_density_margins.1 hv4) (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).1
    (actual_measure_domination s hbar GN e v4 hv4 he).2 r δ hr hδ.le
  have hSf : μ S≠∞ := Box.measure_finite B μ (actualUpper v4)
    (div_nonneg global_density_margins.2.1.le hv4.le)
    (actual_measure_domination s hbar GN e v4 hv4 he).2 (by intro x hx; exact hx.1)
  have hSv : μ.real S ≤ δ := actual_cdf_shell_bound s hbar GN e v4 hv4 he B r δ hr hδ.le
  have hSe : μ S ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hSf]
    exact ENNReal.ofReal_le_ofReal hSv
  calc
    _  ≤ ∫⁻ x,S.indicator (fun _ => ENNReal.ofReal (1/r)) x ∂μ := by
      apply lintegral_mono
      intro x
      have h := ENNReal.ofReal_le_ofReal
        (actual_kernel_shell_error s hbar GN e v4 B.lo B.hi side y hy δ hδ x)
      change ENNReal.ofReal ((actualSharpKernel s hbar GN e v4 B.lo B.hi side y x-
        actualRampKernel s hbar GN e v4 B.lo B.hi side y δ x)^2)≤
        ENNReal.ofReal (if x∈S then 1/r else 0) at h
      by_cases hx : x∈S
      · simpa only [if_pos hx,Set.indicator_of_mem hx] using h
      · simpa only [if_neg hx,Set.indicator_of_notMem hx,ENNReal.ofReal_zero] using h
    _ =ENNReal.ofReal (1/r)*μ S := by rw [lintegral_indicator hSm,lintegral_const]; simp
    _  ≤ ENNReal.ofReal (1/r)*ENNReal.ofReal δ := mul_le_mul_left' hSe _
    _ =ENNReal.ofReal (δ/r) := by
      rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hrp.le)]
      congr 1
      ring

theorem actual_ramp_uniform_budget (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ)
    (hv4 : 0 < v4) (he : |e| ≤ P6639.sourceInterval s hbar GN)
    (side : Bool) (y : ℝ) (hy : |y| ≤ 1/40) (δ : ℝ) (hδ : 0 < δ) :
    (∫⁻ x,ENNReal.ofReal ((actualSharpKernel s hbar GN e v4
      (reservoirBox side v4 hv4).lo (reservoirBox side v4 hv4).hi side y x-
      actualRampKernel s hbar GN e v4 (reservoirBox side v4 hv4).lo
        (reservoirBox side v4 hv4).hi side y δ x)^2)
      ∂actualNativeMeasure s hbar GN e v4) ≤ ENNReal.ofReal ((20/3)*δ) := by
  apply (actual_ramp_square_budget s hbar GN e v4 hv4 he side y hy δ hδ).trans
  apply ENNReal.ofReal_le_ofReal
  have hr := massParameter_margin side y hy
  have hrp : 0 < massParameter side y := lt_of_lt_of_le (by norm_num) hr
  apply (div_le_iff₀ hrp).mpr
  nlinarith

end ActualReturn
end SixBirdsQGGR.Continuum.P6710

end
