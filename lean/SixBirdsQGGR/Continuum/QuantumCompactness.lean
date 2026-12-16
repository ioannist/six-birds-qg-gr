import Mathlib
import SixBirdsQGGR.Continuum.CommonHilbert

/-!
Actual quantum target compactness and explicitly scoped escape control.
Original milestone V2.C2.JOINT. Constructed target compactness for each original
lawful fixed volume; the dyadic escape varies volume and is a separate control.
No field/native protocol, causal/metric/global or full C2 completion is assumed.
Root repairs and kernel evidence are recorded in P4044 and later packets.
-/
set_option autoImplicit false

/- From the immutable P4028 construction source. P4022's actual L2 target is the imported, uncompiled
candidate. Canonical determinant-density measures remain unchanged. Boundary
cells are analytic target limits, not newly positive native source atoms. -/
open Set MeasureTheory
open scoped BigOperators ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section
namespace SixBirdsQGGR.Continuum.C2QuantumCompactness
open C2EFVolumeCells C2MassRefinement C2CommonHilbert

/-- Cache the existing concrete norm instance; no new norm is selected. -/
local instance commonHNormed : NormedAddCommGroup H :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (Bulk × Aux)))
local instance commonHOperatorsNormed : NormedAddCommGroup (H →L[ℂ] H) := inferInstance
local instance commonHT2 : T2Space H := by
  letI : MetricSpace H := commonHNormed.toMetricSpace
  letI : T0Space H := MetricSpace.instT0Space
  letI : RegularSpace H := UniformSpace.to_regularSpace
  letI : T3Space H := instT3Space
  exact @T25Space.t2Space H _ (@T3Space.t25Space H _ inferInstance)
local instance commonHOperatorsT2 : T2Space (H →L[ℂ] H) := by
  letI : MetricSpace (H →L[ℂ] H) := commonHOperatorsNormed.toMetricSpace
  letI : T0Space (H →L[ℂ] H) := MetricSpace.instT0Space
  letI : RegularSpace (H →L[ℂ] H) := UniformSpace.to_regularSpace
  infer_instance

abbrev Parameter := D3CountingMatter.Parameter
def closedChart : Set Parameter := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

theorem closed_atomMass {z : Parameter} (hz : z∈closedChart) (i : Fin 2) :
    0 ≤ D3CountingMatter.atomMass z i ∧ D3CountingMatter.atomMass z i ≤ 2 := by
  fin_cases i
  · change 0 ≤ z.1 ∧ z.1 ≤ 2
    exact ⟨hz.1.1,by linarith [hz.1.2]⟩
  · change 0 ≤ 2*z.2 ∧ 2*z.2 ≤ 2
    constructor <;> linarith [hz.2.1,hz.2.2]

theorem lower_cube_closed {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 2) : (lower w)^3=8-3*w/2 := by
  simpa [lower,one_div] using Real.rpow_inv_natCast_pow
    (show 0 ≤ 8-3*w/2 by linarith [hw.2]) (show (3:ℕ)≠0 by decide)
theorem upper_cube_closed {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 2) : (upper w)^3=8+3*w/2 := by
  simpa [upper,one_div] using Real.rpow_inv_natCast_pow
    (show 0 ≤ 8+3*w/2 by linarith [hw.1]) (show (3:ℕ)≠0 by decide)

theorem lower_antitone {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 2) (hv : 0 ≤ v ∧ v ≤ 2) (huv : u ≤ v) :
    lower v ≤ lower u := by
  apply Real.rpow_le_rpow (by linarith [hv.2]) (by linarith) (by norm_num)
theorem upper_monotone {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 2) (hv : 0 ≤ v ∧ v ≤ 2) (huv : u ≤ v) :
    upper u ≤ upper v := by
  apply Real.rpow_le_rpow (by linarith [hu.1]) (by linarith) (by norm_num)
theorem lower_le_upper {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 2) : lower w ≤ upper w := by
  apply Real.rpow_le_rpow (by linarith [hw.2]) (by linarith [hw.1]) (by norm_num)

theorem productCell_nested {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 2) (hv : 0 ≤ v ∧ v ≤ 2)
    (huv : u ≤ v) (a : ℝ) : productCell u a⊆productCell v a := by
  rintro y ⟨hyv,hyr,hyθ,hyφ⟩
  exact ⟨hyv,⟨lt_of_le_of_lt (lower_antitone hu hv huv) hyr.1,
    lt_of_lt_of_le hyr.2 (upper_monotone hu hv huv)⟩,hyθ,hyφ⟩

theorem productCell_inter {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 2) (hv : 0 ≤ v ∧ v ≤ 2) (a : ℝ) :
    productCell u a∩productCell v a=productCell (min u v) a := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv]
    exact Set.inter_eq_left.mpr (productCell_nested hu hv huv a)
  · rw [min_eq_right hvu]
    exact Set.inter_eq_right.mpr (productCell_nested hv hu hvu a)

theorem productCell_zero (a : ℝ) : productCell 0 a=∅ := by
  ext y
  simp [productCell,lower,upper]
theorem productCell_measurable (w a : ℝ) : MeasurableSet (productCell w a) := by
  unfold productCell
  measurability
theorem productCell_integrable (w a : ℝ) : Integrable ((productCell w a).indicator d) ambientFour := by
  apply (integrable_indicator_iff (productCell_measurable w a)).mpr
  change Integrable d (ambientFour.restrict (productCell w a))
  have h := cell_density_integrable w a
  rw [raw_is_open_cell_restriction] at h
  exact h

/-- Boundary extension of the actual radial integral, including w=0 and w=2.
This does not declare a mass value: it evaluates the same determinant density. -/
theorem cell_radial_integral_closed {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 2) :
    (∫ r,r^2 ∂μr w)=((upper w)^3-(lower w)^3)/3 := by
  change (∫ r in Ioc (lower w) (upper w),r^2)=_
  rw [←intervalIntegral.integral_of_le (lower_le_upper hw)]
  simp only [integral_pow]
  norm_num

theorem cell_density_integral_closed {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 2) (a : ℝ) :
    (∫ y,C2BorelVolume.densityReal y ∂cellRaw w a)=w := by
  have h := cell_product_integral w a (fun _ => 1) (fun r => r^2)
    (fun θ => |Real.sin θ|) (fun _ => 1)
  simp only [one_mul,mul_one] at h
  rw [C2BorelVolume.v_integral,cell_radial_integral_closed hw,C2BorelVolume.angular_abs_integral] at h
  have hφ : (∫ _φ : ℝ,(1:ℝ) ∂μφ a)=1 := by
    change (∫ _φ in Ioc a (a+1),(1:ℝ))=1
    rw [←intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
    simp
  rw [hφ] at h
  calc
    _ = ((upper w)^3-(lower w)^3)/3 := by simpa [C2BorelVolume.densityReal] using h
    _ = w := by rw [upper_cube_closed hw,lower_cube_closed hw]; ring

theorem cellBorel_total_closed (m : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 2) (a : ℝ) :
    cellBorel m w a univ=ENNReal.ofReal w := by
  rw [cellBorel,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    C2BorelVolume.density_formula,
    ←ofReal_integral_eq_lintegral_ofReal (cell_density_integrable w a)
      (ae_of_all _ C2BorelVolume.densityReal_nonnegative),cell_density_integral_closed hw]

theorem productCell_mass_closed {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 2) (a : ℝ) :
    mass (productCell w a)=w := by
  rw [mass,integral_indicator (productCell_measurable w a),←raw_is_open_cell_restriction]
  exact cell_density_integral_closed hw a

theorem cells_cross_disjoint (w v : ℝ) : Disjoint (productCell w (-1)) (productCell v 0) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  have h0 : y.2.2.2 < 0 := by simpa using hy.2.2.2.2
  have h1 : 0 < y.2.2.2 := hz.2.2.2.1
  linarith

theorem mass_union (s t : Set Four) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (his : Integrable (s.indicator d) ambientFour) (hit : Integrable (t.indicator d) ambientFour)
    (hd : Disjoint s t) : mass (s∪t)=mass s+mass t := by
  rw [mass,Set.indicator_union_of_disjoint hd,integral_add his hit]
  rfl

theorem support_eq_cells (z : Parameter) :
    support z=productCell z.1 (-1)∪productCell (2*z.2) 0 := by
  simp [support,sectorCell,D3CountingMatter.atomMass,labelOffset]

theorem support_mass_closed {z : Parameter} (hz : z∈closedChart) :
    mass (support z)=D3CountingMatter.volume z := by
  rw [support_eq_cells,mass_union _ _ (productCell_measurable _ _) (productCell_measurable _ _)
    (productCell_integrable _ _) (productCell_integrable _ _) (cells_cross_disjoint _ _)]
  rw [productCell_mass_closed (show 0 ≤ z.1 ∧ z.1 ≤ 2 by exact ⟨hz.1.1,by linarith [hz.1.2]⟩),
    productCell_mass_closed (show 0 ≤ 2*z.2 ∧ 2*z.2 ≤ 2 by constructor <;> linarith [hz.2.1,hz.2.2]),
    D3CountingMatter.volume_eq]

theorem support_intersection {z z' : Parameter} (hz : z∈closedChart) (hz' : z'∈closedChart) :
    support z∩support z'=productCell (min z.1 z'.1) (-1)∪productCell (min (2*z.2) (2*z'.2)) 0 := by
  have hp : 0 ≤ z.1 ∧ z.1 ≤ 2 := ⟨hz.1.1,by linarith [hz.1.2]⟩
  have hp' : 0 ≤ z'.1 ∧ z'.1 ≤ 2 := ⟨hz'.1.1,by linarith [hz'.1.2]⟩
  have hq : 0 ≤ 2*z.2 ∧ 2*z.2 ≤ 2 := by constructor <;> linarith [hz.2.1,hz.2.2]
  have hq' : 0 ≤ 2*z'.2 ∧ 2*z'.2 ≤ 2 := by constructor <;> linarith [hz'.2.1,hz'.2.2]
  rw [support_eq_cells,support_eq_cells]
  rw [←productCell_inter hp hp' (-1),←productCell_inter hq hq' 0]
  ext y
  constructor
  · rintro ⟨hy|hy,hy'|hy'⟩
    · exact Or.inl ⟨hy,hy'⟩
    · exact False.elim (Set.disjoint_left.mp (cells_cross_disjoint _ _) hy hy')
    · exact False.elim (Set.disjoint_left.mp (cells_cross_disjoint _ _) hy' hy)
    · exact Or.inr ⟨hy,hy'⟩
  · rintro (⟨hy,hy'⟩|⟨hy,hy'⟩)
    · exact ⟨Or.inl hy,Or.inl hy'⟩
    · exact ⟨Or.inr hy,Or.inr hy'⟩

theorem support_intersection_mass {z z' : Parameter} (hz : z∈closedChart) (hz' : z'∈closedChart) :
    mass (support z∩support z')=min z.1 z'.1+2*min z.2 z'.2 := by
  rw [support_intersection hz hz',mass_union _ _
    (productCell_measurable _ _) (productCell_measurable _ _)
    (productCell_integrable _ _) (productCell_integrable _ _) (cells_cross_disjoint _ _)]
  have hp : 0≤ min z.1 z'.1 ∧ min z.1 z'.1 ≤ 2 :=
    ⟨le_min hz.1.1 hz'.1.1,(min_le_left _ _).trans (by linarith [hz.1.2])⟩
  have hq : 0≤ min (2*z.2) (2*z'.2) ∧ min (2*z.2) (2*z'.2)≤2 := by
    constructor
    · exact le_min (by linarith [hz.2.1]) (by linarith [hz'.2.1])
    · exact (min_le_left _ _).trans (by linarith [hz.2.2])
  rw [productCell_mass_closed hp,productCell_mass_closed hq]
  rcases le_total z.2 z'.2 with h | h
  · simp [min_eq_left h,min_eq_left (show 2*z.2 ≤ 2*z'.2 by linarith)]
  · simp [min_eq_right h,min_eq_right (show 2*z'.2 ≤ 2*z.2 by linarith)]



/- From the immutable P4028 construction source. Compactness is proved for the actual positive-amplitude
target Xi on each original lawful fixed-volume family, with its zero-mass
boundary targets. This is not all-phase/all-protocol or global C2 compactness. -/
open Set MeasureTheory Filter
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
open C2MassRefinement C2CommonHilbert

theorem rawTarget_inner (z z' : Parameter) :
    inner ℂ (rawTarget z) (rawTarget z')=(mass (support z∩support z'):ℂ) :=
  amplitude_inner _ _ (supportMeasurable z) (supportMeasurable z')
    (supportIntegrable z) (supportIntegrable z')

theorem Xi_inner_closed {z z' : Parameter} (hz : z∈closedChart) (hz' : z'∈closedChart)
    (hV : 0 < D3CountingMatter.volume z) (hV' : 0 < D3CountingMatter.volume z') :
    inner ℂ (Xi z) (Xi z')=
      (((min z.1 z'.1+2*min z.2 z'.2)/
        (Real.sqrt (D3CountingMatter.volume z)*Real.sqrt (D3CountingMatter.volume z')) : ℝ) : ℂ) := by
  rw [Xi,Xi,bulk_inner,inner_smul_left,inner_smul_right,rawTarget_inner,
    support_intersection_mass hz hz']
  simp only [map_inv₀,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

theorem Xi_norm_sq_closed {z : Parameter} (hz : z∈closedChart)
    (hV : 0 < D3CountingMatter.volume z) : ‖Xi z‖^2=1 := by
  rw [@norm_sq_eq_re_inner ℂ,Xi_inner_closed hz hz hV hV]
  simp only [min_self,Complex.ofReal_re]
  rw [←D3CountingMatter.volume_eq,Real.mul_self_sqrt hV.le,div_self hV.ne']
  rfl

theorem Xi_normalized_closed {z : Parameter} (hz : z∈closedChart)
    (hV : 0 < D3CountingMatter.volume z) : ‖Xi z‖=1 := by
  have h := Xi_norm_sq_closed hz hV
  nlinarith [norm_nonneg (Xi z)]

theorem abs_sub_min_identity (a b : ℝ) : |a-b|=a+b-2*min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring

/-- Exact squared distance on the ENTIRE fixed-volume closed slice. Its
numerator is the actual symmetric-difference determinant-volume, not a proxy. -/
theorem Xi_distance_sq_fixed {V₀ : ℝ} (hV₀ : 0 < V₀) {z z' : Parameter}
    (hz : z∈closedChart) (hz' : z'∈closedChart)
    (hv : D3CountingMatter.volume z=V₀) (hv' : D3CountingMatter.volume z'=V₀) :
    ‖Xi z-Xi z'‖^2=(|z.1-z'.1|+2*|z.2-z'.2|)/V₀ := by
  have hV : 0 < D3CountingMatter.volume z := by rwa [hv]
  have hV' : 0 < D3CountingMatter.volume z' := by rwa [hv']
  have hi := Xi_inner_closed hz hz' hV hV'
  rw [hv,hv',Real.mul_self_sqrt hV₀.le] at hi
  rw [norm_sub_sq (𝕜:=ℂ),Xi_norm_sq_closed hz hV,Xi_norm_sq_closed hz' hV',hi]
  change 1-2*((min z.1 z'.1+2*min z.2 z'.2)/V₀)+1=
    (|z.1-z'.1|+2*|z.2-z'.2|)/V₀
  rw [abs_sub_min_identity,abs_sub_min_identity]
  have hs : z.1+2*z.2=V₀ := by simpa only [D3CountingMatter.volume_eq] using hv
  have hs' : z'.1+2*z'.2=V₀ := by simpa only [D3CountingMatter.volume_eq] using hv'
  field_simp [hV₀.ne']
  nlinarith

def fixedClosure (V₀ : ℝ) : Set Parameter := closedChart∩{z | D3CountingMatter.volume z=V₀}
def fixedLawful (V₀ : ℝ) : Set Parameter := {z | D3CountingMatter.chart z ∧ D3CountingMatter.volume z=V₀}

theorem lawful_subset_closed (V₀ : ℝ) : fixedLawful V₀⊆fixedClosure V₀ := by
  rintro z ⟨hz,hv⟩
  exact ⟨⟨⟨hz.1.le,hz.2.1.le⟩,⟨hz.2.2.1.le,hz.2.2.2.le⟩⟩,hv⟩

theorem original_fixed_volume_family (V₀ : ℝ) (z : Parameter) :
    z∈fixedLawful V₀ ↔ D3CountingMatter.chart z ∧ z.1+2*z.2=V₀ := by
  simp only [fixedLawful,Set.mem_setOf_eq,D3CountingMatter.volume_eq]

theorem Xi_distance_sq_holder {V₀ : ℝ} (hV₀ : 0 < V₀) {z z' : Parameter}
    (hz : z∈fixedClosure V₀) (hz' : z'∈fixedClosure V₀) :
    ‖Xi z-Xi z'‖^2 ≤ 3*dist z z'/V₀ := by
  rw [Xi_distance_sq_fixed hV₀ hz.1 hz'.1 hz.2 hz'.2]
  have hp : |z.1-z'.1|≤dist z z' := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,Prod.fst_sub] using norm_fst_le (z-z')
  have hq : |z.2-z'.2|≤dist z z' := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,Prod.snd_sub] using norm_snd_le (z-z')
  exact div_le_div_of_nonneg_right (by linarith) hV₀.le

theorem Xi_holder_half {V₀ : ℝ} (hV₀ : 0 < V₀) {z z' : Parameter}
    (hz : z∈fixedClosure V₀) (hz' : z'∈fixedClosure V₀) :
    ‖Xi z-Xi z'‖≤Real.sqrt (3*dist z z'/V₀) := by
  have h := Xi_distance_sq_holder hV₀ hz hz'
  have hs := Real.sq_sqrt (show 0 ≤ 3*dist z z'/V₀ by positivity)
  nlinarith [norm_nonneg (Xi z-Xi z'),Real.sqrt_nonneg (3*dist z z'/V₀)]

theorem Xi_continuousOn_fixed {V₀ : ℝ} (hV₀ : 0 < V₀) : ContinuousOn Xi (fixedClosure V₀) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  refine ⟨ε^2*V₀/3,by positivity,?_⟩
  intro z' hz' hdist
  have h := Xi_distance_sq_holder hV₀ hz' hz
  have hsmall : 3*dist z' z/V₀ < ε^2 := by
    apply (div_lt_iff₀ hV₀).mpr
    nlinarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (Xi z'-Xi z)]

theorem fixedClosure_compact (V₀ : ℝ) : IsCompact (fixedClosure V₀) := by
  have hb : IsCompact closedChart := isCompact_Icc.prod isCompact_Icc
  apply hb.inter_right
  apply isClosed_eq
  · have he : D3CountingMatter.volume = (fun z : Parameter => z.1+2*z.2) :=
      funext D3CountingMatter.volume_eq
    rw [he]
    exact continuous_fst.add (continuous_const.mul continuous_snd)
  · exact continuous_const

theorem Xi_fixedClosure_compact {V₀ : ℝ} (hV₀ : 0 < V₀) : IsCompact (Xi '' fixedClosure V₀) :=
  (fixedClosure_compact V₀).image_of_continuousOn (Xi_continuousOn_fixed hV₀)

/-- No lower-volume cutoff: for EACH V0 > 0, the entire original lawful
fixed-volume family has compact Hilbert-norm closure, including zero-mass
target components at its parameter boundary. -/
theorem Xi_lawful_relativelyCompact {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsCompact (closure (Xi '' fixedLawful V₀)) := by
  have hk := Xi_fixedClosure_compact hV₀
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ hk.isClosed
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,lawful_subset_closed V₀ hz,rfl⟩

/-- A constructed normalized target witnesses nontriviality of the same H. -/
local instance commonHNontrivial : Nontrivial H := by
  let ψ : H := Xi ((1/2:ℝ),(1/2:ℝ))
  have hn : ‖ψ‖=1 := Xi_normalized (fun _ => 0)
    (z:=((1/2:ℝ),(1/2:ℝ))) (by norm_num [D3CountingMatter.chart])
  refine ⟨⟨ψ,0,?_⟩⟩
  intro he
  rw [he,norm_zero] at hn
  norm_num at hn
local instance commonHOperatorsNontrivial : Nontrivial (H →L[ℂ] H) := by
  obtain ⟨ψ,hψ⟩ := exists_ne (0:H)
  refine ⟨⟨ContinuousLinearMap.id ℂ H,0,?_⟩⟩
  intro he
  apply hψ
  have hp := congrArg (fun T : H →L[ℂ] H => T ψ) he
  simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.zero_apply] using hp

def projector (ψ : H) : H →L[ℂ] H := InnerProductSpace.rankOne ℂ ψ ψ

theorem projector_difference_norm (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖projector u-projector v‖≤2*‖u-v‖ := by
  have he : projector u-projector v=
      InnerProductSpace.rankOne ℂ (u-v) u+InnerProductSpace.rankOne ℂ v (u-v) := by
    ext x
    simp only [projector,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      InnerProductSpace.rankOne_apply,inner_sub_left,smul_sub,sub_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖InnerProductSpace.rankOne ℂ (u-v) u‖+‖InnerProductSpace.rankOne ℂ v (u-v)‖ := norm_add_le _ _
    _ = 2*‖u-v‖ := by
      rw [InnerProductSpace.norm_rankOne,InnerProductSpace.norm_rankOne,hu,hv]
      ring

theorem projector_continuousOn_fixed {V₀ : ℝ} (hV₀ : 0 < V₀) :
    ContinuousOn (fun z => projector (Xi z)) (fixedClosure V₀) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousOn_iff.mp (Xi_continuousOn_fixed hV₀)
    z hz (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro z' hz' hdist
  have hn := projector_difference_norm (Xi z') (Xi z)
    (Xi_normalized_closed hz'.1 (by rwa [hz'.2])) (Xi_normalized_closed hz.1 (by rwa [hz.2]))
  have hsmall := hbound z' hz' hdist
  simp only [dist_eq_norm] at hsmall ⊢
  linarith

theorem projector_fixedClosure_compact {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsCompact ((fun z => projector (Xi z)) '' fixedClosure V₀) :=
  (fixedClosure_compact V₀).image_of_continuousOn (projector_continuousOn_fixed hV₀)

theorem projector_lawful_relativelyCompact {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsCompact (closure ((fun z => projector (Xi z)) '' fixedLawful V₀)) := by
  have hk := projector_fixedClosure_compact hV₀
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ hk.isClosed
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,lawful_subset_closed V₀ hz,rfl⟩



/- From the immutable P4028 construction source. This control varies the total volume and is an AMBIENT
OPEN-CHART control, outside every original fixed-V lawful trajectory. Its
projector/readout gap prevents a vector-phase artifact interpretation. -/
open Set MeasureTheory Filter
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
open C2MassRefinement C2CommonHilbert

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^(n+2)
def escapingParameter (n : ℕ) : Parameter := (dyadic n,dyadic n)
def escapingVector (n : ℕ) : H := Xi (escapingParameter n)
def escapingProjector (n : ℕ) : H →L[ℂ] H := projector (escapingVector n)

theorem dyadic_positive (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity
theorem dyadic_lt_one (n : ℕ) : dyadic n < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
theorem dyadic_succ (n : ℕ) : dyadic (n+1)=dyadic n/2 := by
  unfold dyadic
  rw [show n+1+2=(n+2)+1 by omega,pow_succ]
  ring
theorem dyadic_strictAnti : StrictAnti dyadic := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [dyadic_succ]
  linarith [dyadic_positive n]

theorem escaping_chart (n : ℕ) : D3CountingMatter.chart (escapingParameter n) :=
  ⟨dyadic_positive n,dyadic_lt_one n,dyadic_positive n,dyadic_lt_one n⟩
theorem escaping_closed (n : ℕ) : escapingParameter n∈closedChart :=
  ⟨⟨(dyadic_positive n).le,(dyadic_lt_one n).le⟩,
    ⟨(dyadic_positive n).le,(dyadic_lt_one n).le⟩⟩
theorem escaping_volume (n : ℕ) : D3CountingMatter.volume (escapingParameter n)=3*dyadic n := by
  simp only [D3CountingMatter.volume_eq,escapingParameter]
  ring
theorem escaping_volume_positive (n : ℕ) : 0 < D3CountingMatter.volume (escapingParameter n) := by
  rw [escaping_volume]
  exact mul_pos (by norm_num) (dyadic_positive n)
theorem escaping_normalized (n : ℕ) : ‖escapingVector n‖=1 :=
  Xi_normalized_closed (escaping_closed n) (escaping_volume_positive n)

theorem escaping_not_fixed_volume (V₀ : ℝ) :
    ¬∀ n,D3CountingMatter.volume (escapingParameter n)=V₀ := by
  intro hv
  have h0 := hv 0
  have h1 := hv 1
  rw [escaping_volume] at h0 h1
  have hh := dyadic_strictAnti (show 0 < 1 by omega)
  linarith

theorem escaping_ratio_bound {n m : ℕ} (hnm : n < m) :
    0 < D3CountingMatter.volume (escapingParameter m)/D3CountingMatter.volume (escapingParameter n) ∧
      D3CountingMatter.volume (escapingParameter m)/D3CountingMatter.volume (escapingParameter n)≤1/2 := by
  constructor
  · exact div_pos (escaping_volume_positive m) (escaping_volume_positive n)
  · apply (div_le_iff₀ (escaping_volume_positive n)).mpr
    have h := dyadic_strictAnti.antitone (Nat.succ_le_of_lt hnm)
    rw [dyadic_succ] at h
    simp only [escaping_volume]
    linarith

theorem escaping_ratio_succ (n : ℕ) :
    D3CountingMatter.volume (escapingParameter (n+1))/D3CountingMatter.volume (escapingParameter n)=1/2 := by
  rw [escaping_volume,escaping_volume,dyadic_succ]
  field_simp [ne_of_gt (dyadic_positive n)]
  <;> ring

/-- The actual L2 inner product from the nested canonical target cells. -/
theorem escaping_inner {n m : ℕ} (hnm : n < m) :
    inner ℂ (escapingVector n) (escapingVector m)=
      (Real.sqrt (D3CountingMatter.volume (escapingParameter m)/
        D3CountingMatter.volume (escapingParameter n)):ℂ) := by
  have hi := Xi_inner_closed (escaping_closed n) (escaping_closed m)
    (escaping_volume_positive n) (escaping_volume_positive m)
  have hle : dyadic m ≤ dyadic n := (dyadic_strictAnti hnm).le
  have hnum : min (escapingParameter n).1 (escapingParameter m).1 +
      2*min (escapingParameter n).2 (escapingParameter m).2 = dyadic m+2*dyadic m := by
    simp only [escapingParameter,min_eq_right hle]
  rw [hnum] at hi
  have he : (dyadic m+2*dyadic m)/
      (Real.sqrt (D3CountingMatter.volume (escapingParameter n))*
        Real.sqrt (D3CountingMatter.volume (escapingParameter m)))=
      Real.sqrt (D3CountingMatter.volume (escapingParameter m)/D3CountingMatter.volume (escapingParameter n)) := by
    rw [Real.sqrt_div (escaping_volume_positive m).le]
    have hs := Real.sq_sqrt (escaping_volume_positive m).le
    have hM := ne_of_gt (Real.sqrt_pos.mpr (escaping_volume_positive m))
    have hN := ne_of_gt (Real.sqrt_pos.mpr (escaping_volume_positive n))
    have hv := escaping_volume m
    field_simp [hM,hN]
    nlinarith
  simpa only [escapingVector,he] using hi

theorem escaping_overlap_sq {n m : ℕ} (hnm : n < m) :
    ‖inner ℂ (escapingVector n) (escapingVector m)‖^2=
      D3CountingMatter.volume (escapingParameter m)/D3CountingMatter.volume (escapingParameter n) := by
  rw [escaping_inner hnm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (escaping_ratio_bound hnm).1.le]

theorem escaping_overlap_bound {n m : ℕ} (hnm : n≠m) :
    ‖inner ℂ (escapingVector n) (escapingVector m)‖^2 ≤ 1/2 := by
  rcases lt_or_gt_of_ne hnm with h | h
  · rw [escaping_overlap_sq h]
    exact (escaping_ratio_bound h).2
  · rw [norm_inner_symm,escaping_overlap_sq h]
    exact (escaping_ratio_bound h).2

theorem escaping_distance_sq {n m : ℕ} (hnm : n < m) :
    ‖escapingVector n-escapingVector m‖^2=
      2-2*Real.sqrt (D3CountingMatter.volume (escapingParameter m)/
        D3CountingMatter.volume (escapingParameter n)) := by
  rw [norm_sub_sq (𝕜:=ℂ),escaping_normalized,escaping_normalized,escaping_inner hnm]
  simp
  ring

theorem escaping_distance_sq_succ (n : ℕ) :
    ‖escapingVector n-escapingVector (n+1)‖^2=2-Real.sqrt 2 := by
  rw [escaping_distance_sq (Nat.lt_succ_self n),escaping_ratio_succ]
  have hs := Real.sq_sqrt (show (0:ℝ)≤1/2 by norm_num)
  have hs2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have he : 2*Real.sqrt (1/2)=Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (1/2),Real.sqrt_nonneg 2]
  rw [he]

theorem escaping_vector_gap_positive : 0<(2-Real.sqrt 2:ℝ) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem escaping_distance_sq_separated {n m : ℕ} (hnm : n≠m) :
    2-Real.sqrt 2≤‖escapingVector n-escapingVector m‖^2 := by
  suffices hf : ∀ n m : ℕ,n < m → 2-Real.sqrt 2≤‖escapingVector n-escapingVector m‖^2 by
    rcases lt_or_gt_of_ne hnm with h | h
    · exact hf n m h
    · rw [norm_sub_rev]; exact hf m n h
  intro n m hnm
  rw [escaping_distance_sq hnm]
  have hs := Real.sq_sqrt (escaping_ratio_bound hnm).1.le
  have hs2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  nlinarith [(escaping_ratio_bound hnm).2,
    Real.sqrt_nonneg (D3CountingMatter.volume (escapingParameter m)/D3CountingMatter.volume (escapingParameter n)),
    Real.sqrt_nonneg 2]

theorem projector_expectation (u v : H) :
    inner ℂ v (projector u v)=((‖inner ℂ u v‖^2 : ℝ) : ℂ) := by
  have hs : inner ℂ v u=conj (inner ℂ u v) := (inner_conj_symm v u).symm
  rw [projector,InnerProductSpace.rankOne_apply,inner_smul_right,hs,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem projector_positive (u : H) : (projector u).IsPositive :=
  InnerProductSpace.isPositive_rankOne_self u
theorem projector_idempotent (u : H) (hu : ‖u‖=1) : IsIdempotentElem (projector u) :=
  InnerProductSpace.isIdempotentElem_rankOne_self hu
theorem projector_norm_one (u : H) (hu : ‖u‖=1) : ‖projector u‖=1 := by simp [projector,hu]

/-- A norm-one, positive, idempotent bounded observable distinguishes the
states. Therefore the escape is not removable by a vector phase choice. -/
theorem projector_test_gap (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖inner ℂ u v‖^2 ≤ 1/2) :
    (1/2:ℝ)≤‖inner ℂ u (projector u u)-inner ℂ v (projector u v)‖ := by
  rw [projector_expectation,projector_expectation]
  have hself : ‖inner ℂ u u‖^2=1 := by
    rw [inner_self_eq_norm_sq_to_K,hu]
    norm_num
  rw [hself]
  simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith : 0 ≤ 1-‖inner ℂ u v‖^2)]
  linarith

theorem projector_norm_separation (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖inner ℂ u v‖^2 ≤ 1/2) : (1/2:ℝ)≤‖projector u-projector v‖ := by
  let T := projector u-projector v
  have hself : inner ℂ u (projector u u)=1 := by
    rw [projector_expectation,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  have he : (inner ℂ u (T u)).re=1-‖inner ℂ u v‖^2 := by
    simp only [T,ContinuousLinearMap.sub_apply,inner_sub_right,hself,projector_expectation,
      Complex.sub_re,Complex.one_re,Complex.ofReal_re]
    rw [norm_inner_symm v u]
  have hbound : ‖inner ℂ u (T u)‖≤‖T‖ := by
    calc
      _ ≤ ‖u‖*‖T u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖*(‖T‖*‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _)
      _ = ‖T‖ := by rw [hu]; ring
  have hre := Complex.re_le_norm (inner ℂ u (T u))
  rw [he] at hre
  linarith

theorem escaping_bounded_observable_gap {n m : ℕ} (hnm : n≠m) :
    (1/2:ℝ)≤‖inner ℂ (escapingVector n) (escapingProjector n (escapingVector n))-
      inner ℂ (escapingVector m) (escapingProjector n (escapingVector m))‖ :=
  projector_test_gap _ _ (escaping_normalized n) (escaping_normalized m) (escaping_overlap_bound hnm)

theorem escaping_projector_separated {n m : ℕ} (hnm : n≠m) :
    (1/2:ℝ)≤‖escapingProjector n-escapingProjector m‖ :=
  projector_norm_separation _ _ (escaping_normalized n) (escaping_normalized m) (escaping_overlap_bound hnm)

theorem escaping_projector_no_cauchy_subsequence (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬CauchySeq (escapingProjector ∘ φ) := by
  intro hc
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (1/2) (by norm_num)
  have hnear := hN N le_rfl (N+1) (by omega)
  have hfar := escaping_projector_separated (hφ.injective.ne (show N≠N+1 by omega))
  simp only [Function.comp_apply,dist_eq_norm] at hnear
  linarith

theorem escaping_projector_not_compactly_contained {K : Set (H →L[ℂ] H)} (hK : IsCompact K) :
    ¬∀ n,escapingProjector n∈K := by
  intro hin
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hK.tendsto_subseq hin
  exact escaping_projector_no_cauchy_subsequence φ hφ hlim.cauchySeq

theorem ambient_open_chart_projectors_not_relativelyCompact :
    ¬IsCompact (closure ((fun z => projector (Xi z)) '' {z | D3CountingMatter.chart z})) := by
  intro hK
  apply escaping_projector_not_compactly_contained hK
  intro n
  apply subset_closure
  exact ⟨escapingParameter n,escaping_chart n,rfl⟩

theorem dyadic_tendsto_zero : Tendsto dyadic atTop (𝓝 0) := by
  exact (tendsto_add_atTop_iff_nat 2).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num))
theorem escaping_volume_tendsto_zero :
    Tendsto (fun n => D3CountingMatter.volume (escapingParameter n)) atTop (𝓝 0) := by
  simpa only [escaping_volume,mul_zero] using dyadic_tendsto_zero.const_mul 3

theorem bounded_raw_test_integrable (m : ℝ → ℝ) (n : ℕ) {B : ℝ}
    {f : C2EFVolumeCells.Coord → ℝ} (hf : Measurable f) (hb : ∀ x,|f x|≤B) :
    Integrable f (targetMeasure m (escapingParameter n)) := by
  exact (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))

theorem raw_target_test_bound (m : ℝ → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (f : C2EFVolumeCells.Coord → ℝ) (hf : ∀ x,|f x|≤B) :
    |∫ x,f x ∂targetMeasure m (escapingParameter n)|≤B*(3*dyadic n) := by
  have h := norm_integral_le_of_norm_le_const (μ:=targetMeasure m (escapingParameter n)) (f:=f) (C:=B)
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hf x))
  rw [measureReal_def,target_total_original m (escaping_chart n),
    ENNReal.toReal_ofReal (escaping_volume_positive n).le,escaping_volume] at h
  simpa only [Real.norm_eq_abs] using h

/-- Uniform against the entire bounded measurable test ball, hence also all
bounded continuous/BL geometric probes. The unnormalized raw measures tend
to zero while their normalized pure quantum projectors have no compact norm
closure. Volume varies in this control; it is NOT a fixed-V counterexample. -/
theorem raw_targets_uniform_zero (m : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ ε > 0,∃ n₀ : ℕ,∀ n ≥ n₀,∀ f : C2EFVolumeCells.Coord → ℝ,
      Measurable f → (∀ x,|f x|≤B) → |∫ x,f x ∂targetMeasure m (escapingParameter n)|<ε := by
  intro ε hε
  have hlim : Tendsto (fun n => B*(3*dyadic n)) atTop (𝓝 0) := by
    simpa using (dyadic_tendsto_zero.const_mul 3).const_mul B
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  exact ⟨n₀,fun n hnn f _hf hbound => (raw_target_test_bound m n hB f hbound).trans_lt (hn n hnn)⟩



/- From the immutable P4028 construction source. Continuity of the ACTUAL old D3 full material state and
P4022's actual CFC-square-root purification; neither endpoint is a record field.
The CStar matrix norm scope induces the same finite matrix topology. -/
open Set
open scoped BigOperators Topology InnerProductSpace ComplexConjugate Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open C2CommonHilbert

theorem schmidt_continuousOn_closed (u : D3CountingMatter.Q × D3CountingMatter.Q) :
    ContinuousOn (fun x => D3CountingMatter.schmidt x u) (Icc (0:ℝ) 1) := by
  have h0 : Continuous (fun x : ℝ => (Real.sqrt x:ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sqrt
  have h1 : Continuous (fun x : ℝ => (Real.sqrt (1-x):ℂ)) := by fun_prop
  rcases u with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · apply h0.continuousOn.congr
    intro x hx
    simp [D3CountingMatter.schmidt,D3CountingMatter.bond,D3CountingMatter.weight,D3CountingMatter.safe_eq hx]
  · simpa [D3CountingMatter.schmidt,D3CountingMatter.bond] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) (Icc (0:ℝ) 1))
  · simpa [D3CountingMatter.schmidt,D3CountingMatter.bond] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) (Icc (0:ℝ) 1))
  · apply h1.continuousOn.congr
    intro x hx
    simp [D3CountingMatter.schmidt,D3CountingMatter.bond,D3CountingMatter.weight,D3CountingMatter.safe_eq hx]

/-- The actual OAQEC source entry, retaining logical and ancillary Schmidt
factors and every complex matrix entry, including at closed-chart endpoints. -/
theorem fullState_entry (z : Parameter) (u v : OriginalMaterial) :
    (D3CountingMatter.fullState z.1 z.2).matrix u v=
      D3CountingMatter.schmidt z.1 (u.1.2.2,u.2.2.2)*
        (D3CountingMatter.schmidt z.2 (u.1.2.1,u.2.2.1)*
          star (D3CountingMatter.schmidt z.2 (v.1.2.1,v.2.2.1)))*
        star (D3CountingMatter.schmidt z.1 (v.1.2.2,v.2.2.2)) := by
  rcases u with ⟨⟨⟨⟩,i,e⟩,⟨⟨⟩,j,f⟩⟩
  rcases v with ⟨⟨⟨⟩,k,g⟩,⟨⟨⟩,l,h⟩⟩
  change (OAQEC.encoding (D3CountingMatter.edgeKet z.1)
      (A:=fun _ : Unit => D3CountingMatter.Q) (B:=fun _ : Unit => D3CountingMatter.Q)*
    (D3CountingMatter.logicalState z.2).matrix*
      Matrix.conjTranspose (OAQEC.encoding (D3CountingMatter.edgeKet z.1)
        (A:=fun _ : Unit => D3CountingMatter.Q) (B:=fun _ : Unit => D3CountingMatter.Q)))
      (⟨(),(i,e)⟩,⟨(),(j,f)⟩) (⟨(),(k,g)⟩,⟨(),(l,h)⟩)=_
  rw [OAQEC.encoded_entry]
  rfl

theorem fullState_matrix_continuousOn_closed :
    ContinuousOn (fun z : Parameter => (D3CountingMatter.fullState z.1 z.2).matrix) closedChart := by
  apply continuousOn_pi.mpr
  intro u
  apply continuousOn_pi.mpr
  intro v
  have hp (ij : D3CountingMatter.Q × D3CountingMatter.Q) :
      ContinuousOn (fun z : Parameter => D3CountingMatter.schmidt z.1 ij) closedChart :=
    (schmidt_continuousOn_closed ij).comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hq (ij : D3CountingMatter.Q × D3CountingMatter.Q) :
      ContinuousOn (fun z : Parameter => D3CountingMatter.schmidt z.2 ij) closedChart :=
    (schmidt_continuousOn_closed ij).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have he := ((hp (u.1.2.2,u.2.2.2)).mul
    ((hq (u.1.2.1,u.2.2.1)).mul (hq (v.1.2.1,v.2.2.1)).star)).mul
      (hp (v.1.2.2,v.2.2.2)).star
  exact he.congr (fun z _ => fullState_entry z u v)

/-- Continuity of the actual positive matrix square root follows from the
isometric CFC theorem on the positive cone; positivity is paid by fullState. -/
theorem material_root_continuousOn_closed :
    ContinuousOn (fun z : Parameter => materialSquareRoot (D3CountingMatter.fullState z.1 z.2)) closedChart := by
  letI : CStarAlgebra (Matrix OriginalMaterial OriginalMaterial ℂ) := {}
  exact CFC.continuousOn_sqrt.comp fullState_matrix_continuousOn_closed
    (fun z _ => Matrix.PosSemidef.nonneg (D3CountingMatter.fullState z.1 z.2).positive)

theorem originalLimit_continuousOn_fixed {V₀ : ℝ} (hV₀ : 0 < V₀) :
    ContinuousOn originalLimit (fixedClosure V₀) := by
  have hs : ContinuousOn
      (fun z : Parameter => materialSquareRoot (D3CountingMatter.fullState z.1 z.2))
      (fixedClosure V₀) :=
    material_root_continuousOn_closed.mono (fun _ hz => hz.1)
  have hXi := Xi_continuousOn_fixed hV₀
  have hp : ContinuousOn
      (fun z : Parameter => fun ab : OriginalMaterial × OriginalMaterial =>
        materialSquareRoot (D3CountingMatter.fullState z.1 z.2) ab.1 ab.2 • Xi z)
      (fixedClosure V₀) := by
    apply continuousOn_pi.mpr
    intro ab
    exact ((continuousOn_pi.mp (continuousOn_pi.mp hs ab.1) ab.2)).smul hXi
  change ContinuousOn (fun z : Parameter => WithLp.toLp 2
    (fun ab : OriginalMaterial × OriginalMaterial =>
      materialSquareRoot (D3CountingMatter.fullState z.1 z.2) ab.1 ab.2 • Xi z)) (fixedClosure V₀)
  exact (PiLp.continuous_toLp 2 (fun _ : OriginalMaterial × OriginalMaterial => H)).comp_continuousOn hp

theorem originalLimit_fixedClosure_compact {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsCompact (originalLimit '' fixedClosure V₀) :=
  (fixedClosure_compact V₀).image_of_continuousOn (originalLimit_continuousOn_fixed hV₀)

theorem originalLimit_lawful_relativelyCompact {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsCompact (closure (originalLimit '' fixedLawful V₀)) := by
  letI : NormedAddCommGroup OriginalWitness := inferInstance
  letI : T0Space OriginalWitness := MetricSpace.instT0Space
  letI : RegularSpace OriginalWitness := UniformSpace.to_regularSpace
  letI : T3Space OriginalWitness := instT3Space
  letI : T2Space OriginalWitness :=
    @T25Space.t2Space OriginalWitness _ (@T3Space.t25Space OriginalWitness _ inferInstance)
  have hk := originalLimit_fixedClosure_compact hV₀
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ hk.isClosed
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,lawful_subset_closed V₀ hz,rfl⟩

theorem closed_original_material_return {V₀ : ℝ} (hV₀ : 0 < V₀) {z : Parameter}
    (hz : z∈fixedClosure V₀) :
    materialMarginal (originalLimit z)=(D3CountingMatter.fullState z.1 z.2).matrix := by
  exact purification_material_return _ _ (Xi_normalized_closed hz.1 (by rwa [hz.2]))



/- From the immutable P4028 construction source. Earned asymptotic compactness for arbitrary parameter
sequences on EACH original fixed-volume slice, as stages tend to infinity.
This is the local declared one-particle/material witness, not full C2.JOINT. -/
open Set Filter
open scoped Topology
open C2CommonHilbert

theorem stage_error_tendsto_zero (m : ℝ → ℝ) (z : ℕ → Parameter) (s : ℕ → ℕ)
    (hz : ∀ k,D3CountingMatter.chart (z k)) (hs : Tendsto s atTop atTop) :
    Tendsto (fun k => embeddedPsi m (z k) (s k)-Xi (z k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n₀,hn⟩ := uniform_common_witness_return m ε hε
  filter_upwards [hs.eventually (eventually_ge_atTop n₀)] with k hk
  simpa only [dist_eq_norm,sub_zero] using hn (s k) hk (z k) (hz k)

theorem native_sampling_asymptotically_compact_fixed {V₀ : ℝ} (hV₀ : 0 < V₀)
    (m : ℝ → ℝ) (z : ℕ → Parameter) (s : ℕ → ℕ)
    (hz : ∀ k,z k∈fixedLawful V₀) (hs : Tendsto s atTop atTop) :
    ∃ ξ∈Xi '' fixedClosure V₀,∃ φ : ℕ → ℕ,StrictMono φ ∧
      Tendsto (fun k => embeddedPsi m (z (φ k)) (s (φ k))) atTop (𝓝 ξ) := by
  obtain ⟨ξ,hξ,φ,hφ,hlim⟩ := (Xi_fixedClosure_compact hV₀).tendsto_subseq
    (fun k => ⟨z k,lawful_subset_closed V₀ (hz k),rfl⟩)
  refine ⟨ξ,hξ,φ,hφ,?_⟩
  have he := (stage_error_tendsto_zero m z s (fun k => (hz k).1) hs).comp hφ.tendsto_atTop
  have hsum := he.add hlim
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hsum

theorem original_distance_eq_sampling (m : ℝ → ℝ) (z : Parameter) (n : ℕ) :
    ‖originalPurified m z n-originalLimit z‖=‖embeddedPsi m z n-Xi z‖ := by
  change ‖purificationIsometry (D3CountingMatter.fullState z.1 z.2) (embeddedPsi m z n)-
    purificationIsometry (D3CountingMatter.fullState z.1 z.2) (Xi z)‖=_
  rw [←map_sub,LinearIsometry.norm_map]

theorem material_stage_error_tendsto_zero (m : ℝ → ℝ) (z : ℕ → Parameter) (s : ℕ → ℕ)
    (hz : ∀ k,D3CountingMatter.chart (z k)) (hs : Tendsto s atTop atTop) :
    Tendsto (fun k => originalPurified m (z k) (s k)-originalLimit (z k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n₀,hn⟩ := uniform_common_witness_return m ε hε
  filter_upwards [hs.eventually (eventually_ge_atTop n₀)] with k hk
  simpa only [dist_eq_norm,sub_zero,original_distance_eq_sampling] using hn (s k) hk (z k) (hz k)

/-- The complete old-D3 material purification is included in the same
compact-limit return; it is not silently discarded during sampling compactness. -/
theorem full_material_asymptotically_compact_fixed {V₀ : ℝ} (hV₀ : 0 < V₀)
    (m : ℝ → ℝ) (z : ℕ → Parameter) (s : ℕ → ℕ)
    (hz : ∀ k,z k∈fixedLawful V₀) (hs : Tendsto s atTop atTop) :
    ∃ ξ∈originalLimit '' fixedClosure V₀,∃ φ : ℕ → ℕ,StrictMono φ ∧
      Tendsto (fun k => originalPurified m (z (φ k)) (s (φ k))) atTop (𝓝 ξ) := by
  obtain ⟨ξ,hξ,φ,hφ,hlim⟩ := (originalLimit_fixedClosure_compact hV₀).tendsto_subseq
    (fun k => ⟨z k,lawful_subset_closed V₀ (hz k),rfl⟩)
  refine ⟨ξ,hξ,φ,hφ,?_⟩
  have he := (material_stage_error_tendsto_zero m z s (fun k => (hz k).1) hs).comp hφ.tendsto_atTop
  have hsum := he.add hlim
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hsum


end SixBirdsQGGR.Continuum.C2QuantumCompactness
