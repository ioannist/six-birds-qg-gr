import Mathlib
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import SixBirdsQGGR.Continuum.GlobalSphereKruskal

/-! P4069 SOURCE CANDIDATE — NOT COMPILED.

The owning GlobalSphereKruskal import is planned. Exact public names below
are those of p4067/GlobalSphereKruskal002.lean. No surface-area or transport
endpoint occurs as a structure field or hypothesis. The difficult transport
is reduced to, and proved using, the actual square-dimensional Jacobian law.
-/
set_option autoImplicit false
noncomputable section
open Set Function Module Metric MeasureTheory
open scoped BigOperators Topology ENNReal Pointwise RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2GlobalSphereVolume
open C2GlobalSphere

def surface : Measure Sphere := (volume : Measure E3).toSphere
instance surface_isFiniteMeasure : IsFiniteMeasure surface := by
  dsimp [surface]
  infer_instance

theorem surface_total_area : surface univ = ENNReal.ofReal (4*Real.pi) := by
  calc
    surface univ=(3:ℝ≥0∞)*ENNReal.ofReal (Real.pi*4/3) := by
      simp [surface,Measure.toSphere_apply_univ,E3,EuclideanSpace.volume_ball_fin_three]
    _ = ENNReal.ofReal ((3:ℝ)*(Real.pi*4/3)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
      norm_num
    _ = ENNReal.ofReal (4*Real.pi) := by congr 1; ring
def lambda (w : E2) : ℝ := 16 / (‖w‖^2+4)^2
def lambdaE (w : E2) : ℝ≥0∞ := ENNReal.ofReal (lambda w)
def stereo (p : Sphere) (w : E2) : Sphere := (chart p).symm w

theorem lambda_pos (w : E2) : 0 < lambda w := stereo_round_coefficient_positive w
theorem lambda_le_one (w : E2) : lambda w ≤ 1 := by
  have hd : 0 < ‖w‖^2+4 := by positivity
  have hn := sq_nonneg ‖w‖
  apply (div_le_one (by positivity : 0 < (‖w‖^2+4)^2)).mpr
  nlinarith
theorem lambda_continuous : Continuous lambda :=
  stereo_round_coefficient_smooth.continuous
theorem lambdaE_measurable : Measurable lambdaE := lambda_continuous.measurable.ennreal_ofReal

theorem stereo_continuous (p : Sphere) : Continuous (stereo p) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  exact (chart p).continuousAt_symm (by rw [chart_target]; trivial)
theorem stereo_right_inverse (p : Sphere) (w : E2) : chart p (stereo p w) = w :=
  (chart p).right_inv (by rw [chart_target]; trivial)
theorem stereo_injective (p : Sphere) : Injective (stereo p) := by
  intro w z h
  simpa only [stereo_right_inverse] using congrArg (chart p) h
theorem stereo_measurableEmbedding (p : Sphere) : MeasurableEmbedding (stereo p) :=
  (stereo_continuous p).measurableEmbedding (stereo_injective p)
theorem stereo_ne_pole (p : Sphere) (w : E2) : stereo p w ≠ p := by
  have h := (chart p).map_target (by rw [chart_target]; trivial : w∈(chart p).target)
  simpa only [chart_source, mem_compl_iff, mem_singleton_iff, stereo] using h
theorem stereo_range (p : Sphere) : range (stereo p) = {p}ᶜ := by
  ext q
  constructor
  · rintro ⟨w,rfl⟩
    exact stereo_ne_pole p w
  · intro hq
    refine ⟨chart p q, ?_⟩
    exact (chart p).left_inv (by simpa only [chart_source] using hq)

/- The actual surface measure has null poles. This uses a proper ambient
linear subspace, not restriction of ambient volume to the sphere. -/
theorem surface_pole_null (p : Sphere) : surface {p} = 0 := by
  have hp : (p:E3) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hproper : (ℝ ∙ (p:E3)) ≠ ⊤ := by
    intro h
    have hdim := finrank_span_singleton (K:=ℝ) hp
    rw [h] at hdim
    norm_num [E3] at hdim
  have hnull := Measure.addHaar_submodule (volume : Measure E3) (ℝ ∙ (p:E3)) hproper
  have hcone : Ioo (0:ℝ) 1 • ((Subtype.val : Sphere → E3) '' {p}) ⊆
      (ℝ ∙ (p:E3) : Set E3) := by
    rintro x ⟨t,ht,y,hy,rfl⟩
    rcases hy with ⟨q,hq,rfl⟩
    have hq' : q=p := mem_singleton_iff.mp hq
    subst q
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)
  rw [surface,(volume : Measure E3).toSphere_apply' (measurableSet_singleton p)]
  have hzero : (volume : Measure E3) (Ioo (0:ℝ) 1 • ((Subtype.val : Sphere → E3) '' {p}))=0 :=
    measure_mono_null hcone hnull
  rw [hzero,mul_zero]

/- Actual Euclidean splitting E3 ≃ ℝ × E2, with the last coordinate first.
This splitting is volume preserving; the E2 norm is the Euclidean L2 norm. -/
def split : E3 ≃ᵐ ℝ × E2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

def horizontalL : E3 →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 =>
      PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i.castSucc))
def verticalL : E3 →L[ℝ] ℝ :=
  PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) 2

theorem horizontal_apply (x : E3) (i : Fin 2) : horizontalL x i = x i.castSucc := rfl
theorem vertical_apply (x : E3) : verticalL x = x 2 := rfl
theorem split_apply (x : E3) : split x = (verticalL x,horizontalL x) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> rfl
theorem split_symm_apply (t : ℝ) (w : E2) : split.symm (t,w)=vec3 (w 0) (w 1) t := by
  apply split.injective
  rw [split.apply_symm_apply,split_apply]
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> rfl

theorem split_preserving : MeasurePreserving split (volume : Measure E3)
    ((volume : Measure ℝ).prod (volume : Measure E2)) := by
  exact (((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp (Fin 3))))

def radialStereo (p : Sphere) (x : E3) : E3 :=
  verticalL x • ambientInverse p (horizontalL x)
def radialDerivative (p : Sphere) (x : E3) : E3 →L[ℝ] E3 :=
  verticalL x • ((inverseDerivative p (horizontalL x)).comp horizontalL) +
    verticalL.smulRight (ambientInverse p (horizontalL x))

theorem radial_hasFDerivAt (p : Sphere) (x : E3) :
    HasFDerivAt (radialStereo p) (radialDerivative p x) x := by
  exact verticalL.hasFDerivAt.smul
    ((inverse_hasFDerivAt p (horizontalL x)).comp x horizontalL.hasFDerivAt)

theorem inverse_radial_orthogonal (p : Sphere) (w u : E2) :
    inner ℝ (ambientInverse p w) (inverseDerivative p w u)=0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (inverseDerivative_tangent p w u)
  simpa only [chart_inverse_ambient] using h

theorem radialDerivative_inner (p : Sphere) (x u v : E3) :
    inner ℝ (radialDerivative p x u) (radialDerivative p x v)=
      (verticalL x)^2 * lambda (horizontalL x) *
        inner ℝ (horizontalL u) (horizontalL v) + verticalL u * verticalL v := by
  have ha : inner ℝ (ambientInverse p (horizontalL x)) (ambientInverse p (horizontalL x))=1 := by
    rw [real_inner_self_eq_norm_sq,ambientInverse_norm]
    norm_num
  have hb := inverse_radial_orthogonal p (horizontalL x) (horizontalL u)
  have hc := inverse_radial_orthogonal p (horizontalL x) (horizontalL v)
  have hb' := hb
  rw [real_inner_comm] at hb'
  simp only [radialDerivative,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,hb,hb',hc,ha,inverse_round_pullback,starRingEnd_apply,star_trivial]
  dsimp [lambda]
  ring

/- Absolute determinant from the ACTUAL derivative. The arbitrary orientation
of the pole's orthonormal plane basis cancels through Aᵀ A. -/
theorem radial_abs_det (p : Sphere) (x : E3) :
    |(radialDerivative p x).det|=(verticalL x)^2*lambda (horizontalL x) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A := LinearMap.toMatrix b b (radialDerivative p x).toLinearMap
  let q := (verticalL x)^2*lambda (horizontalL x)
  have hA (i j : Fin 3) : A i j = radialDerivative p x (b j) i := by
    simp [A,LinearMap.toMatrix_apply,b,EuclideanSpace.basisFun_repr]
  have hh0 : horizontalL (b 0) = EuclideanSpace.single 0 (1:ℝ) := by
    ext i; fin_cases i <;> simp [b,horizontal_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hh1 : horizontalL (b 1) = EuclideanSpace.single 1 (1:ℝ) := by
    ext i; fin_cases i <;> simp [b,horizontal_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hh2 : horizontalL (b 2) = 0 := by
    ext i; fin_cases i <;> simp [b,horizontal_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hv0 : verticalL (b 0)=0 := by
    simp [b,vertical_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hv1 : verticalL (b 1)=0 := by
    simp [b,vertical_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hv2 : verticalL (b 2)=1 := by
    simp [b,vertical_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hgram : A.transpose*A=Matrix.diagonal ![q,q,1] := by
    ext i j
    have h := radialDerivative_inner p x (b i) (b j)
    have hid : (A.transpose*A) i j =
        inner ℝ (radialDerivative p x (b i)) (radialDerivative p x (b j)) := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,hA,PiLp.inner_apply]
      congr 1
      ext k
      simp [RCLike.inner_apply,mul_comm]
    rw [hid,h]
    fin_cases i <;> fin_cases j <;>
      simp [hh0,hh1,hh2,hv0,hv1,hv2,q,
        EuclideanSpace.single_apply,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.diagonal]
  have hd := congrArg Matrix.det hgram
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal] at hd
  have hs : (radialDerivative p x).det^2=q^2 := by
    simpa [A,LinearMap.det_toMatrix,LinearMap.det_toContinuousLinearMap,
      Fin.prod_univ_succ,pow_two] using hd
  have hq : 0≤q := mul_nonneg (sq_nonneg _) (lambda_pos _).le
  have habs := abs_nonneg (radialDerivative p x).det
  have hsabs := sq_abs (radialDerivative p x).det
  dsimp [q] at *
  nlinarith

def coneDomain (s : Set E2) : Set E3 := split ⁻¹' (Ioo (0:ℝ) 1 ×ˢ s)
theorem coneDomain_measurable {s : Set E2} (hs : MeasurableSet s) : MeasurableSet (coneDomain s) :=
  split.measurable (measurableSet_Ioo.prod hs)

theorem radial_injOn (p : Sphere) (s : Set E2) : InjOn (radialStereo p) (coneDomain s) := by
  intro x hx y hy hxy
  have hxpos : 0< verticalL x := by simpa [coneDomain,split_apply] using hx.1.1
  have hypos : 0< verticalL y := by simpa [coneDomain,split_apply] using hy.1.1
  have hnorm (z : E3) (hz : 0< verticalL z) : ‖radialStereo p z‖=verticalL z := by
    rw [radialStereo,norm_smul,ambientInverse_norm,Real.norm_eq_abs,abs_of_pos hz,mul_one]
  have ht : verticalL x=verticalL y := by
    have h := congrArg norm hxy
    simpa only [hnorm x hxpos,hnorm y hypos] using h
  have ha : ambientInverse p (horizontalL x)=ambientInverse p (horizontalL y) := by
    have h := congrArg (fun a : E3 => (verticalL x)⁻¹ • a) hxy
    simpa [radialStereo,←ht,smul_smul,ne_of_gt hxpos] using h
  have hpoint : stereo p (horizontalL x)=stereo p (horizontalL y) := by
    apply Subtype.ext
    simpa only [stereo,chart_inverse_ambient] using ha
  apply split.injective
  rw [split_apply,split_apply,ht,stereo_injective p hpoint]

theorem radial_image (p : Sphere) (s : Set E2) :
    radialStereo p '' coneDomain s =
      Ioo (0:ℝ) 1 • ((Subtype.val : Sphere → E3) '' (stereo p '' s)) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : verticalL x∈Ioo (0:ℝ) 1 ∧ horizontalL x∈s := by
      simpa only [coneDomain,mem_preimage,split_apply,mem_prod] using hx
    refine ⟨verticalL x,hx'.1,ambientInverse p (horizontalL x),?_,rfl⟩
    exact ⟨stereo p (horizontalL x),⟨horizontalL x,hx'.2,rfl⟩,chart_inverse_ambient p _⟩
  · rintro ⟨t,ht,q,⟨a,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    refine ⟨split.symm (t,w),?_,?_⟩
    · simpa only [coneDomain,mem_preimage,split.apply_symm_apply,mem_prod] using And.intro ht hw
    · have h := split.apply_symm_apply (t,w)
      rw [split_apply] at h
      have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      change verticalL (split.symm (t,w))=t at h0
      change horizontalL (split.symm (t,w))=w at h1
      simp only [radialStereo,h0,h1,stereo,chart_inverse_ambient]

theorem radial_integral_one_third :
    (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t^2) ∂volume)=(1/3 : ℝ≥0∞) := by
  have hi : IntegrableOn (fun t : ℝ => t^2) (Ioo (0:ℝ) 1) :=
    (continuous_id.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun t => sq_nonneg t))]
  have h : (∫ t in Ioo (0:ℝ) 1, t^2 ∂volume)=(1/3:ℝ) := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    norm_num [integral_pow]
  rw [h,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<3)]
  norm_num

theorem cone_integral {s : Set E2} (hs : MeasurableSet s) :
    (∫⁻ x in coneDomain s, ENNReal.ofReal ((verticalL x)^2*lambda (horizontalL x)) ∂volume)=
      (1/3:ℝ≥0∞)*(∫⁻ w in s,lambdaE w ∂volume) := by
  have hf : Measurable (fun z : ℝ×E2 => ENNReal.ofReal (z.1^2*lambda z.2)) := by
    exact (measurable_fst.pow_const 2 |>.mul (lambda_continuous.measurable.comp measurable_snd)).ennreal_ofReal
  calc
    _ = ∫⁻ z in Ioo (0:ℝ) 1 ×ˢ s, ENNReal.ofReal (z.1^2*lambda z.2)
        ∂((volume : Measure ℝ).prod (volume : Measure E2)) := by
      simpa only [coneDomain,split_apply] using
        split_preserving.setLIntegral_comp_preimage (measurableSet_Ioo.prod hs) hf
    _ = ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ w in s,
        ENNReal.ofReal (t^2)*lambdaE w ∂volume ∂volume := by
      rw [setLIntegral_prod _ hf.aemeasurable.restrict]
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro w
      exact ENNReal.ofReal_mul (sq_nonneg t)
    _ = (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t^2) ∂volume)*
        (∫⁻ w in s,lambdaE w ∂volume) := by
      simp only [lintegral_const_mul _ lambdaE_measurable]
      exact lintegral_mul_const _
        (show Measurable (fun t : ℝ => ENNReal.ofReal (t^2)) from
          (measurable_id.pow_const 2).ennreal_ofReal)
    _ = _ := by rw [radial_integral_one_third]

/- This is the missing surface/chart Jacobian return. The only area formula
used is Mathlib's ambient E3→E3 theorem, with its hypotheses constructed above. -/
theorem surface_stereo_image (p : Sphere) {s : Set E2} (hs : MeasurableSet s) :
    surface (stereo p '' s) = ∫⁻ w in s, lambdaE w ∂volume := by
  have hmeas := (stereo_measurableEmbedding p).measurableSet_image.mpr hs
  rw [surface,(volume : Measure E3).toSphere_apply' hmeas,←radial_image]
  have hj := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E3)
    (coneDomain_measurable hs)
    (fun x _ => (radial_hasFDerivAt p x).hasFDerivWithinAt) (radial_injOn p s)
  rw [←hj]
  simp only [radial_abs_det]
  rw [cone_integral hs]
  norm_num [E3,←mul_assoc]
  rw [ENNReal.mul_inv_cancel (by norm_num : (3:ℝ≥0∞)≠0)
    (by norm_num : (3:ℝ≥0∞)≠∞),one_mul]

def angularCoordinateMeasure : Measure E2 := volume.withDensity lambdaE
instance angularCoordinate_isSFinite : SFinite angularCoordinateMeasure := by
  dsimp [angularCoordinateMeasure]
  infer_instance

theorem surface_stereo_measurePreserving (p : Sphere) :
    MeasurePreserving (stereo p) angularCoordinateMeasure surface := by
  refine ⟨(stereo_continuous p).measurable,Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply (stereo_continuous p).measurable hs,
    angularCoordinateMeasure,withDensity_apply _ ((stereo_continuous p).measurable hs)]
  rw [←surface_stereo_image p ((stereo_continuous p).measurable hs)]
  have himage : stereo p '' (stereo p ⁻¹' s)=s\{p} := by
    rw [image_preimage_eq_inter_range,stereo_range]
    ext q
    simp only [mem_inter_iff,mem_diff,mem_compl_iff]
  rw [himage,measure_diff_null (surface_pole_null p)]

theorem chart_measurable (p : Sphere) : Measurable (chart p) := by
  classical
  have hc : ContinuousOn (chart p) {p}ᶜ := by
    simpa only [chart_source] using (chart p).continuousOn
  have hm := hc.measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : Sphere => chart p p) ({p}ᶜ)ᶜ)
    (measurableSet_singleton p).compl
  have heq : ({p}ᶜ : Set Sphere).piecewise (chart p) (fun _ : Sphere => chart p p)=chart p := by
    funext q
    by_cases hq : q=p
    · subst q
      simp
    · simp [hq]
  rw [heq] at hm
  exact hm

theorem actual_chart_pushforward (p : Sphere) :
    Measure.map (chart p) surface=volume.withDensity lambdaE := by
  rw [←(surface_stereo_measurePreserving p).map_eq,
    Measure.map_map (chart_measurable p) (stereo_continuous p).measurable]
  have heq : (chart p)∘stereo p=id := funext (stereo_right_inverse p)
  rw [heq,Measure.map_id]
  rfl

theorem chart_measurePreserving (p : Sphere) :
    MeasurePreserving (chart p) surface angularCoordinateMeasure :=
  ⟨chart_measurable p,actual_chart_pushforward p⟩

theorem surface_stereo_bound (p : Sphere) {s : Set E2} (hs : MeasurableSet s) :
    surface (stereo p '' s) ≤ (volume : Measure E2) s := by
  rw [surface_stereo_image p hs,←setLIntegral_one s]
  apply lintegral_mono
  intro w
  exact ENNReal.ofReal_le_one.mpr (lambda_le_one w)

/- A genuine global product-target measure. Its radial factor vanishes
outside UV<1. No finiteness assumption on all of Kruskal spacetime is made. -/
def uvDomain : Set E2 := {uv | uv 0*uv 1<1}
def radiusUV (M : ℝ) (hM : 0< M) (uv : E2) : ℝ :=
  C2Kruskal.radius M hM (uv 0*uv 1)
def cUV (M : ℝ) (hM : 0< M) (uv : E2) : ℝ :=
  16*M^3/radiusUV M hM uv*Real.exp (-radiusUV M hM uv/(2*M))
def bulkWeight (M : ℝ) (hM : 0< M) (uv : E2) : ℝ≥0∞ := by
  classical
  exact if uv∈uvDomain then ENNReal.ofReal (cUV M hM uv*(radiusUV M hM uv)^2) else 0

theorem uvDomain_open : IsOpen uvDomain :=
  isOpen_lt ((angleProj 0).continuous.mul (angleProj 1).continuous) continuous_const
theorem radiusUV_continuousOn (M : ℝ) (hM : 0< M) : ContinuousOn (radiusUV M hM) uvDomain := by
  exact (C2Kruskal.radius_smooth M hM).continuousOn.comp
    ((angleProj 0).continuous.mul (angleProj 1).continuous).continuousOn (fun _ h => h)
theorem radiusUV_pos (M : ℝ) (hM : 0< M) {uv : E2} (h : uv∈uvDomain) : 0< radiusUV M hM uv :=
  (C2Kruskal.radius_spec M hM h).1
theorem cUV_continuousOn (M : ℝ) (hM : 0< M) : ContinuousOn (cUV M hM) uvDomain := by
  have hr := radiusUV_continuousOn M hM
  exact (continuousOn_const.div hr (fun uv huv => ne_of_gt (radiusUV_pos M hM huv))).mul
    ((hr.neg.div_const (2*M)).rexp)
theorem bulkWeight_measurable (M : ℝ) (hM : 0< M) : Measurable (bulkWeight M hM) := by
  classical
  have hc := ENNReal.continuous_ofReal.comp_continuousOn
    ((cUV_continuousOn M hM).mul ((radiusUV_continuousOn M hM).pow 2))
  exact hc.measurable_piecewise continuousOn_const uvDomain_open.measurableSet

def spacetimeMeasure (M : ℝ) (hM : 0< M) : Measure ProductSpace :=
  ((volume : Measure E2).prod surface).withDensity (fun x => bulkWeight M hM x.1)
def stereoCoordinateMeasure (M : ℝ) (hM : 0< M) : Measure StereoCoordinates :=
  ((volume : Measure E2).prod (volume : Measure E2)).withDensity
    (fun z => bulkWeight M hM z.1*lambdaE z.2)
def spacetimeStereo (p : Sphere) : StereoCoordinates → ProductSpace := Prod.map id (stereo p)
def spacetimeChart (p : Sphere) : ProductSpace → StereoCoordinates := Prod.map id (chart p)

theorem spacetimeChart_stereo (p : Sphere) : spacetimeChart p ∘ spacetimeStereo p=id := by
  funext z
  apply Prod.ext
  · rfl
  · exact stereo_right_inverse p z.2

theorem spacetimeMeasure_outside (M : ℝ) (hM : 0< M) :
    spacetimeMeasure M hM productDomainᶜ=0 := by
  rw [spacetimeMeasure,withDensity_apply _ productDomain_open.measurableSet.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem productDomain_open.measurableSet.compl] with x hx
  have huv : x.1∉uvDomain := hx
  simp [bulkWeight,huv]

/- Elementary weighted-map law, proved rather than postulated. -/
theorem map_weight {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A→B} (hf : Measurable f)
    (hmap : Measure.map f μ=ν) {g : B→ℝ≥0∞} (hg : Measurable g) :
    Measure.map f (μ.withDensity (g∘f))=ν.withDensity g := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
  rw [←hmap]
  exact (setLIntegral_map hs hg hf).symm

theorem spacetimeStereo_measurePreserving (M : ℝ) (hM : 0< M) (p : Sphere) :
    MeasurePreserving (spacetimeStereo p) (stereoCoordinateMeasure M hM) (spacetimeMeasure M hM) := by
  have hf : Measurable (spacetimeStereo p) := measurable_id.prodMap (stereo_continuous p).measurable
  have hbase : Measure.map (spacetimeStereo p) ((volume : Measure E2).prod angularCoordinateMeasure)=
      (volume : Measure E2).prod surface := by
    change Measure.map (Prod.map id (stereo p))
      ((volume : Measure E2).prod angularCoordinateMeasure) = (volume : Measure E2).prod surface
    rw [←Measure.map_prod_map _ _ measurable_id (stereo_continuous p).measurable,
      Measure.map_id,(surface_stereo_measurePreserving p).map_eq]
  have hweight := map_weight hf hbase ((bulkWeight_measurable M hM).comp measurable_fst)
  have hsource : stereoCoordinateMeasure M hM =
      ((volume : Measure E2).prod angularCoordinateMeasure).withDensity
        ((fun x : ProductSpace => bulkWeight M hM x.1)∘spacetimeStereo p) := by
    change ((volume : Measure E2).prod (volume : Measure E2)).withDensity
      (fun z : StereoCoordinates => bulkWeight M hM z.1*lambdaE z.2) =
      ((volume : Measure E2).prod ((volume : Measure E2).withDensity lambdaE)).withDensity
        (fun z : StereoCoordinates => bulkWeight M hM z.1)
    rw [prod_withDensity_right lambdaE_measurable]
    calc
      _ = ((volume : Measure E2).prod (volume : Measure E2)).withDensity
          ((fun z : StereoCoordinates => lambdaE z.2) *
            (fun z : StereoCoordinates => bulkWeight M hM z.1)) := by
        congr 1
        ext z
        exact mul_comm _ _
      _ = _ := withDensity_mul ((volume : Measure E2).prod (volume : Measure E2))
        (lambdaE_measurable.comp measurable_snd)
        ((bulkWeight_measurable M hM).comp measurable_fst)
  exact ⟨hf,by rw [hsource]; exact hweight⟩

theorem actual_global_chart_pushforward (M : ℝ) (hM : 0< M) (p : Sphere) :
    Measure.map (spacetimeChart p) (spacetimeMeasure M hM)=stereoCoordinateMeasure M hM := by
  rw [←(spacetimeStereo_measurePreserving M hM p).map_eq]
  change Measure.map (Prod.map id (chart p))
    (Measure.map (Prod.map id (stereo p)) (stereoCoordinateMeasure M hM)) = stereoCoordinateMeasure M hM
  rw [Measure.map_map (measurable_id.prodMap (chart_measurable p))
      (measurable_id.prodMap (stereo_continuous p).measurable)]
  change Measure.map (spacetimeChart p ∘ spacetimeStereo p) (stereoCoordinateMeasure M hM) =
    stereoCoordinateMeasure M hM
  rw [spacetimeChart_stereo,Measure.map_id]

/- Actual chart metric matrix, and its metric-volume determinant. Fin 4
is only a coordinate indexing device; the target remains E2×Sphere. -/
def coordinateBasis (i : Fin 4) : StereoCoordinates :=
  ![(WithLp.toLp 2 ![1,0],0),(WithLp.toLp 2 ![0,1],0),
    (0,WithLp.toLp 2 ![1,0]),(0,WithLp.toLp 2 ![0,1])] i
def metricMatrix (M : ℝ) (hM : 0< M) (z : StereoCoordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => coordinatePairing M hM z (coordinateBasis i) (coordinateBasis j)

theorem actual_metric_matrix (M : ℝ) (hM : 0< M) (p : Sphere) (z : StereoCoordinates) :
    metricMatrix M hM z = fun i j => productPairing M hM (spacetimeStereo p z)
      ((coordinateBasis i).1,inverseTangentMap p z.2 (coordinateBasis i).2)
      ((coordinateBasis j).1,inverseTangentMap p z.2 (coordinateBasis j).2) := by
  ext i j
  exact (product_coordinate_metric_return M hM p z _ _).symm

theorem metricMatrix_formula (M : ℝ) (hM : 0< M) (z : StereoCoordinates) :
    metricMatrix M hM z =
      !![0,-coordinateC M hM z,0,0;
        -coordinateC M hM z,0,0,0;
        0,0,(coordinateRadius M hM z)^2*lambda z.2,0;
        0,0,0,(coordinateRadius M hM z)^2*lambda z.2] := by
  have hn0 : ‖(WithLp.toLp 2 ![1,0] : E2)‖^2=1 := by
    norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  have hn1 : ‖(WithLp.toLp 2 ![0,1] : E2)‖^2=1 := by
    norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  change (fun i j : Fin 4 =>
      -coordinateC M hM z*((coordinateBasis i).1 0*(coordinateBasis j).1 1+
        (coordinateBasis i).1 1*(coordinateBasis j).1 0)+
      (coordinateRadius M hM z)^2*(16/(‖z.2‖^2+4)^2)*
        inner ℝ (coordinateBasis i).2 (coordinateBasis j).2) = _
  generalize hC : coordinateC M hM z = C
  generalize hR : coordinateRadius M hM z = R
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordinateBasis,lambda,PiLp.inner_apply,Fin.sum_univ_succ,hn0,hn1]

theorem metricMatrix_det (M : ℝ) (hM : 0< M) (z : StereoCoordinates) :
    (metricMatrix M hM z).det=
      -(coordinateC M hM z*(coordinateRadius M hM z)^2*lambda z.2)^2 := by
  rw [metricMatrix_formula]
  generalize hC : coordinateC M hM z = C
  generalize hR : coordinateRadius M hM z = R
  simp [Matrix.det_succ_row_zero,Matrix.det_fin_three,Matrix.det_fin_two,Fin.sum_univ_succ,Fin.succAbove]
  ring

theorem metricVolume_density (M : ℝ) (hM : 0< M) {z : StereoCoordinates} (hz : z∈coordinateDomain) :
    Real.sqrt |(metricMatrix M hM z).det| =
      coordinateC M hM z*(coordinateRadius M hM z)^2*lambda z.2 := by
  rw [metricMatrix_det,abs_neg,abs_sq,Real.sqrt_sq_eq_abs,abs_of_pos]
  exact mul_pos (mul_pos (coordinateC_positive M hM hz)
    (sq_pos_of_pos (coordinateRadius_positive M hM hz))) (lambda_pos _)

local instance instCoordinateDomainDecidable (z : StereoCoordinates) :
    Decidable (z∈coordinateDomain) := Classical.propDecidable _

theorem coordinate_metric_volume_return (M : ℝ) (hM : 0< M) :
    stereoCoordinateMeasure M hM = (volume : Measure StereoCoordinates).withDensity
      (fun z => if z∈coordinateDomain then ENNReal.ofReal (Real.sqrt |(metricMatrix M hM z).det|) else 0) := by
  unfold stereoCoordinateMeasure
  congr 1
  ext z
  by_cases hz : z∈coordinateDomain
  · rw [if_pos hz,metricVolume_density M hM hz]
    have huv : z.1∈uvDomain := hz
    change bulkWeight M hM z.1*lambdaE z.2 =
      ENNReal.ofReal (cUV M hM z.1*(radiusUV M hM z.1)^2*lambda z.2)
    simp only [bulkWeight,if_pos huv,lambdaE]
    rw [←ENNReal.ofReal_mul
      (mul_nonneg (show 0≤cUV M hM z.1 from (coordinateC_positive M hM hz).le)
        (sq_nonneg _))]
  · have huv : z.1∉uvDomain := hz
    simp only [bulkWeight,if_neg huv,if_neg hz,zero_mul]

theorem global_metric_volume_transport (M : ℝ) (hM : 0< M) (p : Sphere) :
    Measure.map (spacetimeStereo p)
      ((volume : Measure StereoCoordinates).withDensity
        (fun z => if z∈coordinateDomain then ENNReal.ofReal (Real.sqrt |(metricMatrix M hM z).det|) else 0))
      =spacetimeMeasure M hM := by
  rw [←coordinate_metric_volume_return]
  exact (spacetimeStereo_measurePreserving M hM p).map_eq

theorem all_stereo_metric_volumes_agree (M : ℝ) (hM : 0< M) (p q : Sphere) :
    Measure.map (spacetimeStereo p) (stereoCoordinateMeasure M hM)=
      Measure.map (spacetimeStereo q) (stereoCoordinateMeasure M hM) := by
  rw [(spacetimeStereo_measurePreserving M hM p).map_eq,
    (spacetimeStereo_measurePreserving M hM q).map_eq]

theorem global_nonnegative_readout_return (M : ℝ) (hM : 0< M) (p : Sphere)
    {F : ProductSpace→ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (spacetimeStereo p z) ∂stereoCoordinateMeasure M hM)=
      ∫⁻ x,F x ∂spacetimeMeasure M hM :=
  (spacetimeStereo_measurePreserving M hM p).lintegral_comp hF

/- No EF transport theorem is claimed here. No global finite-mass theorem,
native causal-order identification, field equation, Hawking law, or C2
family/joint completion is asserted by this local measure construction. -/
end SixBirdsQGGR.Continuum.C2GlobalSphereVolume
