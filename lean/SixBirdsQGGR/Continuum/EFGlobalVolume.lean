import Mathlib
import SixBirdsQGGR.Continuum.AnalyticBorelVolume
import SixBirdsQGGR.Continuum.GlobalSphereKruskal
import SixBirdsQGGR.Continuum.GlobalSphereVolume

/-! P4082 immutable SOURCE candidate, not compiled.

The final import is a PLANNED owning import for the exact P4069 candidate.
That dependency remains unqualified until Root checks it. The global surface,
metric and stereo construction are reused, not redefined. This packet pays the
distinct Euler/EF measure return on its actual injective angular window.
No excluded-meridian nullity or unrestricted all-real-phi transport is claimed.
-/
set_option autoImplicit false
noncomputable section
open Set Function Module Metric MeasureTheory
open scoped BigOperators Topology ENNReal Pointwise RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2EFGlobalVolume
open C2GlobalSphere C2GlobalSphereVolume

/- The existing actual injective window is (-pi,pi), of length 2pi. -/
theorem eulerDomain_open : IsOpen eulerDomain := by
  exact ((isOpen_lt continuous_const (angleProj 0).continuous).inter
    (isOpen_lt (angleProj 0).continuous continuous_const)).inter
      ((isOpen_lt continuous_const (angleProj 1).continuous).inter
        (isOpen_lt (angleProj 1).continuous continuous_const))

theorem eulerMap_continuous : Continuous eulerMap :=
  eulerAmbient_smooth.continuous.subtype_mk _

def eulerImage : Set Sphere := eulerMap '' eulerDomain

theorem euler_image_measurable {s : Set E2} (hs : MeasurableSet s)
    (hsub : s ⊆ eulerDomain) : MeasurableSet (eulerMap '' s) :=
  hs.image_of_continuousOn_injOn eulerMap_continuous.continuousOn
    (eulerMap_injective_regular.mono hsub)

theorem eulerImage_measurable : MeasurableSet eulerImage :=
  euler_image_measurable eulerDomain_open.measurableSet Subset.rfl

theorem all_real_phi_not_injective (θ : ℝ) :
    ¬Injective (fun φ : ℝ => eulerMap (angles θ φ)) := by
  intro hinj
  have h := hinj (euler_phi_periodic θ 0)
  have hp := Real.pi_pos
  linarith

def sineDensity (w : E2) : ℝ≥0∞ := ENNReal.ofReal (Real.sin (w 0))
theorem sineDensity_measurable : Measurable sineDensity := by
  exact (Real.continuous_sin.comp (angleProj 0).continuous).measurable.ennreal_ofReal

def eulerMeasure : Measure E2 :=
  ((volume : Measure E2).restrict eulerDomain).withDensity sineDensity

instance eulerMeasure_sfinite : SFinite eulerMeasure := by
  dsimp [eulerMeasure]
  infer_instance

/- Extend the ACTUAL Euler map radially. This is E3 -> E3, so the
square-dimensional Jacobian theorem applies without a postulated area law. -/
def radialEuler (x : E3) : E3 := verticalL x • eulerAmbient (horizontalL x)
def radialEulerDerivative (x : E3) : E3 →L[ℝ] E3 :=
  verticalL x • ((eulerDerivative (horizontalL x)).comp horizontalL) +
    verticalL.smulRight (eulerAmbient (horizontalL x))

theorem radialEuler_hasFDerivAt (x : E3) :
    HasFDerivAt radialEuler (radialEulerDerivative x) x := by
  exact verticalL.hasFDerivAt.smul
    ((euler_hasFDerivAt (horizontalL x)).comp x horizontalL.hasFDerivAt)

theorem euler_radial_orthogonal (w u : E2) :
    inner ℝ (eulerAmbient w) (eulerDerivative w u)=0 := by
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (eulerDerivative_tangent w u)

theorem radialEuler_inner (x u v : E3) :
    inner ℝ (radialEulerDerivative x u) (radialEulerDerivative x v)=
      (verticalL x)^2*((horizontalL u) 0*(horizontalL v) 0+
        (Real.sin ((horizontalL x) 0))^2*(horizontalL u) 1*(horizontalL v) 1)+
      verticalL u*verticalL v := by
  have h0 := euler_radial_orthogonal (horizontalL x) (horizontalL u)
  have h1 := euler_radial_orthogonal (horizontalL x) (horizontalL v)
  have h2 : inner ℝ (eulerDerivative (horizontalL x) (horizontalL u))
      (eulerAmbient (horizontalL x))=0 := by rw [real_inner_comm]; exact h0
  have hn : inner ℝ (eulerAmbient (horizontalL x)) (eulerAmbient (horizontalL x))=1 := by
    rw [real_inner_self_eq_norm_sq,eulerAmbient_norm]
    norm_num
  simp only [radialEulerDerivative,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,h0,h1,h2,hn,euler_round_pullback]
  ring

theorem radialEuler_abs_det {x : E3} (hx : horizontalL x∈eulerDomain) :
    |(radialEulerDerivative x).det|=(verticalL x)^2*Real.sin ((horizontalL x) 0) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A := LinearMap.toMatrix b b (radialEulerDerivative x).toLinearMap
  let t := verticalL x
  let s := Real.sin ((horizontalL x) 0)
  have hA (i j : Fin 3) : A i j=radialEulerDerivative x (b j) i := by
    simp [A,LinearMap.toMatrix_apply,b,EuclideanSpace.basisFun_repr]
  have hgram : A.transpose*A=Matrix.diagonal ![t^2,t^2*s^2,1] := by
    ext i j
    have hid : (A.transpose*A) i j=
        inner ℝ (radialEulerDerivative x (b i)) (radialEulerDerivative x (b j)) := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,hA,PiLp.inner_apply]
      congr 1
      ext k
      simp [RCLike.inner_apply,mul_comm]
    rw [hid,radialEuler_inner]
    fin_cases i <;> fin_cases j <;>
      simp [b,t,s,horizontal_apply,vertical_apply,EuclideanSpace.basisFun_apply,
        EuclideanSpace.single_apply,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.diagonal]
  have hd := congrArg Matrix.det hgram
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal] at hd
  have hsq : (radialEulerDerivative x).det^2=(t^2*s)^2 := by
    simpa [A,LinearMap.det_toMatrix,LinearMap.det_toContinuousLinearMap,
      Fin.prod_univ_succ,pow_two,mul_assoc,mul_comm,mul_left_comm] using hd
  have hs : 0< s := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hq : 0≤t^2*s := mul_nonneg (sq_nonneg _) hs.le
  have ha := abs_nonneg (radialEulerDerivative x).det
  have hb := sq_abs (radialEulerDerivative x).det
  dsimp [t,s] at *
  nlinarith

theorem radialEuler_injOn {s : Set E2} (hs : s ⊆ eulerDomain) :
    InjOn radialEuler (coneDomain s) := by
  intro x hx y hy hxy
  have hx' : verticalL x∈Ioo (0:ℝ) 1 ∧ horizontalL x∈s := by
    simpa only [coneDomain,mem_preimage,split_apply,mem_prod] using hx
  have hy' : verticalL y∈Ioo (0:ℝ) 1 ∧ horizontalL y∈s := by
    simpa only [coneDomain,mem_preimage,split_apply,mem_prod] using hy
  have hn (z : E3) (hz : 0< verticalL z) : ‖radialEuler z‖=verticalL z := by
    rw [radialEuler,norm_smul,eulerAmbient_norm,Real.norm_eq_abs,abs_of_pos hz,mul_one]
  have ht : verticalL x=verticalL y := by
    have h := congrArg norm hxy
    simpa only [hn x hx'.1.1,hn y hy'.1.1] using h
  have he : eulerMap (horizontalL x)=eulerMap (horizontalL y) := by
    apply Subtype.ext
    have h := congrArg (fun z : E3 => (verticalL x)⁻¹ • z) hxy
    simpa [radialEuler,←ht,smul_smul,ne_of_gt hx'.1.1] using h
  have hw := eulerMap_injective_regular (hs hx'.2) (hs hy'.2) he
  apply split.injective
  rw [split_apply,split_apply,ht,hw]

theorem radialEuler_image (s : Set E2) :
    radialEuler '' coneDomain s=
      Ioo (0:ℝ) 1 • ((Subtype.val : Sphere → E3) '' (eulerMap '' s)) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : verticalL x∈Ioo (0:ℝ) 1 ∧ horizontalL x∈s := by
      simpa only [coneDomain,mem_preimage,split_apply,mem_prod] using hx
    exact ⟨verticalL x,hx'.1,eulerAmbient (horizontalL x),
      ⟨eulerMap (horizontalL x),⟨horizontalL x,hx'.2,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨t,ht,q,⟨a,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    refine ⟨split.symm (t,w),?_,?_⟩
    · simpa only [coneDomain,mem_preimage,split.apply_symm_apply,mem_prod] using And.intro ht hw
    · have he := split.apply_symm_apply (t,w)
      rw [split_apply] at he
      have h0 := congrArg Prod.fst he
      have h1 := congrArg Prod.snd he
      change verticalL (split.symm (t,w))=t at h0
      change horizontalL (split.symm (t,w))=w at h1
      simp only [radialEuler,h0,h1,eulerMap]

theorem euler_cone_integral {s : Set E2} (hs : MeasurableSet s) :
    (∫⁻ x in coneDomain s,
      ENNReal.ofReal ((verticalL x)^2*Real.sin ((horizontalL x) 0)) ∂volume)=
      (1/3:ℝ≥0∞)*(∫⁻ w in s,sineDensity w ∂volume) := by
  have hf : Measurable (fun z : ℝ×E2 => ENNReal.ofReal (z.1^2*Real.sin (z.2 0))) := by
    exact ((measurable_fst.pow_const 2).mul
      ((Real.continuous_sin.comp (angleProj 0).continuous).measurable.comp measurable_snd)).ennreal_ofReal
  calc
    _ = ∫⁻ z in Ioo (0:ℝ) 1 ×ˢ s,
        ENNReal.ofReal (z.1^2*Real.sin (z.2 0))
        ∂((volume : Measure ℝ).prod (volume : Measure E2)) := by
      simpa only [coneDomain,split_apply] using
        split_preserving.setLIntegral_comp_preimage (measurableSet_Ioo.prod hs) hf
    _ = ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ w in s,
        ENNReal.ofReal (t^2)*sineDensity w ∂volume ∂volume := by
      rw [setLIntegral_prod _ hf.aemeasurable.restrict]
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro w
      exact ENNReal.ofReal_mul (sq_nonneg t)
    _ = (∫⁻ t in Ioo (0:ℝ) 1,ENNReal.ofReal (t^2) ∂volume)*
        (∫⁻ w in s,sineDensity w ∂volume) := by
      simp only [lintegral_const_mul _ sineDensity_measurable]
      exact lintegral_mul_const _
        (show Measurable (fun t : ℝ => ENNReal.ofReal (t^2)) from
          (measurable_id.pow_const 2).ennreal_ofReal)
    _ = _ := by rw [radial_integral_one_third]

/-- All measurable subsets of the injective Euler window, not only total area. -/
theorem surface_euler_image {s : Set E2} (hs : MeasurableSet s)
    (hsub : s ⊆ eulerDomain) :
    surface (eulerMap '' s)=∫⁻ w in s,sineDensity w ∂volume := by
  rw [surface,(volume : Measure E3).toSphere_apply' (euler_image_measurable hs hsub),←radialEuler_image]
  have hj := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E3)
    (coneDomain_measurable hs)
    (fun x _ => (radialEuler_hasFDerivAt x).hasFDerivWithinAt) (radialEuler_injOn hsub)
  rw [←hj]
  have he : (∫⁻ x in coneDomain s,ENNReal.ofReal |(radialEulerDerivative x).det| ∂volume)=
      ∫⁻ x in coneDomain s,
        ENNReal.ofReal ((verticalL x)^2*Real.sin ((horizontalL x) 0)) ∂volume := by
    apply setLIntegral_congr_fun (coneDomain_measurable hs)
    intro x hx
    have hx' : horizontalL x∈s := by simpa [coneDomain,split_apply] using hx.2
    change ENNReal.ofReal |(radialEulerDerivative x).det| =
      ENNReal.ofReal ((verticalL x)^2*Real.sin ((horizontalL x) 0))
    rw [radialEuler_abs_det (hsub hx')]
  rw [he,euler_cone_integral hs]
  norm_num [E3,←mul_assoc]
  rw [ENNReal.mul_inv_cancel (by norm_num : (3:ℝ≥0∞)≠0)
    (by norm_num : (3:ℝ≥0∞)≠∞),one_mul]

/-- Exact angular transport to the SAME genuine sphere measure, restricted
to the actual Euler image. No nullity of its excluded meridian is assumed. -/
theorem euler_pushforward :
    Measure.map eulerMap eulerMeasure=surface.restrict eulerImage := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply eulerMap_continuous.measurable hs,
    eulerMeasure,withDensity_apply _ (eulerMap_continuous.measurable hs),
    Measure.restrict_restrict (eulerMap_continuous.measurable hs),
    Measure.restrict_apply hs]
  have he : eulerMap '' (eulerMap ⁻¹' s ∩ eulerDomain)=s∩eulerImage := by
    rw [image_preimage_inter]
    rfl
  rw [←he,surface_euler_image ((eulerMap_continuous.measurable hs).inter
    eulerDomain_open.measurableSet) inter_subset_right]

/- A normalized Euclidean coordinate equivalence, not a change of norm volume. -/
def pair : E2 ≃ᵐ ℝ×ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem pair_apply (w : E2) : pair w=(w 0,w 1) := rfl
theorem pair_symm_apply (v r : ℝ) : pair.symm (v,r)=angles v r := rfl
theorem pair_preserving : MeasurePreserving pair (volume : Measure E2)
    ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

abbrev Radial := ℝ×ℝ
def radialDomain : Set Radial := {x | 0< x.2}
def uvPairDomain : Set Radial := {x | x.1*x.2<1 ∧ 0< x.2}
def uvEF : Set E2 := {w | w∈uvDomain ∧ 0< w 1}

theorem radialDomain_open : IsOpen radialDomain := isOpen_lt continuous_const continuous_snd
theorem uvPairDomain_open : IsOpen uvPairDomain :=
  (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).inter
    (isOpen_lt continuous_const continuous_snd)
theorem uvEF_open : IsOpen uvEF :=
  uvDomain_open.inter (isOpen_lt continuous_const (angleProj 1).continuous)

def radialEF (M : ℝ) (x : Radial) : Radial :=
  (C2Kruskal.radialF M x.2*Real.exp (-(x.1/(4*M))),Real.exp (x.1/(4*M)))
def radialEFInverse (M : ℝ) (hM : 0< M) (x : Radial) : Radial :=
  (4*M*Real.log x.2,C2Kruskal.radius M hM (x.1*x.2))

theorem radialEF_continuous (M : ℝ) : Continuous (radialEF M) := by
  unfold radialEF
  have hF : Continuous (fun x : Radial => C2Kruskal.radialF M x.2) :=
    (C2Kruskal.radialF_smooth M).continuous.comp continuous_snd
  exact (hF.mul (by fun_prop)).prodMk (by fun_prop)

theorem radialEF_product (M : ℝ) (x : Radial) :
    (radialEF M x).1*(radialEF M x).2=C2Kruskal.radialF M x.2 := by
  simp only [radialEF]
  rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem radialEF_left_inverse (M : ℝ) (hM : 0< M) {x : Radial}
    (hx : x∈radialDomain) : radialEFInverse M hM (radialEF M x)=x := by
  apply Prod.ext
  · simp only [radialEFInverse,radialEF,Real.log_exp]
    field_simp [ne_of_gt hM]
  · simp only [radialEFInverse,radialEF_product]
    exact C2Kruskal.radius_radialF M hM hx

theorem radialEF_injOn (M : ℝ) (hM : 0< M) : InjOn (radialEF M) radialDomain := by
  intro x hx y hy hxy
  have h := congrArg (radialEFInverse M hM) hxy
  simpa only [radialEF_left_inverse M hM hx,radialEF_left_inverse M hM hy] using h

theorem radialEF_image (M : ℝ) (hM : 0< M) :
    radialEF M '' radialDomain=uvPairDomain := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨by rw [radialEF_product]; exact C2Kruskal.radialF_lt_one M y.2 hM hy,
      Real.exp_pos _⟩
  · intro hx
    refine ⟨radialEFInverse M hM x,(C2Kruskal.radius_spec M hM hx.1).1,?_⟩
    have hlog : 4*M*Real.log x.2/(4*M)=Real.log x.2 := by
      field_simp [ne_of_gt hM]
    apply Prod.ext
    · dsimp only [radialEF,radialEFInverse]
      rw [hlog,(C2Kruskal.radius_spec M hM hx.1).2,Real.exp_neg,Real.exp_log hx.2]
      field_simp [ne_of_gt hx.2]
    · dsimp only [radialEF,radialEFInverse]
      rw [hlog,Real.exp_log hx.2]

def radialEFDerivative (M : ℝ) (x : Radial) : Radial →L[ℝ] Radial :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-C2Kruskal.radialF M x.2*Real.exp (-(x.1/(4*M)))/(4*M),
        C2Kruskal.radialFPrime M x.2*Real.exp (-(x.1/(4*M)));
       Real.exp (x.1/(4*M))/(4*M),0]).toContinuousLinearMap

theorem radialEF_hasFDerivAt (M : ℝ) (hM : 0< M) (x : Radial) :
    HasFDerivAt (radialEF M) (radialEFDerivative M x) x := by
  have hq : HasFDerivAt (fun y : Radial => y.1/(4*M))
      ((4*M)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simpa [div_eq_mul_inv] using (hasFDerivAt_fst (𝕜:=ℝ) (p:=x)).mul_const ((4*M)⁻¹)
  have hF := (C2Kruskal.radialF_hasDerivAt M x.2 hM).comp_hasFDerivAt x
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=x))
  have h := (hF.mul hq.neg.exp).prodMk hq.exp
  unfold radialEF radialEFDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert h using 1 <;>
    ext u <;> simp [ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,smul_eq_mul,div_eq_mul_inv] <;> ring

def radialJac (M r : ℝ) : ℝ := -C2Kruskal.radialFPrime M r/(4*M)

theorem radialEF_det (M : ℝ) (x : Radial) :
    (radialEFDerivative M x).det=radialJac M x.2 := by
  unfold radialEFDerivative radialJac
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
    Matrix.det_fin_two_of,mul_zero,zero_sub]
  have he : Real.exp (-(x.1/(4*M)))*Real.exp (x.1/(4*M))=1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ = -C2Kruskal.radialFPrime M x.2*
        (Real.exp (-(x.1/(4*M)))*Real.exp (x.1/(4*M)))/(4*M) := by ring
    _ = _ := by rw [he]; ring

theorem radialJac_pos (M r : ℝ) (hM : 0< M) (hr : 0< r) : 0< radialJac M r := by
  exact div_pos (neg_pos.mpr (C2Kruskal.radialFPrime_negative M r hM hr))
    (mul_pos (by norm_num) hM)

/-- The literal accepted four-coordinate EF derivative has the same Jacobian;
the two angular directions are identity directions in EF -> Kruskal. -/
theorem actual_four_dimensional_EF_det (M : ℝ) (x : C2Kruskal.Coord) :
    (C2Kruskal.efDerivative M x).det=radialJac M (x 1) := by
  change LinearMap.det (C2Kruskal.efDerivative M x).toLinearMap=radialJac M (x 1)
  rw [←LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' (C2Kruskal.efDerivative M x).toLinearMap=
      ![![-(C2Kruskal.radialF M (x 1)*Real.exp (-(x 0/(4*M))))/(4*M),
            Real.exp (-(x 0/(4*M)))*C2Kruskal.radialFPrime M (x 1),0,0],
        ![Real.exp (x 0/(4*M))/(4*M),0,0,0],![0,0,1,0],![0,0,0,1]] := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change C2Kruskal.efDerivative M x (Pi.single j 1) i=_
    rw [C2Kruskal.efDerivative_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have he : Real.exp (-(x 0/(4*M)))*Real.exp (x 0/(4*M))=1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ = -C2Kruskal.radialFPrime M (x 1)*
        (Real.exp (-(x 0/(4*M)))*Real.exp (x 0/(4*M)))/(4*M) := by
      rw [hmat]
      simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
      <;> ring
    _ = radialJac M (x 1) := by rw [he]; simp [radialJac]

/-- Actual radial EF Jacobian change of variables, for every positive r. -/
theorem radial_jacobian_transport (M : ℝ) (hM : 0< M) :
    Measure.map (radialEF M)
      (((volume : Measure Radial).restrict radialDomain).withDensity
        (fun x => ENNReal.ofReal (radialJac M x.2)))=
      (volume : Measure Radial).restrict uvPairDomain := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Radial)
    radialDomain_open.measurableSet.nullMeasurableSet
    (fun x _ => (radialEF_hasFDerivAt M hM x).hasFDerivWithinAt) (radialEF_injOn M hM)
  rw [radialEF_image M hM] at h
  have he : (((volume : Measure Radial).restrict radialDomain).withDensity
      (fun x => ENNReal.ofReal |(radialEFDerivative M x).det|))=
      (((volume : Measure Radial).restrict radialDomain).withDensity
        (fun x => ENNReal.ofReal (radialJac M x.2))) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem radialDomain_open.measurableSet] with x hx
    rw [radialEF_det,abs_of_pos (radialJac_pos M x.2 hM hx)]
  rwa [he] at h

def radialGlobalMap (M : ℝ) : Radial → E2 := pair.symm ∘ radialEF M
def radialEFMeasure : Measure Radial :=
  ((volume : Measure Radial).restrict radialDomain).withDensity
    (fun x => ENNReal.ofReal (x.2^2))

instance radialEFMeasure_sfinite : SFinite radialEFMeasure := by
  dsimp [radialEFMeasure]
  infer_instance

theorem radial_weight_cancellation (M : ℝ) (hM : 0< M) {x : Radial}
    (hx : x∈radialDomain) :
    ENNReal.ofReal (radialJac M x.2)*bulkWeight M hM (radialGlobalMap M x)=
      ENNReal.ofReal (x.2^2) := by
  have huv : radialGlobalMap M x∈uvDomain := by
    change (radialEF M x).1*(radialEF M x).2<1
    rw [radialEF_product]
    exact C2Kruskal.radialF_lt_one M x.2 hM hx
  have hr : radiusUV M hM (radialGlobalMap M x)=x.2 := by
    change C2Kruskal.radius M hM ((radialEF M x).1*(radialEF M x).2)=x.2
    rw [radialEF_product,C2Kruskal.radius_radialF M hM hx]
  rw [bulkWeight,if_pos huv]
  change ENNReal.ofReal (radialJac M x.2) *
      ENNReal.ofReal ((16*M^3/radiusUV M hM (radialGlobalMap M x)*
        Real.exp (-radiusUV M hM (radialGlobalMap M x)/(2*M)))*
        (radiusUV M hM (radialGlobalMap M x))^2) = ENNReal.ofReal (x.2^2)
  rw [hr,←ENNReal.ofReal_mul (radialJac_pos M x.2 hM hx).le]
  congr 1
  unfold radialJac C2Kruskal.radialFPrime
  rw [show -x.2/(2*M) = -(x.2/(2*M)) by ring,Real.exp_neg]
  field_simp [ne_of_gt hM,ne_of_gt (show 0 < x.2 from hx),
    ne_of_gt (Real.exp_pos (x.2/(2*M)))]
  ring

/-- Radial part of the genuine global metric-volume measure; V>0 is the
actual EF image, including U=0/r=2M. -/
theorem radial_metric_volume_transport (M : ℝ) (hM : 0< M) :
    Measure.map (radialGlobalMap M) radialEFMeasure=
      ((volume : Measure E2).restrict uvEF).withDensity (bulkWeight M hM) := by
  have hbase : Measure.map (radialGlobalMap M)
      (((volume : Measure Radial).restrict radialDomain).withDensity
        (fun x => ENNReal.ofReal (radialJac M x.2)))=
      (volume : Measure E2).restrict uvEF := by
    rw [radialGlobalMap,←Measure.map_map pair.symm.measurable
      (radialEF_continuous M).measurable,radial_jacobian_transport M hM]
    have hp := MeasurePreserving.symm pair pair_preserving
    rw [←hp.map_eq,pair.symm.restrict_map]
    rfl
  have hw := map_weight (f := radialGlobalMap M)
    (pair.symm.measurable.comp (radialEF_continuous M).measurable) hbase
    (bulkWeight_measurable M hM)
  have he :
      ((((volume : Measure Radial).restrict radialDomain).withDensity
        (fun x => ENNReal.ofReal (radialJac M x.2))).withDensity
          ((bulkWeight M hM)∘radialGlobalMap M))=radialEFMeasure := by
    have hf : Measurable (fun x : Radial => ENNReal.ofReal (radialJac M x.2)) := by
      unfold radialJac C2Kruskal.radialFPrime
      fun_prop
    have hg : Measurable (bulkWeight M hM ∘ radialGlobalMap M) :=
      (bulkWeight_measurable M hM).comp
        (pair.symm.measurable.comp (radialEF_continuous M).measurable)
    rw [←withDensity_mul ((volume : Measure Radial).restrict radialDomain) hf hg]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem radialDomain_open.measurableSet] with x hx
    exact radial_weight_cancellation M hM hx
  rwa [he] at hw

abbrev EFCoordinates := Radial × E2
def efProductDomain : Set EFCoordinates := radialDomain ×ˢ eulerDomain
def efProductMeasure : Measure EFCoordinates := radialEFMeasure.prod eulerMeasure
def efGlobalMap (M : ℝ) : EFCoordinates → ProductSpace :=
  Prod.map (radialGlobalMap M) eulerMap
def efGlobalImage : Set ProductSpace := uvEF ×ˢ eulerImage

theorem efGlobalImage_measurable : MeasurableSet efGlobalImage :=
  uvEF_open.measurableSet.prod eulerImage_measurable

/-- Full four-dimensional measure return to the genuine global measure,
restricted EXACTLY to the actual positive-V Euler image. -/
theorem ef_global_metric_volume_transport (M : ℝ) (hM : 0< M) :
    Measure.map (efGlobalMap M) efProductMeasure=
      (spacetimeMeasure M hM).restrict efGlobalImage := by
  have hr : Measurable (radialGlobalMap M) :=
    pair.symm.measurable.comp (radialEF_continuous M).measurable
  rw [efGlobalMap,efProductMeasure,←Measure.map_prod_map _ _ hr
    eulerMap_continuous.measurable,radial_metric_volume_transport M hM,euler_pushforward,
    prod_withDensity_left (bulkWeight_measurable M hM),Measure.prod_restrict]
  change ((volume.prod surface).restrict efGlobalImage).withDensity
      (fun x : ProductSpace => bulkWeight M hM x.1) =
    ((volume.prod surface).withDensity (fun x : ProductSpace => bulkWeight M hM x.1)).restrict efGlobalImage
  exact (restrict_withDensity efGlobalImage_measurable
    (fun x : ProductSpace => bulkWeight M hM x.1)).symm

theorem ef_global_nonnegative_readout (M : ℝ) (hM : 0< M)
    (f : ProductSpace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f (efGlobalMap M z) ∂efProductMeasure)=
      ∫⁻ z in efGlobalImage,f z ∂spacetimeMeasure M hM := by
  rw [←ef_global_metric_volume_transport M hM]
  exact (lintegral_map hf
    (pair.symm.measurable.comp (radialEF_continuous M).measurable |>.prodMap
      eulerMap_continuous.measurable)).symm

/- Reblocking the actual old EF coordinates preserves ordinary Lebesgue
measure. In particular this is not a rational or sup-norm surrogate. -/
def reblock : C2BorelVolume.Four ≃ᵐ EFCoordinates :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.refl Radial).prodCongr pair.symm)

theorem reblock_apply (y : C2BorelVolume.Four) :
    reblock y=((y.1,y.2.1),angles y.2.2.1 y.2.2.2) := rfl

theorem reblock_preserving : MeasurePreserving reblock
    C2BorelVolume.ambientLebesgue ((volume : Measure Radial).prod (volume : Measure E2)) := by
  exact ((MeasurePreserving.id (volume : Measure Radial)).prod
    (MeasurePreserving.symm pair pair_preserving)).comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)

def nativeGlobalMap (M : ℝ) (x : C2Kruskal.Coord) : ProductSpace :=
  C2GlobalSphere.oldToProduct (C2Kruskal.efToK M x)

theorem actual_EF_map_return (M : ℝ) (y : C2BorelVolume.Four) :
    nativeGlobalMap M (C2BorelVolume.pack y)=efGlobalMap M (reblock y) := by
  rfl

theorem native_box_inside_regular_window :
    reblock '' C2BorelVolume.productBox ⊆ efProductDomain := by
  rintro _ ⟨y,hy,rfl⟩
  change 0< y.2.1 ∧
    (0< y.2.2.1 ∧ y.2.2.1< Real.pi) ∧
    (-Real.pi< y.2.2.2 ∧ y.2.2.2< Real.pi)
  have hp := Real.pi_pos
  have hp2 : (2:ℝ)<Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  exact ⟨lt_trans (by norm_num) hy.2.1.1,
    ⟨lt_trans (by positivity) hy.2.2.1.1,lt_of_le_of_lt hy.2.2.1.2 (by linarith)⟩,
    ⟨by linarith [hy.2.2.2.1],by linarith [hy.2.2.2.2]⟩⟩

theorem radialGlobalMap_injOn (M : ℝ) (hM : 0< M) :
    InjOn (radialGlobalMap M) radialDomain := by
  intro x hx y hy hxy
  exact radialEF_injOn M hM hx hy (pair.symm.injective hxy)

theorem radialGlobalMap_image (M : ℝ) (hM : 0< M) :
    radialGlobalMap M '' radialDomain=uvEF := by
  rw [radialGlobalMap,image_comp,radialEF_image M hM]
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hw
    exact ⟨pair w,hw,pair.symm_apply_apply w⟩

theorem efGlobalMap_measurable (M : ℝ) : Measurable (efGlobalMap M) :=
  (pair.symm.measurable.comp (radialEF_continuous M).measurable).prodMap
    eulerMap_continuous.measurable

theorem efGlobalMap_injOn (M : ℝ) (hM : 0< M) :
    InjOn (efGlobalMap M) efProductDomain := by
  intro x hx y hy hxy
  exact Prod.ext
    (radialGlobalMap_injOn M hM hx.1 hy.1 (congrArg Prod.fst hxy))
    (eulerMap_injective_regular hx.2 hy.2 (congrArg Prod.snd hxy))

theorem efGlobalMap_image (M : ℝ) (hM : 0< M) :
    efGlobalMap M '' efProductDomain=efGlobalImage := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by rw [←radialGlobalMap_image M hM]; exact ⟨x.1,hx.1,rfl⟩,
      ⟨x.2,hx.2,rfl⟩⟩
  · rintro ⟨hz,hq⟩
    rw [←radialGlobalMap_image M hM] at hz
    rcases hz with ⟨x,hx,hxz⟩
    rcases hq with ⟨w,hw,hwq⟩
    exact ⟨(x,w),⟨hx,hw⟩,Prod.ext hxz hwq⟩

def efProductDensity (z : EFCoordinates) : ℝ≥0∞ :=
  ENNReal.ofReal (z.1.2^2)*sineDensity z.2

theorem efProductDensity_measurable : Measurable efProductDensity := by
  unfold efProductDensity
  exact ((measurable_snd.comp measurable_fst).pow_const 2).ennreal_ofReal.mul
    (sineDensity_measurable.comp measurable_snd)

theorem efProductMeasure_density : efProductMeasure=
    (((volume : Measure Radial).prod (volume : Measure E2)).restrict efProductDomain).withDensity
      efProductDensity := by
  rw [efProductMeasure,radialEFMeasure,eulerMeasure,
    prod_withDensity (by fun_prop) sineDensity_measurable,Measure.prod_restrict]
  rfl

theorem efProductMeasure_support : efProductMeasure.restrict efProductDomain=efProductMeasure := by
  have hD : MeasurableSet efProductDomain :=
    radialDomain_open.measurableSet.prod eulerDomain_open.measurableSet
  rw [efProductMeasure_density,restrict_withDensity hD,
    Measure.restrict_restrict_of_subset (Subset.refl _)]

/- Actual old-coordinate Lebesgue measure with its analytic EF density.
The chosen definition is primitive restriction plus explicit multiplication;
it does not contain a transport endpoint. -/
def fullFourMeasure : Measure C2BorelVolume.Four :=
  (C2BorelVolume.ambientLebesgue.restrict (reblock ⁻¹' efProductDomain)).withDensity
    (efProductDensity ∘ reblock)

theorem fullFour_density (y : C2BorelVolume.Four) :
    efProductDensity (reblock y)=ENNReal.ofReal (y.2.1^2*Real.sin y.2.2.1) := by
  exact (ENNReal.ofReal_mul (sq_nonneg y.2.1)).symm

theorem fullFour_reblock_transport : Measure.map reblock fullFourMeasure=efProductMeasure := by
  have hb : Measure.map reblock
      (C2BorelVolume.ambientLebesgue.restrict (reblock ⁻¹' efProductDomain))=
      ((volume : Measure Radial).prod (volume : Measure E2)).restrict efProductDomain :=
    (reblock_preserving.restrict_preimage
      (radialDomain_open.measurableSet.prod eulerDomain_open.measurableSet)).map_eq
  rw [fullFourMeasure,efProductMeasure_density]
  exact map_weight reblock.measurable hb efProductDensity_measurable

theorem native_box_measurable : MeasurableSet C2BorelVolume.productBox :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))

/-- The accepted native Borel measure is EXACTLY the restriction of the
full analytic EF density here. The original Ioc boundary convention is kept. -/
theorem native_borel_is_full_restriction (m : ℝ → ℝ) :
    C2BorelVolume.borelVolume m=fullFourMeasure.restrict C2BorelVolume.productBox := by
  rw [C2BorelVolume.borelVolume,C2BorelVolume.raw_is_box_restriction,fullFourMeasure,
    restrict_withDensity native_box_measurable,
    Measure.restrict_restrict_of_subset
      (show C2BorelVolume.productBox ⊆ reblock ⁻¹' efProductDomain from
        fun y hy => native_box_inside_regular_window ⟨y,hy,rfl⟩)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem native_box_measurable] with y hy
  rw [C2BorelVolume.density_formula]
  change ENNReal.ofReal (C2BorelVolume.densityReal y)=efProductDensity (reblock y)
  rw [fullFour_density]
  have hθ := (native_box_inside_regular_window ⟨y,hy,rfl⟩).2.1
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  change 0 < Real.sin y.2.2.1 at hs
  simp only [C2BorelVolume.densityReal,abs_of_pos hs,Function.comp_apply]

def nativeBoxProduct : Set EFCoordinates := reblock '' C2BorelVolume.productBox
def nativeBoxImage (M : ℝ) : Set ProductSpace := efGlobalMap M '' nativeBoxProduct

theorem nativeBoxProduct_measurable : MeasurableSet nativeBoxProduct :=
  reblock.measurableSet_image.mpr native_box_measurable
theorem nativeBoxImage_measurable (M : ℝ) (hM : 0< M) : MeasurableSet (nativeBoxImage M) :=
  nativeBoxProduct_measurable.image_of_measurable_injOn (efGlobalMap_measurable M)
    ((efGlobalMap_injOn M hM).mono native_box_inside_regular_window)

theorem native_box_reblock_transport (m : ℝ → ℝ) :
    Measure.map reblock (C2BorelVolume.borelVolume m)=
      efProductMeasure.restrict nativeBoxProduct := by
  rw [native_borel_is_full_restriction,←fullFour_reblock_transport,reblock.restrict_map]
  unfold nativeBoxProduct
  rw [preimage_image_eq _ reblock.injective]

/- A general elementary restriction law. Its hypotheses here are discharged
by the actual injectivity/image/support proofs, not by supplying the desired
EF transport as a proof-carrying record. -/
theorem map_restrict_image_on_support {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {f : A → B}
    {D s : Set A} (hf : Measurable f) (hD : μ.restrict D=μ)
    (hinj : InjOn f D) (hsub : s ⊆ D) (himage : MeasurableSet (f '' s)) :
    Measure.map f (μ.restrict s)=(Measure.map f μ).restrict (f '' s) := by
  rw [Measure.restrict_map hf himage]
  congr 1
  have hset : (f ⁻¹' (f '' s))∩D=s := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,hyx⟩,hx⟩
      have he : y=x := hinj (hsub hy) hx hyx
      simpa only [←he] using hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hsub hx⟩
  calc
    μ.restrict s=μ.restrict ((f ⁻¹' (f '' s))∩D) := by rw [hset]
    _=(μ.restrict D).restrict (f ⁻¹' (f '' s)) :=
      (Measure.restrict_restrict (hf himage)).symm
    _=μ.restrict (f ⁻¹' (f '' s)) := by rw [hD]

theorem nativeBoxImage_subset (M : ℝ) (hM : 0< M) : nativeBoxImage M ⊆ efGlobalImage := by
  rintro _ ⟨z,hz,rfl⟩
  rw [←efGlobalMap_image M hM]
  exact ⟨z,native_box_inside_regular_window hz,rfl⟩

/-- Exact finite native-box return for the genuine analytic stationary target.
This is a measure equality on all measurable target sets, with the accepted
native measure and its Ioc boundary convention, not just the 28/3 mass. -/
theorem native_box_metric_volume_transport (M : ℝ) (hM : 0< M) :
    Measure.map (nativeGlobalMap M) (C2BorelVolume.coordinateVolume (fun _ => M))=
      (spacetimeMeasure M hM).restrict (nativeBoxImage M) := by
  have hm : Measurable (nativeGlobalMap M) := by
    have he : nativeGlobalMap M=(efGlobalMap M)∘reblock∘C2BorelVolume.unpack := rfl
    rw [he]
    exact (efGlobalMap_measurable M).comp
      (reblock.measurable.comp (by unfold C2BorelVolume.unpack; fun_prop))
  have hcomp : nativeGlobalMap M ∘ C2BorelVolume.pack=efGlobalMap M ∘ reblock := by
    funext y
    exact actual_EF_map_return M y
  rw [C2BorelVolume.coordinateVolume,Measure.map_map hm C2BorelVolume.pack_measurable,
    hcomp,←Measure.map_map (efGlobalMap_measurable M) reblock.measurable,
    native_box_reblock_transport]
  have hres : Measure.map (efGlobalMap M) (efProductMeasure.restrict nativeBoxProduct)=
      (Measure.map (efGlobalMap M) efProductMeasure).restrict (nativeBoxImage M) :=
    map_restrict_image_on_support (μ := efProductMeasure) (f := efGlobalMap M)
      (D := efProductDomain) (s := nativeBoxProduct)
      (efGlobalMap_measurable M) efProductMeasure_support (efGlobalMap_injOn M hM)
      native_box_inside_regular_window (nativeBoxImage_measurable M hM)
  rw [hres,ef_global_metric_volume_transport M hM,
    Measure.restrict_restrict_of_subset (nativeBoxImage_subset M hM)]

/-- The native consumer's nonnegative readouts return without an integrability
assumption. It follows from the measure theorem, not a separate scalar match. -/
theorem native_box_nonnegative_readout (M : ℝ) (hM : 0< M)
    (f : ProductSpace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂Measure.map (nativeGlobalMap M)
      (C2BorelVolume.coordinateVolume (fun _ => M)))=
      ∫⁻ z in nativeBoxImage M,f z ∂spacetimeMeasure M hM := by
  rw [native_box_metric_volume_transport M hM]

end SixBirdsQGGR.Continuum.C2EFGlobalVolume
