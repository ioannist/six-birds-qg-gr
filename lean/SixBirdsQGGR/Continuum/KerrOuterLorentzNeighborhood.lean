import SixBirdsQGGR.Continuum.KerrOuterBifurcation

/-! P5064 SOURCE ONLY. Root owns every compiler/axiom check.
Original V2.C2.FAMILY: a DERIVED full-sphere neighborhood with actual
nondegenerate metric and a continuous native timelike orientation.
No target-equivalent structure field, angular-coordinate replacement,
assumed determinant, assumed continuity, or assumed collar endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrOuterLorentzNeighborhood
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition C2KerrOuterBifurcation
variable (P : Parameters)

def angularB (x : KSpace) : ℝ := P.a^2*(1+HH P (rr P x) x.2)
def angularDen (x : KSpace) : ℝ := Sigma P (rr P x) x.2+angularB P x*q x.2
def angularForm (x : KSpace) (w z : Tangent x.2) : ℝ :=
  Sigma P (rr P x) x.2*C2GlobalSphere.round x.2 w z+angularB P x*axial x.2 w*axial x.2 z
def reducedA (x : KSpace) : ℝ :=
  aa P (rr P x) x.2-(cc P (rr P x) x.2)^2*q x.2/angularDen P x
def shiftedAngular (x : KSpace) (X : Fiber x) : Tangent x.2 :=
  X.2+(cc P (rr P x) x.2/angularDen P x*eta x X) • axialVector x.2
def margin (x : KSpace) : ℝ := c0 P (rr P x) x.2+2*reducedA P x*x.1 0*x.1 1

def orientation (x : KSpace) : Fiber x := (angles 1 1,0)
def orientationNorm (x : KSpace) : ℝ := metric P x (orientation x) (orientation x)

theorem angularB_nonnegative (x : KSpace) (hx : x∈collar P) : 0≤ angularB P x := by
  have hr := rr_positive P x hx
  have hSigma := Sigma_positive P _ hr x.2
  have hH : 0< HH P (rr P x) x.2 :=
    div_pos (mul_pos (mul_pos (by norm_num) P.hM) hr) hSigma
  unfold angularB
  positivity

theorem angularDen_positive (x : KSpace) (hx : x∈collar P) : 0< angularDen P x := by
  have hSigma := Sigma_positive P _ (rr_positive P x hx) x.2
  have hq : 0≤ q x.2 := by unfold q; positivity
  have hB := angularB_nonnegative P x hx
  unfold angularDen
  nlinarith

theorem angularForm_positive (x : KSpace) (hx : x∈collar P)
    (w : Tangent x.2) (hw : w≠0) : 0< angularForm P x w w := by
  have hSigma := Sigma_positive P _ (rr_positive P x hx) x.2
  have hn : 0<‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hB := angularB_nonnegative P x hx
  unfold angularForm
  rw [round_positive]
  nlinarith [mul_pos hSigma hn,mul_nonneg hB (sq_nonneg (axial x.2 w))]

/-- Actual angular completion of the square on p-perp. -/
theorem angular_shift (x : KSpace) (w z : Tangent x.2) (b c : ℝ) :
    angularForm P x (w+b • axialVector x.2) (z+c • axialVector x.2)=
      angularForm P x w z+angularDen P x*(b*axial x.2 z+c*axial x.2 w)+
      b*c*angularDen P x*q x.2 := by
  have hw := round_axialVector x.2 w
  have hz := round_axialVector x.2 z
  have hk := round_axialVector x.2 (axialVector x.2)
  rw [axial_axialVector] at hk
  have hw' : C2GlobalSphere.round x.2 w (axialVector x.2)=axial x.2 w := by rw [round_symmetric,hw]
  unfold angularForm angularDen
  simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul,axial_axialVector]
  simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_add,Submodule.coe_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial] at *
  rw [hz,hw',hk]
  ring

/-- The independent metric is a positive angular form plus an explicit
2x2 radial form. No smooth angular frame or determinant is needed. -/
theorem metric_completed_square (x : KSpace) (hx : x∈collar P) (X Y : Fiber x) :
    metric P x X Y=angularForm P x (shiftedAngular P x X) (shiftedAngular P x Y)-
      c0 P (rr P x) x.2*(X.1 0*Y.1 1+X.1 1*Y.1 0)+
      reducedA P x*eta x X*eta x Y := by
  have hd := ne_of_gt (angularDen_positive P x hx)
  unfold shiftedAngular
  rw [angular_shift]
  unfold metric angularForm reducedA angularB
  field_simp [hd]
  <;> ring

/-- Direct kernel calculation for the explicit radial form. -/
theorem radial_kernel (c b u v x y : ℝ) (hc : 0< c) (hm : 0< c+2*b*u*v)
    (h0 : b*v^2*x+(-c-b*u*v)*y=0)
    (h1 : (-c-b*u*v)*x+b*u^2*y=0) : x=0 ∧ y=0 := by
  have hn : c*(c+2*b*u*v)≠0 := ne_of_gt (mul_pos hc hm)
  have hx : c*(c+2*b*u*v)*x=0 := by
    linear_combination (-c-b*u*v)*h1-(b*u^2)*h0
  have hy : c*(c+2*b*u*v)*y=0 := by
    linear_combination (-c-b*u*v)*h0-(b*v^2)*h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left hn,(mul_eq_zero.mp hy).resolve_left hn⟩

/-- Full ACTUAL-fiber nondegeneracy under a concrete scalar inequality,
which is earned uniformly on a neighborhood below. -/
theorem metric_nondegenerate_of_margin (x : KSpace) (hx : x∈collar P)
    (hm : 0< margin P x) (X : Fiber x) (hX : ∀ Y,metric P x X Y=0) : X=0 := by
  have hshift : shiftedAngular P x X=0 := by
    by_contra hne
    have hp := angularForm_positive P x hx (shiftedAngular P x X) hne
    have h := hX (0,shiftedAngular P x X)
    rw [metric_completed_square P x hx] at h
    simp (config := {congrConsts := false}) only [shiftedAngular,eta,PiLp.zero_apply,zero_mul,mul_zero,sub_zero,zero_sub,
      smul_zero,zero_smul,add_zero,zero_add] at h
    change angularForm P x (shiftedAngular P x X) (shiftedAngular P x X)=0 at h
    exact (ne_of_gt hp) h
  have h0 := hX (angles 1 0,0)
  have h1 := hX (angles 0 1,0)
  rw [metric_completed_square P x hx] at h0 h1
  rw [hshift] at h0 h1
  have h0' : reducedA P x*(x.1 1)^2*X.1 0+
      (-c0 P (rr P x) x.2-reducedA P x*x.1 0*x.1 1)*X.1 1=0 := by
    simp (config := {congrConsts := false}) [angularForm,C2GlobalSphere.round,eta,angles] at h0
    linear_combination h0
  have h1' : (-c0 P (rr P x) x.2-reducedA P x*x.1 0*x.1 1)*X.1 0+
      reducedA P x*(x.1 0)^2*X.1 1=0 := by
    simp (config := {congrConsts := false}) [angularForm,C2GlobalSphere.round,eta,angles] at h1
    linear_combination h1
  have hr := radial_kernel _ _ _ _ _ _
    (c0_positive P _ (radius_collar P _ hx).2.1 x.2) hm h0' h1'
  have hw : X.2=0 := by simpa (config := {congrConsts := false}) [shiftedAngular,eta,hr.1,hr.2] using hshift
  apply Prod.ext
  · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [hr.1,hr.2]
  · exact hw

/-- Explicit norm of the requested fixed actual vector. -/
theorem orientationNorm_formula (x : KSpace) : orientationNorm P x=
    -2*c0 P (rr P x) x.2+aa P (rr P x) x.2*(x.1 1-x.1 0)^2 := by
  unfold orientationNorm orientation metric eta
  simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
  ring

/- Corner coefficient continuity is proved directly from the actual radius
and sphere inclusion. It is not assumed from a metric smoothness record. -/
theorem corner_coefficients_continuous (p : Sphere) :
    ContinuousAt (fun x : KSpace => c0 P (rr P x) x.2) (corner p) ∧
    ContinuousAt (fun x : KSpace => aa P (rr P x) x.2) (corner p) ∧
    ContinuousAt (fun x : KSpace => cc P (rr P x) x.2) (corner p) ∧
    ContinuousAt (angularDen P) (corner p) ∧
    ContinuousAt (fun x : KSpace => q x.2) (corner p) := by
  have h0 : Continuous (fun x : KSpace => x.1 0) := (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : KSpace => x.1 1) := (angleProj 1).continuous.comp continuous_fst
  have hs : ContinuousAt productS (corner p) := (h0.mul h1).neg.continuousAt
  have hr : ContinuousAt (rr P) (corner p) := by
    have hbase : productS (corner p)=0 := by simp (config := {congrConsts := false}) [corner,productS,angles]
    have hi : ContinuousAt (radius P) (productS (corner p)) := by
      rw [hbase]
      exact (radius_analytic_zero P).continuousAt
    exact hi.comp hs
  have hz (i : Fin 3) : Continuous (fun x : KSpace => (x.2:E3) i) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  have hSigma : ContinuousAt (fun x : KSpace => Sigma P (rr P x) x.2) (corner p) :=
    (hr.pow 2).add (continuousAt_const.mul ((hz 2).continuousAt.pow 2))
  have hq : ContinuousAt (fun x : KSpace => q x.2) (corner p) :=
    ((hz 0).continuousAt.pow 2).add ((hz 1).continuousAt.pow 2)
  have hR : ContinuousAt (fun x : KSpace => R P (rr P x)) (corner p) :=
    (hr.pow 2).add continuousAt_const
  have hE : ContinuousAt (fun x : KSpace => E P (rr P x)) (corner p) := by
    have hi : ContinuousAt (E P) (rr P (corner p)) := by
      rw [rr_corner]
      exact (E_analytic P _ (radii_order P)).continuousAt
    exact hi.comp hr
  have hkpos := kappa_positive P
  have hRpos := R_positive P (rr P (corner p))
  have hEpos := E_positive P (rr P (corner p))
  have hSigman : Sigma P (rr P (corner p)) p≠0 := by
    rw [rr_corner]
    exact ne_of_gt (Sigma_positive P _ (radii_positive P).2 p)
  have hRn : R P (rr P (corner p))≠0 := ne_of_gt (R_positive P _)
  have hEn : E P (rr P (corner p))≠0 := ne_of_gt (E_positive P _)
  have hk := ne_of_gt (kappa_positive P)
  have hH : ContinuousAt (fun x : KSpace => HH P (rr P x) x.2) (corner p) :=
    (continuousAt_const.mul hr).div hSigma hSigman
  have hB : ContinuousAt (angularB P) (corner p) :=
    continuousAt_const.mul (continuousAt_const.add hH)
  have hDen : ContinuousAt (angularDen P) (corner p) := hSigma.add (hB.mul hq)
  have hL : ContinuousAt (fun x : KSpace => L P x.2) (corner p) :=
    continuousAt_const.sub (continuousAt_const.mul hq)
  have hb : ContinuousAt (fun x : KSpace => b1 P (rr P x)) (corner p) :=
    continuousAt_const.mul (hr.add continuousAt_const)
  have hW : ContinuousAt (fun x : KSpace => W1 P (rr P x) x.2) (corner p) :=
    (((continuousAt_const.mul (hr.sub continuousAt_const)).mul hL).sub
      (hR.mul hb)).div hSigma hSigman
  have hJ : ContinuousAt (fun x : KSpace => J2 P (rr P x) x.2) (corner p) :=
    (hq.div hSigma hSigman).mul ((hb.pow 2).sub
      ((((continuousAt_const.mul hb).mul (hr.sub continuousAt_const)).mul
        (hSigma.add (hR.mul hL))).div (hR.pow 2) (pow_ne_zero 2 hRn)))
  refine ⟨?_,?_,?_,hDen,hq⟩
  · exact (hSigma.mul (hr.sub continuousAt_const)).div
      ((continuousAt_const.mul (hR.pow 2)).mul hE)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk))
        (pow_ne_zero 2 hRn)) hEn)
  · exact hJ.div (continuousAt_const.mul (hE.pow 2))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) (pow_ne_zero 2 hEn))
  · exact hW.div (continuousAt_const.mul hE)
      (mul_ne_zero (mul_ne_zero (by norm_num) hk) hEn)

theorem corner_margin_continuous (p : Sphere) : ContinuousAt (margin P) (corner p) := by
  rcases corner_coefficients_continuous P p with ⟨hc,ha,hcc,hd,hq⟩
  have hdn := ne_of_gt (angularDen_positive P (corner p) (corner_mem P p))
  have hb : ContinuousAt (reducedA P) (corner p) :=
    ha.sub (((hcc.pow 2).mul hq).div hd hdn)
  have h0 := ((angleProj 0).continuous.comp continuous_fst).continuousAt (x:=corner p)
  have h1 := ((angleProj 1).continuous.comp continuous_fst).continuousAt (x:=corner p)
  exact hc.add (((continuousAt_const.mul hb).mul h0).mul h1)

theorem corner_orientationNorm_continuous (p : Sphere) :
    ContinuousAt (orientationNorm P) (corner p) := by
  rcases corner_coefficients_continuous P p with ⟨hc,ha,hcc,hd,hq⟩
  have h0 := ((angleProj 0).continuous.comp continuous_fst).continuousAt (x:=corner p)
  have h1 := ((angleProj 1).continuous.comp continuous_fst).continuousAt (x:=corner p)
  change ContinuousAt (fun x : KSpace => orientationNorm P x) (corner p)
  simp_rw (config := {congrConsts := false}) [orientationNorm_formula]
  exact (continuousAt_const.mul hc).add (ha.mul ((h1.sub h0).pow 2))

def good (x : KSpace) : Prop := x∈collar P ∧ 0< margin P x ∧ orientationNorm P x< 0

theorem good_eventually_corner (p : Sphere) : ∀ᶠ x in 𝓝 (corner p),good P x := by
  have hc : ∀ᶠ x in 𝓝 (corner p),x∈collar P := (collar_open P).mem_nhds (corner_mem P p)
  have hm : 0< margin P (corner p) := by
    unfold margin
    rw [rr_corner]
    simpa (config := {congrConsts := false}) [corner,angles] using c0_positive P _ (radii_order P) p
  have ht : orientationNorm P (corner p)< 0 := corner_timelike P p
  have hme := (corner_margin_continuous P p).tendsto.eventually (Ioi_mem_nhds hm)
  have hte := (corner_orientationNorm_continuous P p).tendsto.eventually (Iio_mem_nhds ht)
  exact hc.and (hme.and hte)

/-- Compactness over the ENTIRE actual sphere earns ONE nonempty radial
neighborhood. No point-dependent radius is promoted to a uniform one. -/
theorem exists_uniform_neighborhood : ∃ δ : ℝ,0< δ ∧
    ∀ z : E2,‖z‖< δ → ∀ p : Sphere,good P (z,p) := by
  have hK : IsCompact (univ : Set Sphere) := isCompact_univ
  have he : ∀ᶠ z : E2 in 𝓝 (0:E2),∀ p : Sphere,good P (z,p) := by
    have h := hK.eventually_forall_of_forall_eventually (x₀:=(0:E2))
      (P:=fun z p => good P (z,p)) (fun p hp => by
        simpa (config := {congrConsts := false}) [corner,Null.angles_zero] using good_eventually_corner P p)
    simpa (config := {congrConsts := false}) using h
  rcases Metric.eventually_nhds_iff.mp he with ⟨δ,hδ,hall⟩
  exact ⟨δ,hδ,fun z hz p => hall (by simpa (config := {congrConsts := false}) using hz) p⟩

def neighborhoodSize : ℝ := Classical.choose (exists_uniform_neighborhood P)
theorem neighborhoodSize_positive : 0< neighborhoodSize P :=
  (Classical.choose_spec (exists_uniform_neighborhood P)).1
def neighborhood : Set KSpace := {x | ‖x.1‖< neighborhoodSize P}
theorem neighborhood_open : IsOpen (neighborhood P) :=
  isOpen_lt (continuous_fst.norm) continuous_const

theorem neighborhood_good (x : KSpace) (hx : x∈neighborhood P) : good P x :=
  (Classical.choose_spec (exists_uniform_neighborhood P)).2 x.1 hx x.2

theorem whole_corner_in_neighborhood (p : Sphere) : corner p∈neighborhood P := by
  simpa (config := {congrConsts := false}) [neighborhood,corner,Null.angles_zero] using neighborhoodSize_positive P

theorem neighborhood_nonempty : (neighborhood P).Nonempty :=
  ⟨corner north,whole_corner_in_neighborhood P north⟩

theorem neighborhood_subset_collar : neighborhood P⊆collar P :=
  fun x hx => (neighborhood_good P x hx).1

theorem neighborhood_nondegenerate (x : KSpace) (hx : x∈neighborhood P)
    (X : Fiber x) (hX : ∀ Y,metric P x X Y=0) : X=0 :=
  metric_nondegenerate_of_margin P x (neighborhood_good P x hx).1
    (neighborhood_good P x hx).2.1 X hX

theorem neighborhood_native_nondegenerate (x : KSpace) (hx : x∈neighborhood P)
    (X : TangentSpace ProductModel x)
    (hX : ∀ Y : TangentSpace ProductModel x,
      metric P x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)=0) : X=0 := by
  have h := neighborhood_nondegenerate P x hx (actualProductTangentEquiv x X)
    (fun Z => by simpa (config := {congrConsts := false}) using hX ((actualProductTangentEquiv x).symm Z))
  exact (actualProductTangentEquiv x).injective (by simpa (config := {congrConsts := false}) using h)

theorem neighborhood_orientation_timelike (x : KSpace) (hx : x∈neighborhood P) :
    metric P x (orientation x) (orientation x)< 0 := (neighborhood_good P x hx).2.2

/- Continuity is in the ACTUAL native tangent bundle topology. The sphere
component is its genuine zero section, not a selected angular frame. -/
def nativeOrientation (x : KSpace) : TangentSpace ProductModel x := (angles 1 1,0)
def nativeOrientationSection (x : KSpace) : TangentBundle ProductModel KSpace :=
  ⟨x,nativeOrientation x⟩

theorem nativeOrientation_return (x : KSpace) :
    actualProductTangentEquiv x (nativeOrientation x)=orientation x := by
  change (angles 1 1,manifoldTangentEquiv x.2 0)=(angles 1 1,0)
  rw [map_zero]

theorem nativeOrientationSection_continuous : Continuous nativeOrientationSection := by
  let rad : KSpace → TangentBundle 𝓘(ℝ,E2) E2 :=
    fun x => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm (x.1,angles 1 1)
  let ang : KSpace → TangentBundle (𝓡 2) Sphere := fun x => ⟨x.2,0⟩
  have hr : Continuous rad :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have ha : Continuous ang := by
    let sphereTangents : Sphere → Type := fun q => TangentSpace (𝓡 2) q
    have hz : Continuous (Bundle.zeroSection E2 sphereTangents) :=
      (Bundle.contMDiff_zeroSection (𝕜:=ℝ) (B:=Sphere) (F:=E2)
        (E:=sphereTangents) (IB:=𝓡 2) (n:=∞)).continuous
    exact hz.comp continuous_snd
  have hi : Continuous (equivTangentBundleProd 𝓘(ℝ,E2) E2 (𝓡 2) Sphere).symm :=
    (contMDiff_equivTangentBundleProd_symm (I:=𝓘(ℝ,E2)) (I':=𝓡 2) (n:=∞)).continuous
  exact hi.comp (hr.prodMk ha)

theorem neighborhood_nativeOrientation_continuous :
    Continuous (fun x : neighborhood P => nativeOrientationSection x.1) :=
  nativeOrientationSection_continuous.comp continuous_subtype_val

theorem neighborhood_native_orientation_timelike (x : KSpace) (hx : x∈neighborhood P) :
    metric P x (actualProductTangentEquiv x (nativeOrientation x))
      (actualProductTangentEquiv x (nativeOrientation x))< 0 := by
  rw [nativeOrientation_return]
  exact neighborhood_orientation_timelike P x hx

end SixBirdsQGGR.Continuum.C2KerrOuterLorentzNeighborhood

end
