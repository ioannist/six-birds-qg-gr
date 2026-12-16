import SixBirdsQGGR.Continuum.GlobalNativeRadialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Cauchy

/-!
P5403, ORIGINAL V2.C2.FAMILY. Source construction; UNCOMPILED/UNCOUNTED.
Four construction bodies: actual connected nonroot EF retention; actual native
nonroot/nonring uniform retained tail; actual full-sphere native EF velocity
reconstruction; actual native nonroot/nonring source POSITION endpoint.
These are proof-source candidates, not checked/accepted completion evidence.
No supplied tag/retention/bounded-derivative/first-integral certificate is used.
No pending P5381/P5391/P5392/P5393 source is imported. Root owns compilation.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2NonrootNativeEndpoint
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2GlobalNativeRadialBounds (latitude globalSigma)
open C2GlobalCarterQuadraticIntegral (globalK nativeEnergy angularVector)

variable (P : C2KerrCornerAttachment.Parameters)
private abbrev regularParams := C2KerrPuncturedCollarEmbeddings.regularParameters

private def efRange (incoming : Bool) (sheet : Sheet) : Set (Attached P) :=
  Set.range (embedding P (.ef (incoming,sheet)))

private theorem efRange_open (incoming : Bool) (sheet : Sheet) :
    IsOpen (efRange P incoming sheet) := (embedding_open P _).isOpen_range

private theorem efRange_target (incoming : Bool) (sheet : Sheet) :
    efRange P incoming sheet=(parameter P (.ef (incoming,sheet))).target :=
  (parameter_target P _).symm

/- Distinct same-sign sheets cannot be partners. This is the actual quotient
kernel, including singleton root orbits; no arbitrary discrete tag is added. -/
private theorem efRange_disjoint (incoming : Bool) (s t : Sheet) (hst : s≠t) :
    Disjoint (efRange P incoming s) (efRange P incoming t) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  have hq : chartInto (regularParams P) (incoming,s) x=
      chartInto (regularParams P) (incoming,t) y :=
    old_injective P (hx.trans hy.symm)
  rcases (QuotientTopology.kernelRelation_fiber_mem (regularParams P)
      (incoming,s) (incoming,t) x y).mp hq with h | ⟨b,hb,_,_⟩
  · exact hst (congrArg Prod.snd h.1)
  · have hi := congrArg Prod.fst hb
    cases incoming <;> simp (config := {congrConsts := false}) [other] at hi

/- Every nonroot actual point has a representative of EITHER prescribed
sign. Corners are excluded by their literal radius, not by chart selection. -/
private theorem nonroot_ef_coverage (incoming : Bool) (z : Attached P)
    (hp : attachedRadius P z≠rp P.M P.a)
    (hm : attachedRadius P z≠rm P.M P.a) :
    ∃ sheet : Sheet,z∈efRange P incoming sheet := by
  cases z with
  | inr tp =>
    rcases tp with ⟨⟨inner,k⟩,p⟩
    cases inner
    · exact False.elim (hp rfl)
    · exact False.elim (hm rfl)
  | inl q =>
    obtain ⟨c,x,hx⟩ := chartInto_cover (regularParams P) q
    have hr : x.val.1 1=attachedRadius P (Sum.inl q) := by
      change x.val.1 1=C2KerrAttachedHausdorff.oldRadius P q
      rw [←hx,C2KerrAttachedHausdorff.oldRadius_chart]
    by_cases hi : c.1=incoming
    · refine ⟨c.2,x,?_⟩
      have hc : (incoming,c.2)=c := Prod.ext hi.symm rfl
      change old P (chartInto (regularParams P) (incoming,c.2) x)=Sum.inl q
      rw [hc,hx]
      rfl
    · have hD : Delta P.M P.a (x.val.1 1)≠0 := by
        rw [hr,Delta_factor P.M P.a _ P.hsub]
        exact mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hm)
      let b := classify (regularParams P) (x.val.1 1)
      have hb : x∈blockDomain (regularParams P) b := classify_mem (regularParams P) x hD
      have ho : (other b c).1=incoming := by
        change Bool.not c.1=incoming
        cases hc : c.1 <;> cases incoming <;> simp_all (config := {congrConsts := false})
      let y := coordinateChange (regularParams P) c (other b c) x
      refine ⟨(other b c).2,y,?_⟩
      have hc : (incoming,(other b c).2)=other b c := Prod.ext ho.symm rfl
      change old P (chartInto (regularParams P) (incoming,(other b c).2) y)=Sum.inl q
      rw [hc]
      change old P (chartInto (regularParams P) (other b c)
        (coordinateChange (regularParams P) c (other b c) x))=Sum.inl q
      rw [←chartInto_edge (regularParams P) b c x hb,hx]
      rfl

/-- Return 1. Actual all-integer-label stabilization, for EITHER chosen EF
sign, on any connected actual curve segment avoiding BOTH root levels.
Only ordinary continuity and connectedness are needed. In particular the
statement includes negative radius, regular r=0, and every sphere pole. -/
theorem actual_connected_nonroot_ef_retention
    {T : Type*} [TopologicalSpace T] (δ : T → Attached P) (S : Set T)
    (hS : IsConnected S) (hδ : ContinuousOn δ S)
    (hroots : ∀ t∈S,attachedRadius P (δ t)≠rp P.M P.a ∧
      attachedRadius P (δ t)≠rm P.M P.a) (incoming : Bool) :
    ∃ sheet : Sheet,∀ t∈S,δ t∈(parameter P (.ef (incoming,sheet))).target := by
  obtain ⟨t0,ht0⟩ := hS.nonempty
  obtain ⟨s,hs⟩ := nonroot_ef_coverage P incoming (δ t0)
    (hroots t0 ht0).1 (hroots t0 ht0).2
  let U := efRange P incoming s
  let V : Set (Attached P) := ⋃ j : Sheet,⋃ (_ : j≠s),efRange P incoming j
  have hU : IsOpen U := efRange_open P incoming s
  have hV : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => efRange_open P incoming j
  have hUV : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro z hzu hzv
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hzv
    obtain ⟨hjs,hzj⟩ := Set.mem_iUnion.mp hj
    exact Set.disjoint_left.mp (efRange_disjoint P incoming s j hjs.symm) hzu hzj
  have hcover : δ '' S⊆U∪V := by
    rintro z ⟨t,ht,rfl⟩
    obtain ⟨j,hj⟩ := nonroot_ef_coverage P incoming (δ t)
      (hroots t ht).1 (hroots t ht).2
    by_cases hjs : j=s
    · subst j; exact Or.inl hj
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hjs,hj⟩⟩)
  have hretain : δ '' S⊆U :=
    (hS.isPreconnected.image δ hδ).subset_left_of_subset_union hU hV hUV hcover
      ⟨δ t0,⟨⟨t0,ht0,rfl⟩,hs⟩⟩
  refine ⟨s,fun t ht => ?_⟩
  rw [←efRange_target]
  exact hretain ⟨t,ht,rfl⟩

/-- Return 2. On the SAME actual ordinary open-domain native C2 curve,
joint scalar nonroot/nonring CASE limits earn one complete-sphere EF tail
of EITHER prescribed sign and uniform positive Sigma/|Delta| margins.
No actual point/sphere/time/azimuth/tag limit or retention field is an input.
Affinity is unnecessary for this topological/continuous part of the branch. -/
theorem actual_native_nonroot_nonring_tail
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (base tau rStar zStar : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J)
    (hr : Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] tau) (𝓝 rStar))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] tau) (𝓝 zStar))
    (hSigma : 0<rStar^2+P.a^2*zStar^2)
    (hp : rStar≠rp P.M P.a) (hm : rStar≠rm P.M P.a) (incoming : Bool) :
    ∃ t0 : ℝ,base≤t0 ∧ t0<tau ∧ ∃ sheet : Sheet,∃ c C : ℝ,0<c ∧ 0<C ∧
      ∀ t∈Ico t0 tau,
        δ t∈(parameter P (.ef (incoming,sheet))).target ∧
        c≤globalSigma P (δ t) ∧ c≤ |Delta P.M P.a (attachedRadius P (δ t))| ∧
        |attachedRadius P (δ t)|≤C := by
  let sigmaStar := rStar^2+P.a^2*zStar^2
  let deltaStar := Delta P.M P.a rStar
  have hd0 : deltaStar≠0 := by
    dsimp only [deltaStar]
    rw [Delta_factor P.M P.a rStar P.hsub]
    exact mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hm)
  let c := min (sigmaStar/2) (|deltaStar|/2)
  have hc : 0<c := lt_min (by dsimp only [sigmaStar]; linarith)
    (by have := abs_pos.mpr hd0; linarith)
  have hcS : c<sigmaStar := lt_of_le_of_lt (min_le_left _ _) (by dsimp only [sigmaStar]; linarith)
  have hcD : c< |deltaStar| := lt_of_le_of_lt (min_le_right _ _) (by have := abs_pos.mpr hd0; linarith)
  have hslim : Tendsto (fun t => globalSigma P (δ t)) (𝓝[<] tau) (𝓝 sigmaStar) := by
    exact (hr.pow 2).add (tendsto_const_nhds.mul (hz.pow 2))
  have hdlim : Tendsto (fun t => Delta P.M P.a (attachedRadius P (δ t)))
      (𝓝[<] tau) (𝓝 deltaStar) := by
    exact ((hr.pow 2).sub (tendsto_const_nhds.mul hr)).add tendsto_const_nhds
  have hevent : ∀ᶠ t in 𝓝[<] tau,
      c<globalSigma P (δ t) ∧ c< |Delta P.M P.a (attachedRadius P (δ t))| ∧
      |attachedRadius P (δ t)|< |rStar|+1 := by
    filter_upwards [hslim.eventually (Ioi_mem_nhds hcS),
      hdlim.abs.eventually (Ioi_mem_nhds hcD),
      hr.abs.eventually (Iio_mem_nhds (show |rStar|< |rStar|+1 by linarith))] with t hs hd hbound
    exact ⟨hs,hd,hbound⟩
  obtain ⟨l,hl,htail⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hevent
  let t0 := max base l
  have ht0 : t0<tau := max_lt hbt hl
  have hsub : Ico t0 tau⊆Ico base tau := fun t ht => ⟨le_trans (le_max_left _ _) ht.1,ht.2⟩
  have htail' : ∀ t∈Ico t0 tau,
      c<globalSigma P (δ t) ∧ c< |Delta P.M P.a (attachedRadius P (δ t))| ∧
      |attachedRadius P (δ t)|< |rStar|+1 := by
    intro t ht
    exact htail ⟨le_trans (le_max_right _ _) ht.1,ht.2⟩
  have hroots : ∀ t∈Ico t0 tau,attachedRadius P (δ t)≠rp P.M P.a ∧
      attachedRadius P (δ t)≠rm P.M P.a := by
    intro t ht
    have hd : Delta P.M P.a (attachedRadius P (δ t))≠0 := by
      exact abs_pos.mp (lt_trans hc (htail' t ht).2.1)
    rw [Delta_factor P.M P.a _ P.hsub] at hd
    exact ⟨sub_ne_zero.mp (mul_ne_zero_iff.mp hd).1,
      sub_ne_zero.mp (mul_ne_zero_iff.mp hd).2⟩
  obtain ⟨sheet,hsheet⟩ := actual_connected_nonroot_ef_retention P δ (Ico t0 tau)
    (isConnected_Ico ht0) (hδ.continuousOn.mono (hsub.trans hpre)) hroots incoming
  refine ⟨t0,le_max_left _ _,ht0,sheet,c,|rStar|+1,hc,by positivity,?_⟩
  intro t ht
  exact ⟨hsheet t ht,(htail' t ht).1.le,(htail' t ht).2.1.le,(htail' t ht).2.2.le⟩

private theorem fiber_reconstruction (c : Chart) (x : Space) (hx : x∈regularSet (regularParams P))
    (X : Fiber x) :
    let S := rhoSq P.a x
    let A := X.1 0-P.a*axial x.2 X.2
    let W := angularVector P.a S x X (-P.a*X.1 0)
    Delta P.M P.a (x.1 1)*A=
      S*(-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0))-
        P.a*axial x.2 W+chartSign c*S*X.1 1 := by
  dsimp only
  let S := rhoSq P.a x
  let H := kerrH P.M P.a x
  let A := X.1 0-P.a*axial x.2 X.2
  have hE : -signedKerr (chartSign c) P.M P.a x X (angles 1 0,0)=
      X.1 0-H*A-chartSign c*X.1 1 := by
    dsimp only [signedKerr,H,A]
    simp (config := {congrConsts := false}) [angles,map_zero,C2GlobalSphere.round]
    ring
  have hW : axial x.2 (angularVector P.a S x X (-P.a*X.1 0))=
      S*axial x.2 X.2-P.a*A*q x.2 := by
    dsimp only [angularVector]
    simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul,axial_axialVector]
    dsimp only [A]
    ring
  have hsum : S+P.a^2*q x.2=(x.1 1)^2+P.a^2 := by
    dsimp only [S,rhoSq]
    rw [q_eq]
    ring
  have hSH : S*H=2*P.M*x.1 1 := by
    dsimp only [S,H,kerrH]
    field_simp [ne_of_gt (show 0<rhoSq P.a x from hx)] <;> ring
  have hD : Delta P.M P.a (x.1 1)=S+P.a^2*q x.2-S*H := by
    rw [hsum,hSH]
    unfold Delta
    ring
  change Delta P.M P.a (x.1 1)*A=S*(-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0))-
    P.a*axial x.2 (angularVector P.a S x X (-P.a*X.1 0))+chartSign c*S*X.1 1
  rw [hE,hW,hD]
  dsimp only [A]
  ring

/-- Return 3. Native full-tangent EF reconstruction without a polar angle.
Energy and K are the ACTUAL global readouts, and V is the actual parameter
differential of an arbitrary native tangent. No Phi/sin(theta) division or
radial-sign choice occurs; the identities even hold at either root.
On the retained tail Return 2 supplies the positive divisors needed to
turn these identities into actual time/sphere derivative bounds. -/
theorem actual_native_ef_pole_free_reconstruction (c : Chart) (x : Space)
    (hx : x∈(parameter P (.ef c)).source) (Y : Native x) :
    let X := actualProductTangentEquiv x Y
    let V := mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y
    let S := rhoSq P.a x
    let A := X.1 0-P.a*axial x.2 X.2
    let W := angularVector P.a S x X (-P.a*X.1 0)
    Delta P.M P.a (x.1 1)*A=
      S*nativeEnergy P (parameter P (.ef c) x) V-P.a*axial x.2 W+chartSign c*S*X.1 1 ∧
    C2GlobalSphere.round x.2 W W=globalK P (parameter P (.ef c) x) V V+
      P.a^2*(x.2:E3) 2^2*metric P (parameter P (.ef c) x) V V ∧
    S • X.2=W+(P.a*A) • axialVector x.2 := by
  dsimp only
  have hreg : x∈regularSet (regularParams P) := by rwa [parameter_source] at hx
  have he : nativeEnergy P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)=
      -signedKerr (chartSign c) P.M P.a x (actualProductTangentEquiv x Y) (angles 1 0,0) := by
    unfold nativeEnergy
    rw [C2KerrAttachedTimeFlow.generator_oldEF P c x hreg,oldEF_metric_return P c x hreg]
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact fiber_reconstruction P c x hreg (actualProductTangentEquiv x Y)
  · rw [(C2GlobalCarterQuadraticIntegral.actual_global_carter_return P).2.1 (.ef c) x hx Y Y,
      oldEF_metric_return P c x hreg]
    dsimp only [C2GlobalCarterQuadraticIntegral.localK,
      C2GlobalCarterQuadraticIntegral.fiberK,C2GlobalCarterQuadraticIntegral.angularPair,
      C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
      C2GlobalCarterQuadraticIntegral.angularShift,fiberMetric,rhoSq]
    ring
  · dsimp only [angularVector]
    module

private theorem axial_norm_bounds (p : Sphere) :
    ‖axialVector p‖≤1 ∧ ∀ w : Tangent p,|axial p w|≤‖w‖ := by
  have hξ : ‖axialVector p‖^2=q p := by
    rw [←real_inner_self_eq_norm_sq]
    exact (round_axialVector p (axialVector p)).trans (axial_axialVector p)
  have hq : q p≤1 := by rw [q_eq]; nlinarith [sq_nonneg ((p:E3) 2)]
  have hn : ‖axialVector p‖≤1 := by nlinarith [norm_nonneg (axialVector p)]
  refine ⟨hn,fun w => ?_⟩
  calc
    |axial p w|=|inner ℝ (axialVector p:E3) (w:E3)| := by rw [←round_axialVector]; rfl
    _ ≤ ‖axialVector p‖*‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ 1*‖w‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg w)
    _ = ‖w‖ := one_mul _

/- Uniform fiber estimate, kept internal. Its readout hypotheses are later
EARNED from actual closed conservation and the actual global radial square.
It is not an endpoint theorem with a supplied speed certificate. -/
private theorem fiber_speed_bound
    (c0 Smax Br Eb Kb Mb : ℝ) (hc0 : 0<c0) (hSmax : 0≤Smax)
    (hBr : 0≤Br) (hEb : 0≤Eb) (hKb : 0≤Kb) (hMb : 0≤Mb)
    (c : Chart) (x : Space) (hx : x∈(parameter P (.ef c)).source) (Y : Native x)
    (hSlo : c0≤rhoSq P.a x) (hShi : rhoSq P.a x≤Smax)
    (hr : |(actualProductTangentEquiv x Y).1 1|≤Br)
    (he : |nativeEnergy P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)|≤Eb)
    (hk : |globalK P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)|≤Kb)
    (hm : |metric P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)|≤Mb)
    (hd : c0≤ |Delta P.M P.a (x.1 1)|) :
    let Bw := Kb+P.a^2*Mb+1
    let Ba := (Smax*Eb+|P.a| *Bw+Smax*Br)/c0
    let Bs := (Bw+|P.a| *Ba)/c0
    ‖fiberEmbed x (actualProductTangentEquiv x Y)‖≤Ba+|P.a| *Bs+Br+Bs := by
  let X := actualProductTangentEquiv x Y
  let S := rhoSq P.a x
  let A := X.1 0-P.a*axial x.2 X.2
  let W := angularVector P.a S x X (-P.a*X.1 0)
  let Bw := Kb+P.a^2*Mb+1
  let Ba := (Smax*Eb+|P.a| *Bw+Smax*Br)/c0
  let Bs := (Bw+|P.a| *Ba)/c0
  have hBw : 0≤Bw := by dsimp only [Bw]; positivity
  have hBa : 0≤Ba := by dsimp only [Ba]; positivity
  have hBs : 0≤Bs := by dsimp only [Bs]; positivity
  have hS : 0<S := lt_of_lt_of_le hc0 hSlo
  have hid := actual_native_ef_pole_free_reconstruction P c x hx Y
  change Delta P.M P.a (x.1 1)*A=S*nativeEnergy P (parameter P (.ef c) x)
    (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)-
      P.a*axial x.2 W+chartSign c*S*X.1 1 ∧
    C2GlobalSphere.round x.2 W W=globalK P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)+
      P.a^2*(x.2:E3) 2^2*metric P (parameter P (.ef c) x)
        (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
        (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y) ∧
    S • X.2=W+(P.a*A) • axialVector x.2 at hid
  have hz2 : (x.2:E3) 2^2≤1 := by
    have hp := pole_inner x.2
    rw [inner_coordinates] at hp
    nlinarith [sq_nonneg ((x.2:E3) 0),sq_nonneg ((x.2:E3) 1)]
  have hcoef : 0≤P.a^2*(x.2:E3) 2^2 := by positivity
  have hcoef' : P.a^2*(x.2:E3) 2^2≤P.a^2 := by
    simpa (config := {congrConsts := false}) only [mul_one] using mul_le_mul_of_nonneg_left hz2 (sq_nonneg P.a)
  have hw2 : ‖W‖^2≤Kb+P.a^2*Mb := by
    rw [←real_inner_self_eq_norm_sq]
    change C2GlobalSphere.round x.2 W W≤_
    rw [hid.2.1]
    exact add_le_add ((le_abs_self _).trans hk)
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) hcoef).trans
        (mul_le_mul_of_nonneg_right hcoef' hMb))
  have hw : ‖W‖≤Bw := by
    have hnon : 0≤Kb+P.a^2*Mb := by positivity
    dsimp only [Bw]
    nlinarith only [hw2,norm_nonneg W,sq_nonneg (Kb+P.a^2*Mb)]
  have hξ := axial_norm_bounds x.2
  have hsign : |chartSign c|=1 := by
    cases hb : c.1 <;> norm_num [chartSign,hb]
  have hsub (u v : ℝ) : |u-v|≤|u|+|v| := by
    simpa (config := {congrConsts := false}) only [sub_zero,zero_sub,abs_neg] using
      (abs_sub_le u (0:ℝ) v)
  have haProd : |Delta P.M P.a (x.1 1)| *|A|≤Smax*Eb+|P.a| *Bw+Smax*Br := by
    calc
      |Delta P.M P.a (x.1 1)| *|A|=|Delta P.M P.a (x.1 1)*A| := (abs_mul _ _).symm
      _ = |S*nativeEnergy P (parameter P (.ef c) x)
          (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)-
          P.a*axial x.2 W+chartSign c*S*X.1 1| := congrArg abs hid.1
      _ ≤ |S*nativeEnergy P (parameter P (.ef c) x)
          (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)|+
          |P.a*axial x.2 W|+|chartSign c*S*X.1 1| :=
        (abs_add_le _ _).trans (add_le_add (hsub _ _) le_rfl)
      _ = S*|nativeEnergy P (parameter P (.ef c) x)
          (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)|+
          |P.a| *|axial x.2 W|+S*|X.1 1| := by
        simp (config := {congrConsts := false}) only [abs_mul,hsign,abs_of_pos hS,one_mul]
      _ ≤ Smax*Eb+|P.a| *Bw+Smax*Br := by
        exact add_le_add
          (add_le_add (mul_le_mul hShi he (abs_nonneg _) hSmax)
            (mul_le_mul_of_nonneg_left ((hξ.2 W).trans hw) (abs_nonneg P.a)))
          (mul_le_mul hShi hr (abs_nonneg _) hSmax)
  have ha : |A|≤Ba := by
    apply (le_div_iff₀ hc0).mpr
    calc
      |A| *c0=c0*|A| := mul_comm _ _
      _ ≤ |Delta P.M P.a (x.1 1)| *|A| := mul_le_mul_of_nonneg_right hd (abs_nonneg A)
      _ ≤ _ := haProd
  have hsProd : S*‖X.2‖≤Bw+|P.a| *Ba := by
    calc
      S*‖X.2‖=‖S • X.2‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hS]
      _ = ‖W+(P.a*A) • axialVector x.2‖ := congrArg norm hid.2.2
      _ ≤ ‖W‖+‖(P.a*A) • axialVector x.2‖ := norm_add_le _ _
      _ ≤ Bw+|P.a| *Ba := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul]
        apply add_le_add hw
        calc
          |P.a| *|A| *‖axialVector x.2‖ ≤ |P.a| *|A| *1 :=
            mul_le_mul_of_nonneg_left hξ.1 (mul_nonneg (abs_nonneg P.a) (abs_nonneg A))
          _ ≤ |P.a| *Ba := by
            simpa (config := {congrConsts := false}) only [mul_one] using
              mul_le_mul_of_nonneg_left ha (abs_nonneg P.a)
  have hs : ‖X.2‖≤Bs := by
    apply (le_div_iff₀ hc0).mpr
    calc
      ‖X.2‖*c0=c0*‖X.2‖ := mul_comm _ _
      _ ≤ S*‖X.2‖ := mul_le_mul_of_nonneg_right hSlo (norm_nonneg X.2)
      _ ≤ Bw+|P.a| *Ba := hsProd
  have hu : |X.1 0|≤Ba+|P.a| *Bs := by
    have huEq : X.1 0=A+P.a*axial x.2 X.2 := by dsimp only [A]; ring
    rw [huEq]
    calc
      |A+P.a*axial x.2 X.2|≤ |A|+|P.a*axial x.2 X.2| := abs_add_le _ _
      _ ≤ Ba+|P.a| *Bs := by
        rw [abs_mul]
        exact add_le_add ha
          (mul_le_mul_of_nonneg_left ((hξ.2 X.2).trans hs) (abs_nonneg P.a))
  have hE2 : ‖X.1‖≤ |X.1 0|+|X.1 1| := by
    have he2 : ‖X.1‖^2=(X.1 0)^2+(X.1 1)^2 := by
      simp (config := {congrConsts := false}) [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    nlinarith only [he2,norm_nonneg X.1,abs_nonneg (X.1 0),abs_nonneg (X.1 1),
      sq_abs (X.1 0),sq_abs (X.1 1),mul_nonneg (abs_nonneg (X.1 0)) (abs_nonneg (X.1 1))]
  change max ‖X.1‖ ‖(X.2:E3)‖≤Ba+|P.a| *Bs+Br+Bs
  exact max_le (by linarith only [hE2,hu,hr,hBs])
    (by change ‖X.2‖≤_; linarith only [hs,hBa,hBr,mul_nonneg (abs_nonneg P.a) hBs])

private theorem lipschitz_left_limit {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℝ → F) (l tau : ℝ) (hlt : l<tau) (D : NNReal)
    (hf : LipschitzOnWith D f (Ico l tau)) :
    ∃ y : F,Tendsto f (𝓝[<] tau) (𝓝 y) := by
  have hS : Ico l tau∈𝓝[<] tau :=
    mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨l,hlt,Subset.rfl⟩
  have hC : Cauchy (𝓝[<] tau) := cauchy_nhds.mono nhdsWithin_le_nhds
  have hprod : (𝓝[<] tau) ×ˢ (𝓝[<] tau)≤𝓟 (Ico l tau ×ˢ Ico l tau) := by
    rw [←Filter.prod_principal_principal]
    exact Filter.prod_mono (Filter.le_principal_iff.mpr hS) (Filter.le_principal_iff.mpr hS)
  apply cauchy_map_iff_exists_tendsto.mp
  exact cauchy_map_iff'.mpr
    (hf.uniformContinuousOn.mono_left (le_inf hC.2 hprod))

open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2NativeNoetherConstants (nativeVelocity)

/-- Return 4. The actual source POSITION endpoint in the NONROOT/NONRING
branch on the unchanged Attached P. Native velocity is actual mfderiv-at-1;
all containing native charts are affine on the OPEN ordinary time domain.
The only endpoint premises are the two scalar CASE limits, positive limiting
Sigma, and inequality with BOTH physical root radii. Time, full sphere,
integer tag, derivative bounds, and the source point are earned internally.
No radial-sign restriction, affine normalization or velocity limit is used. -/
theorem actual_native_nonroot_nonring_endpoint
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau rStar zStar : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J)
    (hr : Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] tau) (𝓝 rStar))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] tau) (𝓝 zStar))
    (hSigma : 0<rStar^2+P.a^2*zStar^2)
    (hp : rStar≠rp P.M P.a) (hm : rStar≠rm P.M P.a) :
    ∃ x : Attached P,Tendsto δ (𝓝[<] tau) (𝓝 x) := by
  obtain ⟨t0,hbase,ht0,sheet,c,R,hc,hR,htail⟩ :=
    actual_native_nonroot_nonring_tail P δ J hJ hδ base tau rStar zStar hbt hpre
      hr hz hSigma hp hm true
  let chart : Chart := (true,sheet)
  let e := parameter P (.ef chart)
  let q : ℝ → Space := e.symm ∘ δ
  let f : ℝ → Ambient := nativeEmbed ∘ q
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let K := C2GlobalCarterQuadraticIntegral.nativeKReadout P δ base
  let Q := C2GlobalCarterQuadraticIntegral.nativeQReadout P δ base
  have hT : Ico t0 tau⊆Ico base tau := fun t ht => ⟨le_trans hbase ht.1,ht.2⟩
  have hpoint : ∀ t∈Ico t0 tau,e (q t)=δ t :=
    fun t ht => e.right_inv (htail t ht).1
  have hsource : ∀ t∈Ico t0 tau,q t∈e.source :=
    fun t ht => e.map_target (htail t ht).1
  have hmd : ∀ t∈Ico t0 tau,MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t := by
    intro t ht
    exact (hδ.contMDiffAt (hJ.mem_nhds (hpre (hT ht)))).mdifferentiableAt (by norm_num)
  have hqd : ∀ t∈Ico t0 tau,MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel q t := by
    intro t ht
    exact ((parameter_inverse_analyticAt P (.ef chart) (δ t) (htail t ht).1).mdifferentiableAt (by simp)).comp t (hmd t ht)
  have hpush : ∀ t∈Ico t0 tau,
      mfderiv ProductModel ProductModel e (q t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1)=nativeVelocity P δ t := by
    intro t ht
    have heq : e ∘ q=ᶠ[𝓝 t] δ := by
      filter_upwards [(hmd t ht).continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (htail t ht).1)] with u hu
      exact e.right_inv hu
    rw [←mfderiv_comp_apply t
      ((parameter_analyticAt P (.ef chart) (q t) (hsource t ht)).mdifferentiableAt (by simp))
      (hqd t ht),heq.mfderiv_eq]
    rfl
  have hconst : ∀ t∈Ico t0 tau,
      C2NativeNoetherConstants.massSquared P δ t=μ ∧
      C2NativeNoetherConstants.energy P δ t=E ∧
      C2NativeNoetherConstants.axialMomentum P δ t=Φ ∧
      C2GlobalCarterQuadraticIntegral.nativeKReadout P δ t=K ∧
      C2GlobalCarterQuadraticIntegral.nativeQReadout P δ t=Q := by
    intro t ht
    have hbt' : base≤t := (hT ht).1
    have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,lt_of_le_of_lt hu.2 ht.2⟩
    have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
      base t base (left_mem_Icc.mpr hbt') hclosed t (right_mem_Icc.mpr hbt')
    have hk := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
      P δ J hJ hδ haff base t base (left_mem_Icc.mpr hbt') hclosed t (right_mem_Icc.mpr hbt')
    exact ⟨hn.1,hn.2.1,hn.2.2,hk.1,hk.2⟩
  have hpotcont : Continuous (C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q) := by
    unfold C2KerrSeparatedPotentials.radialPotential Delta
    fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (hpotcont.continuousOn
    : ContinuousOn (C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q) (Icc (-R) R))
  let Br := (|B|+1)/c
  let Smax := R^2+P.a^2+1
  let Bw := |K|+P.a^2*|μ|+1
  let Ba := (Smax*|E|+|P.a| *Bw+Smax*Br)/c
  let Bs := (Bw+|P.a| *Ba)/c
  let D := Ba+|P.a| *Bs+Br+Bs
  have hBr : 0≤Br := by dsimp only [Br]; positivity
  have hSmax : 0≤Smax := by dsimp only [Smax]; positivity
  have hBw : 0≤Bw := by dsimp only [Bw]; positivity
  have hBa : 0≤Ba := by dsimp only [Ba]; positivity
  have hBs : 0≤Bs := by dsimp only [Bs]; positivity
  have hD : 0≤D := by dsimp only [D]; positivity
  let v : ℝ → Ambient := fun t => fiberEmbed (q t)
    (actualProductTangentEquiv (q t) (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1))
  have hfd : ∀ t∈Ico t0 tau,HasDerivAt f (v t) t := by
    intro t ht
    have hd := ((nativeEmbed_hasMFDerivAt (q t)).comp t (hqd t ht).hasMFDerivAt).hasFDerivAt.hasDerivAt
    change HasDerivAt (nativeEmbed ∘ q)
      (nativeEmbedDerivative (q t) (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1)) t at hd
    exact hd.congr_deriv (by rfl)
  have hv : ∀ t∈Ico t0 tau,‖v t‖≤D := by
    intro t ht
    let x := q t
    let Y := mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1
    let X := actualProductTangentEquiv x Y
    have hxs : x∈(parameter P (.ef chart)).source := hsource t ht
    have hxP : parameter P (.ef chart) x=δ t := hpoint t ht
    have hyP : mfderiv ProductModel ProductModel (parameter P (.ef chart)) x Y=
        nativeVelocity P δ t := hpush t ht
    have hrx : x.1 1=attachedRadius P (δ t) := by
      have h := C2KerrAttachedRadius.radius_parameter_return P (.ef chart) x hxs
      rw [hxP] at h
      exact h.symm
    have hsx : rhoSq P.a x=globalSigma P (δ t) := by
      have h := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1
        (.ef chart) x hxs
      rw [hxP] at h
      exact h.symm
    have hz2 : (x.2:E3) 2^2≤1 := by
      have hp' := pole_inner x.2
      rw [inner_coordinates] at hp'
      nlinarith [sq_nonneg ((x.2:E3) 0),sq_nonneg ((x.2:E3) 1)]
    have hradx : |x.1 1|≤R := by rw [hrx]; exact (htail t ht).2.2.2
    have hShi : rhoSq P.a x≤Smax := by
      unfold rhoSq Smax
      nlinarith only [sq_abs (x.1 1),mul_nonneg (sub_nonneg.mpr hradx)
        (show 0≤R+|x.1 1| by positivity),
        mul_le_mul_of_nonneg_left hz2 (sq_nonneg P.a)]
    have hSlo : c≤rhoSq P.a x := by rw [hsx]; exact (htail t ht).2.1
    have hn := hconst t ht
    have hrd : C2GlobalNativeRadialBounds.radiusDifferential P (δ t) (nativeVelocity P δ t)=X.1 1 := by
      rw [←hyP,←hxP]
      exact C2KerrAttachedRadius.old_radius_mfderiv P chart x
        (by rwa [parameter_source] at hxs) Y
    have hrad := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2
      (δ t) (nativeVelocity P δ t)
    change (globalSigma P (δ t))^2*
      (C2GlobalNativeRadialBounds.radiusDifferential P (δ t) (nativeVelocity P δ t))^2=
      C2KerrSeparatedPotentials.radialPotential P.M P.a
        (C2NativeNoetherConstants.massSquared P δ t) (C2NativeNoetherConstants.energy P δ t)
        (C2NativeNoetherConstants.axialMomentum P δ t)
        (C2GlobalCarterQuadraticIntegral.nativeQReadout P δ t) (attachedRadius P (δ t)) at hrad
    rw [hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2,hrd,←hsx] at hrad
    have hpot : C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q
        (attachedRadius P (δ t))≤ |B| :=
      (hB ⟨attachedRadius P (δ t),(abs_le.mp (htail t ht).2.2.2),rfl⟩).trans (le_abs_self B)
    have hsq : (rhoSq P.a x*|X.1 1|)^2≤ |B| := by
      rw [mul_pow,sq_abs,hrad]
      exact hpot
    have hprod : rhoSq P.a x*|X.1 1|≤ |B|+1 := by
      have hSpos : 0<rhoSq P.a x := lt_of_lt_of_le hc hSlo
      nlinarith only [hsq,mul_nonneg hSpos.le (abs_nonneg (X.1 1)),abs_nonneg B,sq_nonneg |B|]
    have hrdBound : |X.1 1|≤Br := by
      apply (le_div_iff₀ hc).mpr
      linarith only [hprod,mul_le_mul_of_nonneg_right hSlo (abs_nonneg (X.1 1))]
    have heBound : |nativeEnergy P (parameter P (.ef chart) x)
        (mfderiv ProductModel ProductModel (parameter P (.ef chart)) x Y)|≤ |E| := by
      rw [hyP,hxP]
      exact le_of_eq (congrArg abs hn.2.1)
    have hkBound : |globalK P (parameter P (.ef chart) x)
        (mfderiv ProductModel ProductModel (parameter P (.ef chart)) x Y)
        (mfderiv ProductModel ProductModel (parameter P (.ef chart)) x Y)|≤ |K| := by
      rw [hyP,hxP]
      exact le_of_eq (congrArg abs hn.2.2.2.1)
    have hmBound : |metric P (parameter P (.ef chart) x)
        (mfderiv ProductModel ProductModel (parameter P (.ef chart)) x Y)
        (mfderiv ProductModel ProductModel (parameter P (.ef chart)) x Y)|≤ |μ| := by
      rw [hyP,hxP]
      have hm' := congrArg abs hn.1
      change |-metric P (δ t) (nativeVelocity P δ t) (nativeVelocity P δ t)|=|μ| at hm'
      rw [abs_neg] at hm'
      exact hm'.le
    have hdBound : c≤ |Delta P.M P.a (x.1 1)| := by rw [hrx]; exact (htail t ht).2.2.1
    exact fiber_speed_bound P c Smax Br |E| |K| |μ| hc hSmax hBr
      (abs_nonneg E) (abs_nonneg K) (abs_nonneg μ) chart x hxs Y hSlo hShi hrdBound
      heBound hkBound hmBound hdBound
  have hLip : LipschitzOnWith ⟨D,hD⟩ f (Ico t0 tau) :=
    (convex_Ico t0 tau).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hfd t ht).hasDerivWithinAt) (fun t ht => hv t ht)
  obtain ⟨y,hy⟩ := lipschitz_left_limit f t0 tau ht0 ⟨D,hD⟩ hLip
  have hST : Ico t0 tau∈𝓝[<] tau :=
    mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨t0,ht0,Subset.rfl⟩
  have hySphere : y.2∈Metric.sphere (0:E3) 1 := by
    have hnorm : Tendsto (fun t => ‖(f t).2‖) (𝓝[<] tau) (𝓝 ‖y.2‖) := hy.snd_nhds.norm
    have hnorm1 : Tendsto (fun t => ‖(f t).2‖) (𝓝[<] tau) (𝓝 (1:ℝ)) := by
      apply tendsto_const_nhds.congr'
      exact Filter.Eventually.of_forall fun t => by
        exact (mem_sphere_zero_iff_norm.mp (q t).2.property).symm
    rw [mem_sphere_zero_iff_norm]
    exact tendsto_nhds_unique hnorm hnorm1
  let pStar : Sphere := ⟨y.2,hySphere⟩
  let xStar : Space := (y.1,pStar)
  have hqLimit : Tendsto q (𝓝[<] tau) (𝓝 xStar) := by
    have hps : Tendsto (fun t => (q t).2) (𝓝[<] tau) (𝓝 pStar) :=
      tendsto_subtype_rng.mpr hy.snd_nhds
    exact hy.fst_nhds.prodMk_nhds hps
  have hsLimit : Tendsto (fun t => globalSigma P (δ t)) (𝓝[<] tau)
      (𝓝 (rStar^2+P.a^2*zStar^2)) := (hr.pow 2).add (tendsto_const_nhds.mul (hz.pow 2))
  have hSigmaPoint : rhoSq P.a xStar=rStar^2+P.a^2*zStar^2 := by
    have hsPoint := (rhoSq_continuous P.a).continuousAt.tendsto.comp hqLimit
    have heq : (fun t => rhoSq P.a (q t))=ᶠ[𝓝[<] tau] (fun t => globalSigma P (δ t)) := by
      filter_upwards [hST] with t ht
      have h := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1
        (.ef chart) (q t) (hsource t ht)
      rw [hpoint t ht] at h
      exact h.symm
    exact tendsto_nhds_unique hsPoint (hsLimit.congr' heq.symm)
  have hxStar : xStar∈e.source := by
    rw [parameter_source]
    change 0<rhoSq P.a xStar
    rw [hSigmaPoint]
    exact hSigma
  refine ⟨e xStar,?_⟩
  have heCont : ContinuousAt e xStar := e.continuousOn.continuousAt (e.open_source.mem_nhds hxStar)
  apply (heCont.tendsto.comp hqLimit).congr'
  filter_upwards [hST] with t ht
  exact hpoint t ht

end SixBirdsQGGR.Continuum.C2NonrootNativeEndpoint
end
