import SixBirdsQGGR.Continuum.KerrRegularEF
import SixBirdsQGGR.Continuum.KerrOuterEFCharts

/-! P5114 SOURCE ONLY. Intended module:
SixBirdsQGGR.Continuum.KerrRegularEFAnalytic.
Original milestone V2.C2.FAMILY: analytic old regular EF overlaps and actual
signed metric coefficients, including negative r and r=0 off the ring.
Root owns compilation, axiom qualification and integration. No source-only
claim below is an accepted theorem until those checks pass. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2CarterRegularEF.AnalyticGeometry
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual
open C2KerrOuterBifurcation (ambientInverse_analytic stereoAxial_analytic lambda_analytic)

/-- Real.log is analytic at every nonzero real, including the negative half-line.
The negative branch uses its actual absolute-value convention. -/
theorem real_log_analyticAt_of_ne_zero (r : ℝ) (hr : r ≠ 0) :
    AnalyticAt ℝ Real.log r := by
  rcases lt_or_gt_of_ne hr with hn | hp
  · have hi : AnalyticAt ℝ (fun t : ℝ => -t) r := analyticAt_id.neg
    simpa (config := {congrConsts := false}) only [Real.log_neg_eq_log] using
      (analyticAt_log (neg_pos.mpr hn)).comp' (f := fun t : ℝ => -t) hi
  · exact analyticAt_log hp

/-- Composition has arbitrary Banach-space domain; unlike the convenience
AnalyticAt.log lemma, this statement is not limited to scalar-domain maps. -/
theorem log_comp_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hfx : f x ≠ 0) :
    AnalyticAt ℝ (fun y : E => Real.log (f y)) x :=
  (real_log_analyticAt_of_ne_zero (f x) hfx).comp' (f := f) hf

theorem tortoise_analyticAt (M a r : ℝ) (hp : r ≠ rp M a) (hm : r ≠ rm M a) :
    AnalyticAt ℝ (tortoise M a) r := by
  have hlp : AnalyticAt ℝ (fun s : ℝ => Real.log (s-rp M a)) r :=
    log_comp_analyticAt (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hp)
  have hlm : AnalyticAt ℝ (fun s : ℝ => Real.log (s-rm M a)) r :=
    log_comp_analyticAt (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hm)
  exact (analyticAt_id.add (analyticAt_const.mul hlp)).sub (analyticAt_const.mul hlm)

theorem azimuth_analyticAt (M a r : ℝ) (hp : r ≠ rp M a) (hm : r ≠ rm M a) :
    AnalyticAt ℝ (azimuth M a) r := by
  have hlp : AnalyticAt ℝ (fun s : ℝ => Real.log (s-rp M a)) r :=
    log_comp_analyticAt (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hp)
  have hlm : AnalyticAt ℝ (fun s : ℝ => Real.log (s-rm M a)) r :=
    log_comp_analyticAt (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hm)
  exact analyticAt_const.mul (hlp.sub hlm)

theorem radialTransition_analyticAt (ε M a : ℝ) (z : E2)
    (hp : z 1 ≠ rp M a) (hm : z 1 ≠ rm M a) :
    ContDiffAt ℝ ω (radialTransition ε M a) z := by
  have h0 : ContDiffAt ℝ ω (fun w : E2 => w 0) z :=
    (angleProj 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ω (fun w : E2 => w 1) z :=
    (angleProj 1).contDiff.contDiffAt
  have ht : ContDiffAt ℝ ω (fun w : E2 => tortoise M a (w 1)) z :=
    (tortoise_analyticAt M a (z 1) hp hm).contDiffAt.comp
      (f := fun w : E2 => w 1) z h1
  unfold radialTransition angles
  apply toE2.contDiff.contDiffAt.comp z
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h0.add (contDiffAt_const.mul ht)
  · exact h1

theorem radialAngle_analyticAt (ε M a : ℝ) (z : E2)
    (hp : z 1 ≠ rp M a) (hm : z 1 ≠ rm M a) :
    ContDiffAt ℝ ω (radialAngle ε M a) z := by
  have hr : ContDiffAt ℝ ω (fun w : E2 => azimuth M a (w 1)) z :=
    (azimuth_analyticAt M a (z 1) hp hm).contDiffAt.comp
      (f := fun w : E2 => w 1) z ((angleProj 1).contDiff.contDiffAt)
  exact contDiffAt_const.mul hr

variable (P : Parameters)

/-- The ACTUAL native transition on the underlying product manifold, with
no positive-radius restriction and with every real epsilon allowed. -/
theorem transition_analyticAt (ε : ℝ) (x : Space)
    (hD : Delta P.M P.a (x.1 1) ≠ 0) :
    ContMDiffAt ProductModel ProductModel ω (transition ε P.M P.a) x := by
  have hn := roots_ne P x hD
  have hr : ContMDiffAt ProductModel 𝓘(ℝ,E2) ω
      (fun y : Space => radialTransition ε P.M P.a y.1) x :=
    (radialTransition_analyticAt ε P.M P.a x.1 hn.1 hn.2).contMDiffAt.comp
      (f := fun y : Space => y.1) x contMDiff_fst.contMDiffAt
  have hθ : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ω
      (fun y : Space => radialAngle ε P.M P.a y.1) x :=
    (radialAngle_analyticAt ε P.M P.a x.1 hn.1 hn.2).contMDiffAt.comp
      (f := fun y : Space => y.1) x contMDiff_fst.contMDiffAt
  have hang : ContMDiffAt ProductModel (𝓡 2) ω
      (fun y : Space => sphereAction (radialAngle ε P.M P.a y.1,y.2)) x :=
    C2KerrOuterEFCharts.sphereAction_analytic.contMDiffAt.comp
      (f := fun y : Space => (radialAngle ε P.M P.a y.1,y.2)) x
      (hθ.prodMk contMDiff_snd.contMDiffAt)
  exact hr.prodMk hang

/-- The identity transition is literally the identity even at the two roots;
this handles self-chart compatibility without an artificial Delta exclusion. -/
theorem transition_zero_value (M a : ℝ) : transition 0 M a = id := by
  funext x
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) only
      [C2KerrHorizonTransition.transition,angles,Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,add_zero,id_eq] <;> rfl
  · change sphereRotate (0*2*azimuth M a (x.1 1)) x.2=x.2
    simp (config := {congrConsts := false}) only [zero_mul,sphereRotate_zero]

theorem transition_zero_analyticAt (M a : ℝ) (x : Space) :
    ContMDiffAt ProductModel ProductModel ω (transition 0 M a) x := by
  rw [transition_zero_value]
  exact contMDiff_id.contMDiffAt

theorem coordinateChange_self_native_analyticAt (i : Patches.Chart) (x : Space) :
    ContMDiffAt ProductModel ProductModel ω
      (transition (Patches.potential i-Patches.potential i) P.M P.a) x := by
  rw [sub_self]
  exact transition_zero_analyticAt P.M P.a x

/-- The old regular overlap, on the native underlying Space. -/
def regularOverlap : Set Space := regularSet P ∩ {x | Delta P.M P.a (x.1 1) ≠ 0}

theorem regularOverlap_open : IsOpen (regularOverlap P) := by
  have hd : Continuous (fun x : Space => Delta P.M P.a (x.1 1)) := by
    have hr : Continuous (fun x : Space => x.1 1) :=
      (angleProj 1).continuous.comp continuous_fst
    exact ((hr.pow 2).sub ((continuous_const.mul hr))).add continuous_const
  exact (regularSet_open P).inter (isOpen_ne_fun hd continuous_const)

theorem transition_analyticOn_regular (ε : ℝ) :
    ContMDiffOn ProductModel ProductModel ω (transition ε P.M P.a) (regularOverlap P) :=
  fun x hx => (transition_analyticAt P ε x hx.2).contMDiffWithinAt

/-- Exact return: there is no replacement of the actual subtype point map. -/
theorem regularTransition_value (ε : ℝ) (x : Regular P) :
    (regularTransition P ε x).val = transition ε P.M P.a x.val := rfl

theorem coordinateChange_value (i j : Patches.Chart) (x : Regular P) :
    (Patches.coordinateChange P i j x).val =
      transition (Patches.potential j-Patches.potential i) P.M P.a x.val := rfl

/-- Its ambient analytic representative has exactly the actual coordinateChange
values above; no artificial native subtype model is introduced. -/
theorem coordinateChange_native_analyticAt (i j : Patches.Chart) (x : Regular P)
    (hD : Delta P.M P.a (x.val.1 1) ≠ 0) :
    ContMDiffAt ProductModel ProductModel ω
      (transition (Patches.potential j-Patches.potential i) P.M P.a) x.val :=
  transition_analyticAt P _ x.val hD

/-- The actual three open block domains, transported to underlying Space.
Region inner includes all negative r and the regular r=0 points. -/
def blockSpaceDomain (b : Patches.Region) : Set Space :=
  regularSet P ∩ match b with
    | .exterior => {x | rp P.M P.a < x.1 1}
    | .middle => {x | rm P.M P.a < x.1 1 ∧ x.1 1 < rp P.M P.a}
    | .inner => {x | x.1 1 < rm P.M P.a}

theorem blockSpaceDomain_return (b : Patches.Region) (x : Regular P) :
    x.val ∈ blockSpaceDomain P b ↔ x ∈ Patches.blockDomain P b := by
  cases b <;> simp (config := {congrConsts := false}) only
    [blockSpaceDomain,Patches.blockDomain,Set.mem_inter_iff,Set.mem_setOf_eq,
      x.property,true_and]

theorem blockSpaceDomain_open (b : Patches.Region) : IsOpen (blockSpaceDomain P b) := by
  have hr : Continuous (fun x : Space => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  cases b
  · exact (regularSet_open P).inter (isOpen_lt continuous_const hr)
  · exact (regularSet_open P).inter
      ((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const))
  · exact (regularSet_open P).inter (isOpen_lt hr continuous_const)

theorem blockSpaceDomain_subset_overlap (b : Patches.Region) :
    blockSpaceDomain P b ⊆ regularOverlap P := by
  intro x hx
  let y : Regular P := ⟨x,hx.1⟩
  exact ⟨hx.1,Patches.block_delta_ne P b y ((blockSpaceDomain_return P b y).mp hx)⟩

theorem coordinateChange_native_analyticOn_block (b : Patches.Region)
    (i j : Patches.Chart) :
    ContMDiffOn ProductModel ProductModel ω
      (transition (Patches.potential j-Patches.potential i) P.M P.a)
      (blockSpaceDomain P b) :=
  (transition_analyticOn_regular P _).mono (blockSpaceDomain_subset_overlap P b)

/-! Genuine inverse-chart differential and signed metric coefficients. -/

/-- All sphere inverse charts are analytic, directly from their independently
earned ambient inclusion formula and the actual sphere codomain restriction. -/
theorem stereo_contMDiff (p : Sphere) :
    ContMDiff 𝓘(ℝ,E2) (𝓡 2) ω (C2GlobalSphereVolume.stereo p) := by
  have ha : ContDiff ℝ ω (fun w : E2 => ((chart p).symm w:E3)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    simpa (config := {congrConsts := false}) only [chart_inverse_ambient] using (ambientInverse_analytic p w).contDiffAt
  exact ha.contMDiff.codRestrict_sphere (n := 2)
    (fun w => ((chart p).symm w).property)

theorem spacetimeStereo_contMDiff (p : Sphere) :
    ContMDiff 𝓘(ℝ,StereoCoordinates) ProductModel ω
      (C2GlobalSphereVolume.spacetimeStereo p) := by
  have hs : ContMDiff 𝓘(ℝ,StereoCoordinates) (𝓡 2) ω
      (fun z : StereoCoordinates => C2GlobalSphereVolume.stereo p z.2) :=
    (stereo_contMDiff p).comp contDiff_snd.contMDiff
  exact contDiff_fst.contMDiff.prodMk hs

/-- Actual native inverse-chart Jacobian, earned from the native inclusion
chain rule and the already proved ambient inverse derivative. -/
theorem spacetimeStereo_actual_mfderiv (p : Sphere) (z d : StereoCoordinates) :
    actualProductTangentEquiv (C2GlobalSphereVolume.spacetimeStereo p z)
      (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel
        (C2GlobalSphereVolume.spacetimeStereo p) z d) =
      (d.1,inverseTangentMap p z.2 d.2) := by
  have hs : MDifferentiableAt 𝓘(ℝ,StereoCoordinates) ProductModel
      (C2GlobalSphereVolume.spacetimeStereo p) z :=
    (spacetimeStereo_contMDiff p).contMDiffAt.mdifferentiableAt (by simp)
  have hc : nativeEmbed ∘ C2GlobalSphereVolume.spacetimeStereo p =
      (fun y : StereoCoordinates => (y.1,ambientInverse p y.2)) := by
    funext y
    apply Prod.ext
    · rfl
    · exact chart_inverse_ambient p y.2
  have hd : HasFDerivAt (fun y : StereoCoordinates => (y.1,ambientInverse p y.2))
      ((ContinuousLinearMap.fst ℝ E2 E2).prod
        ((inverseDerivative p z.2).comp (ContinuousLinearMap.snd ℝ E2 E2))) z :=
    hasFDerivAt_fst.prodMk ((inverse_hasFDerivAt p z.2).comp z hasFDerivAt_snd)
  apply fiberEmbed_injective (C2GlobalSphereVolume.spacetimeStereo p z)
  calc
    fiberEmbed _ (actualProductTangentEquiv _
        (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel
          (C2GlobalSphereVolume.spacetimeStereo p) z d)) =
      mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed
        (C2GlobalSphereVolume.spacetimeStereo p z)
        (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel
          (C2GlobalSphereVolume.spacetimeStereo p) z d) :=
      (nativeEmbed_actual_derivative _ _).symm
    _ = mfderiv 𝓘(ℝ,StereoCoordinates) 𝓘(ℝ,Ambient)
        (nativeEmbed ∘ C2GlobalSphereVolume.spacetimeStereo p) z d :=
      (mfderiv_comp_apply z (nativeEmbed_hasMFDerivAt _).mdifferentiableAt hs d).symm
    _ = fiberEmbed (C2GlobalSphereVolume.spacetimeStereo p z)
        (d.1,inverseTangentMap p z.2 d.2) := by
      rw [hc,mfderiv_eq_fderiv,hd.fderiv]
      rfl

/-- Standard vectors in the actual product coordinate space. -/
def coordinateVector (i : Fin 4) : StereoCoordinates :=
  (angles (Null.basisVector i 0) (Null.basisVector i 1),
    angles (Null.basisVector i 2) (Null.basisVector i 3))

theorem spacetimeStereo_basis_return (p : Sphere) (z : StereoCoordinates) (i : Fin 4) :
    actualProductTangentEquiv (C2GlobalSphereVolume.spacetimeStereo p z)
      (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel
        (C2GlobalSphereVolume.spacetimeStereo p) z (coordinateVector i)) =
      Null.stereoBasis p z.2 i :=
  spacetimeStereo_actual_mfderiv p z (coordinateVector i)

/-- Direct evaluation on the genuine inverse-chart tangent basis. -/
def chartEntry (s M a : ℝ) (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) : ℝ :=
  signedKerr s M a (C2GlobalSphereVolume.spacetimeStereo p z)
    (Null.stereoBasis p z.2 i) (Null.stereoBasis p z.2 j)

def angularVector (i : Fin 4) : E2 :=
  angles (Null.basisVector i 2) (Null.basisVector i 3)

/-- Independent expanded coefficient identity for the actual signedKerr,
using the sphere round/axial returns, with no positivity assumption on H. -/
theorem chartEntry_formula (s M a : ℝ) (p : Sphere) (z : StereoCoordinates)
    (i j : Fin 4) :
    let x := C2GlobalSphereVolume.spacetimeStereo p z
    let H := kerrH M a x
    let A := fun k : Fin 4 => stereoAxial p (angularVector k) z.2
    chartEntry s M a p z i j =
      -(1-H)*Null.basisVector i 0*Null.basisVector j 0+
      s*(Null.basisVector i 0*Null.basisVector j 1+
        Null.basisVector i 1*Null.basisVector j 0)-
      s*a*(A i*Null.basisVector j 1+Null.basisVector i 1*A j)-
      a*H*(A i*Null.basisVector j 0+Null.basisVector i 0*A j)+
      rhoSq a x*C2GlobalSphereVolume.lambda z.2*⟪angularVector i,angularVector j⟫+
      a^2*(1+H)*A i*A j := by
  dsimp only [C2GlobalSphereVolume.spacetimeStereo,C2GlobalSphereVolume.stereo,Prod.map,id]
  have ha (v : E2) : axial ((chart p).symm z.2) (inverseTangentMap p z.2 v)=
      stereoAxial p v z.2 := rfl
  have hround (v w : E2) : C2GlobalSphere.round ((chart p).symm z.2)
      (inverseTangentMap p z.2 v) (inverseTangentMap p z.2 w)=
      C2GlobalSphereVolume.lambda z.2*⟪v,w⟫ := intrinsic_stereographic_return p z.2 v w
  unfold chartEntry
  change signedKerr s M a (z.1,(chart p).symm z.2)
    (Null.stereoBasis p z.2 i) (Null.stereoBasis p z.2 j)=_
  unfold signedKerr Null.stereoBasis angularVector
  simp (config := {congrConsts := false}) only
    [angles,Matrix.cons_val_zero,Matrix.cons_val_one,ha,hround]
  ring

/-- ALL SIXTEEN actual signed metric entries are analytic at every regular
inverse-chart point. No restriction on the sign of r, H, s, M or a is used. -/
theorem chartEntry_analytic (s M a : ℝ) (p : Sphere) (z : StereoCoordinates)
    (hz : 0 < rhoSq a (C2GlobalSphereVolume.spacetimeStereo p z)) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : StereoCoordinates => chartEntry s M a p y i j) z := by
  have hr : AnalyticAt ℝ (fun y : StereoCoordinates => y.1 1) z :=
    ((angleProj 1).analyticAt _).comp' (f := fun y : StereoCoordinates => y.1) analyticAt_fst
  have ha : AnalyticAt ℝ (fun y : StereoCoordinates => ambientInverse p y.2) z :=
    (ambientInverse_analytic p z.2).comp' (f := fun y : StereoCoordinates => y.2) analyticAt_snd
  have hp2 : AnalyticAt ℝ (fun y : StereoCoordinates => (ambientInverse p y.2) 2) z :=
    ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) 2).analyticAt _).comp' ha
  have hS : AnalyticAt ℝ (fun y : StereoCoordinates =>
      rhoSq a (C2GlobalSphereVolume.spacetimeStereo p y)) z := by
    have he : (fun y : StereoCoordinates => rhoSq a (C2GlobalSphereVolume.spacetimeStereo p y)) =
        (fun y : StereoCoordinates => (y.1 1)^2+a^2*((ambientInverse p y.2) 2)^2) := by
      funext y
      change (y.1 1)^2+a^2*(((chart p).symm y.2:E3) 2)^2=_
      rw [chart_inverse_ambient]
    rw [he]
    exact (hr.pow 2).add (analyticAt_const.mul (hp2.pow 2))
  have hH : AnalyticAt ℝ (fun y : StereoCoordinates =>
      kerrH M a (C2GlobalSphereVolume.spacetimeStereo p y)) z := by
    exact (analyticAt_const.mul hr).div hS (ne_of_gt hz)
  have hAi : AnalyticAt ℝ (fun y : StereoCoordinates => stereoAxial p (angularVector i) y.2) z :=
    (stereoAxial_analytic p (angularVector i) z.2).comp'
      (f := fun y : StereoCoordinates => y.2) analyticAt_snd
  have hAj : AnalyticAt ℝ (fun y : StereoCoordinates => stereoAxial p (angularVector j) y.2) z :=
    (stereoAxial_analytic p (angularVector j) z.2).comp'
      (f := fun y : StereoCoordinates => y.2) analyticAt_snd
  have hLambda : AnalyticAt ℝ (fun y : StereoCoordinates => C2GlobalSphereVolume.lambda y.2) z :=
    (lambda_analytic z.2).comp' (f := fun y : StereoCoordinates => y.2) analyticAt_snd
  have he : (fun y : StereoCoordinates => chartEntry s M a p y i j) =
      (fun y : StereoCoordinates =>
        -(1-kerrH M a (C2GlobalSphereVolume.spacetimeStereo p y))*
          Null.basisVector i 0*Null.basisVector j 0+
        s*(Null.basisVector i 0*Null.basisVector j 1+
          Null.basisVector i 1*Null.basisVector j 0)-
        s*a*(stereoAxial p (angularVector i) y.2*Null.basisVector j 1+
          Null.basisVector i 1*stereoAxial p (angularVector j) y.2)-
        a*kerrH M a (C2GlobalSphereVolume.spacetimeStereo p y)*
          (stereoAxial p (angularVector i) y.2*Null.basisVector j 0+
            Null.basisVector i 0*stereoAxial p (angularVector j) y.2)+
        rhoSq a (C2GlobalSphereVolume.spacetimeStereo p y)*C2GlobalSphereVolume.lambda y.2*
          ⟪angularVector i,angularVector j⟫+
        a^2*(1+kerrH M a (C2GlobalSphereVolume.spacetimeStereo p y))*
          stereoAxial p (angularVector i) y.2*stereoAxial p (angularVector j) y.2) := by
    funext y
    exact chartEntry_formula s M a p y i j
  rw [he]
  exact (((((analyticAt_const.sub hH).neg.mul analyticAt_const).mul analyticAt_const).add
      analyticAt_const).sub
        (analyticAt_const.mul ((hAi.mul analyticAt_const).add (analyticAt_const.mul hAj)))).sub
        ((analyticAt_const.mul hH).mul ((hAi.mul analyticAt_const).add (analyticAt_const.mul hAj))) |>.add
          ((hS.mul hLambda).mul analyticAt_const) |>.add
            (((analyticAt_const.mul (analyticAt_const.add hH)).mul hAi).mul hAj)

/-- The native coefficient is defined using the ACTUAL mfderiv of the
inverse chart and the already established actual tangent identification. -/
def nativeChartEntry (s M a : ℝ) (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) : ℝ :=
  signedKerr s M a (C2GlobalSphereVolume.spacetimeStereo p z)
    (actualProductTangentEquiv _ (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel
      (C2GlobalSphereVolume.spacetimeStereo p) z (coordinateVector i)))
    (actualProductTangentEquiv _ (mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel
      (C2GlobalSphereVolume.spacetimeStereo p) z (coordinateVector j)))

theorem nativeChartEntry_return (s M a : ℝ) (p : Sphere) (z : StereoCoordinates) (i j : Fin 4) :
    nativeChartEntry s M a p z i j = chartEntry s M a p z i j := by
  unfold nativeChartEntry chartEntry
  rw [spacetimeStereo_basis_return,spacetimeStereo_basis_return]

/-- Analyticity of every actual native inverse-chart metric coefficient. -/
theorem nativeChartEntry_analytic (s M a : ℝ) (p : Sphere) (z : StereoCoordinates)
    (hz : 0 < rhoSq a (C2GlobalSphereVolume.spacetimeStereo p z)) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : StereoCoordinates => nativeChartEntry s M a p y i j) z := by
  have he : (fun y : StereoCoordinates => nativeChartEntry s M a p y i j) =
      (fun y : StereoCoordinates => chartEntry s M a p y i j) := by
    funext y
    exact nativeChartEntry_return s M a p y i j
  rw [he]
  exact chartEntry_analytic s M a p z hz i j

/-- The intended physical old EF charts have analytic native entries at
all their actual regular points, for either signed chart and indeed any s. -/
theorem physical_nativeChartEntry_analytic (s : ℝ) (p : Sphere) (z : StereoCoordinates)
    (hz : C2GlobalSphereVolume.spacetimeStereo p z ∈ regularSet P) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : StereoCoordinates => nativeChartEntry s P.M P.a p y i j) z :=
  nativeChartEntry_analytic s P.M P.a p z hz i j

end SixBirdsQGGR.Continuum.C2CarterRegularEF.AnalyticGeometry
end
