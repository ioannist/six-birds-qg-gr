import SixBirdsQGGR.Continuum.KerrGlobalCurvatureTensor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! P5272 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
The actual transition of two actual allChart charts earns its analytic
regularity, first/second derivatives and affine coefficient transformation
from the accepted native connection returns. Actual coordinate solutions
then transform by the chain rule; their native curves are literally equal.
No compiler or axiom audit was invoked in this construction lane.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2ChartGeodesicInvariance
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrAllChartLocalConnection C2KerrGlobalConnectionGluing
open C2KerrNativeCurvatureTensoriality C2KerrGlobalCurvatureTensor
variable (P : C2KerrCornerAttachment.Parameters)

/-- Actual map, including the actual partial chart functions outside their
usable domains. All differential claims below require genuine overlap. -/
noncomputable def transition (a b : Piece) (p q : Sphere) : E4 → E4 :=
  allChart P b q ∘ allParameter P a p

/-- Exactly the overlap needed in the first coordinate carrier. -/
def Overlap (a b : Piece) (p q : Sphere) (x : E4) : Prop :=
  x ∈ (allChart P a p).target ∧
    allParameter P a p x ∈ (allChart P b q).source

theorem transition_target (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) :
    transition P a b p q x ∈ (allChart P b q).target :=
  (allChart P b q).map_source hx.2

/-- Literal equality in Attached P; no isomorphism/readout quotient. -/
theorem transition_native (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) :
    allParameter P b q (transition P a b p q x)=allParameter P a p x := by
  simpa (config := {congrConsts := false}) only [transition,Function.comp_apply,
    allChart_inverse] using (allChart P b q).left_inv hx.2

theorem overlap_eventually (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) : ∀ᶠ y in 𝓝 x,Overlap P a b p q y := by
  have h₂ := (allParameter_analyticAt P a p x hx.1).continuousAt.tendsto.eventually
    ((allChart P b q).open_source.mem_nhds hx.2)
  filter_upwards [(allChart P a p).open_target.mem_nhds hx.1,h₂] with y hya hyb
  exact ⟨hya,hyb⟩

/-- Actual analytic transition, at every genuine overlap point. -/
theorem transition_contDiffAt (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) : ContDiffAt ℝ ω (transition P a b p q) x := by
  exact ((allChart_analyticAt P b q _ hx.2).comp x
    (allParameter_analyticAt P a p x hx.1)).contDiffAt

/-- Actual first derivative through the native tangent carrier. -/
theorem transition_fderiv (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) (v : E4) :
    fderiv ℝ (transition P a b p q) x v=
      mfderiv ProductModel CoordinateModel (allChart P b q) (allParameter P a p x)
        (allDerivativeEquiv P a p x hx.1 v) := by
  rw [allDerivativeEquiv_apply]
  simpa (config := {congrConsts := false}) only [transition,mfderiv_eq_fderiv] using
    mfderiv_comp_apply x
      ((allChart_analyticAt P b q _ hx.2).mdifferentiableAt (by simp))
      ((allParameter_analyticAt P a p x hx.1).mdifferentiableAt (by simp)) v

/-- The full coordinate/native tangent equality for arbitrary v. -/
theorem transition_push (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) (v : E4) :
    allDerivativeEquiv P b q (transition P a b p q x)
        (transition_target P a b p q x hx) (fderiv ℝ (transition P a b p q) x v)=
      allDerivativeEquiv P a p x hx.1 v := by
  have hc := allChart_derivative_return P b q (transition P a b p q x)
    (transition_target P a b p q x hx)
  rw [transition_native P a b p q x hx] at hc
  rw [transition_fderiv P a b p q x hx v,hc]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

/-- Both derivative orders are earned from the actual analytic maps. -/
theorem transition_hasFDerivAt (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) :
    HasFDerivAt (transition P a b p q) (fderiv ℝ (transition P a b p q) x) x ∧
    HasFDerivAt (fderiv ℝ (transition P a b p q))
      (fderiv ℝ (fderiv ℝ (transition P a b p q)) x) x := by
  have hT := transition_contDiffAt P a b p q x hx
  exact ⟨(hT.differentiableAt (by simp)).hasFDerivAt,
    ((hT.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)).hasFDerivAt⟩

/-- Native field pushed from a constant section in the chosen actual chart.
Its definition has no connection, geodesic or transition-law input. -/
noncomputable def constantNative (a : Piece) (p : Sphere) (v : E4) : Field P :=
  VectorField.mpullback ProductModel CoordinateModel (allChart P a p) (fun _ => v)

private theorem constantNative_value (a : Piece) (p : Sphere) (x : E4)
    (hx : x ∈ (allChart P a p).target) (v : E4) :
    constantNative P a p v (allParameter P a p x)=allDerivativeEquiv P a p x hx v := by
  change (mfderiv ProductModel CoordinateModel (allChart P a p)
    (allParameter P a p x)).inverse v=_
  rw [allChart_derivative_return P a p x hx,ContinuousLinearMap.inverse_equiv]
  rfl

private theorem constantNative_C1 (a : Piece) (p : Sphere) (x : E4)
    (hx : x ∈ (allChart P a p).target) (v : E4) :
    FieldC1At P (constantNative P a p v) (allParameter P a p x) := by
  have he : nativeTestField P a p x hx (allDerivativeEquiv P a p x hx v)=
      constantNative P a p v := by
    dsimp only [nativeTestField,constantNative]
    apply congrArg (VectorField.mpullback ProductModel CoordinateModel (allChart P a p))
    funext y
    exact (allDerivativeEquiv P a p x hx).symm_apply_apply v
  rw [←he]
  exact nativeTestField_C1 P a p x hx _

private theorem constantNative_pulled (a : Piece) (p : Sphere) (x : E4)
    (hx : x ∈ (allChart P a p).target) (v : E4) :
    C2KerrAllChartLocalConnection.pulled P a p (constantNative P a p v) x=v := by
  rw [pulled_eq_inverse P a p x hx,constantNative_value P a p x hx v,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem constantNative_pulled_germ (a : Piece) (p : Sphere) (x : E4)
    (hx : x ∈ (allChart P a p).target) (v : E4) :
    C2KerrAllChartLocalConnection.pulled P a p (constantNative P a p v)=ᶠ[𝓝 x]
      (fun _ => v) := by
  filter_upwards [(allChart P a p).open_target.mem_nhds hx] with y hy
  exact constantNative_pulled P a p y hy v

/-- This is a pointwise derivative return from actual native fields.
Its neighborhood version is used before differentiating. -/
private theorem constantNative_other_pulled (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) (v : E4) :
    C2KerrAllChartLocalConnection.pulled P b q (constantNative P a p v)
      (transition P a b p q x)=fderiv ℝ (transition P a b p q) x v := by
  apply (allDerivativeEquiv P b q (transition P a b p q x)
    (transition_target P a b p q x hx)).injective
  rw [C2KerrAllChartLocalConnection.pushed_pulled,
    transition_native P a b p q x hx,constantNative_value P a p x hx.1 v]
  exact (transition_push P a b p q x hx v).symm

/-- The actual second-derivative bridge. No coordinate-law premise occurs:
it is differentiation of the earned native-field/transition germ. -/
theorem transition_second_derivative_return (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) (v w : E4) :
    fderiv ℝ (C2KerrAllChartLocalConnection.pulled P b q (constantNative P a p v))
        (transition P a b p q x) (fderiv ℝ (transition P a b p q) x w)=
      fderiv ℝ (fderiv ℝ (transition P a b p q)) x w v := by
  let T := transition P a b p q
  let B := C2KerrAllChartLocalConnection.pulled P b q (constantNative P a p v)
  have hsame := transition_native P a b p q x hx
  have hV : FieldC1At P (constantNative P a p v) (allParameter P b q (T x)) := by
    rw [hsame]
    exact constantNative_C1 P a p x hx.1 v
  have hB : DifferentiableAt ℝ B (T x) :=
    C2KerrAllChartLocalConnection.pulled_differentiableAt P b q (T x)
      (transition_target P a b p q x hx) _ hV
  obtain ⟨hT,hDT⟩ := transition_hasFDerivAt P a b p q x hx
  have he : B ∘ T=ᶠ[𝓝 x](fun y => fderiv ℝ T y v) := by
    filter_upwards [overlap_eventually P a b p q x hx] with y hy
    exact constantNative_other_pulled P a b p q y hy v
  have hcomp := hB.hasFDerivAt.comp x hT
  have happ := hDT.clm_apply (hasFDerivAt_const v x)
  have heder := he.fderiv_eq (𝕜 := ℝ)
  rw [hcomp.fderiv,happ.fderiv] at heder
  have hev := congrArg (fun L => L w) heder
  simpa (config := {congrConsts := false}) [T,B] using hev

/-- Earned full affine coefficient law. The actual global connection is
returned in the two actual charts, tested against the same constant native
field, and the genuine second derivative above is substituted. -/
theorem chartGamma_transition (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) (v w : E4) :
    fderiv ℝ (transition P a b p q) x (chartGamma P a p x w v)=
      fderiv ℝ (fderiv ℝ (transition P a b p q)) x w v+
        chartGamma P b q (transition P a b p q x)
          (fderiv ℝ (transition P a b p q) x w)
          (fderiv ℝ (transition P a b p q) x v) := by
  let U := constantNative P a p w
  let V := constantNative P a p v
  have hV := constantNative_C1 P a p x hx.1 v
  have hVb : FieldC1At P V (allParameter P b q (transition P a b p q x)) := by
    rw [transition_native P a b p q x hx]
    exact hV
  have ha := globalCovariant_chart_return P a p x hx.1 U V hV
  have hb := globalCovariant_chart_return P b q (transition P a b p q x)
    (transition_target P a b p q x hx) U V hVb
  rw [transition_native P a b p q x hx] at hb
  have hda : fderiv ℝ (C2KerrAllChartLocalConnection.pulled P a p V) x=0 := by
    exact (constantNative_pulled_germ P a p x hx.1 v).fderiv_eq.trans
      (fderiv_const_apply (𝕜 := ℝ) v)
  have ha' : globalCovariant P U V (allParameter P a p x)=
      allDerivativeEquiv P a p x hx.1 (chartGamma P a p x w v) := by
    simpa (config := {congrConsts := false}) only [covariant,hda,
      ContinuousLinearMap.zero_apply,zero_add,U,V,
      constantNative_pulled P a p x hx.1 w,
      constantNative_pulled P a p x hx.1 v] using ha
  have hb' : globalCovariant P U V (allParameter P a p x)=
      allDerivativeEquiv P b q (transition P a b p q x)
        (transition_target P a b p q x hx)
        (fderiv ℝ (fderiv ℝ (transition P a b p q)) x w v+
          chartGamma P b q (transition P a b p q x)
            (fderiv ℝ (transition P a b p q) x w)
            (fderiv ℝ (transition P a b p q) x v)) := by
    simpa (config := {congrConsts := false}) only [covariant,U,V,
      constantNative_other_pulled P a b p q x hx w,
      constantNative_other_pulled P a b p q x hx v,
      transition_second_derivative_return P a b p q x hx v w] using hb
  apply (allDerivativeEquiv P b q (transition P a b p q x)
    (transition_target P a b p q x hx)).injective
  rw [transition_push P a b p q x hx (chartGamma P a p x w v),←ha',←hb']

/-- In particular the exact quadratic coefficient law requested for the
literal spray acceleration, on the full four-dimensional tangent. -/
theorem chartGamma_transition_diagonal (a b : Piece) (p q : Sphere) (x : E4)
    (hx : Overlap P a b p q x) (v : E4) :
    fderiv ℝ (transition P a b p q) x (chartGamma P a p x v v)=
      fderiv ℝ (fderiv ℝ (transition P a b p q)) x v v+
        chartGamma P b q (transition P a b p q x)
          (fderiv ℝ (transition P a b p q) x v)
          (fderiv ℝ (transition P a b p q) x v) :=
  chartGamma_transition P a b p q x hx v v

/-- Actual transformed velocity, not a field of assumed derivatives. -/
noncomputable def transformedVelocity (a b : Piece) (p q : Sphere)
    (c v : ℝ → E4) (t : ℝ) : E4 :=
  fderiv ℝ (transition P a b p q) (c t) (v t)

/-- Arbitrary real time set, including interval endpoints. The hypotheses
are literal coordinate ODE derivatives and actual overlap membership.
No uniqueness, interval-interior, inverse-curve, transition-law, positive
metric, or native-geodesic premise is supplied. -/
theorem transform_geodesic_at (a b : Piece) (p q : Sphere)
    (c v : ℝ → E4) (s : Set ℝ) (t : ℝ)
    (ht : Overlap P a b p q (c t))
    (hc : HasDerivWithinAt c (v t) s t)
    (hv : HasDerivWithinAt v (-chartGamma P a p (c t) (v t) (v t)) s t) :
    HasDerivWithinAt (transition P a b p q ∘ c)
      (transformedVelocity P a b p q c v t) s t ∧
    HasDerivWithinAt (transformedVelocity P a b p q c v)
      (-chartGamma P b q (transition P a b p q (c t))
        (transformedVelocity P a b p q c v t)
        (transformedVelocity P a b p q c v t)) s t := by
  obtain ⟨hT,hDT⟩ := transition_hasFDerivAt P a b p q (c t) ht
  refine ⟨hT.comp_hasDerivWithinAt t hc,?_⟩
  have hvel := (hDT.comp_hasDerivWithinAt t hc).clm_apply hv
  have hlaw := chartGamma_transition_diagonal P a b p q (c t) ht (v t)
  have he : fderiv ℝ (fderiv ℝ (transition P a b p q)) (c t) (v t) (v t)+
      fderiv ℝ (transition P a b p q) (c t)
        (-chartGamma P a p (c t) (v t) (v t))=
      -chartGamma P b q (transition P a b p q (c t))
        (transformedVelocity P a b p q c v t)
        (transformedVelocity P a b p q c v t) := by
    rw [map_neg,hlaw]
    dsimp only [transformedVelocity]
    abel
  exact he ▸ hvel

/-- Whole-time actual applicability and literal native-curve equality. -/
theorem transform_geodesic_on (a b : Piece) (p q : Sphere)
    (c v : ℝ → E4) (s : Set ℝ)
    (hdom : ∀ t ∈ s,Overlap P a b p q (c t))
    (hc : ∀ t ∈ s,HasDerivWithinAt c (v t) s t)
    (hv : ∀ t ∈ s,HasDerivWithinAt v (-chartGamma P a p (c t) (v t) (v t)) s t) :
    (∀ t ∈ s,
      HasDerivWithinAt (transition P a b p q ∘ c)
        (transformedVelocity P a b p q c v t) s t ∧
      HasDerivWithinAt (transformedVelocity P a b p q c v)
        (-chartGamma P b q (transition P a b p q (c t))
          (transformedVelocity P a b p q c v t)
          (transformedVelocity P a b p q c v t)) s t) ∧
    EqOn (allParameter P b q ∘ (transition P a b p q ∘ c))
      (allParameter P a p ∘ c) s ∧
    (∀ t ∈ s,transition P a b p q (c t) ∈ (allChart P b q).target) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    exact transform_geodesic_at P a b p q c v s t (hdom t ht) (hc t ht) (hv t ht)
  · intro t ht
    exact transition_native P a b p q (c t) (hdom t ht)
  · intro t ht
    exact transition_target P a b p q (c t) (hdom t ht)

/-- Literal equality of the native curves as functions on the actual time
carrier. This is stronger than equality of an auxiliary observable. -/
theorem native_curves_eq (a b : Piece) (p q : Sphere)
    (c : ℝ → E4) (s : Set ℝ)
    (hdom : ∀ t ∈ s,Overlap P a b p q (c t)) :
    (fun t : s => allParameter P b q (transition P a b p q (c t)))=
      (fun t : s => allParameter P a p (c t)) := by
  funext t
  exact transition_native P a b p q (c t) (hdom t t.property)

/-- Both full native velocity representatives coincide literally. Their
identification with derivatives of the native paths can be composed with
the separate actual native-family result; that result is not an import or
assumption in the present transition construction. -/
theorem native_velocities_eq (a b : Piece) (p q : Sphere)
    (c v : ℝ → E4) (s : Set ℝ)
    (hdom : ∀ t ∈ s,Overlap P a b p q (c t)) :
    (fun t : s => mfderiv CoordinateModel ProductModel (allParameter P b q)
      (transition P a b p q (c t)) (transformedVelocity P a b p q c v t))=
      (fun t : s => mfderiv CoordinateModel ProductModel (allParameter P a p)
        (c t) (v t)) := by
  funext t
  exact transition_push P a b p q (c t) (hdom t t.property) (v t)

/-- C2 actual coordinate paths remain C2 in the second actual chart.
The connection law and derivative transport above do not take this
regularity theorem, or any family under construction, as a premise. -/
theorem transform_contDiffOn_two (a b : Piece) (p q : Sphere)
    (c : ℝ → E4) (s : Set ℝ)
    (hdom : ∀ t ∈ s,Overlap P a b p q (c t))
    (hc : ContDiffOn ℝ 2 c s) :
    ContDiffOn ℝ 2 (transition P a b p q ∘ c) s := by
  intro t ht
  exact ((transition_contDiffAt P a b p q (c t) (hdom t ht)).of_le le_top).comp_contDiffWithinAt
    t (hc t ht)

end SixBirdsQGGR.Continuum.C2ChartGeodesicInvariance
end
