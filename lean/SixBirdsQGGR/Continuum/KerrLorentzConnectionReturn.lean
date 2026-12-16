import SixBirdsQGGR.Continuum.LorentzChartConnection
import SixBirdsQGGR.Continuum.GeodesicMetricConservation
import SixBirdsQGGR.Continuum.KerrAttachedLorentzianSignature
import SixBirdsQGGR.Continuum.TimelikeGeodesicJoining

/-!
P5294 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.
Every actual allChart target, including corners and sphere poles. The actual
native metric earns all generic hypotheses, then independently earned generic
Gamma uniqueness identifies the literal full bilinear connection. The final
joining theorem returns actual native C2 curves and actual mfderiv norms.
TimelikeGeodesicJoining is ACCEPTED2 per the root P5289 receipt; its first
required importing object remains in the root lane.
No Lean/Lake/checker/generator was run by this worker; root owns qualification.
No ambient isometry/curvature, finite-exit, Carter or global maximality claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrLorentzConnectionReturn
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrAllChartLocalConnection
open C2KerrGlobalConnectionGluing C2KerrGlobalCurvatureTensor
open C2GeodesicMetricConservation
variable (P : C2KerrCornerAttachment.Parameters)

/-- Full native symmetry pulled back through the actual differential. -/
theorem chartMetric_symmetric (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (v w : E4) :
    chartMetric P a p u v w = chartMetric P a p u w v := by
  rw [chartMetric_native_return P a p u hu,chartMetric_native_return P a p u hu]
  exact metric_symmetric P _ _ _

/-- The test alphabet is EVERY real E4 vector. Surjectivity of the actual
parameter differential returns every native test vector before using native
nondegeneracy; injectivity then returns coordinate nondegeneracy. -/
theorem chartMetric_nondegenerate (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (v : E4)
    (hv : ∀ w : E4,chartMetric P a p u v w = 0) : v = 0 := by
  apply (allDerivativeEquiv P a p u hu).injective
  rw [map_zero]
  apply metric_nondegenerate P (allParameter P a p u)
  intro Z
  obtain ⟨w,rfl⟩ := (allDerivativeEquiv P a p u hu).surjective Z
  exact (chartMetric_native_return P a p u hu v w).symm.trans (hv w)

/-- A genuine full linear frame, pulled back from the accepted pointwise
native Lorentz frame. No global continuity of this selected frame is claimed. -/
def chartLorentzFrame (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) : E4 ≃ₗ[ℝ] E4 :=
  (C2KerrAttachedLorentzianSignature.globalFrame P (allParameter P a p u)).trans
    (allDerivativeEquiv P a p u hu).symm.toLinearEquiv

theorem chartLorentzFrame_pairing (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (v w : E4) :
    chartMetric P a p u (chartLorentzFrame P a p u hu v)
      (chartLorentzFrame P a p u hu w) =
      -v 0*w 0+v 1*w 1+v 2*w 2+v 3*w 3 := by
  rw [chartMetric_native_return P a p u hu]
  change metric P (allParameter P a p u)
    ((allDerivativeEquiv P a p u hu) ((allDerivativeEquiv P a p u hu).symm
      (C2KerrAttachedLorentzianSignature.globalFrame P (allParameter P a p u) v)))
    ((allDerivativeEquiv P a p u hu) ((allDerivativeEquiv P a p u hu).symm
      (C2KerrAttachedLorentzianSignature.globalFrame P (allParameter P a p u) w))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  exact C2KerrAttachedLorentzianSignature.globalFrame_pairing P _ v w

/-- Existence is earned from actual native signature, at every target point. -/
theorem chartMetric_has_negative_vector (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) :
    ∃ v : E4,chartMetric P a p u v v < 0 := by
  refine ⟨chartLorentzFrame P a p u hu ![1,0,0,0],?_⟩
  rw [chartLorentzFrame_pairing]
  change -(1 : ℝ)*1+0*0+0*0+0*0 < 0
  norm_num

/-- Analyticity on the entire actual open target, with no region restriction. -/
theorem chartMetric_contDiffOn (a : Piece) (p : Sphere) :
    ContDiffOn ℝ ω (chartMetric P a p) (allChart P a p).target :=
  fun u hu => (chartMetric_contDiffAt P a p u hu).contDiffWithinAt

/-- Earn the lower-slot symmetry of the ACTUAL coefficient field from the
actual native coefficients, retaining complete independent vector slots. -/
theorem chartGamma_torsion_free (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) (v w : E4) :
    chartGamma P a p u v w = chartGamma P a p u w v := by
  have hs (b d : Fin 4) :
      coefficientCoordinates P a p u b d = coefficientCoordinates P a p u d b := by
    apply (allDerivativeEquiv P a p u hu).injective
    rw [←nativeCoefficient_coordinate_return P a p u hu,
      ←nativeCoefficient_coordinate_return P a p u hu,
      nativeCoefficient_symmetric P a p u hu b d]
  rw [chartGamma_apply,chartGamma_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  rw [hs d b]
  congr 1
  ring

/-- Literal equality of the full nested-CLM coefficients, earned by generic
uniqueness from native nondegeneracy, actual compatibility, actual torsion.
Neither the desired equality nor a competitor certificate is an input. -/
theorem Gamma_chartMetric_eq_chartGamma (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) :
    C2AmbientLorentzChartConnection.Gamma (chartMetric P a p) u = chartGamma P a p u := by
  symm
  apply C2AmbientLorentzChartConnection.Gamma_unique (chartMetric P a p)
    (fun x hx v w => chartMetric_symmetric P a p x hx v w)
    (fun x hx v hv => chartMetric_nondegenerate P a p x hx v hv) u hu
    (chartGamma P a p u)
  · exact chartGamma_torsion_free P a p u hu
  · intro v w z
    exact chartMetric_compatible P a p u hu v w z

/-- Constructed OUTPUT. The native curve is LITERALLY allParameter composed
with the retained coordinate curve; its tangent below is the actual mfderiv
of that same composite, evaluated at 1. No such record is a public input. -/
structure NativeTimelikeAffineSegment (a : Piece) (p : Sphere)
    (h : ℝ) (x y : Attached P) where
  coordinate : ℝ → E4
  timeDomain : Set ℝ
  time_open : IsOpen timeDomain
  closed_subset : Icc 0 h ⊆ timeDomain
  coordinate_C2 : ContDiffOn ℝ 2 coordinate timeDomain
  in_target : ∀ t ∈ timeDomain,coordinate t ∈ (allChart P a p).target
  coordinate_derivative : ∀ t ∈ timeDomain,HasDerivAt coordinate (deriv coordinate t) t
  coordinate_acceleration : ∀ t ∈ timeDomain,
    HasDerivAt (deriv coordinate)
      (-chartGamma P a p (coordinate t) (deriv coordinate t) (deriv coordinate t)) t
  native_C2 : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2
    (allParameter P a p ∘ coordinate) timeDomain
  native_derivative : ∀ t ∈ timeDomain,
    mfderiv 𝓘(ℝ,ℝ) ProductModel (allParameter P a p ∘ coordinate) t 1 =
      mfderiv CoordinateModel ProductModel (allParameter P a p)
        (coordinate t) (deriv coordinate t)
  native_timelike : ∀ t ∈ timeDomain,
    metric P ((allParameter P a p ∘ coordinate) t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (allParameter P a p ∘ coordinate) t 1)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (allParameter P a p ∘ coordinate) t 1) < 0
  initial : allParameter P a p (coordinate 0) = x
  endpoint : allParameter P a p (coordinate h) = y

/-- Internal return of a segment already constructed by the generic
joining theorem. This is not a supplied physical applicability premise. -/
private theorem return_segment (a : Piece) (p : Sphere) (h : ℝ) (x y : E4)
    (S : C2LocalTimelikeGeodesicJoining.TimelikeAffineSegment (chartMetric P a p) (allChart P a p).target h x y) :
    Nonempty (NativeTimelikeAffineSegment P a p h
      (allParameter P a p x) (allParameter P a p y)) := by
  have hD (t : ℝ) (ht : t ∈ S.timeDomain) :
      mfderiv 𝓘(ℝ,ℝ) ProductModel (allParameter P a p ∘ S.curve) t 1 =
        mfderiv CoordinateModel ProductModel (allParameter P a p)
          (S.curve t) (deriv S.curve t) := by
    have hc := mfderiv_comp_apply t
      ((allParameter_analyticAt P a p (S.curve t) (S.in_domain t ht)).mdifferentiableAt
        (by simp)) (S.derivative t ht).differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv,(S.derivative t ht).hasFDerivAt.fderiv] at hc
    have he : (ContinuousLinearMap.toSpanSingleton ℝ (deriv S.curve t)) (1 : ℝ) =
        deriv S.curve t := by
      simp (config := {congrConsts := false}) only
        [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    exact hc.trans (congrArg
      (fun v : E4 => mfderiv CoordinateModel ProductModel
        (allParameter P a p) (S.curve t) v) he)
  refine ⟨{
    coordinate := S.curve
    timeDomain := S.timeDomain
    time_open := S.time_open
    closed_subset := S.closed_subset
    coordinate_C2 := S.regularity
    in_target := S.in_domain
    coordinate_derivative := S.derivative
    coordinate_acceleration := ?_
    native_C2 := ?_
    native_derivative := hD
    native_timelike := ?_
    initial := congrArg (allParameter P a p) S.initial
    endpoint := congrArg (allParameter P a p) S.endpoint }⟩
  · intro t ht
    rw [←Gamma_chartMetric_eq_chartGamma P a p (S.curve t) (S.in_domain t ht)]
    exact S.acceleration t ht
  · have hp2 : ContMDiffOn CoordinateModel ProductModel 2 (allParameter P a p)
        (allChart P a p).target := fun u hu =>
      ((allParameter_analyticAt P a p u hu).of_le le_top).contMDiffWithinAt
    exact hp2.comp S.regularity.contMDiffOn S.in_domain
  · intro t ht
    rw [hD t ht]
    change metric P (allParameter P a p (S.curve t))
      (mfderiv CoordinateModel ProductModel (allParameter P a p)
        (S.curve t) (deriv S.curve t))
      (mfderiv CoordinateModel ProductModel (allParameter P a p)
        (S.curve t) (deriv S.curve t)) < 0
    have he := chartMetric_native_return P a p (S.curve t) (S.in_domain t ht)
      (deriv S.curve t) (deriv S.curve t)
    simp (config := {congrConsts := false}) only [allDerivativeEquiv_apply] at he
    rw [←he]
    exact S.timelike t ht

/-- Actual native-open joining around EVERY actual target center. Every
pair of native points in W has C2 segments x→b→y with one fixed positive
endpoint time. Norms are those of actual native derivatives, on an open time
set containing the full closed segment, including both endpoints. The join
is piecewise; no matching tangent or global future orientation is claimed. -/
theorem actual_local_native_two_piece_timelike_joining
    (a : Piece) (p : Sphere) (u : E4) (hu : u ∈ (allChart P a p).target) :
    ∃ (W : Set (Attached P)) (h : ℝ) (b : Attached P),
      IsOpen W ∧ allParameter P a p u ∈ W ∧
      W ⊆ (allChart P a p).source ∧ 0 < h ∧ b ∈ (allChart P a p).source ∧
      ∀ x ∈ W,∀ y ∈ W,
        Nonempty (NativeTimelikeAffineSegment P a p h x b) ∧
        Nonempty (NativeTimelikeAffineSegment P a p h b y) := by
  obtain ⟨N,h,b,hN,huN,hNU,hh,hb,hjoin⟩ :=
    C2LocalTimelikeGeodesicJoining.actual_local_two_piece_timelike_joining (chartMetric P a p)
      (allChart P a p).open_target (chartMetric_contDiffOn P a p)
      (fun x hx v w => chartMetric_symmetric P a p x hx v w)
      (fun x hx v hv => chartMetric_nondegenerate P a p x hx v hv)
      u hu (chartMetric_has_negative_vector P a p u hu)
  let W : Set (Attached P) := allParameter P a p '' N
  have hW : IsOpen W := by
    change IsOpen (allParameter P a p '' N)
    rw [←allChart_inverse]
    exact (allChart P a p).isOpen_image_symm_of_subset_target hN hNU
  have hsource (x : E4) (hx : x ∈ (allChart P a p).target) :
      allParameter P a p x ∈ (allChart P a p).source := by
    rw [←allChart_inverse]
    exact (allChart P a p).map_target hx
  refine ⟨W,h,allParameter P a p b,hW,⟨u,huN,rfl⟩,?_,hh,hsource b hb,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    exact hsource x (hNU hx)
  · rintro X ⟨x,hx,rfl⟩ Y ⟨y,hy,rfl⟩
    obtain ⟨⟨S⟩,⟨T⟩⟩ := hjoin x hx y hy
    exact ⟨return_segment P a p h x b S,return_segment P a p h b y T⟩

/-- Genuine whole-native-carrier return, using the accepted all-point cover.
Corners, both poles, every piece and all native directions remain included. -/
theorem all_point_native_two_piece_timelike_joining (z : Attached P) :
    ∃ (a : Piece) (p : Sphere) (W : Set (Attached P)) (h : ℝ) (b : Attached P),
      IsOpen W ∧ z ∈ W ∧ W ⊆ (allChart P a p).source ∧
      0 < h ∧ b ∈ (allChart P a p).source ∧
      ∀ x ∈ W,∀ y ∈ W,
        Nonempty (NativeTimelikeAffineSegment P a p h x b) ∧
        Nonempty (NativeTimelikeAffineSegment P a p h b y) := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  obtain ⟨W,h,b,hW,huW,hsource,hh,hb,hjoin⟩ :=
    actual_local_native_two_piece_timelike_joining P a p u hu
  exact ⟨a,p,W,h,b,hW,hz ▸ huW,hsource,hh,hb,hjoin⟩

end SixBirdsQGGR.Continuum.C2KerrLorentzConnectionReturn
end
