import SixBirdsQGGR.Continuum.KerrAttachedGlobalOrientation
import SixBirdsQGGR.Continuum.KerrAttachedLorentzianSignature
import SixBirdsQGGR.Continuum.KerrRadialCausalBarriers
import SixBirdsQGGR.Continuum.KerrAttachedRadius

/-! P5160 SOURCE ONLY, original V2.C2.FAMILY. Actual global/local future-cone
compatibility and return of the signed radial barrier to the EXISTING actual
global attachedRadius. Global orientation/signature/metric are accepted imports.
P5152 radial causal barriers and P5156 attached radius are intended SOURCE-ONLY
imports at construction time; no acceptance of those modules is asserted here.
No new field, metric, radius, continuous frame, causal classification or horizon
recognition is assumed. Root owns compilation/import/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrAttachedFutureCone
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition C2KerrHorizonTransition.Actual
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrActualTimeOrientation
open C2KerrAttachedGlobalOrientation C2KerrAttachedLorentzianSignature
open C2KerrRadialCausalBarriers C2KerrAttachedRadius C2KerrAttachedHausdorff

variable (P : C2KerrCornerAttachment.Parameters)

/-! First endpoint: active positive weights connect the ACTUAL global field
to EVERY local field on its actual earned orientation domain. -/

theorem globalField_localField_pairing_return (a : Piece) (z : Attached P) :
    metric P z (globalField P z) (localField P a z)=
      ∑ b∈(weights P).finsupport z,
        weights P b z*metric P z (localField P b z) (localField P a z) := by
  rw [globalField_finite_return]
  change metricBilin P z _ _=
    ∑ b∈(weights P).finsupport z,weights P b z*metricBilin P z _ _
  simp (config := {congrConsts := false}) only [map_sum,map_smul,LinearMap.coe_sum,
    Finset.sum_apply,LinearMap.smul_apply,smul_eq_mul]

/-- The missing actual GLOBAL-field-to-local-reference sign, on EVERY U a.
Only pointwise native bilinearity and positive active weights enter. -/
theorem globalField_localField_pairing_negative (a : Piece) (z : Attached P)
    (hz : z∈U P a) : metric P z (globalField P z) (localField P a z)< 0 := by
  rw [globalField_localField_pairing_return]
  have hlt : (∑ b∈(weights P).finsupport z,
      weights P b z*metric P z (localField P b z) (localField P a z))<
      ∑ b∈(weights P).finsupport z,(0:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (active_nonempty P z)
    intro b hb
    exact mul_neg_of_pos_of_neg (active_weight_positive P z b hb)
      (localField_pairing_negative P b a z (active_mem_U P z b hb) hz)
  simpa (config := {congrConsts := false}) only [Finset.sum_const_zero] using hlt

theorem localField_globalField_pairing_negative (a : Piece) (z : Attached P)
    (hz : z∈U P a) : metric P z (localField P a z) (globalField P z)< 0 := by
  rw [metric_symmetric]
  exact globalField_localField_pairing_negative P a z hz

/-! Second endpoint: an intrinsic native cone law. The frame is the accepted
pointwise actual frame; no continuity or global trivialization is used. -/

def nativeCoordinates (z : Attached P) (X : GlobalNative P z) : Null.Coord :=
  (globalFrame P z).symm X

theorem metric_nativeCoordinates_return (z : Attached P) (X Y : GlobalNative P z) :
    metric P z X Y=coordinatePair (nativeCoordinates P z X) (nativeCoordinates P z Y) := by
  have h := globalFrame_pairing P z ((globalFrame P z).symm X) ((globalFrame P z).symm Y)
  simp (config := {congrConsts := false}) only [LinearEquiv.apply_symm_apply] at h
  exact h

theorem nativeCoordinates_ne_zero (z : Attached P) (X : GlobalNative P z) (hX : X≠0) :
    nativeCoordinates P z X≠0 := by
  intro hz
  apply hX
  exact (globalFrame P z).symm.injective
    (by simpa (config := {congrConsts := false}) only [map_zero] using hz)

/-- Nonzero null AND strictly timelike native vectors are both included.
This uses the intended P5152 nonzero-causal boundary law. -/
theorem native_causal_timelike_pairing_ne_zero (z : Attached P) (X T : GlobalNative P z)
    (hX : metric P z X X≤ 0) (hX0 : X≠0) (hT : metric P z T T< 0) :
    metric P z X T≠0 := by
  have hcoord := nativeCoordinates_ne_zero P z X hX0
  simp (config := {congrConsts := false}) only [metric_nativeCoordinates_return] at hX hT ⊢
  exact coordinate_causal_timelike_ne_zero _ _ hX hcoord hT

theorem native_causal_timelike_pairing_negative_iff (z : Attached P) (X T : GlobalNative P z)
    (hX : metric P z X X≤ 0) (hX0 : X≠0) (hT : metric P z T T< 0) :
    metric P z X T< 0 ↔
      0<(nativeCoordinates P z X) 0*(nativeCoordinates P z T) 0 := by
  have hcoord := nativeCoordinates_ne_zero P z X hX0
  simp (config := {congrConsts := false}) only [metric_nativeCoordinates_return] at hX hT ⊢
  exact coordinate_causal_timelike_negative_iff _ _ hX hcoord hT

theorem native_causal_cone_transitive (z : Attached P) (X A B : GlobalNative P z)
    (hX : metric P z X X≤ 0) (hX0 : X≠0)
    (hA : metric P z A A< 0) (hB : metric P z B B< 0)
    (hXA : metric P z X A< 0) (hAB : metric P z A B< 0) :
    metric P z X B< 0 := by
  have hcoord := nativeCoordinates_ne_zero P z X hX0
  simp (config := {congrConsts := false}) only [metric_nativeCoordinates_return] at hX hA hB hXA hAB ⊢
  exact coordinate_causal_cone_transitive _ _ _ hX hcoord hA hB hXA hAB

/-- Intrinsic cone equivalence for ANY compatible actual timelike reference
pair and ANY actual nonzero causal native vector. No reference field assumed. -/
theorem compatible_references_future_iff (z : Attached P) (X A B : GlobalNative P z)
    (hX : metric P z X X≤ 0) (hX0 : X≠0)
    (hA : metric P z A A< 0) (hB : metric P z B B< 0)
    (hAB : metric P z A B< 0) :
    metric P z X A< 0 ↔ metric P z X B< 0 := by
  constructor
  · intro hXA
    exact native_causal_cone_transitive P z X A B hX hX0 hA hB hXA hAB
  · intro hXB
    have hBA : metric P z B A< 0 := by rw [metric_symmetric]; exact hAB
    exact native_causal_cone_transitive P z X B A hX hX0 hB hA hXB hBA

/-! Third endpoint: future relative to the actual GLOBAL field is equivalent
to each genuine local future condition, using actual inverse differentials. -/

theorem global_future_iff_localField (a : Piece) (z : Attached P) (hz : z∈U P a)
    (X : GlobalNative P z) (hX : metric P z X X≤ 0) (hX0 : X≠0) :
    metric P z X (globalField P z)< 0 ↔ metric P z X (localField P a z)< 0 :=
  compatible_references_future_iff P z X (globalField P z) (localField P a z)
    hX hX0 (globalField_timelike P z) (localField_timelike P a z hz)
    (globalField_localField_pairing_negative P a z hz)

/-- Complete actual inverse-chart metric return against the native reference.
This is an equality of ACTUAL global and local metric contractions. -/
theorem localField_pairing_return (a : Piece) (z : Attached P) (hz : z∈U P a)
    (X : GlobalNative P z) :
    metric P z X (localField P a z)=
      localMetric P a ((parameter P a).symm z)
        (mfderiv ProductModel ProductModel (parameter P a).symm z X)
        (nativeReference P a ((parameter P a).symm z)) := by
  have ht := U_target P a hz
  have hx := (parameter P a).map_target ht
  have hi := parameter_inverse_derivative P a ((parameter P a).symm z) hx
    (nativeReference P a ((parameter P a).symm z))
  rw [(parameter P a).right_inv ht] at hi
  rw [metric_transport_return P a z ht]
  unfold transported localField
  exact congrArg
    (fun W : Native ((parameter P a).symm z) => localMetric P a ((parameter P a).symm z)
      (mfderiv ProductModel ProductModel (parameter P a).symm z X) W) hi

/-- EVERY earned cover member, old EF or smaller corner seed, identifies
exactly the same nonzero causal future cone as the actual global field. -/
theorem global_future_iff_local_inverse (a : Piece) (z : Attached P) (hz : z∈U P a)
    (X : GlobalNative P z) (hX : metric P z X X≤ 0) (hX0 : X≠0) :
    metric P z X (globalField P z)< 0 ↔
      localMetric P a ((parameter P a).symm z)
        (mfderiv ProductModel ProductModel (parameter P a).symm z X)
        (nativeReference P a ((parameter P a).symm z))< 0 := by
  rw [global_future_iff_localField P a z hz X hX hX0,localField_pairing_return P a z hz X]

theorem localField_parameter_return (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) :
    localField P a (parameter P a x)=mfderiv ProductModel ProductModel
      (parameter P a) x (nativeReference P a x) := by
  unfold localField
  rw [(parameter P a).left_inv hx]

/-- Forward native-chart form, with nonzero causal local vectors transported
by the actual earned parameter differential. -/
theorem global_future_iff_parameter_reference (a : Piece) (x : Space)
    (hx : x∈orientationDomain P a) (X : Native x)
    (hX : localMetric P a x X X≤ 0) (hX0 : X≠0) :
    metric P (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)
      (globalField P (parameter P a x))< 0 ↔
      localMetric P a x X (nativeReference P a x)< 0 := by
  have hs := orientationDomain_subset P a hx
  have hz : parameter P a x∈U P a := ⟨x,hx,rfl⟩
  have hglobal : metric P (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)
      (mfderiv ProductModel ProductModel (parameter P a) x X)≤ 0 := by
    rw [parameter_metric_return P a x hs]
    exact hX
  have hglobal0 : mfderiv ProductModel ProductModel (parameter P a) x X≠0 := by
    intro he
    apply hX0
    exact (parameter_derivative_bijective P a x hs).1
      (by simpa (config := {congrConsts := false}) only [map_zero] using he)
  rw [global_future_iff_localField P a (parameter P a x) hz _ hglobal hglobal0,
    localField_parameter_return P a x hs,parameter_metric_return P a x hs]

/-- Actual old EF future condition. The full regular carrier is retained,
including negative r and regular off-ring r=0; no Delta premise is needed. -/
theorem global_future_iff_old_native_reference (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)) (X : Native x)
    (hX : nativeSignedMetric (efSign c.1) P.M P.a x X X≤ 0) (hX0 : X≠0) :
    metric P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)
      (globalField P (parameter P (.ef c) x))< 0 ↔
      nativeSignedMetric (efSign c.1) P.M P.a x X
        (nativeEFOrientation (C2KerrPuncturedCollarEmbeddings.regularParameters P) c x)< 0 := by
  exact global_future_iff_parameter_reference P (.ef c) x hx X hX hX0

/-- Actual small seed future condition for every outer/inner integer tag.
There is NO claim that its constant direction is valid on a full collar. -/
theorem global_future_iff_seed_native_reference (t : Tag) (x : Space)
    (hx : x∈seedSet P t.1) (X : Native x)
    (hX : localMetric P (.corner t) x X X≤ 0) (hX0 : X≠0) :
    metric P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x X)
      (globalField P (parameter P (.corner t) x))< 0 ↔
      localMetric P (.corner t) x X (nativeCornerDirection t.1 x)< 0 :=
  global_future_iff_parameter_reference P (.corner t) x hx X hX hX0

/-! Fourth endpoint: the local radial barrier is returned to the EXISTING
actual attachedRadius. This endpoint uses SOURCE-ONLY intended P5152/P5156. -/

theorem global_future_old_push_radial_sign (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P))
    (hD : Delta P.M P.a (x.1 1)< 0) (X : Native x)
    (hX : nativeSignedMetric (efSign c.1) P.M P.a x X X≤ 0) (hX0 : X≠0)
    (hf : metric P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)
      (globalField P (parameter P (.ef c) x))< 0) :
    (· * · : ℝ → ℝ → ℝ) (sheetSign c.2)
      (mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (parameter P (.ef c) x)
        (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X))< 0 := by
  have hlocal := (global_future_iff_old_native_reference P c x hx X hX hX0).mp hf
  have h := native_future_causal_radial_sign
    (C2KerrPuncturedCollarEmbeddings.regularParameters P) c x hx hD X hX hX0 hlocal
  rw [radialCoordinate_mfderiv] at h
  rw [old_radius_mfderiv P c x hx X]
  exact h

/-- EVERY actual global native tangent at EVERY old EF parameter point is
covered, by surjectivity of its actual derivative. Nonzero null vectors remain
included. This uses the original attachedRadius, not a replacement function. -/
theorem global_future_old_native_radial_sign (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P))
    (hD : Delta P.M P.a (x.1 1)< 0)
    (X : GlobalNative P (parameter P (.ef c) x))
    (hX : metric P (parameter P (.ef c) x) X X≤ 0) (hX0 : X≠0)
    (hf : metric P (parameter P (.ef c) x) X (globalField P (parameter P (.ef c) x))< 0) :
    (· * · : ℝ → ℝ → ℝ) (sheetSign c.2)
      (mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (parameter P (.ef c) x) X)< 0 := by
  have hs : x∈(parameter P (.ef c)).source := by rwa [parameter_source]
  obtain ⟨Y,rfl⟩ := (parameter_derivative_bijective P (.ef c) x hs).2 X
  have hY : nativeSignedMetric (efSign c.1) P.M P.a x Y Y≤ 0 := by
    rw [oldEF_metric_return P c x hx Y Y] at hX
    exact hX
  have hY0 : Y≠0 := by
    intro he
    apply hX0
    rw [he,map_zero]
  exact global_future_old_push_radial_sign P c x hx hD Y hY hY0 hf

end SixBirdsQGGR.Continuum.C2KerrAttachedFutureCone
end
