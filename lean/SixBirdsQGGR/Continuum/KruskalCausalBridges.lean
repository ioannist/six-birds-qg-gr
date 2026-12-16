import SixBirdsQGGR.Continuum.GlobalSphereKruskal

/-!
P4836 SOURCE-ONLY candidate. This file has not been compiled.

The existing genuine full-sphere Kruskal metric and its existing frame-defined
orientation determine the cone; no cone/sign implication is assumed as a field.
Every statement is uniform in M > 0, x in UV < 1, and all sphere tangents.
Zero tangent is retained. No causal-curve or escape-set theorem is claimed.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2GlobalSphere

/-- The actual orientation pairing, derived from the existing stable frame. -/
theorem productPairing_orientation (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (u : Fiber x) :
    productPairing M hM x u (productOrientation M hM x) =
      -(u.1 0 / 2 + productC M hM x * u.1 1) := by
  calc
    productPairing M hM x u (productOrientation M hM x) =
        productPairing M hM x (productFrame M hM x (productUnframe M hM x u))
          (productFrame M hM x (1, 0)) :=
      congrArg (fun v : Fiber x => productPairing M hM x v (productOrientation M hM x))
        (productFrame_right_inverse M hM x hx u).symm
    _ = -(productUnframe M hM x u).1 := by
      rw [productFrame_pairing M hM x hx]
      simp
    _ = -(u.1 0 / 2 + productC M hM x * u.1 1) := by
      simp only [productUnframe]
      ring

/-- Exact polynomial normal form, with the entire actual angular tangent. -/
theorem productPairing_self (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (u : Fiber x) :
    productPairing M hM x u u =
      -2 * productC M hM x * u.1 0 * u.1 1 +
        (productRadius M hM x)^2 * round x.2 u.2 u.2 := by
  unfold productPairing
  ring

theorem product_angular_energy_nonneg (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (u : Fiber x) :
    0 ≤ (productRadius M hM x)^2 * round x.2 u.2 u.2 := by
  rw [round_positive]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Native causal cone plus the actual chosen orientation forces both null
coordinate velocities to be nonnegative, at every angular point and tangent. -/
theorem productFuture_null_coordinates (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (u : Fiber x)
    (hu : ProductFuture M hM x u) :
    0 ≤ u.1 0 ∧ 0 ≤ u.1 1 := by
  have hC : 0 < productC M hM x := productC_positive M hM hx
  have hA := product_angular_energy_nonneg M hM x u
  have hg := hu.1
  rw [productPairing_self] at hg
  have hmul : 0 ≤ (2 * productC M hM x) * (u.1 0 * u.1 1) := by
    nlinarith only [hg, hA]
  have hab : 0 ≤ u.1 0 * u.1 1 :=
    nonneg_of_mul_nonneg_right hmul (by positivity)
  have htime := hu.2
  rw [productPairing_orientation M hM x hx u] at htime
  constructor
  · by_contra ha
    have ha' : u.1 0 < 0 := lt_of_not_ge ha
    have hb : u.1 1 ≤ 0 := by
      by_contra hb
      have hb' : 0 < u.1 1 := lt_of_not_ge hb
      exact (mul_neg_of_neg_of_pos ha' hb').not_ge hab
    have hCb : productC M hM x * u.1 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC.le hb
    linarith
  · by_contra hb
    have hb' : u.1 1 < 0 := lt_of_not_ge hb
    have ha : u.1 0 ≤ 0 := by
      by_contra ha
      have ha' : 0 < u.1 0 := lt_of_not_ge ha
      exact (mul_neg_of_pos_of_neg ha' hb').not_ge hab
    have hCb : productC M hM x * u.1 1 < 0 := mul_neg_of_pos_of_neg hC hb'
    linarith

/-- Exact cone criterion on the original full-sphere fiber. The angular
energy bound remains present: coordinate signs alone do not characterize it. -/
theorem productFuture_iff_null_coordinates (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (u : Fiber x) :
    ProductFuture M hM x u ↔
      0 ≤ u.1 0 ∧ 0 ≤ u.1 1 ∧
        (productRadius M hM x)^2 * round x.2 u.2 u.2 ≤
          2 * productC M hM x * u.1 0 * u.1 1 := by
  constructor
  · intro hu
    have hs := productFuture_null_coordinates M hM x hx u hu
    refine ⟨hs.1, hs.2, ?_⟩
    have hg := hu.1
    rw [productPairing_self] at hg
    linarith
  · rintro ⟨ha, hb, henergy⟩
    constructor
    · rw [productPairing_self]
      linarith
    · rw [productPairing_orientation M hM x hx u]
      have hCb : 0 ≤ productC M hM x * u.1 1 :=
        mul_nonneg (productC_positive M hM hx).le hb
      linarith

/-- Same sign return on the actual manifold tangent, through the already
constructed and proved genuine product tangent identification. -/
theorem actualProductFuture_null_coordinates (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain)
    (u : TangentSpace ProductModel x)
    (hu : ProductFuture M hM x (actualProductTangentEquiv x u)) :
    0 ≤ (actualProductTangentEquiv x u).1 0 ∧
      0 ≤ (actualProductTangentEquiv x u).1 1 :=
  productFuture_null_coordinates M hM x hx (actualProductTangentEquiv x u) hu

/-- A genuine fiber vector with zero angular velocity; a and b are arbitrary
real null-coordinate velocities, not a finite sign table. -/
def productRadialTangent (x : ProductSpace) (a b : ℝ) : Fiber x :=
  (angles a b, 0)

theorem productRadialTangent_U_ne_zero (x : ProductSpace) (a : ℝ) (ha : a ≠ 0) :
    productRadialTangent x a 0 ≠ 0 := by
  intro h
  apply ha
  have hU := congrArg (fun u : Fiber x => u.1 0) h
  simpa [productRadialTangent, angles] using hU

theorem productRadialTangent_V_ne_zero (x : ProductSpace) (b : ℝ) (hb : b ≠ 0) :
    productRadialTangent x 0 b ≠ 0 := by
  intro h
  apply hb
  have hV := congrArg (fun u : Fiber x => u.1 1) h
  simpa [productRadialTangent, angles] using hV

theorem productRadialTangent_future_iff (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (a b : ℝ) :
    ProductFuture M hM x (productRadialTangent x a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  constructor
  · intro hu
    simpa [productRadialTangent, angles] using
      productFuture_null_coordinates M hM x hx (productRadialTangent x a b) hu
  · rintro ⟨ha, hb⟩
    apply (productFuture_iff_null_coordinates M hM x hx
      (productRadialTangent x a b)).2
    refine ⟨?_, ?_, ?_⟩
    · simpa [productRadialTangent, angles] using ha
    · simpa [productRadialTangent, angles] using hb
    · have hC : 0 ≤ 2 * productC M hM x := by
        have := productC_positive M hM hx
        positivity
      simpa [productRadialTangent, angles, round] using
        (mul_nonneg (mul_nonneg hC ha) hb)

/-- Arbitrary nonnegative speed along the forward U-null ray. -/
theorem productRadialTangent_U_future_null (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (a : ℝ) (ha : 0 ≤ a) :
    ProductFuture M hM x (productRadialTangent x a 0) ∧
      productPairing M hM x (productRadialTangent x a 0)
        (productRadialTangent x a 0) = 0 := by
  refine ⟨(productRadialTangent_future_iff M hM x hx a 0).2 ⟨ha, le_rfl⟩, ?_⟩
  simp [productPairing, productRadialTangent, angles, round]

/-- Arbitrary nonnegative speed along the forward V-null ray. -/
theorem productRadialTangent_V_future_null (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (b : ℝ) (hb : 0 ≤ b) :
    ProductFuture M hM x (productRadialTangent x 0 b) ∧
      productPairing M hM x (productRadialTangent x 0 b)
        (productRadialTangent x 0 b) = 0 := by
  refine ⟨(productRadialTangent_future_iff M hM x hx 0 b).2 ⟨le_rfl, hb⟩, ?_⟩
  simp [productPairing, productRadialTangent, angles, round]

/-- The original cone lawfully includes pauses. -/
theorem productFuture_zero (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) :
    ProductFuture M hM x (0 : Fiber x) := by
  apply (productFuture_iff_null_coordinates M hM x hx 0).2
  simp [round]

end SixBirdsQGGR.Continuum.C2GlobalSphere

end


/-!
P4837 SOURCE ONLY: this file has not been compiled or axiom-audited.
The first namespace uses only KruskalTargets. GlobalSphereKruskal is imported
for the three final adapters to the actual E2 x S2 target.
No causal-curve, conformal-boundary, or event-horizon recognition is asserted.
-/

noncomputable section
open Set Filter

namespace SixBirdsQGGR.Continuum.C2Kruskal

/-- The actual positive real inverse reverses order on its native image. -/
theorem radius_strictAntiOn (M : ℝ) (hM : 0 < M) :
    StrictAntiOn (radius M hM) (Iio 1) := by
  intro s hs t ht hst
  apply ((radialF_strictAntiOn M hM).lt_iff_gt
    (radius_spec M hM hs).1 (radius_spec M hM ht).1).mp
  simpa only [(radius_spec M hM hs).2, (radius_spec M hM ht).2] using hst

/-- Exact comparison with any positive real radius; no rational surrogate. -/
theorem le_radius_iff (M : ℝ) (hM : 0 < M) {s r : ℝ}
    (hs : s < 1) (hr : 0 < r) :
    r ≤ radius M hM s ↔ s ≤ radialF M r := by
  simpa only [(radius_spec M hM hs).2] using
    ((radialF_strictAntiOn M hM).le_iff_ge (radius_spec M hM hs).1 hr).symm

theorem radius_le_iff (M : ℝ) (hM : 0 < M) {s r : ℝ}
    (hs : s < 1) (hr : 0 < r) :
    radius M hM s ≤ r ↔ radialF M r ≤ s := by
  simpa only [(radius_spec M hM hs).2] using
    ((radialF_strictAntiOn M hM).le_iff_ge hr (radius_spec M hM hs).1).symm

theorem radius_le_horizon_iff (M : ℝ) (hM : 0 < M) {s : ℝ} (hs : s < 1) :
    radius M hM s ≤ 2 * M ↔ 0 ≤ s := by
  simpa only [radialF_horizon M hM] using
    radius_le_iff M hM hs (show 0 < 2 * M by positivity)

theorem horizon_lt_radius_iff (M : ℝ) (hM : 0 < M) {s : ℝ} (hs : s < 1) :
    2 * M < radius M hM s ↔ s < 0 := by
  simpa only [not_le] using not_congr (radius_le_horizon_iff M hM hs)

/-- The explicit owned bracket supplies a point below every real threshold;
strict decrease propagates that bound to the whole tail. -/
theorem radialF_tendsto_atTop_atBot (M : ℝ) (hM : 0 < M) :
    Tendsto (radialF M) atTop atBot := by
  refine tendsto_atTop_atBot.mpr ?_
  intro b
  let r : ℝ := 2 * M * (|b| + 2)
  have hbr : 0 < r ∧ radialF M r < b := radialF_bracket M b hM
  refine ⟨r, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := hbr.1.le.trans ht
  have hmono : radialF M t ≤ radialF M r :=
    (radialF_strictAntiOn_nonnegative M hM).antitoneOn hbr.1.le ht0 ht
  exact hmono.trans hbr.2.le

/-- Actual escape of the native positive real inverse. For each requested
lower bound b, the explicit cutoff is radialF M (max b 1). -/
theorem radius_tendsto_atBot_atTop (M : ℝ) (hM : 0 < M) :
    Tendsto (radius M hM) atBot atTop := by
  refine tendsto_atBot_atTop.mpr ?_
  intro b
  let r : ℝ := max b 1
  have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right b 1)
  refine ⟨radialF M r, ?_⟩
  intro s hs
  have hs1 : s < 1 := hs.trans_lt (radialF_lt_one M r hM hr)
  have hbr : b ≤ r := le_max_left b 1
  exact hbr.trans ((le_radius_iff M hM hs1 hr).mpr hs)

/-- On every eventually native input family, radius escape is exactly
escape of the null-coordinate product to negative infinity. The filter is
arbitrary; neither sequentiality nor nontriviality is required. -/
theorem radius_tendsto_atTop_iff (M : ℝ) (hM : 0 < M)
    {α : Type*} {l : Filter α} {s : α → ℝ} (hs : ∀ᶠ t in l, s t < 1) :
    Tendsto (fun t => radius M hM (s t)) l atTop ↔ Tendsto s l atBot := by
  constructor
  · intro h
    have hh : Tendsto (fun t => radialF M (radius M hM (s t))) l atBot :=
      (radialF_tendsto_atTop_atBot M hM).comp h
    have heq : (fun t => radialF M (radius M hM (s t))) =ᶠ[l] s := by
      filter_upwards [hs] with t ht
      exact (radius_spec M hM ht).2
    exact Filter.Tendsto.congr' heq hh
  · intro h
    exact (radius_tendsto_atBot_atTop M hM).comp h

end SixBirdsQGGR.Continuum.C2Kruskal

namespace SixBirdsQGGR.Continuum.C2GlobalSphere

/-- Full-sphere adapter: the angular point is unrestricted. -/
theorem productRadius_le_horizon_iff (M : ℝ) (hM : 0 < M)
    {x : ProductSpace} (hx : x ∈ productDomain) :
    productRadius M hM x ≤ 2 * M ↔ 0 ≤ x.1 0 * x.1 1 := by
  exact C2Kruskal.radius_le_horizon_iff M hM hx

theorem horizon_lt_productRadius_iff (M : ℝ) (hM : 0 < M)
    {x : ProductSpace} (hx : x ∈ productDomain) :
    2 * M < productRadius M hM x ↔ x.1 0 * x.1 1 < 0 := by
  exact C2Kruskal.horizon_lt_radius_iff M hM hx

/-- Analytic return for any eventually native full-sphere curve or family.
Future causality and regularity are deliberately not hypotheses of this
purely analytic statement and must be established by the curve construction. -/
theorem productRadius_tendsto_atTop_iff (M : ℝ) (hM : 0 < M)
    {α : Type*} {l : Filter α} {γ : α → ProductSpace}
    (hγ : ∀ᶠ t in l, γ t ∈ productDomain) :
    Tendsto (fun t => productRadius M hM (γ t)) l atTop ↔
      Tendsto (fun t => (γ t).1 0 * (γ t).1 1) l atBot := by
  exact C2Kruskal.radius_tendsto_atTop_iff M hM hγ

end SixBirdsQGGR.Continuum.C2GlobalSphere

end

noncomputable section
namespace SixBirdsQGGR.Continuum.C2GlobalSphere

/-- Dropping time orientation admits a past null vector. The rejection is
derived directly from the actual orientation pairing, not the sign theorem. -/
theorem backward_null_control (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) :
    productPairing M hM x (productRadialTangent x (-1) 0)
      (productRadialTangent x (-1) 0) = 0 ∧
      ¬ProductFuture M hM x (productRadialTangent x (-1) 0) := by
  constructor
  · simp [productPairing,productRadialTangent,angles,round]
  · intro h
    have ht := h.2
    rw [productPairing_orientation M hM x hx] at ht
    norm_num [productRadialTangent,angles] at ht

/-- Nonnegative null-coordinate velocities alone do not imply causality:
every nonzero actual angular tangent with zero radial velocity is spacelike. -/
theorem angular_spacelike_control (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain)
    (w : Tangent x.2) (hw : w ≠ 0) :
    let u : Fiber x := (0,w)
    u.1 0 = 0 ∧ u.1 1 = 0 ∧
      0 < productPairing M hM x u u ∧ ¬ProductFuture M hM x u := by
  have hr := productRadius_positive M hM hx
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hg : 0 < productPairing M hM x (0,w) (0,w) := by
    simpa [productPairing,round_positive] using
      mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hn)
  exact ⟨rfl,rfl,hg,fun h => (not_le_of_gt hg) h.1⟩

/-- The angular control is inhabited at every sphere point; it is not a
conditional counterexample over an unspecified nonzero tangent. -/
theorem actual_angular_counterexample (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) :
    ∃ u : Fiber x, u.1 0 = 0 ∧ u.1 1 = 0 ∧
      0 < productPairing M hM x u u ∧ ¬ProductFuture M hM x u := by
  let w : Tangent x.2 := (tangentEuclideanEquiv x.2).symm (angles 1 0)
  have hw : w ≠ 0 := by
    intro hz
    have he := congrArg (tangentEuclideanEquiv x.2) hz
    have he0 := congrArg (fun z : E2 => z 0) he
    norm_num [w,angles] at he0
  exact ⟨(0,w),angular_spacelike_control M hM x hx w hw⟩

end SixBirdsQGGR.Continuum.C2GlobalSphere
end

/-!
P4849 SOURCE ONLY: no compilation or axiom acceptance is claimed.

Native differentiable future curves on the full Kruskal product E2 × S2,
with the existing actual full-sphere metric and time orientation.  Parameters
are real and all obligations hold at every t ≥ 0, including t = 0.  Derivative
fields are actual ambient derivatives, with velocity in the genuine sphere
normal-complement tangent.  Coordinate monotonicity and continuity are earned
below, rather than supplied as fields.  Pauses are admitted by the existing cone.

This declares a native differentiable class.  There is no assertion of equality
with all standard piecewise differentiable or locally Lipschitz causal curves,
nor event-horizon/null-infinity recognition or completion of original C2.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold

namespace SixBirdsQGGR.Continuum.C2GlobalSphere

/-- A genuine product curve whose declared velocity is its actual derivative
after the sphere inclusion.  No order/monotonicity/escape conclusion is a field. -/
structure NativeFutureCurve (M : ℝ) (hM : 0 < M) where
  curve : ℝ → ProductSpace
  velocity : ∀ t, Fiber (curve t)
  inside : ∀ t, 0 ≤ t → curve t ∈ productDomain
  derivativeU : ∀ t, 0 ≤ t →
    HasDerivAt (fun s => (curve s).1 0) ((velocity t).1 0) t
  derivativeV : ∀ t, 0 ≤ t →
    HasDerivAt (fun s => (curve s).1 1) ((velocity t).1 1) t
  derivativeAngular : ∀ t, 0 ≤ t →
    HasDerivAt (fun s => ((curve s).2 : E3)) ((velocity t).2 : E3) t
  future : ∀ t, 0 ≤ t → ProductFuture M hM (curve t) (velocity t)

namespace NativeFutureCurve

variable {M : ℝ} {hM : 0 < M}

/-- The actual metric and time orientation, with the entire angular tangent,
force both coordinate velocities to be nonnegative. -/
theorem velocity_null_nonneg (c : NativeFutureCurve M hM) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (c.velocity t).1 0 ∧ 0 ≤ (c.velocity t).1 1 :=
  productFuture_null_coordinates M hM (c.curve t) (c.inside t ht)
    (c.velocity t) (c.future t ht)

theorem U_monotone (c : NativeFutureCurve M hM) :
    MonotoneOn (fun t => (c.curve t).1 0) (Ici (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · intro t ht
    exact (c.derivativeU t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (c.derivativeU t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(c.derivativeU t ht').deriv]
    exact (c.velocity_null_nonneg ht').1

theorem V_monotone (c : NativeFutureCurve M hM) :
    MonotoneOn (fun t => (c.curve t).1 1) (Ici (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · intro t ht
    exact (c.derivativeV t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (c.derivativeV t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(c.derivativeV t ht').deriv]
    exact (c.velocity_null_nonneg ht').2

/-- Endpoint coordinate bounds for any ordered nonnegative parameters. -/
theorem coordinates_le (c : NativeFutureCurve M hM) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t) :
    (c.curve s).1 0 ≤ (c.curve t).1 0 ∧
      (c.curve s).1 1 ≤ (c.curve t).1 1 :=
  ⟨c.U_monotone hs ht hst, c.V_monotone hs ht hst⟩

theorem U_initial_le (c : NativeFutureCurve M hM) {t : ℝ} (ht : 0 ≤ t) :
    (c.curve 0).1 0 ≤ (c.curve t).1 0 :=
  c.U_monotone (by simp) (by exact ht) ht

theorem V_initial_le (c : NativeFutureCurve M hM) {t : ℝ} (ht : 0 ≤ t) :
    (c.curve 0).1 1 ≤ (c.curve t).1 1 :=
  c.V_monotone (by simp) (by exact ht) ht

theorem U_nonneg (c : NativeFutureCurve M hM)
    (h0 : 0 ≤ (c.curve 0).1 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (c.curve t).1 0 :=
  h0.trans (c.U_initial_le ht)

theorem V_nonneg (c : NativeFutureCurve M hM)
    (h0 : 0 ≤ (c.curve 0).1 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (c.curve t).1 1 :=
  h0.trans (c.V_initial_le ht)

/-- The two scalar derivatives assemble to the genuine E2 derivative, using
the continuous linear equivalence between the finite product and Euclidean E2. -/
theorem derivativeE2 (c : NativeFutureCurve M hM) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (c.curve s).1) (c.velocity t).1 t := by
  have hp : HasDerivAt (fun s => fun i : Fin 2 => (c.curve s).1 i)
      (fun i : Fin 2 => (c.velocity t).1 i) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact c.derivativeU t ht
    · exact c.derivativeV t ht
  exact (PiLp.hasFDerivAt_toLp 2 (fun i : Fin 2 => (c.curve t).1 i)).comp_hasDerivAt t hp

/-- Joint actual ambient derivative of the embedded E2 × S2 curve in E2 × E3.
The angular derivative is that of the actual sphere-inclusion curve; no free
angular coordinate or continuous global tangent frame is supplied. -/
theorem derivativeAmbient (c : NativeFutureCurve M hM) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => ((c.curve s).1, ((c.curve s).2 : E3)))
      ((c.velocity t).1, ((c.velocity t).2 : E3)) t :=
  (c.derivativeE2 ht).prodMk (c.derivativeAngular t ht)

theorem continuousAt (c : NativeFutureCurve M hM) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt c.curve t := by
  have ha : ContinuousAt (fun s => (c.curve s).2) t :=
    tendsto_subtype_rng.mpr (c.derivativeAngular t ht).continuousAt
  exact (c.derivativeE2 ht).continuousAt.prodMk ha

theorem continuousOn (c : NativeFutureCurve M hM) :
    ContinuousOn c.curve (Ici (0 : ℝ)) := by
  intro t ht
  exact (c.continuousAt ht).continuousWithinAt

/-- The declared velocity also determines a unique actual manifold tangent,
through the existing proved product tangent identification.  This definition
does not claim an additional manifold calculus theorem. -/
def actualVelocity (c : NativeFutureCurve M hM) (t : ℝ) :
    TangentSpace ProductModel (c.curve t) :=
  (actualProductTangentEquiv (c.curve t)).symm (c.velocity t)

theorem actualVelocity_returns (c : NativeFutureCurve M hM) (t : ℝ) :
    actualProductTangentEquiv (c.curve t) (c.actualVelocity t) = c.velocity t :=
  (actualProductTangentEquiv (c.curve t)).apply_symm_apply (c.velocity t)

/-- A lawful pause at every actual native point; no nonzero-velocity axiom is
added to the cone or to the curve class. -/
def stationary (M : ℝ) (hM : 0 < M) (x : ProductSpace) (hx : x ∈ productDomain) :
    NativeFutureCurve M hM where
  curve := fun _ => x
  velocity := fun _ => 0
  inside := fun _ _ => hx
  derivativeU := fun t _ => by simpa using (hasDerivAt_const t (x.1 0))
  derivativeV := fun t _ => by simpa using (hasDerivAt_const t (x.1 1))
  derivativeAngular := fun t _ => by simpa using (hasDerivAt_const t (x.2 : E3))
  future := fun _ _ => productFuture_zero M hM x hx

theorem stationary_curve (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (t : ℝ) :
    (stationary M hM x hx).curve t = x := rfl

end NativeFutureCurve
end SixBirdsQGGR.Continuum.C2GlobalSphere
end

/-!
P4850 SOURCE ONLY. No Lean/compiler/axiom check has run on this file.

This consumes P4849's native coordinate-differentiable future half-line class.
Its fields are actual derivatives and the actual metric-defined future cone;
monotonicity and escape are conclusions, not constructor fields. The angular
carrier is the complete genuine sphere, including both poles. Parameter t is
real, with future and domain requirements on t >= 0; the explicit rays are
defined for all real t. No conformal boundary, maximality, future-inextendibility,
standard event horizon, Kerr, evaporation, or original C2 completion is claimed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace SixBirdsQGGR.Continuum.C2GlobalSphere

/-- Forward V-null path with the original sphere point fixed. -/
def nativeVNullRayPath (x : ProductSpace) (t : ℝ) : ProductSpace :=
  (angles (x.1 0) (x.1 1 + t), x.2)

/-- Forward U-null path with the original sphere point fixed. -/
def nativeUNullRayPath (x : ProductSpace) (t : ℝ) : ProductSpace :=
  (angles (x.1 0 + t) (x.1 1), x.2)

theorem nativeVNullRayPath_zero (x : ProductSpace) :
    nativeVNullRayPath x 0 = x := by
  apply Prod.ext
  · ext a
    fin_cases a <;> simp [nativeVNullRayPath, angles]
  · rfl

theorem nativeUNullRayPath_zero (x : ProductSpace) :
    nativeUNullRayPath x 0 = x := by
  apply Prod.ext
  · ext a
    fin_cases a <;> simp [nativeUNullRayPath, angles]
  · rfl

/-- The negative constant U coordinate makes the product decrease. -/
theorem nativeVNullRayPath_inside (x : ProductSpace) (hx : x ∈ productDomain)
    (hU : x.1 0 < 0) {t : ℝ} (ht : 0 ≤ t) :
    nativeVNullRayPath x t ∈ productDomain := by
  change x.1 0 * (x.1 1 + t) < 1
  have hprod : x.1 0 * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hU.le ht
  change x.1 0 * x.1 1 < 1 at hx
  nlinarith only [hx, hprod]

/-- The negative constant V coordinate makes the product decrease. -/
theorem nativeUNullRayPath_inside (x : ProductSpace) (hx : x ∈ productDomain)
    (hV : x.1 1 < 0) {t : ℝ} (ht : 0 ≤ t) :
    nativeUNullRayPath x t ∈ productDomain := by
  change (x.1 0 + t) * x.1 1 < 1
  have hprod : t * x.1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hV.le
  change x.1 0 * x.1 1 < 1 at hx
  nlinarith only [hx, hprod]

/-- Actual native forward V-null ray; every constructor obligation is proved. -/
def nativeVNullRay (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (hx : x ∈ productDomain) (hU : x.1 0 < 0) : NativeFutureCurve M hM where
  curve := nativeVNullRayPath x
  velocity := fun t => productRadialTangent (nativeVNullRayPath x t) 0 1
  inside := fun _ ht => nativeVNullRayPath_inside x hx hU ht
  derivativeU := by
    intro t ht
    simpa [nativeVNullRayPath, productRadialTangent, angles] using
      (hasDerivAt_const t (x.1 0))
  derivativeV := by
    intro t ht
    simpa [nativeVNullRayPath, productRadialTangent, angles] using
      ((hasDerivAt_id t).const_add (x.1 1))
  derivativeAngular := by
    intro t ht
    simpa [nativeVNullRayPath, productRadialTangent] using
      (hasDerivAt_const t (x.2 : E3))
  future := by
    intro t ht
    exact (productRadialTangent_V_future_null M hM (nativeVNullRayPath x t)
      (nativeVNullRayPath_inside x hx hU ht) 1 (by norm_num)).1

/-- Actual native forward U-null ray; every constructor obligation is proved. -/
def nativeUNullRay (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (hx : x ∈ productDomain) (hV : x.1 1 < 0) : NativeFutureCurve M hM where
  curve := nativeUNullRayPath x
  velocity := fun t => productRadialTangent (nativeUNullRayPath x t) 1 0
  inside := fun _ ht => nativeUNullRayPath_inside x hx hV ht
  derivativeU := by
    intro t ht
    simpa [nativeUNullRayPath, productRadialTangent, angles] using
      ((hasDerivAt_id t).const_add (x.1 0))
  derivativeV := by
    intro t ht
    simpa [nativeUNullRayPath, productRadialTangent, angles] using
      (hasDerivAt_const t (x.1 1))
  derivativeAngular := by
    intro t ht
    simpa [nativeUNullRayPath, productRadialTangent] using
      (hasDerivAt_const t (x.2 : E3))
  future := by
    intro t ht
    exact (productRadialTangent_U_future_null M hM (nativeUNullRayPath x t)
      (nativeUNullRayPath_inside x hx hV ht) 1 (by norm_num)).1

theorem nativeVNullRay_zero (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (hx : x ∈ productDomain) (hU : x.1 0 < 0) :
    (nativeVNullRay M hM x hx hU).curve 0 = x :=
  nativeVNullRayPath_zero x

theorem nativeUNullRay_zero (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (hx : x ∈ productDomain) (hV : x.1 1 < 0) :
    (nativeUNullRay M hM x hx hV).curve 0 = x :=
  nativeUNullRayPath_zero x

/-- The rays are genuinely null at every future parameter, not just causal. -/
theorem nativeVNullRay_null (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (hx : x ∈ productDomain) (hU : x.1 0 < 0) {t : ℝ} (ht : 0 ≤ t) :
    productPairing M hM ((nativeVNullRay M hM x hx hU).curve t)
      ((nativeVNullRay M hM x hx hU).velocity t)
      ((nativeVNullRay M hM x hx hU).velocity t) = 0 :=
  (productRadialTangent_V_future_null M hM (nativeVNullRayPath x t)
    (nativeVNullRayPath_inside x hx hU ht) 1 (by norm_num)).2

theorem nativeUNullRay_null (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (hx : x ∈ productDomain) (hV : x.1 1 < 0) {t : ℝ} (ht : 0 ≤ t) :
    productPairing M hM ((nativeUNullRay M hM x hx hV).curve t)
      ((nativeUNullRay M hM x hx hV).velocity t)
      ((nativeUNullRay M hM x hx hV).velocity t) = 0 :=
  (productRadialTangent_U_future_null M hM (nativeUNullRayPath x t)
    (nativeUNullRayPath_inside x hx hV ht) 1 (by norm_num)).2

/-- Elementary real affine escape, with the sign hypothesis explicit. -/
theorem native_negative_affine_tendsto_atBot (a b : ℝ) (ha : a < 0) :
    Tendsto (fun t : ℝ => a * (b + t)) atTop atBot := by
  have hshift : Tendsto (fun t : ℝ => b + t) atTop atTop := by
    refine tendsto_atTop_atTop.mpr ?_
    intro B
    refine ⟨B - b, ?_⟩
    intro t ht
    linarith
  exact Filter.Tendsto.neg_mul_atTop ha tendsto_const_nhds hshift

theorem nativeVNullRay_product_tendsto_atBot (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (hU : x.1 0 < 0) :
    Tendsto (fun t => ((nativeVNullRay M hM x hx hU).curve t).1 0 *
      ((nativeVNullRay M hM x hx hU).curve t).1 1) atTop atBot := by
  simpa [nativeVNullRay, nativeVNullRayPath, angles] using
    native_negative_affine_tendsto_atBot (x.1 0) (x.1 1) hU

theorem nativeUNullRay_product_tendsto_atBot (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (hV : x.1 1 < 0) :
    Tendsto (fun t => ((nativeUNullRay M hM x hx hV).curve t).1 0 *
      ((nativeUNullRay M hM x hx hV).curve t).1 1) atTop atBot := by
  simpa [nativeUNullRay, nativeUNullRayPath, angles, mul_comm] using
    native_negative_affine_tendsto_atBot (x.1 1) (x.1 0) hV

theorem nativeVNullRay_radius_tendsto_atTop (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (hU : x.1 0 < 0) :
    Tendsto (fun t => productRadius M hM
      ((nativeVNullRay M hM x hx hU).curve t)) atTop atTop := by
  apply (productRadius_tendsto_atTop_iff M hM ?_).2
    (nativeVNullRay_product_tendsto_atBot M hM x hx hU)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (nativeVNullRay M hM x hx hU).inside t ht

theorem nativeUNullRay_radius_tendsto_atTop (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (hV : x.1 1 < 0) :
    Tendsto (fun t => productRadius M hM
      ((nativeUNullRay M hM x hx hV).curve t)) atTop atTop := by
  apply (productRadius_tendsto_atTop_iff M hM ?_).2
    (nativeUNullRay_product_tendsto_atBot M hM x hx hV)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (nativeUNullRay M hM x hx hV).inside t ht

/-- Native radius escape for the explicitly declared actual future-curve class.
This is an existential escape property, with no conformal infinity recognition. -/
def NativeRadiusEscapes (M : ℝ) (hM : 0 < M) (x : ProductSpace) : Prop :=
  ∃ c : NativeFutureCurve M hM, c.curve 0 = x ∧
    Tendsto (fun t => productRadius M hM (c.curve t)) atTop atTop

namespace NativeFutureCurve

/-- Future-cone-derived coordinate monotonicity gives the sharp radial barrier
for every native curve starting in the closed future quadrant. -/
theorem radius_le_horizon_of_initial_nonnegative {M : ℝ} {hM : 0 < M}
    (c : NativeFutureCurve M hM)
    (hU : 0 ≤ (c.curve 0).1 0) (hV : 0 ≤ (c.curve 0).1 1)
    {t : ℝ} (ht : 0 ≤ t) : productRadius M hM (c.curve t) ≤ 2 * M := by
  apply (productRadius_le_horizon_iff M hM (c.inside t ht)).2
  exact mul_nonneg (hU.trans (c.U_initial_le ht)) (hV.trans (c.V_initial_le ht))

end NativeFutureCurve

theorem not_nativeRadiusEscapes_of_nonnegative (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hU : 0 ≤ x.1 0) (hV : 0 ≤ x.1 1) :
    ¬ NativeRadiusEscapes M hM x := by
  rintro ⟨c, hc, hr⟩
  have hcU : 0 ≤ (c.curve 0).1 0 := by simpa only [hc] using hU
  have hcV : 0 ≤ (c.curve 0).1 1 := by simpa only [hc] using hV
  have hlarge : ∀ᶠ t in atTop, 2 * M < productRadius M hM (c.curve t) :=
    hr.eventually (eventually_gt_atTop (2 * M))
  obtain ⟨t, ht, hrt⟩ := ((eventually_ge_atTop (0 : ℝ)).and hlarge).exists
  exact (not_lt_of_ge (c.radius_le_horizon_of_initial_nonnegative hcU hcV ht)) hrt

/-- Exact native escape region on the genuine complete-sphere target,
uniformly for every real M > 0 and every x with UV < 1. -/
theorem nativeRadiusEscapes_iff (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) :
    NativeRadiusEscapes M hM x ↔ x.1 0 < 0 ∨ x.1 1 < 0 := by
  constructor
  · intro hescape
    by_contra hs
    have hU : 0 ≤ x.1 0 := le_of_not_gt (fun h => hs (Or.inl h))
    have hV : 0 ≤ x.1 1 := le_of_not_gt (fun h => hs (Or.inr h))
    exact not_nativeRadiusEscapes_of_nonnegative M hM x hU hV hescape
  · rintro (hU | hV)
    · exact ⟨nativeVNullRay M hM x hx hU, nativeVNullRay_zero M hM x hx hU,
        nativeVNullRay_radius_tendsto_atTop M hM x hx hU⟩
    · exact ⟨nativeUNullRay M hM x hx hV, nativeUNullRay_zero M hM x hx hV,
        nativeUNullRay_radius_tendsto_atTop M hM x hx hV⟩

end SixBirdsQGGR.Continuum.C2GlobalSphere

end

/-!
P4851 SOURCE ONLY: not compiled, not axiom-audited.

Relative topology of the genuine open target FullTarget = {UV < 1} in E2 x S2.
The escape sign region is defined independently of curves. Every closure and
frontier below lives in FullTarget, never in its ambient product space.
No standard event-horizon or conformal-boundary identification is claimed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace SixBirdsQGGR.Continuum.C2GlobalSphere

def fullTargetU (x : FullTarget) : ℝ := x.val.1 0
def fullTargetV (x : FullTarget) : ℝ := x.val.1 1

/-- Negative U or negative V, on the actual UV < 1 target with its inherited
topology. There is no restriction on the actual unit-sphere point. -/
def coordinateEscapeRegion : Set FullTarget :=
  {x | fullTargetU x < 0 ∨ fullTargetV x < 0}

/-- The future-facing half-axes, including their whole bifurcation sphere. -/
def coordinateEscapeBoundary : Set FullTarget :=
  {x | (fullTargetU x = 0 ∧ 0 ≤ fullTargetV x) ∨
    (fullTargetV x = 0 ∧ 0 ≤ fullTargetU x)}

theorem continuous_fullTargetU : Continuous fullTargetU :=
  (angleProj 0).continuous.comp (continuous_fst.comp continuous_subtype_val)

theorem continuous_fullTargetV : Continuous fullTargetV :=
  (angleProj 1).continuous.comp (continuous_fst.comp continuous_subtype_val)

theorem coordinateEscapeRegion_isOpen : IsOpen coordinateEscapeRegion := by
  exact (isOpen_lt continuous_fullTargetU continuous_const).union
    (isOpen_lt continuous_fullTargetV continuous_const)

/-- Closed relative superset used for the exclusion direction. In particular,
the UV = 1 ambient singular boundary cannot enter this statement. -/
theorem coordinateEscapeRegion_closure_subset :
    closure coordinateEscapeRegion ⊆
      {x | fullTargetU x ≤ 0 ∨ fullTargetV x ≤ 0} := by
  apply closure_minimal
  · intro x hx
    rcases hx with hU | hV
    · exact Or.inl hU.le
    · exact Or.inr hV.le
  · exact (isClosed_le continuous_fullTargetU continuous_const).union
      (isClosed_le continuous_fullTargetV continuous_const)

/-- This is an actual negative real perturbation, rather than an order
endpoint definition or a rational-radius surrogate. -/
def negativeCoordinateStep (n : ℕ) : ℝ := -(1 / ((n : ℝ) + 1))

theorem negativeCoordinateStep_neg (n : ℕ) : negativeCoordinateStep n < 0 := by
  unfold negativeCoordinateStep
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact neg_lt_zero.mpr (one_div_pos.mpr hn)

theorem negativeCoordinateStep_tendsto :
    Tendsto negativeCoordinateStep atTop (𝓝 0) := by
  simpa only [negativeCoordinateStep, neg_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).neg

/-- Fixed nonnegative V and fixed unrestricted sphere point; every term is
native because its null-coordinate product is nonpositive. -/
def coordinateEscapeUApproach (V : ℝ) (hV : 0 ≤ V) (p : Sphere)
    (n : ℕ) : FullTarget :=
  ⟨(angles (negativeCoordinateStep n) V, p), by
    change negativeCoordinateStep n * V < 1
    exact (mul_nonpos_of_nonpos_of_nonneg
      (negativeCoordinateStep_neg n).le hV).trans_lt (by norm_num)⟩

/-- Fixed nonnegative U and fixed unrestricted sphere point. -/
def coordinateEscapeVApproach (U : ℝ) (hU : 0 ≤ U) (p : Sphere)
    (n : ℕ) : FullTarget :=
  ⟨(angles U (negativeCoordinateStep n), p), by
    change U * negativeCoordinateStep n < 1
    exact (mul_nonpos_of_nonneg_of_nonpos hU
      (negativeCoordinateStep_neg n).le).trans_lt (by norm_num)⟩

theorem coordinateEscapeUApproach_mem (V : ℝ) (hV : 0 ≤ V)
    (p : Sphere) (n : ℕ) :
    coordinateEscapeUApproach V hV p n ∈ coordinateEscapeRegion := by
  left
  simpa [fullTargetU, coordinateEscapeUApproach, angles] using
    negativeCoordinateStep_neg n

theorem coordinateEscapeVApproach_mem (U : ℝ) (hU : 0 ≤ U)
    (p : Sphere) (n : ℕ) :
    coordinateEscapeVApproach U hU p n ∈ coordinateEscapeRegion := by
  right
  simpa [fullTargetV, coordinateEscapeVApproach, angles] using
    negativeCoordinateStep_neg n

private theorem continuous_angles_pair :
    Continuous (fun z : ℝ × ℝ => angles z.1 z.2) := by
  unfold angles
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro a
  fin_cases a
  · exact continuous_fst
  · exact continuous_snd

/-- Convergence is proved in the genuine subtype topology using the ambient
product convergence criterion for subtypes. -/
theorem coordinateEscapeUApproach_tendsto (x : FullTarget)
    (hU : fullTargetU x = 0) (hV : 0 ≤ fullTargetV x) :
    Tendsto (coordinateEscapeUApproach (fullTargetV x) hV x.val.2)
      atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  have heq : (angles 0 (fullTargetV x), x.val.2) = x.val := by
    apply Prod.ext
    · ext a
      fin_cases a
      · simpa [angles, fullTargetU] using hU.symm
      · rfl
    · rfl
  rw [← heq]
  have hrad : Tendsto (fun n : ℕ =>
      angles (negativeCoordinateStep n) (fullTargetV x))
      atTop (𝓝 (angles 0 (fullTargetV x))) :=
    (continuous_angles_pair.tendsto (0, fullTargetV x)).comp
      (negativeCoordinateStep_tendsto.prodMk_nhds tendsto_const_nhds)
  exact hrad.prodMk_nhds tendsto_const_nhds

theorem coordinateEscapeVApproach_tendsto (x : FullTarget)
    (hV : fullTargetV x = 0) (hU : 0 ≤ fullTargetU x) :
    Tendsto (coordinateEscapeVApproach (fullTargetU x) hU x.val.2)
      atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  have heq : (angles (fullTargetU x) 0, x.val.2) = x.val := by
    apply Prod.ext
    · ext a
      fin_cases a
      · rfl
      · simpa [angles, fullTargetV] using hV.symm
    · rfl
  rw [← heq]
  have hrad : Tendsto (fun n : ℕ =>
      angles (fullTargetU x) (negativeCoordinateStep n))
      atTop (𝓝 (angles (fullTargetU x) 0)) :=
    (continuous_angles_pair.tendsto (fullTargetU x, 0)).comp
      (tendsto_const_nhds.prodMk_nhds negativeCoordinateStep_tendsto)
  exact hrad.prodMk_nhds tendsto_const_nhds

theorem coordinateEscapeBoundary_subset_closure :
    coordinateEscapeBoundary ⊆ closure coordinateEscapeRegion := by
  intro x hx
  rcases hx with ⟨hU, hV⟩ | ⟨hV, hU⟩
  · apply mem_closure_of_tendsto (coordinateEscapeUApproach_tendsto x hU hV)
    exact Eventually.of_forall
      (coordinateEscapeUApproach_mem (fullTargetV x) hV x.val.2)
  · apply mem_closure_of_tendsto (coordinateEscapeVApproach_tendsto x hV hU)
    exact Eventually.of_forall
      (coordinateEscapeVApproach_mem (fullTargetU x) hU x.val.2)

/-- Exact relative frontier. The boundary is independently earned from the
sign region and explicit native approximants, with no escape theorem assumed. -/
theorem frontier_coordinateEscapeRegion :
    frontier coordinateEscapeRegion = coordinateEscapeBoundary := by
  rw [coordinateEscapeRegion_isOpen.frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hnot⟩
    have hsign := coordinateEscapeRegion_closure_subset hx
    have hU : 0 ≤ fullTargetU x := by
      by_contra h
      exact hnot (Or.inl (lt_of_not_ge h))
    have hV : 0 ≤ fullTargetV x := by
      by_contra h
      exact hnot (Or.inr (lt_of_not_ge h))
    rcases hsign with h | h
    · exact Or.inl ⟨le_antisymm h hU, hV⟩
    · exact Or.inr ⟨le_antisymm h hV, hU⟩
  · intro hx
    refine ⟨coordinateEscapeBoundary_subset_closure hx, ?_⟩
    rcases hx with ⟨hU, hV⟩ | ⟨hV, hU⟩
    · rintro (h | h)
      · rw [hU] at h
        exact lt_irrefl _ h
      · exact (not_lt_of_ge hV) h
    · rintro (h | h)
      · exact (not_lt_of_ge hU) h
      · rw [hV] at h
        exact lt_irrefl _ h

/-- Same exact statement with the original coordinates visible in the type. -/
theorem mem_frontier_coordinateEscapeRegion_iff (x : FullTarget) :
    x ∈ frontier coordinateEscapeRegion ↔
      (x.val.1 0 = 0 ∧ 0 ≤ x.val.1 1) ∨
      (x.val.1 1 = 0 ∧ 0 ≤ x.val.1 0) := by
  rw [frontier_coordinateEscapeRegion]
  rfl

/-- Every relative-frontier point has the owned actual inverse radius 2M,
uniformly for every positive real mass. The axis-radius theorem has no angular
chart hypothesis and comes from the actual positive real inverse. -/
theorem frontier_coordinateEscapeRegion_radius (M : ℝ) (hM : 0 < M)
    (x : FullTarget) (hx : x ∈ frontier coordinateEscapeRegion) :
    productRadius M hM x.val = 2 * M := by
  apply product_horizon_radius M hM x.val
  rcases (mem_frontier_coordinateEscapeRegion_iff x).mp hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Discriminating interior control: strict positive quadrant points are not
even in the relative closure, independently of their angular point. -/
theorem positive_quadrant_not_mem_coordinateEscapeRegion_closure
    (x : FullTarget) (hU : 0 < fullTargetU x) (hV : 0 < fullTargetV x) :
    x ∉ closure coordinateEscapeRegion := by
  intro hx
  rcases coordinateEscapeRegion_closure_subset hx with h | h
  · exact (not_le_of_gt hU) h
  · exact (not_le_of_gt hV) h

def fullTargetBifurcation (p : Sphere) : FullTarget :=
  ⟨bifurcationSphere p, bifurcationSphere_in_domain p⟩

/-- Every actual sphere point at the crossing is retained, including poles. -/
theorem fullTargetBifurcation_mem_frontier (p : Sphere) :
    fullTargetBifurcation p ∈ frontier coordinateEscapeRegion := by
  rw [mem_frontier_coordinateEscapeRegion_iff]
  left
  simp [fullTargetBifurcation, bifurcationSphere, angles]

end SixBirdsQGGR.Continuum.C2GlobalSphere

end

/-!
P4851 SOURCE ONLY. This adapter has not been compiled or axiom-audited.
The first proposed canonical import is KruskalEscapeBoundary001.lean staged as
Continuum.KruskalEscapeBoundary. The second is the inspected P4850 owner.
The relative sign-region frontier is independently constructed in the former;
this file transfers it through P4850's exact actual-curve escape theorem.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace SixBirdsQGGR.Continuum.C2GlobalSphere

theorem nativeRadiusEscapeRegion_eq (M : ℝ) (hM : 0 < M) :
    {x : FullTarget | NativeRadiusEscapes M hM x.val} =
      coordinateEscapeRegion := by
  ext x
  exact nativeRadiusEscapes_iff M hM x.val x.property

theorem nativeRadiusEscapeRegion_isOpen (M : ℝ) (hM : 0 < M) :
    IsOpen {x : FullTarget | NativeRadiusEscapes M hM x.val} := by
  rw [nativeRadiusEscapeRegion_eq M hM]
  exact coordinateEscapeRegion_isOpen

theorem frontier_nativeRadiusEscapeRegion (M : ℝ) (hM : 0 < M) :
    frontier {x : FullTarget | NativeRadiusEscapes M hM x.val} =
      coordinateEscapeBoundary := by
  rw [nativeRadiusEscapeRegion_eq M hM, frontier_coordinateEscapeRegion]

theorem frontier_nativeRadiusEscapeRegion_radius (M : ℝ) (hM : 0 < M)
    (x : FullTarget)
    (hx : x ∈ frontier {y : FullTarget | NativeRadiusEscapes M hM y.val}) :
    productRadius M hM x.val = 2 * M := by
  apply frontier_coordinateEscapeRegion_radius M hM x
  simpa only [nativeRadiusEscapeRegion_eq M hM] using hx

end SixBirdsQGGR.Continuum.C2GlobalSphere

end

/-!
P4856 SOURCE ONLY: no Lean/compiler/axiom acceptance is claimed.

Original milestone V2.C2.FAMILY.  This file constructs a relation on the actual
FullTarget = {x : E2 × S2 | UV < 1} from finite concatenations of actual future
differentiable arcs.  The arc contract has no endpoint, monotonicity, order,
rigidity, or escape fields.  Endpoints enter only in the existential primitive
step relation.  The cone is the existing metric/time-orientation predicate.

The declared piecewise differentiable class is finite lists of these unit
arcs, encoded by reflexive-transitive closure.  Continuity and actual ambient
derivatives are earned from the component derivative fields.  Joins need not
have a common derivative, and derivative continuity is not required.

This imports the owner's planned combined KruskalCausalBridges module, which
contains P4838 and P4849--P4851.  It does not import a second incompatible copy
of NativeFutureCurve.  It does not identify the native relation with all
standard Lipschitz causal curves, or supply horizons/Kerr/evaporation/C2 closure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace SixBirdsQGGR.Continuum.C2GlobalSphere

/-- Actual finite future arc.  Each derivative exists in an ambient parameter
neighborhood at every t in [0,1], including endpoints; only the stated interval
is constrained to lie in the native domain and future cone. -/
structure NativeFutureArc (M : ℝ) (hM : 0 < M) where
  curve : ℝ → ProductSpace
  velocity : ∀ t, Fiber (curve t)
  inside : ∀ t ∈ Icc (0 : ℝ) 1, curve t ∈ productDomain
  derivativeU : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun s => (curve s).1 0) ((velocity t).1 0) t
  derivativeV : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun s => (curve s).1 1) ((velocity t).1 1) t
  derivativeAngular : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun s => ((curve s).2 : E3)) ((velocity t).2 : E3) t
  future : ∀ t ∈ Icc (0 : ℝ) 1, ProductFuture M hM (curve t) (velocity t)

/-- The actual cone cannot move angularly when its U velocity is zero.
Radius positivity and the genuine round norm, not coordinate order alone,
discharge this rigidity statement. -/
theorem productFuture_U_zero_angular (M : ℝ) (hM : 0 < M)
    (x : ProductSpace) (hx : x ∈ productDomain) (u : Fiber x)
    (hu : ProductFuture M hM x u) (hU : u.1 0 = 0) : u.2 = 0 := by
  have he : (productRadius M hM x)^2 * ‖u.2‖^2 ≤ 0 := by
    simpa [productPairing_self, hU, round_positive] using hu.1
  have hr : 0 < (productRadius M hM x)^2 :=
    sq_pos_of_pos (productRadius_positive M hM hx)
  have hn : ‖u.2‖^2 ≤ 0 := nonpos_of_mul_nonpos_right he hr
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg u.2]

namespace NativeFutureArc

variable {M : ℝ} {hM : 0 < M}

theorem velocity_null_nonneg (c : NativeFutureArc M hM) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (c.velocity t).1 0 ∧ 0 ≤ (c.velocity t).1 1 :=
  productFuture_null_coordinates M hM (c.curve t) (c.inside t ht)
    (c.velocity t) (c.future t ht)

theorem U_monotone (c : NativeFutureArc M hM) :
    MonotoneOn (fun t => (c.curve t).1 0) (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht
    exact (c.derivativeU t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (c.derivativeU t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(c.derivativeU t (interior_subset ht)).deriv]
    exact (c.velocity_null_nonneg (interior_subset ht)).1

theorem V_monotone (c : NativeFutureArc M hM) :
    MonotoneOn (fun t => (c.curve t).1 1) (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht
    exact (c.derivativeV t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (c.derivativeV t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(c.derivativeV t (interior_subset ht)).deriv]
    exact (c.velocity_null_nonneg (interior_subset ht)).2

theorem coordinates_le (c : NativeFutureArc M hM) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    (c.curve s).1 0 ≤ (c.curve t).1 0 ∧
      (c.curve s).1 1 ≤ (c.curve t).1 1 :=
  ⟨c.U_monotone hs ht hst, c.V_monotone hs ht hst⟩

theorem endpoint_coordinates_le (c : NativeFutureArc M hM) :
    (c.curve 0).1 0 ≤ (c.curve 1).1 0 ∧
      (c.curve 0).1 1 ≤ (c.curve 1).1 1 :=
  c.coordinates_le (by norm_num) (by norm_num) zero_le_one

theorem derivativeE2 (c : NativeFutureArc M hM) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => (c.curve s).1) (c.velocity t).1 t := by
  have hp : HasDerivAt (fun s => fun i : Fin 2 => (c.curve s).1 i)
      (fun i : Fin 2 => (c.velocity t).1 i) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact c.derivativeU t ht
    · exact c.derivativeV t ht
  exact (PiLp.hasFDerivAt_toLp 2 (fun i : Fin 2 => (c.curve t).1 i)).comp_hasDerivAt t hp

theorem derivativeAmbient (c : NativeFutureArc M hM) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => ((c.curve s).1, ((c.curve s).2 : E3)))
      ((c.velocity t).1, ((c.velocity t).2 : E3)) t :=
  (c.derivativeE2 ht).prodMk (c.derivativeAngular t ht)

theorem continuousAt (c : NativeFutureArc M hM) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt c.curve t := by
  have ha : ContinuousAt (fun s => (c.curve s).2) t :=
    tendsto_subtype_rng.mpr (c.derivativeAngular t ht).continuousAt
  exact (c.derivativeE2 ht).continuousAt.prodMk ha

theorem continuousOn (c : NativeFutureArc M hM) :
    ContinuousOn c.curve (Icc (0 : ℝ) 1) :=
  fun _ ht => (c.continuousAt ht).continuousWithinAt

/-- Monotonicity plus equal endpoints forces every intermediate U,V value
to coincide with its initial value. -/
theorem coordinates_constant (c : NativeFutureArc M hM)
    (hU : (c.curve 0).1 0 = (c.curve 1).1 0)
    (hV : (c.curve 0).1 1 = (c.curve 1).1 1) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (c.curve t).1 0 = (c.curve 0).1 0 ∧
        (c.curve t).1 1 = (c.curve 0).1 1 := by
  intro t ht
  have hlo := c.coordinates_le (by norm_num) ht ht.1
  have hhi := c.coordinates_le ht (by norm_num) ht.2
  exact ⟨le_antisymm (hhi.1.trans_eq hU.symm) hlo.1,
    le_antisymm (hhi.2.trans_eq hV.symm) hlo.2⟩

/-- These are actual interior derivatives, identified uniquely with zero from
local constancy of the actual coordinate functions. -/
theorem radial_velocity_zero (c : NativeFutureArc M hM)
    (hU : (c.curve 0).1 0 = (c.curve 1).1 0)
    (hV : (c.curve 0).1 1 = (c.curve 1).1 1) :
    ∀ t ∈ Ioo (0 : ℝ) 1, (c.velocity t).1 0 = 0 ∧ (c.velocity t).1 1 = 0 := by
  intro t ht
  have heU : (fun s => (c.curve s).1 0) =ᶠ[𝓝 t]
      (fun _ => (c.curve 0).1 0) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (c.coordinates_constant hU hV s hs).1
  have heV : (fun s => (c.curve s).1 1) =ᶠ[𝓝 t]
      (fun _ => (c.curve 0).1 1) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (c.coordinates_constant hU hV s hs).2
  exact ⟨(c.derivativeU t ⟨ht.1.le, ht.2.le⟩).unique
      ((hasDerivAt_const t ((c.curve 0).1 0)).congr_of_eventuallyEq heU),
    (c.derivativeV t ⟨ht.1.le, ht.2.le⟩).unique
      ((hasDerivAt_const t ((c.curve 0).1 1)).congr_of_eventuallyEq heV)⟩

theorem angular_velocity_zero (c : NativeFutureArc M hM)
    (hU : (c.curve 0).1 0 = (c.curve 1).1 0)
    (hV : (c.curve 0).1 1 = (c.curve 1).1 1) :
    ∀ t ∈ Ioo (0 : ℝ) 1, (c.velocity t).2 = 0 := by
  intro t ht
  exact productFuture_U_zero_angular M hM (c.curve t)
    (c.inside t ⟨ht.1.le, ht.2.le⟩) (c.velocity t)
    (c.future t ⟨ht.1.le, ht.2.le⟩) (c.radial_velocity_zero hU hV t ht).1

/-- Vector-valued mean-value argument on the interior, followed by the actual
continuous extension to the closed interval.  This is used with E3 directly,
not with a rational or angular-coordinate surrogate. -/
private theorem eq_initial_of_derivative_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f v : ℝ → E)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (v t) t)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, v t = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hinner : EqOn f (fun _ => f (1 / 2)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hd0 : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt f (0 : E) (Ioo (0 : ℝ) 1) s := by
      intro s hs
      exact ((hd s ⟨hs.1.le, hs.2.le⟩).congr_deriv (hz s hs)).hasDerivWithinAt
    have hnorm : ‖f t - f (1 / 2)‖ ≤ 0 := by
      simpa using (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun _ => (0 : E)) (C := (0 : ℝ)) hd0 (fun _ _ => by simp) hhalf ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  have hclosed : EqOn f (fun _ => f (1 / 2)) (Icc (0 : ℝ) 1) := by
    apply hinner.of_subset_closure
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) continuousOn_const
      Ioo_subset_Icc_self
    intro t ht
    rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    exact ht
  intro t ht
  exact (hclosed ht).trans (hclosed (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)).symm

theorem angular_constant (c : NativeFutureArc M hM)
    (hU : (c.curve 0).1 0 = (c.curve 1).1 0)
    (hV : (c.curve 0).1 1 = (c.curve 1).1 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, (c.curve t).2 = (c.curve 0).2 := by
  have hz : ∀ t ∈ Ioo (0 : ℝ) 1, ((c.velocity t).2 : E3) = 0 := by
    intro t ht
    simp [c.angular_velocity_zero hU hV t ht]
  have hc := eq_initial_of_derivative_zero
    (fun t => ((c.curve t).2 : E3)) (fun t => ((c.velocity t).2 : E3))
    c.derivativeAngular hz
  intro t ht
  exact Subtype.ext (hc t ht)

/-- Rigidity on the actual product target, including every sphere point. -/
theorem curve_eq_initial (c : NativeFutureArc M hM)
    (hU : (c.curve 0).1 0 = (c.curve 1).1 0)
    (hV : (c.curve 0).1 1 = (c.curve 1).1 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, c.curve t = c.curve 0 := by
  intro t ht
  apply Prod.ext
  · ext i
    fin_cases i
    · exact (c.coordinates_constant hU hV t ht).1
    · exact (c.coordinates_constant hU hV t ht).2
  · exact c.angular_constant hU hV t ht

theorem endpoints_eq (c : NativeFutureArc M hM)
    (hU : (c.curve 0).1 0 = (c.curve 1).1 0)
    (hV : (c.curve 0).1 1 = (c.curve 1).1 1) : c.curve 0 = c.curve 1 :=
  (c.curve_eq_initial hU hV 1 (by norm_num)).symm

/-- Lawful stationary actual arc at every native point. -/
def stationary (M : ℝ) (hM : 0 < M) (x : ProductSpace) (hx : x ∈ productDomain) :
    NativeFutureArc M hM where
  curve := fun _ => x
  velocity := fun _ => 0
  inside := fun _ _ => hx
  derivativeU := fun t _ => by simpa using (hasDerivAt_const t (x.1 0))
  derivativeV := fun t _ => by simpa using (hasDerivAt_const t (x.1 1))
  derivativeAngular := fun t _ => by simpa using (hasDerivAt_const t (x.2 : E3))
  future := fun _ _ => productFuture_zero M hM x hx

end NativeFutureArc

/-- Restrict the existing half-line class to the unit interval without adding
any endpoint/monotonicity/continuity premise. -/
def NativeFutureCurve.toArc {M : ℝ} {hM : 0 < M} (c : NativeFutureCurve M hM) :
    NativeFutureArc M hM where
  curve := c.curve
  velocity := c.velocity
  inside := fun t ht => c.inside t ht.1
  derivativeU := fun t ht => c.derivativeU t ht.1
  derivativeV := fun t ht => c.derivativeV t ht.1
  derivativeAngular := fun t ht => c.derivativeAngular t ht.1
  future := fun t ht => c.future t ht.1

/-- Primitive pair relation: actual endpoints of an actual native future arc.
Endpoint equations are witnesses in the relation, not assumptions in Arc. -/
def NativeArcStep (M : ℝ) (hM : 0 < M) (x y : FullTarget) : Prop :=
  ∃ c : NativeFutureArc M hM, c.curve 0 = x.val ∧ c.curve 1 = y.val

/-- Finite concatenations, including the empty one, of the declared genuine
future arcs.  This explicitly defines the native piecewise differentiable class. -/
def NativeCausal (M : ℝ) (hM : 0 < M) : FullTarget → FullTarget → Prop :=
  Relation.ReflTransGen (NativeArcStep M hM)

theorem nativeArcStep_refl (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    NativeArcStep M hM x x :=
  ⟨NativeFutureArc.stationary M hM x.val x.property, rfl, rfl⟩

theorem nativeArcStep_invariant {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (h : NativeArcStep M hM x y) :
    x.val.1 0 ≤ y.val.1 0 ∧ x.val.1 1 ≤ y.val.1 1 ∧
      (x.val.1 0 = y.val.1 0 → x.val.1 1 = y.val.1 1 → x = y) := by
  obtain ⟨c, hx, hy⟩ := h
  have hb := c.endpoint_coordinates_le
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hx, hy] using hb.1
  · simpa only [hx, hy] using hb.2
  · intro hU hV
    apply Subtype.ext
    exact hx.symm.trans ((c.endpoints_eq
      (by simpa only [hx, hy] using hU)
      (by simpa only [hx, hy] using hV)).trans hy)

/-- The invariant quantifies over every admitted finite path in FullTarget,
including paths outside any eventual discrete sample image. -/
theorem nativeCausal_invariant {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (h : NativeCausal M hM x y) :
    x.val.1 0 ≤ y.val.1 0 ∧ x.val.1 1 ≤ y.val.1 1 ∧
      (x.val.1 0 = y.val.1 0 → x.val.1 1 = y.val.1 1 → x = y) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl a => exact ⟨le_rfl, le_rfl, fun _ _ => rfl⟩
  | single h => exact nativeArcStep_invariant h
  | @trans a b c hab hbc ihab ihbc =>
    refine ⟨ihab.1.trans ihbc.1, ihab.2.1.trans ihbc.2.1, ?_⟩
    intro hU hV
    have hUab : a.val.1 0 = b.val.1 0 := by linarith only [ihab.1, ihbc.1, hU]
    have hVab : a.val.1 1 = b.val.1 1 := by linarith only [ihab.2.1, ihbc.2.1, hV]
    have hUbc : b.val.1 0 = c.val.1 0 := hUab.symm.trans hU
    have hVbc : b.val.1 1 = c.val.1 1 := hVab.symm.trans hV
    exact (ihab.2.2 hUab hVab).trans (ihbc.2.2 hUbc hVbc)

theorem nativeCausal_refl (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    NativeCausal M hM x x := Relation.ReflTransGen.refl

theorem nativeCausal_trans {M : ℝ} {hM : 0 < M} {x y z : FullTarget}
    (hxy : NativeCausal M hM x y) (hyz : NativeCausal M hM y z) :
    NativeCausal M hM x z := hxy.trans hyz

theorem nativeCausal_antisymmetric (M : ℝ) (hM : 0 < M) :
    ∀ x y : FullTarget, NativeCausal M hM x y → NativeCausal M hM y x → x = y := by
  intro x y hxy hyx
  have hx := nativeCausal_invariant hxy
  have hy := nativeCausal_invariant hyx
  exact hx.2.2 (le_antisymm hx.1 hy.1) (le_antisymm hx.2.1 hy.2.1)

/-- Actual partial order earned from genuine finite future-arc concatenations.
It is an explicit order object, not an overriding global instance. -/
def nativeCausalOrder (M : ℝ) (hM : 0 < M) : PartialOrder FullTarget where
  le := NativeCausal M hM
  lt := fun x y => NativeCausal M hM x y ∧ ¬NativeCausal M hM y x
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ hxy hyz => hxy.trans hyz
  le_antisymm := nativeCausal_antisymmetric M hM
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

theorem nativeCausal_of_arc {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (c : NativeFutureArc M hM) (hx : c.curve 0 = x.val) (hy : c.curve 1 = y.val) :
    NativeCausal M hM x y :=
  Relation.ReflTransGen.single ⟨c, hx, hy⟩

theorem NativeFutureCurve.nativeCausal_zero_one {M : ℝ} {hM : 0 < M}
    (c : NativeFutureCurve M hM) {x y : FullTarget}
    (hx : c.curve 0 = x.val) (hy : c.curve 1 = y.val) : NativeCausal M hM x y :=
  nativeCausal_of_arc c.toArc hx hy

/-- A constant sphere point and nonnegative radial coordinate speeds yield an
actual future path when the two endpoints lie in the native domain. -/
def linearRadialPath (x : ProductSpace) (a b : ℝ) (t : ℝ) : ProductSpace :=
  (angles (x.1 0 + t * a) (x.1 1 + t * b), x.2)

theorem linearRadialPath_zero (x : ProductSpace) (a b : ℝ) :
    linearRadialPath x a b 0 = x := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [linearRadialPath, angles]
  · rfl

theorem linearRadialPath_inside (x : ProductSpace) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ productDomain)
    (hy : linearRadialPath x a b 1 ∈ productDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : linearRadialPath x a b t ∈ productDomain := by
  by_cases ht1 : t = 1
  · simpa only [ht1] using hy
  change (x.1 0 + t * a) * (x.1 1 + t * b) < 1
  have hx' : x.1 0 * x.1 1 < 1 := hx
  have hy' : (x.1 0 + a) * (x.1 1 + b) < 1 := by
    simpa [productDomain, linearRadialPath, angles] using hy
  have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hleft := mul_lt_mul_of_pos_left hx' (sub_pos.mpr htlt)
  have hright := mul_le_mul_of_nonneg_left hy'.le ht.1
  have hconvex : (1 - t) * (x.1 0 * x.1 1) + t * ((x.1 0 + a) * (x.1 1 + b)) < 1 := by
    nlinarith only [hleft, hright]
  have hcorrection : 0 ≤ t * (1 - t) * (a * b) :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (mul_nonneg ha hb)
  calc
    (x.1 0 + t * a) * (x.1 1 + t * b) =
        ((1 - t) * (x.1 0 * x.1 1) + t * ((x.1 0 + a) * (x.1 1 + b))) -
          t * (1 - t) * (a * b) := by ring
    _ ≤ (1 - t) * (x.1 0 * x.1 1) + t * ((x.1 0 + a) * (x.1 1 + b)) :=
      sub_le_self _ hcorrection
    _ < 1 := hconvex

def linearRadialArc (M : ℝ) (hM : 0 < M) (x : ProductSpace) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ productDomain)
    (hy : linearRadialPath x a b 1 ∈ productDomain) : NativeFutureArc M hM where
  curve := linearRadialPath x a b
  velocity := fun t => productRadialTangent (linearRadialPath x a b t) a b
  inside := fun _ ht => linearRadialPath_inside x a b ha hb hx hy ht
  derivativeU := by
    intro t ht
    simpa [linearRadialPath, productRadialTangent, angles] using
      (((hasDerivAt_id t).mul_const a).const_add (x.1 0))
  derivativeV := by
    intro t ht
    simpa [linearRadialPath, productRadialTangent, angles] using
      (((hasDerivAt_id t).mul_const b).const_add (x.1 1))
  derivativeAngular := by
    intro t ht
    simpa [linearRadialPath, productRadialTangent] using
      (hasDerivAt_const t (x.2 : E3))
  future := by
    intro t ht
    exact (productRadialTangent_future_iff M hM (linearRadialPath x a b t)
      (linearRadialPath_inside x a b ha hb hx hy ht) a b).mpr ⟨ha, hb⟩

/-- Constructive pair witness for arbitrary native endpoints sharing their
actual sphere point, with nonnegative U,V increments.  This includes both
primitive radial null directions and pauses. -/
theorem nativeCausal_of_same_angle {M : ℝ} {hM : 0 < M} (x y : FullTarget)
    (hangle : x.val.2 = y.val.2) (hU : x.val.1 0 ≤ y.val.1 0)
    (hV : x.val.1 1 ≤ y.val.1 1) : NativeCausal M hM x y := by
  let a := y.val.1 0 - x.val.1 0
  let b := y.val.1 1 - x.val.1 1
  have hy : linearRadialPath x.val a b 1 = y.val := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [linearRadialPath, angles, a, b] <;> ring
    · exact hangle
  have hinside : linearRadialPath x.val a b 1 ∈ productDomain := by
    rw [hy]
    exact y.property
  exact nativeCausal_of_arc
    (linearRadialArc M hM x.val a b (sub_nonneg.mpr hU) (sub_nonneg.mpr hV)
      x.property hinside)
    (linearRadialPath_zero x.val a b) hy

/-- Angular rigidity is essential: equal U,V values at distinct actual sphere
points do not define a native causal step or a native finite causal path. -/
theorem nativeCausal_same_coordinates_iff {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (hU : x.val.1 0 = y.val.1 0) (hV : x.val.1 1 = y.val.1 1) :
    NativeCausal M hM x y ↔ x = y := by
  constructor
  · intro h
    exact (nativeCausal_invariant h).2.2 hU hV
  · rintro rfl
    exact Relation.ReflTransGen.refl

theorem not_nativeCausal_of_same_coordinates_ne {M : ℝ} {hM : 0 < M}
    {x y : FullTarget} (hU : x.val.1 0 = y.val.1 0) (hV : x.val.1 1 = y.val.1 1)
    (hne : x ≠ y) : ¬NativeCausal M hM x y := by
  intro h
  exact hne ((nativeCausal_same_coordinates_iff hU hV).mp h)

/-- An inhabited control at actual, angularly separated full-sphere points.
Both U,V pairs agree; the genuine native causal relation still rejects them. -/
theorem north_south_bifurcation_control (M : ℝ) (hM : 0 < M) :
    ¬NativeCausal M hM
      (⟨bifurcationSphere north, bifurcationSphere_in_domain north⟩ : FullTarget)
      (⟨bifurcationSphere south, bifurcationSphere_in_domain south⟩ : FullTarget) := by
  apply not_nativeCausal_of_same_coordinates_ne (M := M) (hM := hM)
    (x := (⟨bifurcationSphere north, bifurcationSphere_in_domain north⟩ : FullTarget))
    (y := (⟨bifurcationSphere south, bifurcationSphere_in_domain south⟩ : FullTarget)) rfl rfl
  intro h
  exact north_ne_south (congrArg (fun z : FullTarget => z.val.2) h)

end SixBirdsQGGR.Continuum.C2GlobalSphere
end
