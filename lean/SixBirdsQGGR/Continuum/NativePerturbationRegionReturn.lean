import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.NativeCoordinatePerturbation
import SixBirdsQGGR.Continuum.NativeChartJacobianLift
import SixBirdsQGGR.Continuum.NativeCutoffFourierPerturbation
import SixBirdsQGGR.Continuum.NativeD3WeightedRegionReturn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
P6529 / original V2.C3.BRACKETS. SOURCE ONLY; ROOT alone compiles/audits.
The first three imports denote exact source candidates, not accepted parents.
One actual id+v native family with common compact support and Lipschitz k<1
has one earned uniform Jacobian bound and an actual original WHOLE-CELL image
volume return. No native RN, Jacobian bound or weighted convergence is assumed.
Forward IMAGE orientation: j=rho(Fx)|det DFx|/rho(x), so mu(f '' S)=int_S j.
No higher parameter derivative, source/marker/ADM/global C3 claim is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff

namespace SixBirdsQGGR.Continuum.NativePerturbationRegionReturn
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open C2NativeLocalizedQuantum

abbrev E := StereoCoordinates

/-- Injectivity earns support invariance; no convexity or volume assumption. -/
theorem mapsTo_support (F : E ≃ₜ E) (K : Set E)
    (hFK : ∀ x ∉ K, F x = x) : MapsTo F K K := by
  intro x hx
  by_contra hn
  have hfix : F (F x) = F x := hFK (F x) hn
  have he : F x = x := F.injective hfix
  exact hn (he.symm ▸ hx)

/-- The actual homeomorphism sends its entire support ONTO itself. -/
theorem image_support_eq (F : E ≃ₜ E) (K : Set E)
    (hFK : ∀ x ∉ K, F x = x) : F '' K = K := by
  apply Subset.antisymm
  · exact (mapsTo_support F K hFK).image_subset
  · intro y hy
    refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
    by_contra hn
    have hfix := hFK (F.symm y) hn
    have he : y = F.symm y := (F.apply_symm_apply y).symm.trans hfix
    exact hn (he ▸ hy)

/-- Support augmentation removes every artificial nonempty-support hypothesis. -/
def supportEnvelope (K : Set E) : Set E := insert 0 K

theorem coordinate_zero_mem : (0 : E) ∈ coordinateDomain := by
  change (0 : E).1 0 * (0 : E).1 1 < 1
  norm_num

theorem supportEnvelope_compact (K : Set E) (hK : IsCompact K) :
    IsCompact (supportEnvelope K) := hK.insert 0

theorem supportEnvelope_domain (K : Set E) (hKD : K ⊆ coordinateDomain) :
    supportEnvelope K ⊆ coordinateDomain := by
  intro x hx
  rcases hx with rfl | hx
  · exact coordinate_zero_mem
  · exact hKD hx

/-- Compactness of a finite-dimensional closed OPERATOR ball earns a bound
on determinant. The bound is chosen without reference to a parameter family. -/
theorem determinant_ball_bound (k : ℝ≥0) :
    ∃ D : ℝ, 0 < D ∧ ∀ A : E →L[ℝ] E,
      ‖A‖ ≤ 1 + (k : ℝ) → |A.det| ≤ D := by
  have hc : IsCompact (Metric.closedBall (0 : E →L[ℝ] E) (1 + (k : ℝ))) :=
    isCompact_closedBall _ _
  obtain ⟨D,hD⟩ := hc.bddAbove_image
    (ContinuousLinearMap.continuous_det.abs.continuousOn)
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro A hA
  have hmem : A ∈ Metric.closedBall (0 : E →L[ℝ] E) (1 + (k : ℝ)) := by
    simpa (config := {congrConsts := false}) only [Metric.mem_closedBall, dist_zero_right] using hA
  exact (hD ⟨A,hmem,rfl⟩).trans (le_max_left _ _)

theorem actual_derivative_norm (v : E → E) {k : ℝ≥0}
    (hv : LipschitzWith k v) (x : E) : ‖NativeCoordinatePerturbation.derivative v x‖ ≤ 1 + (k : ℝ) := by
  unfold NativeCoordinatePerturbation.derivative
  exact (norm_add_le _ _).trans
    (add_le_add ContinuousLinearMap.norm_id_le (norm_fderiv_le_of_lipschitz ℝ hv))

/-- The native output is CONSTRUCTED from the actual Banach inverse and chart lift. -/
def nativeMap (pole : Sphere) (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (K : Set E) (hKD : K ⊆ coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0) : FullTarget ≃ᵐ FullTarget :=
  NativeChartJacobianLift.nativeEquiv pole (NativeCoordinatePerturbation.homeomorph v hk hv)
    (NativeCoordinatePerturbation.mem_coordinateDomain_iff v hk hv K hKD hsupport)

/-- The ACTUAL forward image Jacobian; no weight field is supplied by the caller. -/
def nativeJac (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : E → E) {k : ℝ≥0} (hk : k < 1) (hv : LipschitzWith k v) : FullTarget → ℝ :=
  NativeChartJacobianLift.nativeJacobian M hM pole (NativeCoordinatePerturbation.homeomorph v hk hv) (NativeCoordinatePerturbation.derivative v)

/-- ONE common finite bound, earned before choosing any parameter.
It uses rho extrema on K∪{0}, actual support invariance, the Lipschitz derivative
bound and determinant compactness. Empty K and empty parameter types are covered. -/
theorem actual_nativeJac_uniform_bound {P : Type*} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (v : P → E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : ∀ p, LipschitzWith k (v p))
    (hs : ∀ p, ContDiff ℝ ∞ (v p)) (K : Set E) (hK : IsCompact K)
    (hKD : K ⊆ coordinateDomain) (hsupport : ∀ p x, x ∉ K → v p x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p x,
      0 ≤ nativeJac M hM pole (v p) hk (hv p) x ∧
      nativeJac M hM pole (v p) hk (hv p) x ≤ C := by
  let L := supportEnvelope K
  have hL : IsCompact L := supportEnvelope_compact K hK
  have hLD : L ⊆ coordinateDomain := supportEnvelope_domain K hKD
  have hne : L.Nonempty := ⟨0, Or.inl rfl⟩
  have hcont : ContinuousOn (NativeChartJacobianLift.rho M hM) L := (NativeChartJacobianLift.rho_continuousOn M hM).mono hLD
  obtain ⟨a,ha,hmin⟩ := hL.exists_isMinOn hne hcont
  obtain ⟨b,hb,hmax⟩ := hL.exists_isMaxOn hne hcont
  have hlo : 0 < NativeChartJacobianLift.rho M hM a := NativeChartJacobianLift.rho_positive M hM (hLD ha)
  have hhi : 0 < NativeChartJacobianLift.rho M hM b := NativeChartJacobianLift.rho_positive M hM (hLD hb)
  obtain ⟨D,hD,hdet⟩ := determinant_ball_bound k
  let C := max 1 (NativeChartJacobianLift.rho M hM b * D / NativeChartJacobianLift.rho M hM a)
  refine ⟨C, (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _), ?_⟩
  intro p x
  have hF : NativeChartJacobianLift.PreservesDomain (NativeCoordinatePerturbation.homeomorph (v p) hk (hv p)) :=
    NativeCoordinatePerturbation.mem_coordinateDomain_iff (v p) hk (hv p) K hKD (hsupport p)
  have hoff : ∀ z ∉ L, NativeCoordinatePerturbation.homeomorph (v p) hk (hv p) z = z := by
    intro z hz
    exact NativeCoordinatePerturbation.off_support (v p) hk (hv p) K (hsupport p)
      (fun hzK => hz (Or.inr hzK))
  refine ⟨NativeChartJacobianLift.nativeJacobian_nonneg M hM pole _ hF _ x, ?_⟩
  by_cases hx : x ∈ NativeChartJacobianLift.nativeSupport pole L
  · rcases hx with ⟨z,hz,rfl⟩
    change NativeChartJacobianLift.nativeJacobian M hM pole (NativeCoordinatePerturbation.homeomorph (v p) hk (hv p))
      (NativeCoordinatePerturbation.derivative (v p)) (NativeChartJacobianLift.nativeStereo pole z) ≤ C
    rw [NativeChartJacobianLift.nativeJacobian_stereo]
    have hFz : NativeCoordinatePerturbation.homeomorph (v p) hk (hv p) z.val ∈ L :=
      mapsTo_support _ L hoff hz
    have hd : |(NativeCoordinatePerturbation.derivative (v p) z.val).det| ≤ D :=
      hdet _ (actual_derivative_norm (v p) (hv p) z.val)
    have hnum : NativeChartJacobianLift.rho M hM (NativeCoordinatePerturbation.homeomorph (v p) hk (hv p) z.val) *
          |(NativeCoordinatePerturbation.derivative (v p) z.val).det| ≤ NativeChartJacobianLift.rho M hM b * D :=
      mul_le_mul (hmax hFz) hd (abs_nonneg _) hhi.le
    have hratio : NativeChartJacobianLift.coordinateJacobian M hM (NativeCoordinatePerturbation.homeomorph (v p) hk (hv p))
        (NativeCoordinatePerturbation.derivative (v p)) z.val ≤ NativeChartJacobianLift.rho M hM b * D / NativeChartJacobianLift.rho M hM a := by
      exact div_le_div₀ (mul_nonneg hhi.le hD.le) hnum hlo (hmin hz)
    exact hratio.trans (le_max_right _ _)
  · have hderiv : ∀ z ∈ coordinateDomain,
        HasFDerivAt (NativeCoordinatePerturbation.homeomorph (v p) hk (hv p)) (NativeCoordinatePerturbation.derivative (v p) z) z :=
      fun z _ => NativeCoordinatePerturbation.hasFDerivAt_homeomorph (v p) hk (hv p) (hs p) z
    have he := NativeChartJacobianLift.nativeJacobian_one_outside_support M hM pole
      (NativeCoordinatePerturbation.homeomorph (v p) hk (hv p)) hF (NativeCoordinatePerturbation.derivative (v p)) hderiv
      L hL.isClosed hoff x hx
    change NativeChartJacobianLift.nativeJacobian M hM pole (NativeCoordinatePerturbation.homeomorph (v p) hk (hv p))
      (NativeCoordinatePerturbation.derivative (v p)) x ≤ C
    rw [he]
    exact le_max_left _ _

theorem actual_nativeJac_measurable (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : E → E) {k : ℝ≥0} (hk : k < 1) (hv : LipschitzWith k v)
    (hs : ContDiff ℝ ∞ v) (K : Set E) (hKD : K ⊆ coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0) :
    Measurable (nativeJac M hM pole v hk hv) := by
  apply NativeChartJacobianLift.nativeJacobian_measurable M hM pole (NativeCoordinatePerturbation.homeomorph v hk hv)
    (NativeCoordinatePerturbation.mem_coordinateDomain_iff v hk hv K hKD hsupport) (NativeCoordinatePerturbation.derivative v)
  exact continuous_const.add (hs.continuous_fderiv (by simp (config := {congrConsts := false})))

/-- A measurable bounded nonnegative actual Jacobian is integrable on EACH
finite old cell/region. The entire native spacetime need not have finite mass. -/
theorem jac_integrableOn (M : ℝ) (hM : 0 < M) (j : FullTarget → ℝ)
    (hj : Measurable j) (C : ℝ) (hC : 0 ≤ C)
    (hj0 : ∀ x, 0 ≤ j x) (hjC : ∀ x, j x ≤ C)
    (S : Set FullTarget) (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞)) :
    IntegrableOn j S (nativeMeasure M hM) := by
  have hc : IntegrableOn (fun _ : FullTarget => C) S (nativeMeasure M hM) :=
    integrableOn_const hSfin (show ‖C‖ₑ ≠ (⊤ : ℝ≥0∞) from enorm_ne_top)
  exact hc.mono' hj.aestronglyMeasurable
    (ae_of_all _ (fun x => by
      calc
        ‖j x‖ = j x := (Real.norm_eq_abs (j x)).trans (abs_of_nonneg (hj0 x))
        _ ≤ C := hjC x))

/-- Convert the actual native image law to the literal REAL volume, and earn
finiteness of the image before taking toReal. -/
theorem actual_image_integral (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : E → E) {k : ℝ≥0} (hk : k < 1) (hv : LipschitzWith k v)
    (hs : ContDiff ℝ ∞ v) (K : Set E) (hKD : K ⊆ coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hjC : ∀ x, nativeJac M hM pole v hk hv x ≤ C)
    (S : Set FullTarget) (hS : MeasurableSet S)
    (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞)) :
    nativeMeasure M hM (nativeMap pole v hk hv K hKD hsupport '' S) < (⊤ : ℝ≥0∞) ∧
    (∫ x in S, nativeJac M hM pole v hk hv x ∂nativeMeasure M hM) =
      (nativeMeasure M hM).real (nativeMap pole v hk hv K hKD hsupport '' S) := by
  have hF : NativeChartJacobianLift.PreservesDomain (NativeCoordinatePerturbation.homeomorph v hk hv) :=
    NativeCoordinatePerturbation.mem_coordinateDomain_iff v hk hv K hKD hsupport
  have hderiv : ∀ z ∈ coordinateDomain,
      HasFDerivAt (NativeCoordinatePerturbation.homeomorph v hk hv) (NativeCoordinatePerturbation.derivative v z) z :=
    fun z _ => NativeCoordinatePerturbation.hasFDerivAt_homeomorph v hk hv hs z
  have hj0 : ∀ x, 0 ≤ nativeJac M hM pole v hk hv x :=
    NativeChartJacobianLift.nativeJacobian_nonneg M hM pole _ hF _
  have hj := actual_nativeJac_measurable M hM pole v hk hv hs K hKD hsupport
  have hi := jac_integrableOn M hM _ hj C hC hj0 hjC S hSfin
  have hvol := NativeChartJacobianLift.native_image_volume M hM pole (NativeCoordinatePerturbation.homeomorph v hk hv)
    hF (NativeCoordinatePerturbation.derivative v) hderiv hS
  change nativeMeasure M hM (nativeMap pole v hk hv K hKD hsupport '' S) = _ at hvol
  have he : nativeMeasure M hM (nativeMap pole v hk hv K hKD hsupport '' S) =
      ENNReal.ofReal (∫ x in S, nativeJac M hM pole v hk hv x ∂nativeMeasure M hM) := by
    rw [hvol]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hj0)).symm
  refine ⟨?_, ?_⟩
  · rw [he]
    exact ENNReal.ofReal_lt_top
  · rw [measureReal_def, he, ENNReal.toReal_ofReal (integral_nonneg hj0)]

/-- Complex integral equality consumes the REAL whole-cell image volume. -/
theorem actual_complex_image_integral (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : E → E) {k : ℝ≥0} (hk : k < 1) (hv : LipschitzWith k v)
    (hs : ContDiff ℝ ∞ v) (K : Set E) (hKD : K ⊆ coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hjC : ∀ x, nativeJac M hM pole v hk hv x ≤ C)
    (S : Set FullTarget) (hS : MeasurableSet S)
    (hSfin : nativeMeasure M hM S ≠ (⊤ : ℝ≥0∞)) :
    (∫ x in S, (nativeJac M hM pole v hk hv x : ℂ) ∂nativeMeasure M hM) =
      ((nativeMeasure M hM).real (nativeMap pole v hk hv K hKD hsupport '' S) : ℂ) := by
  rw [integral_complex_ofReal,
    (actual_image_integral M hM pole v hk hv hs K hKD hsupport C hC hjC S hS hSfin).2]

/-- Literal ALL-original-label sum of actual transported WHOLE-CELL volumes. -/
def finiteImageVolume (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (f : FullTarget ≃ᵐ FullTarget) : ℝ :=
  ∑ i : Sample M hM n, if site M hM n i ∈ S then
    (nativeMeasure M hM).real (f '' nativeCell M hM n i) else 0

/-- The checked weighted finite coefficient is now an ACTUAL image-volume sum. -/
theorem finite_weighted_eq_actual_images (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : E → E) {k : ℝ≥0} (hk : k < 1) (hv : LipschitzWith k v)
    (hs : ContDiff ℝ ∞ v) (K : Set E) (hKD : K ⊆ coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hjC : ∀ x, nativeJac M hM pole v hk hv x ≤ C)
    (n : ℕ) (S : Set FullTarget) :
    NativeD3WeightedRegionReturn.finiteWeightedMass M hM n S (fun x => (nativeJac M hM pole v hk hv x : ℂ)) =
      (finiteImageVolume M hM n S (nativeMap pole v hk hv K hKD hsupport) : ℂ) := by
  unfold NativeD3WeightedRegionReturn.finiteWeightedMass finiteImageVolume
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : site M hM n i ∈ S
  · simp (config := {congrConsts := false}) only [if_pos hx]
    exact actual_complex_image_integral M hM pole v hk hv hs K hKD hsupport C hC hjC
      _ (nativeCell_measurable M hM n i) (nativeCell_lt_top M hM n i).ne
  · simp (config := {congrConsts := false}) only [if_neg hx, Complex.ofReal_zero]

/-- Zero weights are retained and their actual transported whole cells stay null. -/
theorem transported_zero_weight (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (v : E → E) {k : ℝ≥0} (hk : k < 1) (hv : LipschitzWith k v)
    (hs : ContDiff ℝ ∞ v) (K : Set E) (hKD : K ⊆ coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0) (n : ℕ) (i : Sample M hM n)
    (hi : weight M hM n i = 0) :
    nativeMeasure M hM (nativeMap pole v hk hv K hKD hsupport '' nativeCell M hM n i) = 0 := by
  have hF : NativeChartJacobianLift.PreservesDomain (NativeCoordinatePerturbation.homeomorph v hk hv) :=
    NativeCoordinatePerturbation.mem_coordinateDomain_iff v hk hv K hKD hsupport
  rw [show nativeMap pole v hk hv K hKD hsupport =
    NativeChartJacobianLift.nativeEquiv pole (NativeCoordinatePerturbation.homeomorph v hk hv) hF from rfl,
    NativeChartJacobianLift.native_image_volume M hM pole _ hF (NativeCoordinatePerturbation.derivative v)
      (fun z _ => NativeCoordinatePerturbation.hasFDerivAt_homeomorph v hk hv hs z) (nativeCell_measurable M hM n i)]
  have hzero : nativeMeasure M hM (nativeCell M hM n i) = 0 := by
    rw [nativeCell_mass, hi]
  simp (config := {congrConsts := false}) only [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

/-- FINAL GENERIC ENDPOINT: one native family is constructed from primitive
coordinate perturbations; the tail is chosen BEFORE parameter AND event label.
No native Jacobian/RN/bounded-weight convergence hypothesis occurs. -/
theorem actual_event_image_volume_uniform {P : Type*} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (v : P → E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : ∀ p, LipschitzWith k (v p)) (hs : ∀ p, ContDiff ℝ ∞ (v p))
    (K : Set E) (hK : IsCompact K) (hKD : K ⊆ coordinateDomain)
    (hsupport : ∀ p x, x ∉ K → v p x = 0)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : P, ∀ i : Fin 2,
      |finiteImageVolume M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz i)
          (nativeMap pole (v p) hk (hv p) K hKD (hsupport p)) -
        (nativeMeasure M hM).real
          (nativeMap pole (v p) hk (hv p) K hKD (hsupport p) ''
            C2D3MovingNativeRegions.eventRegion M hM z hz i)| < ε := by
  obtain ⟨C,hC,hbound⟩ := actual_nativeJac_uniform_bound M hM pole v hk hv hs K hK hKD hsupport
  let a : P → FullTarget → ℂ := fun p x => (nativeJac M hM pole (v p) hk (hv p) x : ℂ)
  have ha : ∀ p, Measurable (a p) := fun p =>
    Complex.continuous_ofReal.measurable.comp
      (actual_nativeJac_measurable M hM pole (v p) hk (hv p) (hs p) K hKD (hsupport p))
  have haC : ∀ p x, ‖a p x‖ ≤ C := by
    intro p x
    simpa (config := {congrConsts := false}) only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbound p x).1] using
      (hbound p x).2
  intro ε hε
  have hall : ∀ i : Fin 2, ∀ᶠ n in atTop, ∀ p : P,
      ‖NativeD3WeightedRegionReturn.finiteWeightedMass M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz i) (a p) -
        NativeD3WeightedRegionReturn.weightedMass M hM (C2D3MovingNativeRegions.eventRegion M hM z hz i) (a p)‖ < ε :=
    fun i => NativeD3WeightedRegionReturn.actual_event_weighted_uniform_family M hM z hz i a ha C hC haC ε hε
  filter_upwards [Filter.eventually_all.mpr hall] with n hn
  intro p i
  have hi := hn i p
  have hf := finite_weighted_eq_actual_images M hM pole (v p) hk (hv p) (hs p)
    K hKD (hsupport p) C hC (fun x => (hbound p x).2) n
    (C2D3MovingNativeRegions.eventRegion M hM z hz i)
  have hc := actual_complex_image_integral M hM pole (v p) hk (hv p) (hs p)
    K hKD (hsupport p) C hC (fun x => (hbound p x).2)
    (C2D3MovingNativeRegions.eventRegion M hM z hz i)
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i).measurableSet
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i).measure_lt_top.ne
  change ‖NativeD3WeightedRegionReturn.finiteWeightedMass M hM n _
      (fun x => (nativeJac M hM pole (v p) hk (hv p) x : ℂ)) -
    (∫ x in C2D3MovingNativeRegions.eventRegion M hM z hz i,
      (nativeJac M hM pole (v p) hk (hv p) x : ℂ) ∂nativeMeasure M hM)‖ < ε at hi
  rw [hf, hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hi
  exact hi

/-- ALL finite real Fourier/component alphabets, not a per-regulator case list.
The sole smallness input is the independently earned weighted Lipschitz budget. -/
def FourierParameter {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (k : ℝ≥0) :=
  Σ n : ℕ, Σ m : Fin n → NativeCutoffFourierPerturbation.Mode,
    {a : Fin n → ℝ // NativeCutoffFourierPerturbation.lipschitzBudget c m a ≤ k}

def fourierDisplacement {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (k : ℝ≥0)
    (p : FourierParameter c k) : E → E := NativeCutoffFourierPerturbation.displacement c p.2.1 p.2.2.val

theorem fourier_family_lipschitz {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (k : ℝ≥0)
    (p : FourierParameter c k) : LipschitzWith k (fourierDisplacement c k p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact ((NativeCutoffFourierPerturbation.displacement_lipschitz c p.2.1 p.2.2.val).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast p.2.2.property) dist_nonneg)

/-- P6526's earned positive envelope actually supplies parameters of this family. -/
def fourierParameterOfEnvelope {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    {n : ℕ} (m : Fin n → NativeCutoffFourierPerturbation.Mode) (a : Fin n → ℝ)
    (ha : ∀ j, |a j| ≤ NativeCutoffFourierPerturbation.coefficientRadius c m) : FourierParameter c (1/2) :=
  ⟨n,m,⟨a,by
    have h := (NativeCutoffFourierPerturbation.budget_lt_half_of_envelope c m a ha).le
    exact_mod_cast h⟩⟩

/-- ACTUAL cutoff-Fourier final return, uniform simultaneously over every
finite alphabet, its size/frequencies/components, and admitted coefficients.
The same cutoff/support and k=1/2 earn ONE bound and ONE original source tail. -/
theorem actual_all_fourier_event_image_volume_uniform {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell) (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ p : FourierParameter c (1/2), ∀ i : Fin 2,
      |finiteImageVolume M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz i)
          (nativeMap pole (fourierDisplacement c (1/2) p) (by norm_num)
            (fourier_family_lipschitz c (1/2) p) (tsupport c.chi) c.support_domain
            (fun x hx => NativeCutoffFourierPerturbation.displacement_zero_off_support c p.2.1 p.2.2.val x hx)) -
        (nativeMeasure M hM).real
          (nativeMap pole (fourierDisplacement c (1/2) p) (by norm_num)
            (fourier_family_lipschitz c (1/2) p) (tsupport c.chi) c.support_domain
            (fun x hx => NativeCutoffFourierPerturbation.displacement_zero_off_support c p.2.1 p.2.2.val x hx) ''
            C2D3MovingNativeRegions.eventRegion M hM z hz i)| < ε := by
  exact actual_event_image_volume_uniform M hM pole (fourierDisplacement c (1/2))
    (by norm_num) (fourier_family_lipschitz c (1/2))
    (fun p => NativeCutoffFourierPerturbation.displacement_smooth c p.2.1 p.2.2.val)
    (tsupport c.chi) c.compact c.support_domain
    (fun p x hx => NativeCutoffFourierPerturbation.displacement_zero_off_support c p.2.1 p.2.2.val x hx) z hz

end SixBirdsQGGR.Continuum.NativePerturbationRegionReturn
end
