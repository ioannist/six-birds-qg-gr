import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.NativeChartJacobianLift
import SixBirdsQGGR.Continuum.NativeCutoffFourierPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
P6531 SOURCE CANDIDATE. ROOT alone owns compilation and axiom qualification.
ONE all-fixed-orders compact native first-jet law, followed by the actual
finite Fourier adapter. No Jacobian derivative bound is a supplied field.
No weighted-volume law, inverse or cutoff is reconstructed here.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology BigOperators Classical ContDiff

namespace SixBirdsQGGR.Continuum.ActualNativeFirstJetDerivatives
open C2GlobalSphere C2GlobalSphereVolume
open NativeChartJacobianLift

abbrev EndE := StereoCoordinates →L[ℝ] StereoCoordinates
abbrev Variation := StereoCoordinates × EndE
abbrev Jet := StereoCoordinates × (StereoCoordinates × EndE)

/-- Literal native image Jacobian evaluated on the fixed first-jet carrier. -/
def jetJacobian (M : ℝ) (hM : 0 < M) (q : Jet) : ℝ :=
  rho M hM q.2.1 * |q.2.2.det| / rho M hM q.1

def jetDomain : Set Jet :=
  coordinateDomain ×ˢ (coordinateDomain ×ˢ Metric.ball (ContinuousLinearMap.id ℝ StereoCoordinates) 1)

def compactJets (K : Set StereoCoordinates) (κ : ℝ) : Set Jet :=
  K ×ˢ (K ×ˢ Metric.closedBall (ContinuousLinearMap.id ℝ StereoCoordinates) κ)

/-- Smoothness is DERIVED from the actual metric coefficients/radius and
    actual stereographic lambda; rho is not an arbitrary input function. -/
theorem actual_rho_smooth (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (rho M hM) coordinateDomain := by
  change ContDiffOn ℝ ∞ (fun z : StereoCoordinates => coordinateC M hM z *
    (coordinateRadius M hM z)^2 * lambda z.2) coordinateDomain
  have hlam : ContDiff ℝ ∞ (fun z : StereoCoordinates => lambda z.2) :=
    stereo_round_coefficient_smooth.comp contDiff_snd
  exact ((coordinateC_smooth M hM).mul ((coordinateRadius_smooth M hM).pow 2)).mul
    hlam.contDiffOn

/-- A direct kernel estimate earns nonsingularity on the WHOLE open operator
    ball. No inverse or nonzero determinant is supplied as an endpoint premise. -/
theorem det_ne_zero_of_norm_sub_id_lt_one (A : EndE)
    (hA : ‖A - ContinuousLinearMap.id ℝ StereoCoordinates‖ < 1) : A.det ≠ 0 := by
  have hz : ∀ u : StereoCoordinates, A u = 0 → u = 0 := by
    intro u hu
    have hn : ‖u‖ ≤ ‖A - ContinuousLinearMap.id ℝ StereoCoordinates‖ * ‖u‖ := by
      calc
        ‖u‖ = ‖(A - ContinuousLinearMap.id ℝ StereoCoordinates) u‖ := by
          simp (config := {congrConsts := false}) only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hu,
            zero_sub, norm_neg]
        _ ≤ _ := (A - ContinuousLinearMap.id ℝ StereoCoordinates).le_opNorm u
    have hnu : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    exact norm_eq_zero.mp hnu
  have hi : Injective A := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hz (u-v)
    rw [map_sub, huv, sub_self]
  intro hd
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd) (LinearMap.ker_eq_bot.mpr hi)

/-- Determinant is a polynomial in actual continuous-linear-map entries.
    This proof expands the finite basis matrix, rather than assuming a smooth
    determinant theorem or using a matrix surrogate for the native map. -/
theorem actual_det_smooth : ContDiff ℝ ∞ (fun A : EndE => A.det) := by
  let b := Module.finBasis ℝ StereoCoordinates
  let entry (i j : Fin (Module.finrank ℝ StereoCoordinates)) : EndE →ₗ[ℝ] ℝ :=
    { toFun := fun A => b.repr (A (b j)) i
      map_add' := by intro A B; simp (config := {congrConsts := false})
      map_smul' := by intro a A; simp (config := {congrConsts := false}) }
  have he : ∀ i j, ContDiff ℝ ∞
      (fun A : EndE => LinearMap.toMatrix b b A.toLinearMap i j) := by
    intro i j
    simpa (config := {congrConsts := false}) only [LinearMap.toMatrix_apply] using (entry i j).toContinuousLinearMap.contDiff
  have hm : ContDiff ℝ ∞
      (fun A : EndE => (LinearMap.toMatrix b b A.toLinearMap).det) := by
    simp_rw [Matrix.det_apply']
    apply ContDiff.sum
    intro σ hσ
    apply contDiff_const.mul
    apply contDiff_prod
    intro i hi
    exact he (σ i) i
  simpa (config := {congrConsts := false}) only [LinearMap.det_toMatrix] using hm

theorem jetDomain_open : IsOpen jetDomain :=
  coordinateDomain_open.prod (coordinateDomain_open.prod Metric.isOpen_ball)

theorem compactJets_compact (K : Set StereoCoordinates) (hK : IsCompact K) (κ : ℝ) :
    IsCompact (compactJets K κ) :=
  hK.prod (hK.prod (isCompact_closedBall _ _))

theorem compactJets_subset_domain (K : Set StereoCoordinates)
    (hKD : K ⊆ coordinateDomain) (κ : ℝ) (hκ : κ < 1) :
    compactJets K κ ⊆ jetDomain := by
  intro q hq
  exact ⟨hKD hq.1, hKD hq.2.1, lt_of_le_of_lt hq.2.2 hκ⟩

/-- The absolute determinant is smooth on an OPEN neighborhood of the whole
    compact operator ball, because nonsingularity has just been earned. -/
theorem actual_jetJacobian_smooth (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ∞ (jetJacobian M hM) jetDomain := by
  intro q hq
  have hx : ContDiffAt ℝ ∞ (fun z : Jet => rho M hM z.1) q :=
    ((actual_rho_smooth M hM).contDiffAt (coordinateDomain_open.mem_nhds hq.1)).comp q
      contDiff_fst.contDiffAt
  have hy : ContDiffAt ℝ ∞ (fun z : Jet => rho M hM z.2.1) q :=
    ((actual_rho_smooth M hM).contDiffAt (coordinateDomain_open.mem_nhds hq.2.1)).comp q
      (contDiff_fst.comp contDiff_snd).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun z : Jet => z.2.2.det) q :=
    actual_det_smooth.contDiffAt.comp q (contDiff_snd.comp contDiff_snd).contDiffAt
  have hn : q.2.2.det ≠ 0 := det_ne_zero_of_norm_sub_id_lt_one _
    (by simpa (config := {congrConsts := false}) only [Metric.mem_ball, dist_eq_norm] using hq.2.2)
  exact ((hy.mul (hd.abs hn)).div hx (ne_of_gt (rho_positive M hM hq.1))).contDiffWithinAt

/-- ONE universal law over ALL fixed derivative orders. The constants depend
    only on actual M, K and κ, on a FIXED native finite-dimensional jet carrier.
    No Fourier alphabet, coefficient dimension, sampling stage or test enters. -/
theorem all_fixed_jet_derivative_bounds (M : ℝ) (hM : 0 < M)
    (K : Set StereoCoordinates) (hK : IsCompact K) (hKD : K ⊆ coordinateDomain)
    (κ : ℝ) (hκ : κ < 1) :
    ∃ C : ℕ → ℝ, (∀ ell, 0 ≤ C ell) ∧
      ∀ ell q, q ∈ compactJets K κ →
        ‖iteratedFDeriv ℝ ell (jetJacobian M hM) q‖ ≤ C ell := by
  have hc (ell : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ compactJets K κ,
      ‖iteratedFDeriv ℝ ell (jetJacobian M hM) q‖ ≤ C := by
    have hle : (ell : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (ell : ℕ∞) ≤ ⊤ from le_top)
    have hsWithin := (actual_jetJacobian_smooth M hM).continuousOn_iteratedFDerivWithin
      hle jetDomain_open.uniqueDiffOn
    have hs : ContinuousOn (iteratedFDeriv ℝ ell (jetJacobian M hM)) jetDomain := by
      apply hsWithin.congr
      intro q hq
      exact (iteratedFDerivWithin_eq_iteratedFDeriv jetDomain_open.uniqueDiffOn
        (((actual_jetJacobian_smooth M hM).contDiffAt
          (jetDomain_open.mem_nhds hq)).of_le hle) hq).symm
    obtain ⟨B,hB⟩ := (compactJets_compact K hK κ).exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ ell (jetJacobian M hM)) (hs.mono (compactJets_subset_domain K hKD κ hκ))
    exact ⟨max B 0, le_max_right _ _, fun q hq => (hB q hq).trans (le_max_left _ _)⟩
  choose C hC hbound using hc
  exact ⟨C,hC,hbound⟩

section AffineAdapter
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Exact local all-order affine chain rule. The outside function only needs
    smoothness on its earned OPEN domain; no global extension is assumed. -/
theorem affine_iteratedFDeriv (M : ℝ) (hM : 0 < M) (q : Jet)
    (B : P →L[ℝ] Jet) (a : P) (ha : q+B a ∈ jetDomain) (ell : ℕ) :
    iteratedFDeriv ℝ ell (fun b : P => jetJacobian M hM (q+B b)) a =
      (iteratedFDeriv ℝ ell (jetJacobian M hM) (q+B a)).compContinuousLinearMap
        (fun _ => B) := by
  let s : Set Jet := (fun z : Jet => q+z) ⁻¹' jetDomain
  have hs : IsOpen s := jetDomain_open.preimage (continuous_const.add continuous_id)
  have ht : IsOpen (B ⁻¹' s) := hs.preimage B.continuous
  have hf : ContDiffOn ℝ ∞ (fun z : Jet => jetJacobian M hM (q+z)) s :=
    (actual_jetJacobian_smooth M hM).comp
      (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
  have hc := B.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ht.uniqueDiffOn ha
    (i := ell) (WithTop.coe_le_coe.mpr (show (ell : ℕ∞) ≤ ⊤ from le_top))
  have hfAt : ContDiffAt ℝ (ell : WithTop ℕ∞)
      (fun z : Jet => jetJacobian M hM (q+z)) (B a) :=
    (hf.contDiffAt (hs.mem_nhds ha)).of_le
      (WithTop.coe_le_coe.mpr (show (ell : ℕ∞) ≤ ⊤ from le_top))
  have hgAt : ContDiffAt ℝ (ell : WithTop ℕ∞)
      ((fun z : Jet => jetJacobian M hM (q+z)) ∘ B) a :=
    ((hf.comp_continuousLinearMap B).contDiffAt (ht.mem_nhds ha)).of_le
      (WithTop.coe_le_coe.mpr (show (ell : ℕ∞) ≤ ⊤ from le_top))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn hgAt ha,
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hfAt ha,
    iteratedFDeriv_comp_add_left] at hc
  exact hc

def variationMap (L : P →L[ℝ] Variation) : P →L[ℝ] Jet :=
  (0 : P →L[ℝ] StereoCoordinates).prod L

def firstJet (x : StereoCoordinates) (L : P →L[ℝ] Variation) (a : P) : Jet :=
  (x,(x,ContinuousLinearMap.id ℝ StereoCoordinates)) + variationMap L a

def affineNativeJacobian (M : ℝ) (hM : 0 < M) (x : StereoCoordinates)
    (L : P →L[ℝ] Variation) (a : P) : ℝ := jetJacobian M hM (firstJet x L a)

theorem variationMap_norm (L : P →L[ℝ] Variation) (h : P) :
    ‖variationMap L h‖ = ‖L h‖ := by
  change max ‖(0 : StereoCoordinates)‖ ‖L h‖ = ‖L h‖
  simp (config := {congrConsts := false}) only [norm_zero, max_eq_right (norm_nonneg _)]

/-- The same constants work for EVERY parameter space and linear perturbation
    jet map. Directions are measured by their ACTUAL value/derivative jets,
    not by a coefficient Euclidean norm and not by the operator norm of L. -/
theorem all_affine_parameter_derivative_bounds (M : ℝ) (hM : 0 < M)
    (K : Set StereoCoordinates) (hK : IsCompact K) (hKD : K ⊆ coordinateDomain)
    (κ : ℝ) (hκ : κ < 1) :
    ∃ C : ℕ → ℝ, (∀ ell, 0 ≤ C ell) ∧
      ∀ {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
        (L : Q →L[ℝ] Variation) x a,
        firstJet x L a ∈ compactJets K κ → ∀ ell (h : Fin ell → Q),
        ‖iteratedFDeriv ℝ ell (affineNativeJacobian M hM x L) a h‖ ≤
          C ell * ∏ i, ‖L (h i)‖ := by
  obtain ⟨C,hC,hbound⟩ := all_fixed_jet_derivative_bounds M hM K hK hKD κ hκ
  refine ⟨C,hC,?_⟩
  intro Q _ _ L x a ha ell h
  have hd := affine_iteratedFDeriv M hM (x,(x,ContinuousLinearMap.id ℝ StereoCoordinates))
    (variationMap L) a (compactJets_subset_domain K hKD κ hκ ha) ell
  change ‖iteratedFDeriv ℝ ell
    (fun b : Q => jetJacobian M hM ((x,(x,ContinuousLinearMap.id ℝ StereoCoordinates))+
      variationMap L b)) a h‖ ≤ _
  rw [hd, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc
    _ ≤ ‖iteratedFDeriv ℝ ell (jetJacobian M hM) (firstJet x L a)‖ *
        ∏ i, ‖variationMap L (h i)‖ :=
      (iteratedFDeriv ℝ ell (jetJacobian M hM) (firstJet x L a)).le_opNorm _
    _ ≤ C ell * ∏ i, ‖variationMap L (h i)‖ :=
      mul_le_mul_of_nonneg_right (hbound ell _ ha) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by simp (config := {congrConsts := false}) only [variationMap_norm]

end AffineAdapter

section ActualFourier
open NativeCutoffFourierPerturbation
variable {J : Type*} [Fintype J] {T0 ell : ℝ}

/-- Spatial derivative is earned by differentiating the actual finite sum. -/
theorem displacement_fderiv_sum (c : Cutoff T0 ell) (m : J → Mode)
    (a : J → ℝ) (x : StereoCoordinates) :
    fderiv ℝ (displacement c m a) x =
      ∑ j, a j • fderiv ℝ (modeVector c (m j)) x := by
  have hd (j : J) : DifferentiableAt ℝ (modeVector c (m j)) x :=
    (modeVector_smooth c (m j)).differentiable (by simp (config := {congrConsts := false})) x
  unfold displacement
  rw [fderiv_fun_sum (u := Finset.univ)
    (A := fun j : J => fun z : StereoCoordinates => a j • modeVector c (m j) z)
    (fun j _ => (hd j).const_smul (a j))]
  apply Finset.sum_congr rfl
  intro j hj
  exact fderiv_fun_const_smul (hd j) (a j)

/-- The fixed-x first jet of the ACTUAL arbitrary finite Fourier family. -/
def fourierJetLinear (c : Cutoff T0 ell) (m : J → Mode) (x : StereoCoordinates) :
    (J → ℝ) →ₗ[ℝ] Variation where
  toFun a := ∑ j, a j • (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)
  map_add' a b := by
    change (∑ j, (a j+b j) • (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact add_smul (a j) (b j) (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)
  map_smul' r a := by
    change (∑ j, (r*a j) • (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)) =
      r • ∑ j, a j • (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_smul r (a j) _

def fourierJet (c : Cutoff T0 ell) (m : J → Mode) (x : StereoCoordinates) :
    (J → ℝ) →L[ℝ] Variation := (fourierJetLinear c m x).toContinuousLinearMap

theorem fourierJet_actual (c : Cutoff T0 ell) (m : J → Mode)
    (x : StereoCoordinates) (a : J → ℝ) :
    fourierJet c m x a = (displacement c m a x, fderiv ℝ (displacement c m a) x) := by
  apply Prod.ext
  · change (∑ j, a j • (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)).1 =
      ∑ j, a j • modeVector c (m j) x
    rw [Prod.fst_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  · change (∑ j, a j • (modeVector c (m j) x, fderiv ℝ (modeVector c (m j)) x)).2 =
      fderiv ℝ (displacement c m a) x
    rw [Prod.snd_sum, displacement_fderiv_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rfl

/-- The actual density ratio for x↦x+v_a(x), with its actual derivative.
    P6524/P6525 identify this literal expression with the native lifted j. -/
def fourierNativeJacobian (M : ℝ) (hM : 0 < M) (c : Cutoff T0 ell)
    (m : J → Mode) (a : J → ℝ) (x : StereoCoordinates) : ℝ :=
  rho M hM (x+displacement c m a x) *
    |(ContinuousLinearMap.id ℝ StereoCoordinates + fderiv ℝ (displacement c m a) x).det| /
      rho M hM x

theorem fourierNativeJacobian_affine (M : ℝ) (hM : 0 < M) (c : Cutoff T0 ell)
    (m : J → Mode) (x : StereoCoordinates) :
    (fun a => fourierNativeJacobian M hM c m a x) =
      affineNativeJacobian M hM x (fourierJet c m x) := by
  funext a
  simp (config := {congrConsts := false}) only [affineNativeJacobian, firstJet, variationMap, jetJacobian,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, Prod.fst_add,
    Prod.snd_add, zero_add, add_zero, fourierJet_actual]
    <;> rfl

/-- The adapter's enclosure premise means only actual point/image compactness
    and the actual displacement derivative bound. ROOT earns these uniformly
    from its common coefficient brick and the accepted coordinate constructor. -/
theorem actual_fourier_firstJet_mem (K : Set StereoCoordinates) (κ : ℝ)
    (c : Cutoff T0 ell) (m : J → Mode) (x : StereoCoordinates) (a : J → ℝ)
    (hx : x ∈ K) (hy : x+displacement c m a x ∈ K)
    (hD : ‖fderiv ℝ (displacement c m a) x‖ ≤ κ) :
    firstJet x (fourierJet c m x) a ∈ compactJets K κ := by
  change (firstJet x (fourierJet c m x) a).1 ∈ K ∧
    (firstJet x (fourierJet c m x) a).2.1 ∈ K ∧
    dist (firstJet x (fourierJet c m x) a).2.2
      (ContinuousLinearMap.id ℝ StereoCoordinates) ≤ κ
  simp (config := {congrConsts := false}) only [firstJet, variationMap, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, Prod.fst_add, Prod.snd_add, zero_add, add_zero,
    fourierJet_actual, dist_eq_norm, add_sub_cancel_left]
  exact ⟨hx,hy,hD⟩

/-- Actual arbitrary-finite-alphabet return. ONE fixed-jet constant sequence
    is selected before c,m,x,a and before every Fourier direction. Only the
    zeroth geometric enclosure firstJet∈compactJets is supplied; no Jacobian
    derivative estimate or target-valued record is a premise. -/
theorem actual_fourier_all_fixed_derivative_bounds (M : ℝ) (hM : 0 < M)
    (K : Set StereoCoordinates) (hK : IsCompact K) (hKD : K ⊆ coordinateDomain)
    (κ : ℝ) (hκ : κ < 1) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {T0' ell' : ℝ} {J' : Type*} [Fintype J']
        (c : Cutoff T0' ell') (m : J' → Mode) x a,
        firstJet x (fourierJet c m x) a ∈ compactJets K κ →
        ∀ n (h : Fin n → (J' → ℝ)),
          ‖iteratedFDeriv ℝ n (fun b => fourierNativeJacobian M hM c m b x) a h‖ ≤
            C n * ∏ i, ‖(displacement c m (h i) x,
              fderiv ℝ (displacement c m (h i)) x)‖ := by
  obtain ⟨C,hC,hbound⟩ := all_affine_parameter_derivative_bounds
    M hM K hK hKD κ hκ
  refine ⟨C,hC,?_⟩
  intro T0' ell' J' _ c m x a ha n h
  rw [fourierNativeJacobian_affine]
  simpa (config := {congrConsts := false}) only [fourierJet_actual] using hbound (fourierJet c m x) x a ha n h

theorem displacement_fderiv_zero_off_support (c : Cutoff T0 ell) (m : J → Mode)
    (a : J → ℝ) (x : StereoCoordinates) (hx : x ∉ tsupport c.chi) :
    fderiv ℝ (displacement c m a) x = 0 := by
  have he : displacement c m a =ᶠ[𝓝 x] (fun _ => (0 : StereoCoordinates)) := by
    filter_upwards [(isClosed_tsupport c.chi).isOpen_compl.mem_nhds hx] with y hy
    exact displacement_zero_off_support c m a y hy
  exact ((hasFDerivAt_const (0 : StereoCoordinates) x).congr_of_eventuallyEq he).fderiv

/-- Outside the COMMON actual cutoff support the whole coefficient function
    is 1, so every strictly positive parameter derivative is exactly zero. -/
theorem fourierNativeJacobian_one_off_support (M : ℝ) (hM : 0 < M)
    (c : Cutoff T0 ell) (m : J → Mode) (x : StereoCoordinates)
    (hxD : x ∈ coordinateDomain) (hx : x ∉ tsupport c.chi) :
    (fun a => fourierNativeJacobian M hM c m a x) = (fun _ => (1 : ℝ)) := by
  funext a
  rw [fourierNativeJacobian, displacement_zero_off_support c m a x hx,
    displacement_fderiv_zero_off_support c m a x hx]
  simp (config := {congrConsts := false}) only [add_zero]
  change rho M hM x * |LinearMap.det (LinearMap.id : StereoCoordinates →ₗ[ℝ] StereoCoordinates)| /
    rho M hM x = 1
  rw [LinearMap.det_id, abs_one, mul_one]
  exact div_self (ne_of_gt (rho_positive M hM hxD))

theorem fourierNativeJacobian_higher_derivatives_zero_off_support
    (M : ℝ) (hM : 0 < M) (c : Cutoff T0 ell) (m : J → Mode)
    (x : StereoCoordinates) (hxD : x ∈ coordinateDomain) (hx : x ∉ tsupport c.chi)
    (n : ℕ) (hn : n ≠ 0) :
    iteratedFDeriv ℝ n (fun a => fourierNativeJacobian M hM c m a x) = 0 := by
  rw [fourierNativeJacobian_one_off_support M hM c m x hxD hx]
  exact iteratedFDeriv_const_of_ne hn (1 : ℝ)

end ActualFourier
end SixBirdsQGGR.Continuum.ActualNativeFirstJetDerivatives
end
