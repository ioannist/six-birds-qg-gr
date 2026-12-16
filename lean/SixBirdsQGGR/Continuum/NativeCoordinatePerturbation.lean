import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.GlobalSphereVolume
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
P6524: the actual coordinate perturbation x ↦ x + v x on the original
StereoCoordinates = E2 × E2. SOURCE DELIVERY; ROOT alone compiles/audits.
The inverse is constructed by Banach iteration, rather than supplied in a record.
The assumptions are primitive smoothness, a global Lipschitz constant < 1,
and vanishing outside a compact subset of the original UV < 1 coordinate domain.
No chi*u parameter-family estimate or invariant volume Jacobian is assumed/proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Function
open scoped Topology NNReal ContDiff

namespace SixBirdsQGGR.Continuum.NativeCoordinatePerturbation

abbrev E := C2GlobalSphere.StereoCoordinates

/-- The required literal forward map, without a replacement family. -/
def forward (v : E → E) (x : E) : E := x + v x

/-- The inverse equation is x = y - v x; its right-hand side is contracting. -/
theorem inverse_contraction (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (y : E) :
    ContractingWith k (fun x : E => y - v x) := by
  refine ⟨hk, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖y - v x - (y - v z)‖ = ‖-(v x - v z)‖ := by
      congr 1
      abel
    _ = ‖v x - v z‖ := norm_neg _
    _ ≤ (k : ℝ) * ‖x - z‖ := hv.norm_sub_le x z

/-- An actual inverse value, obtained from the complete-space fixed-point theorem. -/
def inverse (v : E → E) {k : ℝ≥0} (hk : k < 1) (hv : LipschitzWith k v)
    (y : E) : E :=
  ContractingWith.fixedPoint (fun x : E => y - v x) (inverse_contraction v hk hv y)

theorem forward_inverse (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (y : E) :
    forward v (inverse v hk hv y) = y := by
  have hfix : y - v (inverse v hk hv y) = inverse v hk hv y :=
    (inverse_contraction v hk hv y).fixedPoint_isFixedPt
  exact (eq_sub_iff_add_eq).mp hfix.symm

/-- The quantitative global injectivity law, independently of smoothness/support. -/
theorem forward_antilipschitz (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) :
    AntilipschitzWith (1 - k)⁻¹ (forward v) := by
  simpa (config := {congrConsts := false}) only [inv_one, id_eq, forward] using
    (AntilipschitzWith.id : AntilipschitzWith 1 (id : E → E)).add_lipschitzWith
      hv (by simpa (config := {congrConsts := false}) only [inv_one] using hk)

theorem inverse_forward (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (x : E) :
    inverse v hk hv (forward v x) = x := by
  apply (forward_antilipschitz v hk hv).injective
  exact forward_inverse v hk hv (forward v x)

/-- The constructed global homeomorphism with forward map exactly id+v. -/
def homeomorph (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) : E ≃ₜ E where
  toEquiv :=
    { toFun := forward v
      invFun := inverse v hk hv
      left_inv := inverse_forward v hk hv
      right_inv := forward_inverse v hk hv }
  continuous_toFun := continuous_id.add hv.continuous
  continuous_invFun :=
    ((forward_antilipschitz v hk hv).to_rightInverse (forward_inverse v hk hv)).continuous

@[simp] theorem homeomorph_apply (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (x : E) :
    homeomorph v hk hv x = x + v x := rfl

@[simp] theorem homeomorph_symm_apply (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (x : E) :
    (homeomorph v hk hv).symm x = inverse v hk hv x := rfl

/-- Primitive support information earns literal identity outside K. -/
theorem off_support (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (K : Set E)
    (hsupport : ∀ x ∉ K, v x = 0) {x : E} (hx : x ∉ K) :
    homeomorph v hk hv x = x := by
  simp (config := {congrConsts := false}) only [homeomorph_apply, hsupport x hx, add_zero]

theorem symm_off_support (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (K : Set E)
    (hsupport : ∀ x ∉ K, v x = 0) {x : E} (hx : x ∉ K) :
    (homeomorph v hk hv).symm x = x := by
  apply (homeomorph v hk hv).injective
  rw [(homeomorph v hk hv).apply_symm_apply, off_support v hk hv K hsupport hx]

/-- Exact preservation of the ACTUAL original UV < 1 domain in both directions.
An image cannot leave the domain: every exterior point is fixed, and injectivity
then forces its preimage to equal that exterior point. No convexity is needed. -/
theorem mem_coordinateDomain_iff (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (K : Set E)
    (hKD : K ⊆ C2GlobalSphere.coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0) (x : E) :
    homeomorph v hk hv x ∈ C2GlobalSphere.coordinateDomain ↔
      x ∈ C2GlobalSphere.coordinateDomain := by
  constructor
  · intro hx
    by_contra hn
    have hxK : x ∉ K := fun hxK => hn (hKD hxK)
    exact hn ((off_support v hk hv K hsupport hxK) ▸ hx)
  · intro hx
    by_contra hn
    have hyK : homeomorph v hk hv x ∉ K := fun hyK => hn (hKD hyK)
    have hfix := off_support v hk hv K hsupport hyK
    have heq : homeomorph v hk hv x = x := (homeomorph v hk hv).injective hfix
    exact hn (heq.symm ▸ hx)

theorem symm_mem_coordinateDomain_iff (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (K : Set E)
    (hKD : K ⊆ C2GlobalSphere.coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0) (x : E) :
    (homeomorph v hk hv).symm x ∈ C2GlobalSphere.coordinateDomain ↔
      x ∈ C2GlobalSphere.coordinateDomain := by
  simpa (config := {congrConsts := false}) only [(homeomorph v hk hv).apply_symm_apply] using
    (mem_coordinateDomain_iff v hk hv K hKD hsupport ((homeomorph v hk hv).symm x)).symm

/-- The actual derivative, not an independent Jacobian input. -/
def derivative (v : E → E) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + fderiv ℝ v x

theorem hasFDerivAt_homeomorph (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (hs : ContDiff ℝ ∞ v) (x : E) :
    HasFDerivAt (homeomorph v hk hv : E → E) (derivative v x) x := by
  exact (hasFDerivAt_id x).add ((hs.differentiable (by simp (config := {congrConsts := false}))) x).hasFDerivAt

theorem fderiv_homeomorph (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (hs : ContDiff ℝ ∞ v) (x : E) :
    fderiv ℝ (homeomorph v hk hv : E → E) x =
      ContinuousLinearMap.id ℝ E + fderiv ℝ v x :=
  (hasFDerivAt_homeomorph v hk hv hs x).fderiv

theorem smooth_homeomorph (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (hs : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (homeomorph v hk hv : E → E) :=
  contDiff_id.add hs

/-- The same Lipschitz margin controls the actual derivative at EVERY point. -/
theorem derivative_injective (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (x : E) : Function.Injective (derivative v x) := by
  have hL : LipschitzWith k (fderiv ℝ v x) :=
    ContinuousLinearMap.lipschitzWith_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hv)
  have hA : AntilipschitzWith (1 - k)⁻¹ (derivative v x) := by
    simpa (config := {congrConsts := false}) only [inv_one, id_eq, derivative, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply] using
      (AntilipschitzWith.id : AntilipschitzWith 1 (id : E → E)).add_lipschitzWith
        hL (by simpa (config := {congrConsts := false}) only [inv_one] using hk)
  exact hA.injective

/-- Nonzero determinant is earned from the derivative bound and native finite dimension. -/
theorem derivative_det_ne_zero (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (x : E) : (derivative v x).det ≠ 0 := by
  intro hzero
  have hker : (derivative v x).toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (derivative_injective v hk hv x)
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero) hker

/-- The equivalence is constructed from the proved nonzero actual determinant. -/
def derivativeEquiv (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (x : E) : E ≃L[ℝ] E :=
  (derivative v x).toContinuousLinearEquivOfDetNeZero (derivative_det_ne_zero v hk hv x)

@[simp] theorem derivativeEquiv_coe (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (x : E) :
    (derivativeEquiv v hk hv x : E →L[ℝ] E) = derivative v x := by
  exact ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

/-- Both directions are smooth: this is an actual smooth diffeomorphism. -/
theorem smooth_homeomorph_symm (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (hs : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ ((homeomorph v hk hv).symm : E → E) := by
  apply (homeomorph v hk hv).contDiff_symm
    (f₀' := derivativeEquiv v hk hv)
  · intro x
    simpa (config := {congrConsts := false}) only [derivativeEquiv_coe] using hasFDerivAt_homeomorph v hk hv hs x
  · exact smooth_homeomorph v hk hv hs

/-- A single native constructor contract retaining compact support, the literal map,
the actual UV-domain equivalence, both smooth directions and the actual determinant.
The compact-support and smallness inputs are primitive applicability hypotheses;
the chi*u parameter family still has to establish them independently. -/
theorem compact_native_constructor (v : E → E) {k : ℝ≥0} (hk : k < 1)
    (hv : LipschitzWith k v) (hs : ContDiff ℝ ∞ v) (K : Set E)
    (hK : IsCompact K) (hKD : K ⊆ C2GlobalSphere.coordinateDomain)
    (hsupport : ∀ x ∉ K, v x = 0) :
    ∃ H : E ≃ₜ E,
      (∀ x, H x = x + v x) ∧
      (∀ x ∉ K, H x = x) ∧
      (∀ x ∉ K, H.symm x = x) ∧
      (∀ x, H x ∈ C2GlobalSphere.coordinateDomain ↔
        x ∈ C2GlobalSphere.coordinateDomain) ∧
      (∀ x, H.symm x ∈ C2GlobalSphere.coordinateDomain ↔
        x ∈ C2GlobalSphere.coordinateDomain) ∧
      ContDiff ℝ ∞ (H : E → E) ∧ ContDiff ℝ ∞ (H.symm : E → E) ∧
      (∀ x, HasFDerivAt (H : E → E)
        (ContinuousLinearMap.id ℝ E + fderiv ℝ v x) x) ∧
      (∀ x, (ContinuousLinearMap.id ℝ E + fderiv ℝ v x).det ≠ 0) ∧
      IsCompact K := by
  refine ⟨homeomorph v hk hv, homeomorph_apply v hk hv, ?_, ?_,
    mem_coordinateDomain_iff v hk hv K hKD hsupport,
    symm_mem_coordinateDomain_iff v hk hv K hKD hsupport,
    smooth_homeomorph v hk hv hs, smooth_homeomorph_symm v hk hv hs,
    hasFDerivAt_homeomorph v hk hv hs, derivative_det_ne_zero v hk hv, hK⟩
  · intro x hx
    exact off_support v hk hv K hsupport hx
  · intro x hx
    exact symm_off_support v hk hv K hsupport hx

end SixBirdsQGGR.Continuum.NativeCoordinatePerturbation
end
