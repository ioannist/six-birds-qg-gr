import Lean.Util.CollectAxioms
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import SixBirdsQGGR.Continuum.ActualFourierEinstein
import Mathlib.Tactic

/-!
P6624 source proposal. ROOT is the sole compiler owner.
All spatial norms and spheres in this file are Euclidean.
There are no measure-preservation/Jacobian hypotheses in the geometric admission.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace SixBirdsQGGR.Continuum.P6624

abbrev Space := EuclideanSpace ℝ (Fin 3)
-- Cache the SAME standard Euclidean group, as in accepted ActualCurvatureVariation.
-- This private reducible data cache supplies no premise and gets no proof credit.
private abbrev spaceNormedGroup : NormedAddCommGroup Space :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)))
attribute [local instance] spaceNormedGroup
abbrev Sphere := Metric.sphere (0 : Space) 1
def angularMeasure : Measure Sphere := (volume : Measure Space).toSphere
private instance finiteAngularMeasure : IsFiniteMeasure angularMeasure := by
  unfold angularMeasure
  infer_instance
def punctured : Set Space := {0}ᶜ
def energy (a z : Space) : ℝ := Real.sqrt (4 * ‖z‖ ^ 2 + ‖a‖ ^ 2)
def coefficient (a z : Space) : ℝ := 1 / (2 * ‖z‖ * (energy a z + 2 * ‖z‖))
def firstMomentum (a z : Space) : Space :=
  (1 / 2 : ℝ) • a + z + (coefficient a z * ⟪a, z⟫_ℝ) • a
def secondMomentum (a z : Space) : Space := a - firstMomentum a z
def firstEnergy (a z : Space) : ℝ := (energy a z + ⟪a, z⟫_ℝ / ‖z‖) / 2
def secondEnergy (a z : Space) : ℝ := (energy a z - ⟪a, z⟫_ℝ / ‖z‖) / 2
def pairDiscriminant (a k : Space) : ℝ := (‖k‖ + ‖a - k‖) ^ 2 - ‖a‖ ^ 2
def fiber (a : Space) : Set Space := {k | 0 < pairDiscriminant a k}
def inverseMomentum (a k : Space) : Space :=
  k - ((‖k‖ + Real.sqrt (pairDiscriminant a k) / 2) /
    (‖k‖ + ‖a - k‖ + Real.sqrt (pairDiscriminant a k))) • a

private theorem radius_pos {z : Space} (hz : z ∈ punctured) : 0 < ‖z‖ := by
  exact norm_pos_iff.mpr (by simpa (config := {congrConsts := false}) [punctured] using hz)

theorem energy_sq (a z : Space) : energy a z ^ 2 = 4 * ‖z‖ ^ 2 + ‖a‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

theorem energy_pos (a : Space) {z : Space} (hz : z ∈ punctured) : 0 < energy a z := by
  unfold energy
  exact Real.sqrt_pos.mpr (by nlinarith [radius_pos hz, sq_nonneg ‖a‖])

theorem energy_gt_norm (a : Space) {z : Space} (hz : z ∈ punctured) : ‖a‖ < energy a z := by
  have hw := energy_pos a hz
  have hr := radius_pos hz
  have hs := energy_sq a z
  nlinarith [norm_nonneg a]

private theorem scalar_coefficients {r w A : ℝ} (hr : 0 < r) (hw : 0 < w)
    (h : w ^ 2 = 4 * r ^ 2 + A) :
    let b := 1 / (2 * r * (w + 2 * r))
    1 + b * A = w / (2 * r) ∧ 2 * b + b ^ 2 * A = 1 / (4 * r ^ 2) := by
  dsimp
  have hr0 : r ≠ 0 := hr.ne'
  have hd : w + 2 * r ≠ 0 := (by positivity : 0 < w + 2 * r).ne'
  have hA : A = w ^ 2 - 4 * r ^ 2 := by linarith
  rw [hA]
  constructor
  · field_simp [hr0, hd]
    ring
  · field_simp [hr0, hd]
    ring

private theorem inner_bounds (a z : Space) :
    -‖a‖ * ‖z‖ ≤ ⟪a, z⟫_ℝ ∧ ⟪a, z⟫_ℝ ≤ ‖a‖ * ‖z‖ := by
  have h := abs_real_inner_le_norm a z
  exact ⟨by simpa (config := {congrConsts := false}) only [neg_mul] using (abs_le.mp h).1, (abs_le.mp h).2⟩

theorem firstEnergy_pos (a : Space) {z : Space} (hz : z ∈ punctured) :
    0 < firstEnergy a z := by
  have hr := radius_pos hz
  have h := (div_le_iff₀ hr).mpr (inner_bounds a z).2
  have h' : -‖a‖ ≤ ⟪a, z⟫_ℝ / ‖z‖ :=
    (le_div_iff₀ hr).mpr (inner_bounds a z).1
  have hw := energy_gt_norm a hz
  unfold firstEnergy
  linarith

theorem secondEnergy_pos (a : Space) {z : Space} (hz : z ∈ punctured) :
    0 < secondEnergy a z := by
  have hr := radius_pos hz
  have h := (div_le_iff₀ hr).mpr (inner_bounds a z).2
  have hw := energy_gt_norm a hz
  unfold secondEnergy
  linarith

private theorem firstMomentum_norm_sq (a : Space) {z : Space} (hz : z ∈ punctured) :
    ‖firstMomentum a z‖ ^ 2 = firstEnergy a z ^ 2 := by
  have hr := radius_pos hz
  have hw := energy_pos a hz
  obtain ⟨h₁, h₂⟩ := scalar_coefficients hr hw (energy_sq a z)
  change 1 + coefficient a z * ‖a‖ ^ 2 = energy a z / (2 * ‖z‖) at h₁
  change 2 * coefficient a z + coefficient a z ^ 2 * ‖a‖ ^ 2 =
    1 / (4 * ‖z‖ ^ 2) at h₂
  have hs := energy_sq a z
  have he : ‖firstMomentum a z‖ ^ 2 =
      ‖a‖ ^ 2 / 4 + ‖z‖ ^ 2 +
      (1 + coefficient a z * ‖a‖ ^ 2) * ⟪a, z⟫_ℝ +
      (2 * coefficient a z + coefficient a z ^ 2 * ‖a‖ ^ 2) * ⟪a, z⟫_ℝ ^ 2 := by
    simp (config := {congrConsts := false}) only [firstMomentum, norm_add_sq_real, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm z a, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [he, h₁, h₂]
  rw [show ‖a‖ ^ 2 = energy a z ^ 2 - 4 * ‖z‖ ^ 2 by nlinarith [hs]]
  unfold firstEnergy
  field_simp [hr.ne']
  ring

theorem firstMomentum_norm (a : Space) {z : Space} (hz : z ∈ punctured) :
    ‖firstMomentum a z‖ = firstEnergy a z := by
  exact (sq_eq_sq₀ (norm_nonneg _) (firstEnergy_pos a hz).le).mp
    (firstMomentum_norm_sq a hz)

theorem firstMomentum_neg (a z : Space) :
    firstMomentum a (-z) = secondMomentum a z := by
  ext j
  simp (config := {congrConsts := false}) [firstMomentum, secondMomentum, coefficient, energy, inner_neg_right]
  ring

theorem secondMomentum_norm (a : Space) {z : Space} (hz : z ∈ punctured) :
    ‖secondMomentum a z‖ = secondEnergy a z := by
  have hn : -z ∈ punctured := by simpa (config := {congrConsts := false}) [punctured] using hz
  rw [← firstMomentum_neg, firstMomentum_norm a hn]
  simp (config := {congrConsts := false}) [firstEnergy, secondEnergy, energy, inner_neg_right, sub_eq_add_neg, neg_div]

theorem momentum_sum (a z : Space) : firstMomentum a z + secondMomentum a z = a := by
  simp (config := {congrConsts := false}) [secondMomentum]

theorem energy_sum (a z : Space) : firstEnergy a z + secondEnergy a z = energy a z := by
  unfold firstEnergy secondEnergy
  ring

theorem pairDiscriminant_forward (a : Space) {z : Space} (hz : z ∈ punctured) :
    pairDiscriminant a (firstMomentum a z) = 4 * ‖z‖ ^ 2 := by
  unfold pairDiscriminant
  change (‖firstMomentum a z‖ + ‖secondMomentum a z‖) ^ 2 - ‖a‖ ^ 2 = _
  rw [firstMomentum_norm a hz, secondMomentum_norm a hz, energy_sum, energy_sq]
  ring

theorem firstMomentum_mem_fiber (a : Space) {z : Space} (hz : z ∈ punctured) :
    firstMomentum a z ∈ fiber a := by
  change 0 < pairDiscriminant a (firstMomentum a z)
  rw [pairDiscriminant_forward a hz]
  have := radius_pos hz
  positivity

theorem inverse_left (a : Space) {z : Space} (hz : z ∈ punctured) :
    inverseMomentum a (firstMomentum a z) = z := by
  have hr := radius_pos hz
  have hw := energy_pos a hz
  have hd : energy a z + 2 * ‖z‖ ≠ 0 :=
    (add_pos hw (mul_pos (by norm_num) hr)).ne'
  have hm : Real.sqrt (pairDiscriminant a (firstMomentum a z)) = 2 * ‖z‖ := by
    rw [pairDiscriminant_forward a hz]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    ring
  unfold inverseMomentum
  rw [firstMomentum_norm a hz]
  change firstMomentum a z -
    ((firstEnergy a z + Real.sqrt (pairDiscriminant a (firstMomentum a z)) / 2) /
      (firstEnergy a z + ‖secondMomentum a z‖ +
        Real.sqrt (pairDiscriminant a (firstMomentum a z)))) • a = z
  rw [secondMomentum_norm a hz, energy_sum, hm]
  ext j
  simp (config := {congrConsts := false}) only [firstMomentum, firstEnergy, coefficient, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hr.ne', hd]
  ring

private theorem inverse_scalars (a k : Space) (hk : k ∈ fiber a) :
    let s := ‖k‖ + ‖a - k‖
    let m := Real.sqrt (pairDiscriminant a k)
    let c := (‖k‖ + m / 2) / (s + m)
    ‖inverseMomentum a k‖ = m / 2 ∧
      ⟪a, inverseMomentum a k⟫_ℝ = m * (‖k‖ - s / 2) := by
  dsimp only
  let s := ‖k‖ + ‖a - k‖
  let m := Real.sqrt (pairDiscriminant a k)
  have hD : 0 < pairDiscriminant a k := hk
  have hm : 0 < m := Real.sqrt_pos.mpr hD
  have hm2 : m ^ 2 = s ^ 2 - ‖a‖ ^ 2 := Real.sq_sqrt hD.le
  have hs : 0 ≤ s := add_nonneg (norm_nonneg k) (norm_nonneg (a-k))
  have hd : s + m ≠ 0 := (add_pos_of_nonneg_of_pos hs hm).ne'
  have hA : ‖a‖ ^ 2 = s ^ 2 - m ^ 2 := by linarith
  have hak : ⟪a, k⟫_ℝ = s * ‖k‖ - m ^ 2 / 2 := by
    have hh := norm_sub_sq_real a k
    dsimp [s] at hm2 ⊢
    nlinarith
  have hdot : ⟪a, inverseMomentum a k⟫_ℝ = m * (‖k‖ - s / 2) := by
    simp (config := {congrConsts := false}) only [inverseMomentum, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    change ⟪a, k⟫_ℝ - (‖k‖ + m / 2) / (s + m) * ‖a‖ ^ 2 = _
    rw [hak, hA]
    field_simp [hd]
    ring
  have hnorm2 : ‖inverseMomentum a k‖ ^ 2 = (m / 2) ^ 2 := by
    simp (config := {congrConsts := false}) only [inverseMomentum, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_comm a k, hak]
    change ‖k‖ ^ 2 - 2 * ((‖k‖ + m / 2) / (s + m) *
      (s * ‖k‖ - m ^ 2 / 2)) + ((‖k‖ + m / 2) / (s + m)) ^ 2 * ‖a‖ ^ 2 = _
    rw [hA]
    field_simp [hd]
    ring
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm2, hdot⟩

theorem inverse_mem_punctured (a k : Space) (hk : k ∈ fiber a) :
    inverseMomentum a k ∈ punctured := by
  obtain ⟨hr, _⟩ := inverse_scalars a k hk
  have hm := Real.sqrt_pos.mpr (show 0 < pairDiscriminant a k from hk)
  have hp : 0 < ‖inverseMomentum a k‖ := by rw [hr]; positivity
  simpa (config := {congrConsts := false}) [punctured] using norm_pos_iff.mp hp

theorem inverse_energy (a k : Space) (hk : k ∈ fiber a) :
    energy a (inverseMomentum a k) = ‖k‖ + ‖a - k‖ := by
  obtain ⟨hr, _⟩ := inverse_scalars a k hk
  have hD : 0 < pairDiscriminant a k := hk
  have h : Real.sqrt (pairDiscriminant a k) ^ 2 =
      (‖k‖ + ‖a-k‖)^2 - ‖a‖^2 := Real.sq_sqrt hD.le
  unfold energy
  rw [hr]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  nlinarith

theorem inverse_right (a k : Space) (hk : k ∈ fiber a) :
    firstMomentum a (inverseMomentum a k) = k := by
  obtain ⟨hr, hdot⟩ := inverse_scalars a k hk
  have hD : 0 < pairDiscriminant a k := hk
  have hm := Real.sqrt_pos.mpr hD
  have hs := add_nonneg (norm_nonneg k) (norm_nonneg (a-k))
  have hd : ‖k‖ + ‖a-k‖ + Real.sqrt (pairDiscriminant a k) ≠ 0 :=
    (add_pos_of_nonneg_of_pos hs hm).ne'
  unfold firstMomentum coefficient
  rw [hr, hdot, inverse_energy a k hk]
  ext j
  simp (config := {congrConsts := false}) only [inverseMomentum, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [hm.ne', hd]
  ring

theorem firstMomentum_injOn (a : Space) : InjOn (firstMomentum a) punctured := by
  intro z hz z' hz' h
  simpa (config := {congrConsts := false}) [inverse_left a hz, inverse_left a hz'] using congrArg (inverseMomentum a) h

theorem firstMomentum_image (a : Space) : firstMomentum a '' punctured = fiber a := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact firstMomentum_mem_fiber a hz
  · intro k hk
    exact ⟨inverseMomentum a k, inverse_mem_punctured a k hk, inverse_right a k hk⟩

theorem fiber_nonzero_left (a k : Space) (hk : k ∈ fiber a) : k ≠ 0 := by
  intro h
  subst k
  simpa (config := {congrConsts := false}) [fiber, pairDiscriminant] using hk

theorem fiber_nonzero_right (a k : Space) (hk : k ∈ fiber a) : a - k ≠ 0 := by
  intro h
  have hak : a = k := sub_eq_zero.mp h
  subst a
  simpa (config := {congrConsts := false}) [fiber, pairDiscriminant] using hk

theorem isOpen_fiber (a : Space) : IsOpen (fiber a) := by
  apply isOpen_lt continuous_const
  unfold pairDiscriminant
  fun_prop

theorem angularMeasure_univ : angularMeasure univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [angularMeasure, Measure.toSphere_apply_univ]
  simp (config := {congrConsts := false}) only [Space, finrank_euclideanSpace, Fintype.card_fin]
  rw [EuclideanSpace.volume_ball_fin_three]
  simp (config := {congrConsts := false}) only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast 3,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((3 : ℕ) : ℝ))]
  congr 1
  norm_num <;> ring

/-- The independent rank-one formula needed by the physical Jacobian. -/
theorem det_identity_add_rankOne (a q : Space) :
    (ContinuousLinearMap.id ℝ Space + InnerProductSpace.rankOne ℝ a q).det =
      1 + ⟪q, a⟫_ℝ := by
  classical
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det
    (ContinuousLinearMap.id ℝ Space + InnerProductSpace.rankOne ℝ a q).toLinearMap =
      1 + ⟪q, a⟫_ℝ
  rw [← LinearMap.det_toMatrix e]
  have hm : LinearMap.toMatrix e e
      (ContinuousLinearMap.id ℝ Space + InnerProductSpace.rankOne ℝ a q).toLinearMap =
      1 + Matrix.replicateCol Unit (fun j => a j) *
        Matrix.replicateRow Unit (fun j => q j) := by
    ext i j
    simp (config := {congrConsts := false}) [LinearMap.toMatrix_apply, e, InnerProductSpace.rankOne_apply,
      EuclideanSpace.basisFun_apply, Matrix.mul_apply,
      EuclideanSpace.inner_single_right, EuclideanSpace.single_apply,
      Matrix.one_apply, mul_comm, eq_comm]
  rw [hm, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp (config := {congrConsts := false}) [PiLp.inner_apply, dotProduct, mul_comm]

def jacobianVector (a z : Space) : Space :=
  coefficient a z • a - (⟪a, z⟫_ℝ / (2 * energy a z * ‖z‖ ^ 3)) • z
def momentumDerivative (a z : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space + InnerProductSpace.rankOne ℝ a (jacobianVector a z)

private theorem norm_hasFDerivAt {z : Space} (hz : z ∈ punctured) :
    HasFDerivAt (fun u : Space => ‖u‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hr := radius_pos hz
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hr.ne')
  have he : (fun u : Space => Real.sqrt (‖u‖ ^ 2)) = fun u => ‖u‖ := by
    funext u
    exact Real.sqrt_sq (norm_nonneg u)
  rw [he, Real.sqrt_sq (norm_nonneg z)] at h
  convert h using 1
  ext v
  simp (config := {congrConsts := false}) [smul_smul]
  field_simp

def radialEnergy (a : Space) (r : ℝ) : ℝ := Real.sqrt (4 * r ^ 2 + ‖a‖ ^ 2)
def radialCoefficient (a : Space) (r : ℝ) : ℝ := 1 / (2 * r * (radialEnergy a r + 2 * r))

theorem radialEnergy_deriv (a : Space) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialEnergy a) (4 * r / radialEnergy a r) r := by
  have hpos : 0 < 4 * r ^ 2 + ‖a‖ ^ 2 :=
    add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hr)) (sq_nonneg ‖a‖)
  convert ((((hasDerivAt_id r).pow 2).const_mul 4).add_const (‖a‖ ^ 2)).sqrt
    hpos.ne' using 1 <;>
      simp (config := {congrConsts := false}) [radialEnergy, id_eq, Pi.pow_apply, add_comm, mul_comm] <;> ring

theorem radialCoefficient_deriv (a : Space) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialCoefficient a) (-1 / (2 * radialEnergy a r * r ^ 2)) r := by
  have hpos : 0 < 4 * r ^ 2 + ‖a‖ ^ 2 :=
    add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hr)) (sq_nonneg ‖a‖)
  have hw : 0 < radialEnergy a r := Real.sqrt_pos.mpr hpos
  have hw2 : radialEnergy a r ^ 2 = 4 * r ^ 2 + ‖a‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd : 2 * r * (radialEnergy a r + 2 * r) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hr)
      (add_pos hw (mul_pos (by norm_num : (0 : ℝ) < 2) hr))).ne'
  have h := (((hasDerivAt_id r).const_mul 2).mul
    ((radialEnergy_deriv a hr).add ((hasDerivAt_id r).const_mul 2))).inv hd
  convert h using 1
  · funext u
    simp (config := {congrConsts := false}) [radialCoefficient, one_div]
  · simp (config := {congrConsts := false}) only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, id_eq, mul_one]
    field_simp [hr.ne', hw.ne', (by positivity : 0 < radialEnergy a r + 2*r).ne']
    ring

theorem firstMomentum_hasFDerivAt (a : Space) {z : Space} (hz : z ∈ punctured) :
    HasFDerivAt (firstMomentum a) (momentumDerivative a z) z := by
  have hr := radius_pos hz
  have hb := (radialCoefficient_deriv a hr).comp_hasFDerivAt z (norm_hasFDerivAt hz)
  have ht := (innerSL ℝ a).hasFDerivAt (x := z)
  have h := ((hasFDerivAt_const ((1/2 : ℝ) • a) z).add
    (hasFDerivAt_id z)).add ((hb.mul ht).smul_const a)
  convert h using 1
  ext v j
  simp (config := {congrConsts := false}) only [momentumDerivative, jacobianVector, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
    innerSL_apply_apply, inner_sub_left, real_inner_smul_left, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, zero_add, radialEnergy, radialCoefficient,
    energy, coefficient, Function.comp_apply, div_eq_mul_inv, mul_inv_rev,
    ← inv_pow] <;> ring

theorem momentumDerivative_det (a : Space) {z : Space} (hz : z ∈ punctured) :
    (momentumDerivative a z).det =
      2 * firstEnergy a z * secondEnergy a z / (energy a z * ‖z‖) := by
  have hr := radius_pos hz
  have hw := energy_pos a hz
  have hd : energy a z + 2 * ‖z‖ ≠ 0 :=
    (add_pos hw (mul_pos (by norm_num : (0 : ℝ) < 2) hr)).ne'
  rw [momentumDerivative, det_identity_add_rankOne]
  simp (config := {congrConsts := false}) only [jacobianVector, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm a z]
  unfold firstEnergy secondEnergy coefficient
  have hw2 := energy_sq a z
  rw [show ‖a‖ ^ 2 = energy a z ^ 2 - 4 * ‖z‖ ^ 2 by nlinarith [hw2]]
  field_simp [hr.ne', hw.ne', hd]
  ring

theorem momentumDerivative_det_pos (a : Space) {z : Space} (hz : z ∈ punctured) :
    0 < (momentumDerivative a z).det := by
  rw [momentumDerivative_det a hz]
  exact div_pos (mul_pos (mul_pos (by norm_num) (firstEnergy_pos a hz))
    (secondEnergy_pos a hz)) (mul_pos (energy_pos a hz) (radius_pos hz))

def pairDensity (k p : Space) : ℝ :=
  1 / (4 * (2 * Real.pi) ^ 6 * ‖k‖ * ‖p‖)
def relativeDensity (a z : Space) : ℝ :=
  1 / (2 * (2 * Real.pi) ^ 6 * energy a z * ‖z‖)
def cPhi : ℝ := 1 / (8 * (2 * Real.pi) ^ 6)

theorem jacobian_density_cancel (a : Space) {z : Space} (hz : z ∈ punctured) :
    |(momentumDerivative a z).det| *
      pairDensity (firstMomentum a z) (secondMomentum a z) = relativeDensity a z := by
  rw [abs_of_pos (momentumDerivative_det_pos a hz), momentumDerivative_det a hz]
  unfold pairDensity relativeDensity
  rw [firstMomentum_norm a hz, secondMomentum_norm a hz]
  field_simp [(firstEnergy_pos a hz).ne', (secondEnergy_pos a hz).ne',
    (energy_pos a hz).ne', (radius_pos hz).ne', Real.pi_ne_zero]
  ring

/-- This is the actual (unweighted) Jacobian theorem, instantiated on the actual map.
No equation in its hypotheses is a change-of-variables conclusion. -/
theorem fiber_change_of_variables (a : Space) (g : Space → ℝ≥0∞) :
    ∫⁻ k in fiber a, g k = ∫⁻ z in punctured,
      ENNReal.ofReal |(momentumDerivative a z).det| * g (firstMomentum a z) := by
  rw [← firstMomentum_image a]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_compl_singleton.measurableSet) (fun z hz =>
      (firstMomentum_hasFDerivAt a hz).hasFDerivWithinAt)
    (firstMomentum_injOn a) g

/-- The physical mass-shell density cancels the derived absolute Jacobian. -/
theorem weighted_fiber_change_of_variables (a : Space) (g : Space → ℝ≥0∞) :
    ∫⁻ k in fiber a, ENNReal.ofReal (pairDensity k (a-k)) * g k =
      ∫⁻ z in punctured, ENNReal.ofReal (relativeDensity a z) *
        g (firstMomentum a z) := by
  rw [fiber_change_of_variables]
  apply setLIntegral_congr_fun (isOpen_compl_singleton.measurableSet)
  intro z hz
  change ENNReal.ofReal |(momentumDerivative a z).det| *
      (ENNReal.ofReal (pairDensity (firstMomentum a z) (secondMomentum a z)) *
        g (firstMomentum a z)) =
    ENNReal.ofReal (relativeDensity a z) * g (firstMomentum a z)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), jacobian_density_cancel a hz]

def inverseRadius (a : Space) (s : ℝ) : ℝ := Real.sqrt (s ^ 2 - ‖a‖ ^ 2) / 2
def boostedMomentum (a : Space) (s : ℝ) (n : Sphere) : Space :=
  firstMomentum a (inverseRadius a s • (n : Space))

private theorem norm_sphere (n : Sphere) : ‖(n : Space)‖ = 1 := by
  simpa (config := {congrConsts := false}) only [Metric.mem_sphere, dist_zero_right] using n.property

theorem inverseRadius_pos (a : Space) {s : ℝ} (hs : ‖a‖ < s) :
    0 < inverseRadius a s := by
  unfold inverseRadius
  apply div_pos (Real.sqrt_pos.mpr _) (by norm_num)
  nlinarith [norm_nonneg a]

theorem radialEnergy_inverse (a : Space) {s : ℝ} (hs : ‖a‖ < s) :
    radialEnergy a (inverseRadius a s) = s := by
  have hD : 0 ≤ s ^ 2 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  unfold radialEnergy inverseRadius
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (le_trans (norm_nonneg a) hs.le)).mpr
  nlinarith [Real.sq_sqrt hD]

theorem inverseRadius_energy (a : Space) {r : ℝ} (hr : 0 < r) :
    inverseRadius a (radialEnergy a r) = r := by
  have hw2 : radialEnergy a r ^ 2 = 4 * r ^ 2 + ‖a‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  unfold inverseRadius
  have h : Real.sqrt (radialEnergy a r ^ 2 - ‖a‖ ^ 2) = 2 * r := by
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).mpr
    nlinarith
  rw [h]
  ring

theorem radialEnergy_injOn (a : Space) : InjOn (radialEnergy a) (Ioi 0) := by
  intro r hr r' hr' h
  have hi := congrArg (inverseRadius a) h
  simpa (config := {congrConsts := false}) [inverseRadius_energy a hr, inverseRadius_energy a hr'] using hi

theorem radialEnergy_image (a : Space) : radialEnergy a '' Ioi 0 = Ioi ‖a‖ := by
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hw2 : radialEnergy a r ^ 2 = 4 * r ^ 2 + ‖a‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hw : 0 ≤ radialEnergy a r := Real.sqrt_nonneg _
    change ‖a‖ < radialEnergy a r
    have hr' : 0 < r := hr
    nlinarith [norm_nonneg a]
  · intro hs
    exact ⟨inverseRadius a s, inverseRadius_pos a hs, radialEnergy_inverse a hs⟩

theorem radial_density_cancel (a : Space) {r : ℝ} (hr : 0 < r) :
    cPhi * (4 * r / radialEnergy a r) =
      r / (2 * (2 * Real.pi) ^ 6 * radialEnergy a r) := by
  unfold cPhi
  field_simp
  ring

/-- Actual one-dimensional Jacobian substitution, retaining the factor 1/8. -/
theorem radial_change_of_variables (a : Space) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r / (2 * (2 * Real.pi) ^ 6 * radialEnergy a r)) *
        g (radialEnergy a r) =
      ENNReal.ofReal cPhi * ∫⁻ s in Ioi ‖a‖, g s := by
  have hc : 0 ≤ cPhi := by unfold cPhi; positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← radialEnergy_image a]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r hr => (radialEnergy_deriv a hr).hasDerivWithinAt)
    (radialEnergy_injOn a)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0 : 0 < r := hr
  have hpos : 0 < 4 * r ^ 2 + ‖a‖ ^ 2 :=
    add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hr0)) (sq_nonneg ‖a‖)
  have hw : 0 < radialEnergy a r := Real.sqrt_pos.mpr hpos
  have hd : 0 < 4 * r / radialEnergy a r :=
    div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hr0) hw
  change ENNReal.ofReal (r / (2 * (2 * Real.pi) ^ 6 * radialEnergy a r)) *
      g (radialEnergy a r) =
    ENNReal.ofReal |4 * r / radialEnergy a r| *
      (ENNReal.ofReal cPhi * g (radialEnergy a r))
  have he : ENNReal.ofReal (r / (2 * (2 * Real.pi) ^ 6 * radialEnergy a r)) =
      ENNReal.ofReal |4 * r / radialEnergy a r| * ENNReal.ofReal cPhi := by
    calc
      _ = ENNReal.ofReal (cPhi * (4 * r / radialEnergy a r)) :=
        congrArg ENNReal.ofReal (radial_density_cancel a hr0).symm
      _ = ENNReal.ofReal cPhi * ENNReal.ofReal (4 * r / radialEnergy a r) :=
        ENNReal.ofReal_mul hc
      _ = ENNReal.ofReal |4 * r / radialEnergy a r| * ENNReal.ofReal cPhi := by
        rw [abs_of_pos hd, mul_comm]
  rw [he, mul_assoc]

/-- Haar polar decomposition on the genuine Euclidean sphere. -/
theorem polar_lintegral (f : Space → ℝ≥0∞) :
    ∫⁻ z in punctured, f z =
      ∫⁻ u : Sphere × Ioi (0 : ℝ), f (u.2.1 • (u.1 : Space))
        ∂(angularMeasure.prod (Measure.volumeIoiPow 2)) := by
  let e := homeomorphUnitSphereProd Space
  have hdim : Module.finrank ℝ Space - 1 = 2 := by simp (config := {congrConsts := false}) [Space]
  have hp : MeasurePreserving e
      (Measure.comap (fun z : punctured => (z : Space)) (volume : Measure Space))
      (angularMeasure.prod (Measure.volumeIoiPow 2)) := by
    simpa (config := {congrConsts := false}) only [hdim, angularMeasure] using
      (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have h := hp.lintegral_comp_emb e.measurableEmbedding
    (fun u => f ((e.symm u : punctured) : Space))
  calc
    (∫⁻ z in punctured, f z) =
        ∫⁻ z : punctured, f (z : Space)
          ∂Measure.comap (fun z : punctured => (z : Space)) (volume : Measure Space) :=
      (lintegral_subtype_comap (isOpen_compl_singleton.measurableSet) f).symm
    _ = ∫⁻ u : Sphere × Ioi (0 : ℝ), f ((e.symm u : punctured) : Space)
          ∂(angularMeasure.prod (Measure.volumeIoiPow 2)) := by
      simpa (config := {congrConsts := false}) only [Homeomorph.symm_apply_apply] using h
    _ = ∫⁻ u : Sphere × Ioi (0 : ℝ), f (u.2.1 • (u.1 : Space))
          ∂(angularMeasure.prod (Measure.volumeIoiPow 2)) := by
      apply lintegral_congr
      intro u
      rfl

private theorem radial_relative_density (a : Space) (n : Sphere) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * relativeDensity a (r • (n : Space)) =
      r / (2 * (2 * Real.pi) ^ 6 * radialEnergy a r) := by
  have hn := norm_sphere n
  have hw : 0 < radialEnergy a r := Real.sqrt_pos.mpr (by positivity)
  simp (config := {congrConsts := false}) only [relativeDensity, energy, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
  change r ^ 2 * (1 / (2 * (2 * Real.pi) ^ 6 * radialEnergy a r * r)) = _
  field_simp [hr.ne', hw.ne', Real.pi_ne_zero]

private theorem measurable_firstMomentum (a : Space) : Measurable (firstMomentum a) := by
  unfold firstMomentum coefficient energy
  fun_prop

/-- This complete three-dimensional physical fiber law is uniform in a and in the test.
The sphere is the physical Euclidean S², and s is ordinary total energy. -/
theorem physical_fiber_lintegral (a : Space) (g : Space → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ k in fiber a, ENNReal.ofReal (pairDensity k (a-k)) * g k =
      ENNReal.ofReal cPhi * ∫⁻ n : Sphere, (∫⁻ s in Ioi ‖a‖,
        g (boostedMomentum a s n)) ∂angularMeasure := by
  rw [weighted_fiber_change_of_variables, polar_lintegral]
  have hf : Measurable (fun u : Sphere × Ioi (0 : ℝ) =>
      ENNReal.ofReal (relativeDensity a (u.2.1 • (u.1 : Space))) *
        g (firstMomentum a (u.2.1 • (u.1 : Space)))) := by
    apply Measurable.mul
    · unfold relativeDensity energy
      fun_prop
    · exact hg.comp ((measurable_firstMomentum a).comp (by fun_prop))
  rw [lintegral_prod _ hf.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro n
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  change (∫⁻ r : Ioi (0 : ℝ),
      ENNReal.ofReal (r.1 ^ 2) *
        (ENNReal.ofReal (relativeDensity a (r.1 • (n : Space))) *
          g (firstMomentum a (r.1 • (n : Space))))
      ∂Measure.comap (fun r : Ioi (0 : ℝ) => (r : ℝ)) (volume : Measure ℝ)) =
    ENNReal.ofReal cPhi * ∫⁻ s in Ioi ‖a‖, g (boostedMomentum a s n)
  rw [lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      (ENNReal.ofReal (relativeDensity a (r • (n : Space))) *
        g (firstMomentum a (r • (n : Space)))))]
  have he : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) *
          (ENNReal.ofReal (relativeDensity a (r • (n : Space))) *
            g (firstMomentum a (r • (n : Space)))) =
        ENNReal.ofReal (r / (2 * (2 * Real.pi) ^ 6 * radialEnergy a r)) *
          g (boostedMomentum a (radialEnergy a r) n) := by
      intro r hr
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r),
        radial_relative_density a n hr]
      simp (config := {congrConsts := false}) only [boostedMomentum, inverseRadius_energy a hr]
  rw [setLIntegral_congr_fun measurableSet_Ioi he]
  exact radial_change_of_variables a (fun s => g (boostedMomentum a s n))

/-- Explicit formula of the SAME rotation-free boost; it is not an alternative
source-dependent chart or a definition of the physical measure. -/
theorem boostedMomentum_formula (a : Space) {s : ℝ} (hs : ‖a‖ < s) (n : Sphere) :
    boostedMomentum a s n = (1/2 : ℝ) • a +
      (Real.sqrt (s ^ 2 - ‖a‖ ^ 2) / 2) • (n : Space) +
      (⟪a, (n : Space)⟫_ℝ / (2 * (s + Real.sqrt (s ^ 2 - ‖a‖ ^ 2)))) • a := by
  have hr := inverseRadius_pos a hs
  have hn := norm_sphere n
  have henergy : energy a (inverseRadius a s • (n : Space)) = s := by
    simpa (config := {congrConsts := false}) [energy, radialEnergy, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn]
      using radialEnergy_inverse a hs
  have hm : 0 < Real.sqrt (s ^ 2 - ‖a‖ ^ 2) := by
    have := inverseRadius_pos a hs
    unfold inverseRadius at this
    linarith
  have hd : s + Real.sqrt (s ^ 2 - ‖a‖ ^ 2) ≠ 0 :=
    (add_pos (lt_of_le_of_lt (norm_nonneg a) hs) hm).ne'
  unfold boostedMomentum firstMomentum coefficient
  rw [henergy]
  simp (config := {congrConsts := false}) only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one,
    real_inner_smul_right]
  unfold inverseRadius
  congr 1
  congr 1
  field_simp [hm.ne', hd] <;> ring

theorem boostedMomentum_totalEnergy (a : Space) {s : ℝ} (hs : ‖a‖ < s) (n : Sphere) :
    ‖boostedMomentum a s n‖ + ‖a - boostedMomentum a s n‖ = s := by
  have hr := inverseRadius_pos a hs
  have hn := norm_sphere n
  have hz : inverseRadius a s • (n : Space) ∈ punctured := by
    change inverseRadius a s • (n : Space) ≠ 0
    apply norm_pos_iff.mp
    simpa (config := {congrConsts := false}) [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn] using hr
  unfold boostedMomentum
  rw [firstMomentum_norm a hz]
  change firstEnergy a _ + ‖secondMomentum a _‖ = s
  rw [secondMomentum_norm a hz, energy_sum]
  simpa (config := {congrConsts := false}) [energy, radialEnergy, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn]
    using radialEnergy_inverse a hs

abbrev Coord := P6614.Coord
def spatial (P : Coord) : Space := WithLp.toLp 2 (fun j => P (some j))
def future : Set Coord := {P | ‖spatial P‖ < P none}
def timelikePairs : Set (Space × Space) :=
  {u | 0 < (‖u.1‖ + ‖u.2‖) ^ 2 - ‖u.1 + u.2‖ ^ 2}
def totalMomentum (u : Space × Space) : Coord
  | none => ‖u.1‖ + ‖u.2‖
  | some j => (u.1 + u.2) j
def boostedPair (u : Coord × Sphere) : Space × Space :=
  (boostedMomentum (spatial u.1) (u.1 none) u.2,
    spatial u.1 - boostedMomentum (spatial u.1) (u.1 none) u.2)

private theorem measurable_totalMomentum : Measurable totalMomentum := by
  apply measurable_pi_lambda
  intro i
  cases i <;> simp (config := {congrConsts := false}) only [totalMomentum] <;> fun_prop

def oneParticleDensity (k : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / ((2 * Real.pi) ^ 3 * 2 * ‖k‖))
/-- The physical measure is defined on the punctured positive mass shell by its
ordinary d³k density. The density is set to zero at k=0 by real division. -/
def massShellMeasure : Measure Space := volume.withDensity oneParticleDensity
def physicalPairMeasure : Measure (Space × Space) :=
  (massShellMeasure.prod massShellMeasure).restrict timelikePairs
def momentumAngularMeasure : Measure (Coord × Sphere) :=
  ((volume : Measure Coord).restrict future).prod angularMeasure

private theorem measurable_boostedPair : Measurable boostedPair := by
  unfold boostedPair boostedMomentum firstMomentum coefficient energy inverseRadius spatial
  fun_prop

private theorem measurableSet_timelikePairs : MeasurableSet timelikePairs := by
  apply IsOpen.measurableSet
  apply isOpen_lt continuous_const
  fun_prop

private theorem measurableSet_future : MeasurableSet future := by
  apply IsOpen.measurableSet
  apply isOpen_lt _ (continuous_apply none)
  unfold spatial
  fun_prop

private theorem product_density : massShellMeasure.prod massShellMeasure =
    (volume.prod volume : Measure (Space × Space)).withDensity
      (fun u => ENNReal.ofReal (pairDensity u.1 u.2)) := by
  unfold massShellMeasure
  rw [prod_withDensity (by unfold oneParticleDensity; fun_prop)
    (by unfold oneParticleDensity; fun_prop)]
  congr 1
  funext u
  rw [oneParticleDensity, oneParticleDensity, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold pairDensity
  simp (config := {congrConsts := false}) only [one_div, mul_inv_rev, ← inv_pow]
  ring

/-- An actual Haar shear supplies the first coordinate change, including its
normalization, without a six-dimensional block determinant obligation. -/
def pairShear : Space × Space ≃ᵐ Space × Space where
  toFun u := (u.2, u.1-u.2)
  invFun u := (u.1+u.2, u.1)
  left_inv u := by ext <;> simp (config := {congrConsts := false})
  right_inv u := by ext <;> simp (config := {congrConsts := false})
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

theorem pairShear_measurePreserving :
    MeasurePreserving pairShear (volume.prod volume) (volume.prod volume) :=
  measurePreserving_prod_sub_swap volume volume

private theorem shear_indicator (g : Space × Space → ℝ≥0∞) (a k : Space) :
    timelikePairs.indicator (fun u => ENNReal.ofReal (pairDensity u.1 u.2) * g u)
        (pairShear (a,k)) =
      (fiber a).indicator (fun k => ENNReal.ofReal (pairDensity k (a-k)) * g (k,a-k)) k := by
  have h : pairShear (a,k) ∈ timelikePairs ↔ k ∈ fiber a := by
    simp (config := {congrConsts := false}) [pairShear, timelikePairs, fiber, pairDiscriminant]
  by_cases hk : k ∈ fiber a
  · rw [Set.indicator_of_mem (h.mpr hk), Set.indicator_of_mem hk]
    rfl
  · rw [Set.indicator_of_notMem ((not_congr h).mpr hk), Set.indicator_of_notMem hk]

theorem physicalPair_lintegral_fibers (g : Space × Space → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u, g u ∂physicalPairMeasure =
      ∫⁻ a : Space, ∫⁻ k in fiber a,
        ENNReal.ofReal (pairDensity k (a-k)) * g (k,a-k) := by
  rw [physicalPairMeasure, product_density,
    setLIntegral_withDensity_eq_setLIntegral_mul (volume.prod volume)
      (by unfold pairDensity; fun_prop) hg measurableSet_timelikePairs]
  rw [← lintegral_indicator measurableSet_timelikePairs]
  rw [← pairShear_measurePreserving.lintegral_comp_emb pairShear.measurableEmbedding]
  have hm : Measurable (fun u : Space × Space =>
      timelikePairs.indicator (fun u => ENNReal.ofReal (pairDensity u.1 u.2) * g u)
        (pairShear u)) := by
    exact (((by unfold pairDensity; fun_prop : Measurable
      (fun u : Space × Space => ENNReal.ofReal (pairDensity u.1 u.2))).mul hg).indicator
        measurableSet_timelikePairs).comp pairShear.measurable
  change (∫⁻ u : Space × Space,
    timelikePairs.indicator (fun v => ENNReal.ofReal (pairDensity v.1 v.2) * g v)
      (pairShear u) ∂volume.prod volume) = _
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro a
  simp_rw [shear_indicator]
  rw [lintegral_indicator (isOpen_fiber a).measurableSet]

/-- Fixed ordinary coordinates; the time coordinate is `none`, as in P6614. -/
def momentumCoordinates : Space × ℝ ≃ᵐ Coord where
  toFun u i := match i with | none => u.2 | some j => u.1 j
  invFun P := (spatial P, P none)
  left_inv u := by ext j <;> rfl
  right_inv P := by ext i; cases i <;> rfl
  measurable_toFun := by
    change Measurable (fun u : Space × ℝ => fun i : Option (Fin 3) =>
      match i with | none => u.2 | some j => u.1 j)
    apply measurable_pi_lambda
    intro i
    cases i <;> fun_prop
  measurable_invFun := by unfold spatial; fun_prop

theorem momentumCoordinates_measurePreserving :
    MeasurePreserving momentumCoordinates (volume.prod volume) volume := by
  have hp : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin 3) => ℝ)).symm
      ((volume : Measure (Fin 3 → ℝ)).prod volume) (volume : Measure Coord) := by
    refine ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable, ?_⟩
    exact Measure.pi_map_piOptionEquivProd (fun _ => (volume : Measure ℝ))
  have hq := (PiLp.volume_preserving_ofLp (Fin 3)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  convert hp.comp hq using 1
  funext u i
  cases i <;> rfl

theorem coordinate_futureTimelike (P : Coord) :
    P ∈ future ↔ P6614.FutureTimelike P := by
  have hn : ‖spatial P‖ ^ 2 = ∑ j : Fin 3, P (some j) ^ 2 := by
    simp (config := {congrConsts := false}) [spatial, EuclideanSpace.norm_sq_eq]
  change (‖spatial P‖ < P none) ↔
    (0 < P none ∧ 0 < P none ^ 2 - ∑ j : Fin 3, P (some j)^2)
  constructor
  · intro h
    have ht : 0 < P none := lt_of_le_of_lt (norm_nonneg _) h
    have hs := (sq_lt_sq₀ (norm_nonneg (spatial P)) ht.le).mpr h
    exact ⟨ht, by nlinarith [hn]⟩
  · rintro ⟨ht, hD⟩
    apply (sq_lt_sq₀ (norm_nonneg (spatial P)) ht.le).mp
    nlinarith [hn]

/-- The universal actual two-body massless law, ordinary d⁴P and physical S².
Every measurable nonnegative pair kernel is covered by a single theorem. -/
theorem actual_massless_pair_lintegral (g : Space × Space → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u, g u ∂physicalPairMeasure =
      ENNReal.ofReal cPhi * ∫⁻ v, g (boostedPair v) ∂momentumAngularMeasure := by
  rw [physicalPair_lintegral_fibers g hg]
  have hf : ∀ a : Space, Measurable (fun k : Space => g (k,a-k)) := by
    intro a
    exact hg.comp (by fun_prop)
  simp_rw [physical_fiber_lintegral _ _ (hf _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hright :
      (∫⁻ v, g (boostedPair v) ∂momentumAngularMeasure) =
        ∫⁻ P in future, ∫⁻ n : Sphere, g (boostedPair (P,n)) ∂angularMeasure := by
    rw [momentumAngularMeasure]
    exact lintegral_prod (fun v => g (boostedPair v))
      (show AEMeasurable (fun v => g (boostedPair v)) _ from
        (hg.comp measurable_boostedPair).aemeasurable)
  rw [hright, ← momentumCoordinates_measurePreserving.setLIntegral_comp_preimage_emb
    momentumCoordinates.measurableEmbedding]
  have hs : momentumCoordinates ⁻¹' future = {u : Space × ℝ | ‖u.1‖ < u.2} := by
    ext u
    rfl
  rw [hs]
  have hregion : MeasurableSet {u : Space × ℝ | ‖u.1‖ < u.2} :=
    (isOpen_lt continuous_fst.norm continuous_snd).measurableSet
  rw [← lintegral_indicator hregion]
  have hm : Measurable (fun u : Space × ℝ =>
      {u : Space × ℝ | ‖u.1‖ < u.2}.indicator
        (fun u => ∫⁻ n : Sphere, g (boostedPair (momentumCoordinates u,n)) ∂angularMeasure) u) := by
    apply Measurable.indicator _ hregion
    apply Measurable.lintegral_prod_right (ν := angularMeasure)
    exact hg.comp (measurable_boostedPair.comp
      (show Measurable (fun u : (Space × ℝ) × Sphere =>
        (momentumCoordinates u.1,u.2)) from momentumCoordinates.measurable.comp measurable_fst |>.prodMk measurable_snd))
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro a
  have hi : (fun s => {u : Space × ℝ | ‖u.1‖ < u.2}.indicator
      (fun u => ∫⁻ n : Sphere, g (boostedPair (momentumCoordinates u,n)) ∂angularMeasure) (a,s)) =
      (Ioi ‖a‖).indicator (fun s => ∫⁻ n : Sphere,
        g (boostedPair (momentumCoordinates (a,s),n)) ∂angularMeasure) := by
    funext s
    by_cases h : ‖a‖ < s <;> simp (config := {congrConsts := false}) [h]
  rw [hi, lintegral_indicator measurableSet_Ioi]
  have hswap : Measurable (fun u : Sphere × ℝ =>
      g (boostedPair (momentumCoordinates (a,u.2),u.1))) :=
    hg.comp (measurable_boostedPair.comp (by fun_prop))
  exact lintegral_lintegral_swap hswap.aemeasurable

/-- Restricted equality of ACTUAL measures, not a pushforward definition of dmu. -/
theorem actual_massless_pair_measure :
    physicalPairMeasure = ENNReal.ofReal cPhi • Measure.map boostedPair momentumAngularMeasure := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [actual_massless_pair_lintegral g hg, lintegral_smul_measure,
    lintegral_map hg measurable_boostedPair]
  simp (config := {congrConsts := false}) only [smul_eq_mul]

/-- Bochner version includes real norm kernels and complex scalar/stress kernels.
It does not select chi, and assumes neither the identity nor an isometry. -/
theorem actual_massless_pair_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Space × Space → F) (hg : StronglyMeasurable g) :
    ∫ u, g u ∂physicalPairMeasure =
      cPhi • ∫ v, g (boostedPair v) ∂momentumAngularMeasure := by
  rw [actual_massless_pair_measure, integral_smul_measure,
    integral_map_of_stronglyMeasurable measurable_boostedPair hg,
    ENNReal.toReal_ofReal (by unfold cPhi; positivity)]

/-- The product law supplies its own absolute-integrability equivalence. -/
theorem actual_massless_pair_integrable_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : Space × Space → F) (hg : StronglyMeasurable g) :
    Integrable g physicalPairMeasure ↔
      Integrable (fun v => g (boostedPair v)) momentumAngularMeasure := by
  have hc : 0 < cPhi := by unfold cPhi; positivity
  rw [actual_massless_pair_measure, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  exact integrable_map_measure hg.aestronglyMeasurable measurable_boostedPair.aemeasurable

theorem cPhi_eq_checked_source : cPhi = P6614.phaseSpaceConstant := rfl

theorem same_source_support_future (s : P6614.SpinTwoSource) : tsupport s.chi ⊆ future := by
  intro P hP
  exact (coordinate_futureTimelike P).mpr (s.timelike P hP)

theorem totalMomentum_boostedPair {P : Coord} (hP : P ∈ future) (n : Sphere) :
    totalMomentum (boostedPair (P,n)) = P := by
  ext i
  cases i with
  | none => exact boostedMomentum_totalEnergy (spatial P) hP n
  | some j => simp (config := {congrConsts := false}) [totalMomentum, boostedPair, spatial]

theorem pair_timelike_iff_total_future (u : Space × Space) :
    u ∈ timelikePairs ↔ totalMomentum u ∈ future := by
  have hsp : spatial (totalMomentum u) = u.1 + u.2 := by ext j; rfl
  change (0 < (‖u.1‖ + ‖u.2‖)^2 - ‖u.1+u.2‖^2) ↔
    ‖spatial (totalMomentum u)‖ < totalMomentum u none
  rw [hsp]
  change (0 < (‖u.1‖ + ‖u.2‖) ^ 2 - ‖u.1 + u.2‖ ^ 2) ↔
    ‖u.1 + u.2‖ < ‖u.1‖ + ‖u.2‖
  constructor <;> intro h <;> nlinarith [norm_nonneg u.1, norm_nonneg u.2,
    norm_nonneg (u.1+u.2)]

theorem same_source_zero_off_timelike (s : P6614.SpinTwoSource)
    {u : Space × Space} (hu : u ∉ timelikePairs) : s.chi (totalMomentum u) = 0 := by
  by_contra hc
  have hs : totalMomentum u ∈ tsupport s.chi := subset_tsupport s.chi hc
  exact hu ((pair_timelike_iff_total_future u).mpr (same_source_support_future s hs))

/-- Source-weighted unrestricted physical product law. Q may be the norm kernel,
the scalar kernel or any complex improved-stress test. SAME chi, SAME cPhi,
SAME ordinary d⁴P and SAME boost are retained uniformly. -/
theorem same_source_kernel_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : P6614.SpinTwoSource) (Q : Space × Space → F) (hQ : StronglyMeasurable Q) :
    ∫ u, s.chi (totalMomentum u) • Q u ∂massShellMeasure.prod massShellMeasure =
      P6614.phaseSpaceConstant • ∫ v,
        s.chi v.1 • Q (boostedPair v) ∂momentumAngularMeasure := by
  have hm : StronglyMeasurable (fun u : Space × Space => s.chi (totalMomentum u) • Q u) := by
    apply StronglyMeasurable.smul _ hQ
    exact (s.smooth.continuous.measurable.comp measurable_totalMomentum).stronglyMeasurable
  have hzero : ∀ u : Space × Space, u ∉ timelikePairs →
      s.chi (totalMomentum u) • Q u = 0 := by
    intro u hu
    rw [same_source_zero_off_timelike s hu, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  change (∫ u, s.chi (totalMomentum u) • Q u ∂physicalPairMeasure) = _
  rw [actual_massless_pair_integral _ hm, cPhi_eq_checked_source]
  congr 1
  apply integral_congr_ae
  have hp : ∀ᵐ v ∂momentumAngularMeasure, v.1 ∈ future := by
    rw [momentumAngularMeasure]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_future.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_future] with P hP
    exact Filter.Eventually.of_forall (fun _ => hP)
  filter_upwards [hp] with v hv
  rw [totalMomentum_boostedPair hv v.2]

/-- Euclidean direction recovered from the inverse physical boost. -/
def relativeDirection (u : Space × Space) : Space :=
  let z := inverseMomentum (u.1+u.2) u.1
  ‖z‖⁻¹ • z
def angularY (n : Space) : ℝ :=
  (-(n 0)^2 - (n 1)^2 + 2*(n 2)^2) / P6614.harmonicNormalization
def pairSource (s : P6614.SpinTwoSource) (u : Space × Space) : ℝ :=
  P6614.sourceNormalization s * s.chi (totalMomentum u) * angularY (relativeDirection u)

theorem relativeDirection_boostedPair {P : Coord} (hP : P ∈ future) (n : Sphere) :
    relativeDirection (boostedPair (P,n)) = (n : Space) := by
  have hr := inverseRadius_pos (spatial P) hP
  have hn := norm_sphere n
  have hz : inverseRadius (spatial P) (P none) • (n : Space) ∈ punctured := by
    change inverseRadius (spatial P) (P none) • (n : Space) ≠ 0
    apply norm_pos_iff.mp
    simpa (config := {congrConsts := false}) [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn] using hr
  unfold relativeDirection boostedPair boostedMomentum
  simp (config := {congrConsts := false}) only [add_sub_cancel]
  rw [inverse_left (spatial P) hz]
  simp (config := {congrConsts := false}) [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, smul_smul, hr.ne']

theorem pairSource_boostedPair (s : P6614.SpinTwoSource) {P : Coord}
    (hP : P ∈ future) (n : Sphere) :
    pairSource s (boostedPair (P,n)) =
      P6614.sourceNormalization s * s.chi P * angularY (n : Space) := by
  rw [pairSource, totalMomentum_boostedPair hP n, relativeDirection_boostedPair hP n]

def lowerMomentum (k : Space) : P6614.Index → ℝ
  | none => -‖k‖
  | some j => k j
def masslessInner (k p : Space) : ℝ := -‖k‖ * ‖p‖ + ⟪k,p⟫_ℝ
def canonicalStressBracket (u : Space × Space) (mu nu : P6614.Index) : ℝ :=
  -(lowerMomentum u.1 mu * lowerMomentum u.2 nu +
    lowerMomentum u.1 nu * lowerMomentum u.2 mu) / 2 +
      (if mu = nu then P6614.sign mu else 0) * masslessInner u.1 u.2 / 2
def normKernel (s : P6614.SpinTwoSource) (u : Space × Space) : ℝ := pairSource s u ^ 2
def stressKernel (s : P6614.SpinTwoSource) (x : Coord) (mu nu : P6614.Index)
    (u : Space × Space) : ℂ :=
  ((pairSource s u * canonicalStressBracket u mu nu : ℝ) : ℂ) *
    P6614.physicalPhase (totalMomentum u) x

theorem normKernel_boostedPair (s : P6614.SpinTwoSource) {P : Coord}
    (hP : P ∈ future) (n : Sphere) :
    normKernel s (boostedPair (P,n)) =
      P6614.sourceNormalization s ^ 2 * s.chi P ^ 2 * angularY (n : Space) ^ 2 := by
  rw [normKernel, pairSource_boostedPair s hP n]
  ring

theorem stressKernel_boostedPair (s : P6614.SpinTwoSource) (x : Coord)
    (mu nu : P6614.Index) {P : Coord} (hP : P ∈ future) (n : Sphere) :
    stressKernel s x mu nu (boostedPair (P,n)) =
      ((P6614.sourceNormalization s * s.chi P * angularY (n : Space) *
        canonicalStressBracket (boostedPair (P,n)) mu nu : ℝ) : ℂ) *
          P6614.physicalPhase P x := by
  rw [stressKernel, pairSource_boostedPair s hP n, totalMomentum_boostedPair hP n]

private theorem measurable_pairSource (s : P6614.SpinTwoSource) : Measurable (pairSource s) := by
  have hchi : Measurable (fun u : Space × Space => s.chi (totalMomentum u)) :=
    s.smooth.continuous.measurable.comp measurable_totalMomentum
  unfold pairSource
  apply Measurable.mul (measurable_const.mul hchi)
  unfold angularY relativeDirection inverseMomentum pairDiscriminant
  fun_prop

/-- Both original norm and stress kernels are explicit applications of the
universal law; neither is used as an assumption in the measure proof. -/
theorem same_source_norm_kernel (s : P6614.SpinTwoSource) :
    ∫ u, normKernel s u ∂massShellMeasure.prod massShellMeasure =
      P6614.phaseSpaceConstant * ∫ v, normKernel s (boostedPair v) ∂momentumAngularMeasure := by
  have hm : StronglyMeasurable (normKernel s) :=
    ((measurable_pairSource s).pow_const 2).stronglyMeasurable
  have hz : ∀ u : Space × Space, u ∉ timelikePairs → normKernel s u = 0 := by
    intro u hu
    simp (config := {congrConsts := false}) [normKernel, pairSource, same_source_zero_off_timelike s hu]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change (∫ u, normKernel s u ∂physicalPairMeasure) = _
  rw [actual_massless_pair_integral _ hm, cPhi_eq_checked_source, smul_eq_mul]

theorem same_source_stress_kernel (s : P6614.SpinTwoSource) (x : Coord)
    (mu nu : P6614.Index) :
    ∫ u, stressKernel s x mu nu u ∂massShellMeasure.prod massShellMeasure =
      P6614.phaseSpaceConstant • ∫ v, stressKernel s x mu nu (boostedPair v)
        ∂momentumAngularMeasure := by
  have hm : StronglyMeasurable (stressKernel s x mu nu) := by
    have hb : Measurable (fun u : Space × Space => canonicalStressBracket u mu nu) := by
      cases mu <;> cases nu <;>
        unfold canonicalStressBracket lowerMomentum masslessInner <;> fun_prop
    have hp : Measurable (fun P : Coord => P6614.physicalPhase P x) := by
      unfold P6614.physicalPhase
      fun_prop
    apply Measurable.stronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_pairSource s).mul hb)).mul (hp.comp measurable_totalMomentum)
  have hz : ∀ u : Space × Space, u ∉ timelikePairs → stressKernel s x mu nu u = 0 := by
    intro u hu
    simp (config := {congrConsts := false}) [stressKernel, pairSource, same_source_zero_off_timelike s hu]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change (∫ u, stressKernel s x mu nu u ∂physicalPairMeasure) = _
  rw [actual_massless_pair_integral _ hm, cPhi_eq_checked_source]

end SixBirdsQGGR.Continuum.P6624

end
