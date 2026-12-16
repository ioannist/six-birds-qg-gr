import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.GlobalSphereKruskal

/-!
P6526: actual finite real Fourier perturbations in the native stereo carrier.
SOURCE ONLY. ROOT owns every compiler/axiom check and canonical placement.

This constructs the cutoff and the smooth compactly supported displacement,
including a positive explicit coefficient radius making its global Lipschitz
constant < 1/2. Homeomorphism, native lift, Jacobian and physical returns are
separate consumers; none is a premise here.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology BigOperators NNReal Manifold ContDiff

namespace SixBirdsQGGR.Continuum.NativeCutoffFourierPerturbation
open C2GlobalSphere

abbrev Source := Fin 3 → ℝ
abbrev TXCoordinates := Fin 4 → ℝ

/-- The actual linear coordinate change U=T-X, V=T+X, w=(w1,w2). -/
def txToNativeLinear : TXCoordinates →ₗ[ℝ] StereoCoordinates where
  toFun t := (angles (t 0 - t 1) (t 0 + t 1), angles (t 2) (t 3))
  map_add' t s := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> simp (config := {congrConsts := false}) [angles] <;> ring
  map_smul' a t := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> simp (config := {congrConsts := false}) [angles] <;> ring

def txToNative : TXCoordinates →L[ℝ] StereoCoordinates :=
  txToNativeLinear.toContinuousLinearMap

@[simp] theorem txToNative_apply (t : TXCoordinates) :
    txToNative t = (angles (t 0 - t 1) (t 0 + t 1), angles (t 2) (t 3)) := rfl

/-- P5561's affine cube, with P6514's allowed constant-time translation. -/
def referenceTX (T0 ell : ℝ) (x : Source) : TXCoordinates :=
  ![T0, ell * x 0, ell * x 1, ell * x 2]

def reference (T0 ell : ℝ) (x : Source) : StereoCoordinates :=
  txToNative (referenceTX T0 ell x)

def closedCube : Set Source := Icc (fun _ => -Real.pi) (fun _ => Real.pi)

theorem closedCube_compact : IsCompact closedCube := isCompact_Icc

theorem reference_smooth (T0 ell : ℝ) : ContDiff ℝ ∞ (reference T0 ell) := by
  apply txToNative.contDiff.comp
  apply contDiff_pi.2
  intro i
  fin_cases i <;> dsimp [referenceTX] <;> fun_prop

theorem reference_image_compact (T0 ell : ℝ) :
    IsCompact (reference T0 ell '' closedCube) :=
  closedCube_compact.image (reference_smooth T0 ell).continuous

/-- The slice is genuinely inside UV<1; no flat metric replaces this domain. -/
theorem reference_mem_domain (T0 ell : ℝ) (hT : T0 ^ 2 < 1) (x : Source) :
    reference T0 ell x ∈ coordinateDomain := by
  change (reference T0 ell x).1 0 * (reference T0 ell x).1 1 < 1
  simp (config := {congrConsts := false}) only [reference, txToNative_apply, referenceTX, angles,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (ell * x 0)]

/-- Primitive cutoff properties only, subsequently constructed by smooth Urysohn.
`support` is always the same actual closed support, independent of the alphabet,
coefficients and regulator. -/
structure Cutoff (T0 ell : ℝ) where
  chi : StereoCoordinates → ℝ
  smooth : ContDiff ℝ ∞ chi
  compact : HasCompactSupport chi
  support_domain : tsupport chi ⊆ coordinateDomain
  one_near : ∀ᶠ z in 𝓝ˢ (reference T0 ell '' closedCube), chi z = 1
  range_unit : ∀ z, chi z ∈ Icc 0 1

/-- The cutoff's existence is earned on the actual compact embedded cube.
The independent law is the standard smooth Urysohn construction, after compact
thickening inside the original native open domain. -/
theorem cutoff_exists (T0 ell : ℝ) (hT : T0 ^ 2 < 1) : Nonempty (Cutoff T0 ell) := by
  have hC := reference_image_compact T0 ell
  have hCD : reference T0 ell '' closedCube ⊆ coordinateDomain := by
    rintro z ⟨x, hx, rfl⟩
    exact reference_mem_domain T0 ell hT x
  obtain ⟨K, hK, hCK, hKD⟩ := exists_compact_between hC coordinateDomain_open hCD
  obtain ⟨f, hf1, hf0, hf01⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, StereoCoordinates)) (n := (⊤ : ℕ∞)) hC.isClosed hCK
  have hsupp : Function.support (f : StereoCoordinates → ℝ) ⊆ K := by
    intro z hz
    by_contra hzK
    exact hz (hf0 z hzK)
  have htsupp : tsupport (f : StereoCoordinates → ℝ) ⊆ K :=
    hK.isClosed.closure_subset_iff.2 hsupp
  exact ⟨{
    chi := f
    smooth := f.contMDiff.contDiff
    compact := hK.of_isClosed_subset isClosed_closure htsupp
    support_domain := htsupp.trans hKD
    one_near := hf1
    range_unit := hf01 }⟩

theorem Cutoff.one_on_reference {T0 ell : ℝ} (c : Cutoff T0 ell)
    (x : Source) (hx : x ∈ closedCube) : c.chi (reference T0 ell x) = 1 :=
  c.one_near.self_of_nhdsSet _ ⟨x, hx, rfl⟩

/-- Read source coordinates from the genuine UV/angular carrier. -/
def spatial (ell : ℝ) (z : StereoCoordinates) : Source :=
  ![((z.1 1 - z.1 0) / 2) / ell, z.2 0 / ell, z.2 1 / ell]

theorem spatial_smooth (ell : ℝ) : ContDiff ℝ ∞ (spatial ell) := by
  apply contDiff_pi.2
  intro i
  fin_cases i <;> dsimp [spatial] <;> fun_prop

theorem spatial_reference (T0 ell : ℝ) (hell : ell ≠ 0) (x : Source) :
    spatial ell (reference T0 ell x) = x := by
  ext i
  fin_cases i <;>
    simp (config := {congrConsts := false}) [spatial, reference, referenceTX, angles, hell] <;> field_simp <;> ring

inductive Wave where
  | cosine
  | sine
  deriving DecidableEq

/-- Full real Fourier/component labels, with no axis or component restriction.
Cosine at frequency zero includes the constant mode. Choosing the usual
nonredundant frequency representatives gives the old real orthonormal alphabet;
redundant/zero sine labels do not invalidate the constructor. -/
structure Mode where
  frequency : Fin 3 → ℤ
  wave : Wave
  component : Fin 4

def phase (k : Fin 3 → ℤ) (x : Source) : ℝ := ∑ i, (k i : ℝ) * x i

/-- L2((-pi,pi)^3) normalization, including the constant-mode normalization. -/
def normalization (k : Fin 3 → ℤ) : ℝ :=
  if k = 0 then (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹
  else Real.sqrt 2 / Real.sqrt ((2 * Real.pi) ^ 3)

def scalarMode (m : Mode) (x : Source) : ℝ :=
  normalization m.frequency *
    match m.wave with
    | .cosine => Real.cos (phase m.frequency x)
    | .sine => Real.sin (phase m.frequency x)

theorem scalarMode_smooth (m : Mode) : ContDiff ℝ ∞ (scalarMode m) := by
  have hp : ContDiff ℝ ∞ (phase m.frequency) := by
    apply ContDiff.sum
    intro i hi
    fun_prop
  cases hm : m.wave
  · have he : scalarMode m =
        (fun x : Source => normalization m.frequency * Real.cos (phase m.frequency x)) := by
      funext x
      simp (config := {congrConsts := false}) only [scalarMode, hm]
    rw [he]
    exact contDiff_const.mul hp.cos
  · have he : scalarMode m =
        (fun x : Source => normalization m.frequency * Real.sin (phase m.frequency x)) := by
      funext x
      simp (config := {congrConsts := false}) only [scalarMode, hm]
    rw [he]
    exact contDiff_const.mul hp.sin

def nativeBasis (component : Fin 4) : StereoCoordinates :=
  txToNative (Pi.single component 1)

/-- Actual chi(z) phi_k(spatial(z)) times the TX basis transformed into UV. -/
def modeVector {T0 ell : ℝ} (c : Cutoff T0 ell) (m : Mode)
    (z : StereoCoordinates) : StereoCoordinates :=
  (c.chi z * scalarMode m (spatial ell z)) • nativeBasis m.component

theorem modeVector_smooth {T0 ell : ℝ} (c : Cutoff T0 ell) (m : Mode) :
    ContDiff ℝ ∞ (modeVector c m) :=
  (c.smooth.mul ((scalarMode_smooth m).comp (spatial_smooth ell))).smul contDiff_const

theorem modeVector_tsupport {T0 ell : ℝ} (c : Cutoff T0 ell) (m : Mode) :
    tsupport (modeVector c m) ⊆ tsupport c.chi :=
  (tsupport_smul_subset_left _ _).trans tsupport_mul_subset_left

theorem modeVector_compact {T0 ell : ℝ} (c : Cutoff T0 ell) (m : Mode) :
    HasCompactSupport (modeVector c m) :=
  c.compact.of_isClosed_subset isClosed_closure (modeVector_tsupport c m)

/-- A finite global constant earned from compact support and smoothness, rather
than postulated for the desired family. Mathlib bounds the continuous fderiv
on its compact support and applies the global mean value estimate. -/
def modeLipschitz {T0 ell : ℝ} (c : Cutoff T0 ell) (m : Mode) : ℝ≥0 :=
  Classical.choose (ContDiff.lipschitzWith_of_hasCompactSupport
    (modeVector_compact c m) (modeVector_smooth c m) (by simp (config := {congrConsts := false})))

theorem modeVector_lipschitz {T0 ell : ℝ} (c : Cutoff T0 ell) (m : Mode) :
    LipschitzWith (modeLipschitz c m) (modeVector c m) :=
  Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport
    (modeVector_compact c m) (modeVector_smooth c m) (by simp (config := {congrConsts := false})))

section FiniteAlphabet
variable {J : Type*} [Fintype J]
variable {T0 ell : ℝ} (c : Cutoff T0 ell) (m : J → Mode)

def displacement (a : J → ℝ) (z : StereoCoordinates) : StereoCoordinates :=
  ∑ j, a j • modeVector c (m j) z

def oldFourierDisplacement (a : J → ℝ) (x : Source) : TXCoordinates :=
  ∑ j, (a j * scalarMode (m j) x) • (Pi.single (m j).component (1 : ℝ) : TXCoordinates)

/-- All coefficients and the native variable jointly; this is stronger than
smoothness for each fixed coefficient and is needed by the Jacobian consumer. -/
theorem displacement_joint_smooth :
    ContDiff ℝ ∞ (fun p : (J → ℝ) × StereoCoordinates => displacement c m p.1 p.2) := by
  apply ContDiff.sum
  intro j hj
  have ha : ContDiff ℝ ∞ (fun p : (J → ℝ) × StereoCoordinates => p.1 j) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun p : (J → ℝ) × StereoCoordinates => modeVector c (m j) p.2) :=
    (modeVector_smooth c (m j)).comp contDiff_snd
  exact (ha.smul hb : ContDiff ℝ ∞
    (fun p : (J → ℝ) × StereoCoordinates => p.1 j • modeVector c (m j) p.2))

theorem displacement_smooth (a : J → ℝ) : ContDiff ℝ ∞ (displacement c m a) := by
  apply ContDiff.sum
  intro j hj
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : StereoCoordinates => a j)).smul
    (modeVector_smooth c (m j))

/-- All finite alphabets and all coefficients have the SAME actual support K. -/
theorem displacement_tsupport (a : J → ℝ) :
    tsupport (displacement c m a) ⊆ tsupport c.chi := by
  apply isClosed_closure.closure_subset_iff.2
  intro z hz
  by_contra hzK
  have hzero : c.chi z = 0 := by
    by_contra hne
    exact hzK (subset_tsupport c.chi hne)
  apply hz
  simp (config := {congrConsts := false}) [displacement, modeVector, hzero]

theorem displacement_compact (a : J → ℝ) : HasCompactSupport (displacement c m a) :=
  c.compact.of_isClosed_subset isClosed_closure (displacement_tsupport c m a)

theorem displacement_zero_off_support (a : J → ℝ) (z : StereoCoordinates)
    (hz : z ∉ tsupport c.chi) : displacement c m a z = 0 := by
  by_contra hn
  exact hz (displacement_tsupport c m a (subset_tsupport _ hn))

theorem displacement_reference (hell : ell ≠ 0) (a : J → ℝ)
    (x : Source) (hx : x ∈ closedCube) :
    displacement c m a (reference T0 ell x) = txToNative (oldFourierDisplacement m a x) := by
  simp (config := {congrConsts := false}) only [displacement, modeVector, c.one_on_reference x hx,
    spatial_reference T0 ell hell x, one_mul, oldFourierDisplacement, map_sum, map_smul,
    nativeBasis, mul_smul]

theorem perturbed_embedding_reference (hell : ell ≠ 0) (a : J → ℝ)
    (x : Source) (hx : x ∈ closedCube) :
    reference T0 ell x + displacement c m a (reference T0 ell x) =
      txToNative (referenceTX T0 ell x + oldFourierDisplacement m a x) := by
  rw [displacement_reference c m hell a x hx, map_add]
  rfl

def lipschitzBudget (a : J → ℝ) : ℝ≥0 :=
  ∑ j, ‖a j‖₊ * modeLipschitz c (m j)

/-- Exact arbitrary-finite-mode weighted global estimate ∑ |a_j| L_j. -/
theorem displacement_lipschitz (a : J → ℝ) :
    LipschitzWith (lipschitzBudget c m a) (displacement c m a) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hbound (j : J) :
      ‖modeVector c (m j) z - modeVector c (m j) w‖ ≤
        (modeLipschitz c (m j) : ℝ) * dist z w := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using (modeVector_lipschitz c (m j)).dist_le_mul z w
  calc
    dist (displacement c m a z) (displacement c m a w)
        = ‖∑ j, a j • (modeVector c (m j) z - modeVector c (m j) w)‖ := by
          simp (config := {congrConsts := false}) only [dist_eq_norm, displacement, smul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j, ‖a j • (modeVector c (m j) z - modeVector c (m j) w)‖ := norm_sum_le _ _
    _ = ∑ j, |a j| * ‖modeVector c (m j) z - modeVector c (m j) w‖ := by
      simp (config := {congrConsts := false}) only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |a j| * ((modeLipschitz c (m j) : ℝ) * dist z w) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg _)
    _ = (lipschitzBudget c m a : ℝ) * dist z w := by
      simp (config := {congrConsts := false}) only [lipschitzBudget, NNReal.coe_sum, NNReal.coe_mul, coe_nnnorm,
        Real.norm_eq_abs, Finset.sum_mul, mul_assoc]

/-- Explicit, strictly positive radius in the coefficient sup norm. -/
def coefficientRadius : ℝ :=
  1 / (2 * (1 + ∑ j, (modeLipschitz c (m j) : ℝ)))

theorem coefficientRadius_positive : 0 < coefficientRadius c m := by
  unfold coefficientRadius
  have hL : 0 ≤ ∑ j, (modeLipschitz c (m j) : ℝ) :=
    Finset.sum_nonneg fun j hj => (modeLipschitz c (m j)).coe_nonneg
  positivity

/-- Even the closed componentwise envelope gives strict Lipschitz < 1/2.
The +1 in the denominator covers empty alphabets and zero-Lipschitz modes. -/
theorem budget_lt_half_of_envelope (a : J → ℝ)
    (ha : ∀ j, |a j| ≤ coefficientRadius c m) : (lipschitzBudget c m a : ℝ) < 1 / 2 := by
  let L : ℝ := ∑ j, (modeLipschitz c (m j) : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg fun j hj => (modeLipschitz c (m j)).coe_nonneg
  have hbudget : (lipschitzBudget c m a : ℝ) ≤ coefficientRadius c m * L := by
    simp (config := {congrConsts := false}) only [lipschitzBudget, NNReal.coe_sum, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (ha j) (modeLipschitz c (m j)).coe_nonneg
  have hsmall : coefficientRadius c m * L < (1 : ℝ) / 2 := by
    change (1 / (2 * (1 + L))) * L < (1 : ℝ) / 2
    have hden : 0 < 2 * (1 + L) := by positivity
    have heq : (1 / (2 * (1 + L))) * L = L / (2 * (1 + L)) := by ring
    rw [heq, div_lt_iff₀ hden]
    nlinarith
  exact hbudget.trans_lt hsmall

theorem budget_lt_half_of_ball (a : J → ℝ) (ha : ‖a‖ < coefficientRadius c m) :
    (lipschitzBudget c m a : ℝ) < 1 / 2 := by
  apply budget_lt_half_of_envelope c m a
  intro j
  have hj : |a j| ≤ ‖a‖ := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using norm_le_pi_norm a j
  exact hj.trans ha.le

/-- ONE applicability theorem for every finite real Fourier/component alphabet.
It constructs the actual cutoff, joint smoothness, common compact support,
finite global weighted Lipschitz constant and positive explicit coefficient
ball; the native embedding agrees exactly with P5561/P6514 on the whole closed
cube. No Homeomorph/Jacobian/physical endpoint is assumed or concluded. -/
theorem native_cutoff_fourier_applicability (T0 ell : ℝ)
    (hT : T0 ^ 2 < 1) (hell : 0 < ell) (m : J → Mode) :
    ∃ c : Cutoff T0 ell,
      0 < coefficientRadius c m ∧
      ContDiff ℝ ∞ (fun p : (J → ℝ) × StereoCoordinates => displacement c m p.1 p.2) ∧
      ∀ a : J → ℝ, ‖a‖ < coefficientRadius c m →
        ContDiff ℝ ∞ (displacement c m a) ∧
        HasCompactSupport (displacement c m a) ∧
        tsupport (displacement c m a) ⊆ tsupport c.chi ∧
        LipschitzWith (lipschitzBudget c m a) (displacement c m a) ∧
        (lipschitzBudget c m a : ℝ) < 1 / 2 ∧
        ∀ x ∈ closedCube,
          reference T0 ell x + displacement c m a (reference T0 ell x) =
            txToNative (referenceTX T0 ell x + oldFourierDisplacement m a x) := by
  obtain ⟨c⟩ := cutoff_exists T0 ell hT
  refine ⟨c, coefficientRadius_positive c m, displacement_joint_smooth c m, ?_⟩
  intro a ha
  exact ⟨displacement_smooth c m a, displacement_compact c m a,
    displacement_tsupport c m a, displacement_lipschitz c m a,
    budget_lt_half_of_ball c m a ha,
    fun x hx => perturbed_embedding_reference c m hell.ne' a x hx⟩

end FiniteAlphabet
end SixBirdsQGGR.Continuum.NativeCutoffFourierPerturbation

end
