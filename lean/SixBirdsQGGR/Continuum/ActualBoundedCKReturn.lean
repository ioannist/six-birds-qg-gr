import SixBirdsQGGR.Continuum.ActualMasslessWickForm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-!
P6716 SOURCE PROPOSAL ONLY. ROOT owns compilation, exported-axiom checking,
integration and every count. No compiler was run for this packet.

Concrete SAME-Fock coherent lp elements with earned square summability, actual
Gram and all-n density proof bodies, ENTIRE-Fock displacement/unitarity/adjoint,
actual source Gaussian matrix elements pinned to P6648's Wick form, and a
quantitative bounded-difference return uniform over normalized original sources.
The generic finite-Gram law is ACTUALLY instantiated below; no density or Gaussian
field is supplied. DERIVATION.md constructs the physical ball/quadrature family
in ordinary mathematics. Its real-test MemLp and geometric/quadrature selection
formalization edges remain explicit; this source DOES NOT export a checked
physical-A existence or CK-limit theorem. No axioms, holes, target-limit fields,
answer-fitted scalars, alternate coherent Hilbert carrier or complement-identity
surrogate is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open UniformSpace
open scoped ENNReal NNReal TensorProduct InnerProductSpace Topology BigOperators

namespace SixBirdsQGGR.Continuum.P6716
open SixBirdsQGGR.Literature
open ActualPhysicalSourceKernel
open ActualFiniteModeFockIdentification hiding OneParticle

abbrev Fock := SymmetricFock
abbrev Observable := Fock →L[ℂ] Fock
private instance actualFockComplete : CompleteSpace Fock := by
  letI : ∀ k : ℕ, CompleteSpace (symmetricPower k) := fun k => symmetricComplete k
  change CompleteSpace (lp (fun k : ℕ => symmetricPower k) 2)
  exact lp.completeSpace

private abbrev actualObservableCStarAlgebra : CStarAlgebra Observable :=
  inferInstanceAs (CStarAlgebra (Fock →L[ℂ] Fock))
attribute [local instance] actualObservableCStarAlgebra

abbrev FormalCoherent := OneParticle →₀ ℂ

/-- Literal diagonal tensor in the existing completed symmetric sector. -/
def diagonal (n : ℕ) (z : OneParticle) : symmetricPower n :=
  ⟨symTensor n (fun _ => z), symTensor_mem n _⟩

/-- Actual completed-sector diagonal Gram law, with the original symmetrizer. -/
theorem diagonal_inner (n : ℕ) (z w : OneParticle) :
    inner ℂ (diagonal n z) (diagonal n w) = (inner ℂ z w)^n := by
  classical
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  change inner ℂ (symTensor n (fun _ => z)) (symTensor n (fun _ => w)) = _
  rw [symTensor_inner]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, star_div₀, star_one,
    star_natCast]
  field_simp

def coherentCoordinate (z : OneParticle) (n : ℕ) : symmetricPower n :=
  ((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • diagonal n z

theorem coherentCoordinate_inner (z w : OneParticle) (n : ℕ) :
    inner ℂ (coherentCoordinate z n) (coherentCoordinate w n) =
      (inner ℂ z w)^n / (n.factorial : ℂ) := by
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hs : (Real.sqrt (n.factorial : ℝ))^2 = (n.factorial : ℝ) :=
    Real.sq_sqrt hn.le
  rw [coherentCoordinate, coherentCoordinate, inner_smul_left, inner_smul_right,
    diagonal_inner]
  change (starRingEnd ℂ) (((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
    ((((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) * (inner ℂ z w)^n) = _
  rw [Complex.conj_ofReal]
  have hc : (((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ))^2 =
      1 / (n.factorial : ℂ) := by
    have hr : (1 / Real.sqrt (n.factorial : ℝ))^2 = 1 / (n.factorial : ℝ) := by
      rw [one_div_pow, hs]
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast] using congrArg Complex.ofReal hr
  rw [← mul_assoc, ← pow_two, hc]
  ring

theorem coherentCoordinate_norm_sq (z : OneParticle) (n : ℕ) :
    ‖coherentCoordinate z n‖^2 = (‖z‖^2)^n / (n.factorial : ℝ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), coherentCoordinate_inner,
    inner_self_eq_norm_sq_to_K]
  change (((‖z‖ : ℂ)^2)^n / (n.factorial : ℂ)).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]

theorem coherentCoordinate_memℓp (z : OneParticle) : Memℓp (coherentCoordinate z) 2 := by
  apply (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
  have h := Real.summable_pow_div_factorial (‖z‖^2)
  convert h using 1
  ext n
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using coherentCoordinate_norm_sq z n

/-- Literal degree-n contribution to the SAME completed Fock. -/
def coherentTerm (z : OneParticle) (n : ℕ) : Fock :=
  lp.single 2 n (coherentCoordinate z n)

/-- Actual lp element; square summability is earned before constructing it. -/
def coherent (z : OneParticle) : Fock :=
  ⟨coherentCoordinate z, coherentCoordinate_memℓp z⟩

theorem coherent_apply (z : OneParticle) (n : ℕ) :
    coherent z n = coherentCoordinate z n := rfl

theorem coherent_hasSum (z : OneParticle) : HasSum (coherentTerm z) (coherent z) := by
  simpa only [coherentTerm, coherent_apply] using
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (coherent z)

/-- The ACTUAL Fock exponential kernel: no Gram premise is supplied. -/
theorem coherent_gram (z w : OneParticle) :
    inner ℂ (coherent z) (coherent w) = Complex.exp (inner ℂ z w) := by
  rw [lp.inner_eq_tsum]
  simp_rw [coherent_apply, coherentCoordinate_inner]
  simpa only [← Complex.exp_eq_exp_ℂ] using
    (NormedSpace.expSeries_div_hasSum_exp (inner ℂ z w)).tsum_eq

/-- The existing iterated tensor constructor, bundled multilinearly; this
supplies polarization through the generic iterated-derivative identity. -/
def pureMultilinear : (n : ℕ) → MultilinearMap ℂ (fun _ : Fin n => OneParticle) (Power n) :=
  Nat.rec (motive := fun n => MultilinearMap ℂ (fun _ : Fin n => OneParticle) (Power n))
    (MultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 => OneParticle) (1 : ℂ))
    (fun n previous => LinearMap.uncurryLeft
      { toFun := fun h =>
          (TensorProduct.mk ℂ OneParticle (Power n) h).compMultilinearMap previous
        map_add' := by intros; ext p; simp
        map_smul' := by intros; ext p; simp })

theorem pureMultilinear_apply (n : ℕ) (p : Fin n → OneParticle) :
    pureMultilinear n p = pure n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change p 0 ⊗ₜ[ℂ] pureMultilinear n (fun i => p i.succ) = _
    rw [ih]
    rfl

theorem pure_norm (n : ℕ) (p : Fin n → OneParticle) :
    ‖pure n p‖ = ∏ i, ‖p i‖ := by
  induction n with
  | zero =>
    change ‖(1 : ℂ)‖ = _
    simp
  | succ n ih =>
    change ‖p 0 ⊗ₜ[ℂ] pure n (fun i => p i.succ)‖ = _
    rw [TensorProduct.norm_tmul, ih, Fin.prod_univ_succ]

def pureContinuousMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => OneParticle) (Power n) :=
  (pureMultilinear n).mkContinuous 1 (by
    intro p
    rw [pureMultilinear_apply, pure_norm, one_mul])

def completedPureMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => OneParticle) (Completion (Power n)) :=
  (Completion.toComplₗᵢ : Power n →ₗᵢ[ℂ] Completion (Power n)).toContinuousLinearMap
    |>.compContinuousMultilinearMap (pureContinuousMultilinear n)

/-- Projection supplies an actual symmetric-sector multilinear map, without
assuming a diagonal polarization theorem or redefining the sector. -/
def sectorMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => OneParticle) (symmetricPower n) :=
  (symmetricPower n).orthogonalProjection.compContinuousMultilinearMap
    (completedPureMultilinear n)

theorem sectorMultilinear_apply (n : ℕ) (p : Fin n → OneParticle) :
    sectorMultilinear n p = ⟨symTensor n p, symTensor_mem n p⟩ := by
  apply Subtype.ext
  change (symmetricPower n).starProjection
    ((pureMultilinear n p : Power n) : Completion (Power n)) = _
  rw [pureMultilinear_apply]
  exact project_completePure n p

theorem sectorMultilinear_diagonal (n : ℕ) (h : OneParticle) :
    sectorMultilinear n (fun _ => h) = diagonal n h := by
  rw [sectorMultilinear_apply]
  rfl

theorem sectorMultilinear_permuted (n : ℕ) (p : Fin n → OneParticle)
    (σ : Equiv.Perm (Fin n)) :
    sectorMultilinear n (fun i => p (σ i)) = sectorMultilinear n p := by
  apply Subtype.ext
  simpa only [sectorMultilinear_apply] using symTensor_permuted n p σ

theorem diagonal_smul (n : ℕ) (c : ℂ) (h : OneParticle) :
    diagonal n (c • h) = c^n • diagonal n h := by
  rw [← sectorMultilinear_diagonal, ← sectorMultilinear_diagonal]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (sectorMultilinear n).map_smul_univ (fun _ => c) (fun _ => h)

theorem coherentCoordinate_smul (n : ℕ) (c : ℂ) (h : OneParticle) :
    coherentCoordinate (c • h) n = c^n • coherentCoordinate h n := by
  simp only [coherentCoordinate, diagonal_smul, smul_smul]
  congr 1
  ring

def testedSeries (v : Fock) (h : OneParticle) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
    (inner ℂ (v n) (coherentCoordinate h n))

/-- Scalar Cauchy--Schwarz on the actual lp coordinates earns the radius;
there is no assumed analyticity or coefficient-uniqueness input. -/
theorem testedSeries_radius (v : Fock) (h : OneParticle) :
    (testedSeries v h).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  have hm := lp.summable_mul (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
    (by rw [Real.holderConjugate_iff]; norm_num) v (coherent ((r : ℂ) • h))
  apply Summable.of_norm_bounded hm
  intro n
  simp only [testedSeries, ContinuousMultilinearMap.norm_mkPiRing,
    norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (pow_nonneg r.coe_nonneg n)]
  calc
    ‖inner ℂ (v n) (coherentCoordinate h n)‖ * (r : ℝ)^n
        ≤ (‖v n‖ * ‖coherentCoordinate h n‖) * (r : ℝ)^n := by
          gcongr
          exact norm_inner_le_norm _ _
    _ = ‖v n‖ * ‖coherent ((r : ℂ) • h) n‖ := by
      rw [coherent_apply, coherentCoordinate_smul, norm_smul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]
      ring

theorem testedSeries_hasFPowerSeries (v : Fock) (h : OneParticle) :
    HasFPowerSeriesOnBall (fun t : ℂ => inner ℂ v (coherent (t • h)))
      (testedSeries v h) 0 ⊤ := by
  refine ⟨by simp [testedSeries_radius], by simp, ?_⟩
  intro t ht
  have hs := lp.hasSum_inner (𝕜 := ℂ) v (coherent (t • h))
  simpa only [testedSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    coherent_apply, coherentCoordinate_smul, inner_smul_right, zero_add] using hs

/-- Coherent orthogonality detects EVERY actual diagonal sector coefficient. -/
theorem coherent_orthogonal_diagonal (v : Fock)
    (hv : ∀ z, inner ℂ v (coherent z) = 0) (n : ℕ) (h : OneParticle) :
    inner ℂ (v n) (diagonal n h) = 0 := by
  have hp := (testedSeries_hasFPowerSeries v h).hasFPowerSeriesAt
  have he : (fun t : ℂ => inner ℂ v (coherent (t • h))) =ᶠ[𝓝 0] 0 := by
    exact Filter.Eventually.of_forall (fun t => hv (t • h))
  have hz := hp.eq_zero_of_eventually he
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) hz
  simp only [testedSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const_one, one_smul, Pi.zero_apply,
    ContinuousMultilinearMap.zero_apply] at hc
  have hn : (Real.sqrt (n.factorial : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  have hcn : (((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast one_div_ne_zero hn
  rw [coherentCoordinate, inner_smul_right] at hc
  exact (mul_eq_zero.mp hc).resolve_left hcn

/-- Generic all-n symmetric polarization, earned by the actual multilinear
tensor and the exact permutation formula for its nth derivative. -/
theorem diagonal_orthogonal_sector (n : ℕ) (v : symmetricPower n)
    (hv : ∀ h, inner ℂ v (diagonal n h) = 0)
    (p : Fin n → OneParticle) :
    inner ℂ v (sectorMultilinear n p) = 0 := by
  let T := (innerSL ℂ v).compContinuousMultilinearMap (sectorMultilinear n)
  have hdiag : (fun h : OneParticle => T (fun _ => h)) = 0 := by
    funext h
    change inner ℂ v (sectorMultilinear n (fun _ => h)) = 0
    rw [sectorMultilinear_diagonal]
    exact hv h
  have he := T.iteratedFDeriv_comp_diagonal (0 : OneParticle) p
  rw [hdiag] at he
  have hz : iteratedFDeriv ℂ n (0 : OneParticle → ℂ) = 0 :=
    iteratedFDeriv_zero_fun
  rw [hz] at he
  simp only [Pi.zero_apply, ContinuousMultilinearMap.zero_apply] at he
  have hs : (∑ σ : Equiv.Perm (Fin n), T (fun i => p (σ i))) =
      (n.factorial : ℂ) * inner ℂ v (sectorMultilinear n p) := by
    change (∑ σ : Equiv.Perm (Fin n), inner ℂ v
      (sectorMultilinear n (fun i => p (σ i)))) = _
    simp only [sectorMultilinear_permuted, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hs] at he
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_eq_zero.mp he.symm).resolve_left hn

/-- The actual coherent span has no missing Fock sector. -/
theorem coherent_orthogonal_zero (v : Fock)
    (hv : ∀ z, inner ℂ v (coherent z) = 0) : v = 0 := by
  apply lp.ext
  funext n
  have hd := coherent_orthogonal_diagonal v hv n
  let L : Completion (Power n) →L[ℂ] ℂ := innerSL ℂ (v n : Completion (Power n))
  have hle : symmetricPower n ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro x ⟨p, rfl⟩
    have hh := diagonal_orthogonal_sector n (v n) hd p
    change inner ℂ (v n : Completion (Power n)) (symTensor n p) = 0
    simpa only [sectorMultilinear_apply] using hh
  have hz := hle (v n).property
  change inner ℂ (v n : Completion (Power n)) (v n : Completion (Power n)) = 0 at hz
  apply Subtype.ext
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp hz

def synthesis : FormalCoherent →ₗ[ℂ] Fock :=
  Finsupp.linearCombination ℂ coherent

/-- Actual density, obtained from actual coefficient detection and all-n
symmetric polarization, not from a supplied density field. -/
theorem synthesis_dense : DenseRange synthesis := by
  have horth : (Submodule.span ℂ (Set.range coherent))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    change v = 0
    apply coherent_orthogonal_zero v
    intro z
    exact Submodule.inner_left_of_mem_orthogonal
      (K := Submodule.span ℂ (Set.range coherent))
      (Submodule.subset_span (show coherent z ∈ Set.range coherent from ⟨z, rfl⟩)) hv
  have hc := (Submodule.topologicalClosure_eq_top_iff
    (K := Submodule.span ℂ (Set.range coherent))).mpr horth
  have hr : LinearMap.range synthesis = Submodule.span ℂ (Set.range coherent) := by
    exact Finsupp.range_linearCombination ℂ
  have hd : Dense (LinearMap.range synthesis : Set Fock) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    rw [hr]
    exact hc
  change Dense (Set.range synthesis) at hd
  exact hd

def displacementCoefficient (v z : OneParticle) : ℂ :=
  Complex.exp (((-(‖v‖^2) / 2 : ℝ) : ℂ) - inner ℂ v z)

def displacedCoherent (v z : OneParticle) : Fock :=
  displacementCoefficient v z • coherent (z + v)

def displacedSynthesis (v : OneParticle) : FormalCoherent →ₗ[ℂ] Fock :=
  Finsupp.linearCombination ℂ (displacedCoherent v)

/-- Actual candidate on the original Fock via norm extension. Its actual
kernel, density and values are established in the proof bodies below; the
extension constructor alone would not identify them. -/
def displacement (v : OneParticle) : Observable :=
  (displacedSynthesis v).extendOfNorm synthesis

def weyl (hbar a : ℝ) (h : OneParticle) : Observable :=
  displacement ((Complex.I * ((a * Real.sqrt hbar : ℝ) : ℂ)) • h)

/-- Actual displaced kernel computed from the earned coherent Gram theorem. -/
theorem displacedCoherent_gram (v z w : OneParticle) :
    inner ℂ (displacedCoherent v z) (displacedCoherent v w) =
      inner ℂ (coherent z) (coherent w) := by
  rw [displacedCoherent, displacedCoherent, inner_smul_left, inner_smul_right,
    coherent_gram, coherent_gram]
  change (starRingEnd ℂ) (displacementCoefficient v z) *
    (displacementCoefficient v w * Complex.exp (inner ℂ (z+v) (w+v))) =
      Complex.exp (inner ℂ z w)
  rw [displacementCoefficient, displacementCoefficient, ← Complex.exp_conj]
  simp only [map_sub, Complex.conj_ofReal, inner_conj_symm]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hvn : inner ℂ v v = ((‖v‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖v‖ 2).symm
  simp only [inner_add_left, inner_add_right, hvn,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast]
  norm_num <;> ring

/-- Finite Gram equality is the independent algebraic extension law. -/
theorem finite_gram {I : Type*} (v w : I → Fock)
    (hGram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j))
    (c d : I →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ v c) (Finsupp.linearCombination ℂ v d) =
      inner ℂ (Finsupp.linearCombination ℂ w c) (Finsupp.linearCombination ℂ w d) := by
  classical
  simp only [Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, hGram]

theorem finite_gram_norm {I : Type*} (v w : I → Fock)
    (hGram : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j))
    (c : I →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ v c‖ = ‖Finsupp.linearCombination ℂ w c‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    finite_gram v w hGram c c]

theorem displacement_on_coherent (v : OneParticle)
    (hDense : DenseRange synthesis)
    (hGram : ∀ z w, inner ℂ (displacedCoherent v z) (displacedCoherent v w) =
      inner ℂ (coherent z) (coherent w)) (z : OneParticle) :
    displacement v (coherent z) = displacedCoherent v z := by
  have hn : ∀ c : FormalCoherent, ‖displacedSynthesis v c‖ ≤ 1 * ‖synthesis c‖ := by
    intro c
    exact le_of_eq (by simpa only [displacedSynthesis, synthesis, one_mul] using (finite_gram_norm (displacedCoherent v) coherent hGram c))
  have he := LinearMap.extendOfNorm_eq (f := displacedSynthesis v) (e := synthesis)
    hDense ⟨1, hn⟩ (Finsupp.single z 1)
  simpa [displacement, synthesis, displacedSynthesis] using he

theorem displacement_norm_le (v : OneParticle)
    (hDense : DenseRange synthesis)
    (hGram : ∀ z w, inner ℂ (displacedCoherent v z) (displacedCoherent v w) =
      inner ℂ (coherent z) (coherent w)) : ‖displacement v‖ ≤ 1 := by
  apply LinearMap.opNorm_extendOfNorm_le hDense (by norm_num : (0 : ℝ) ≤ 1)
  intro c
  exact le_of_eq (by simpa only [displacedSynthesis, synthesis, one_mul] using (finite_gram_norm (displacedCoherent v) coherent hGram c))

/-- Actual instantiation: both structural inputs have theorem bodies above. -/
theorem displacement_coherent (v z : OneParticle) :
    displacement v (coherent z) = displacedCoherent v z :=
  displacement_on_coherent v synthesis_dense (displacedCoherent_gram v) z

theorem displacement_bound (v : OneParticle) : ‖displacement v‖ ≤ 1 :=
  displacement_norm_le v synthesis_dense (displacedCoherent_gram v)

theorem displacementCoefficient_cancel (v z : OneParticle) :
    displacementCoefficient v z * displacementCoefficient (-v) (z+v) = 1 := by
  rw [displacementCoefficient, displacementCoefficient, ← Complex.exp_add]
  have he : (((-(‖v‖^2) / 2 : ℝ) : ℂ)-inner ℂ v z) +
      (((-(‖-v‖^2) / 2 : ℝ) : ℂ)-inner ℂ (-v) (z+v)) = 0 := by
    have hvn : inner ℂ v v = ((‖v‖^2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow ‖v‖ 2).symm
    simp only [norm_neg, inner_neg_left, inner_add_right, hvn,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast]
    norm_num <;> ring
  rw [he, Complex.exp_zero]

theorem displacement_inverse_coherent (v z : OneParticle) :
    displacement (-v) (displacement v (coherent z)) = coherent z := by
  rw [displacement_coherent, displacedCoherent, map_smul, displacement_coherent,
    displacedCoherent, smul_smul, displacementCoefficient_cancel]
  simp

theorem displacement_inverse (v : OneParticle) (x : Fock) :
    displacement (-v) (displacement v x) = x := by
  refine synthesis_dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single z a =>
    simp only [synthesis, Finsupp.linearCombination_single, map_smul,
      displacement_inverse_coherent]

theorem displacement_norm (v : OneParticle) (x : Fock) :
    ‖displacement v x‖ = ‖x‖ := by
  have hu : ‖displacement v x‖ ≤ ‖x‖ := calc
    ‖displacement v x‖ ≤ ‖displacement v‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm (displacement v) x
    _ ≤ 1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right (displacement_bound v) (norm_nonneg x)
    _ = ‖x‖ := one_mul _
  have hl : ‖x‖ ≤ ‖displacement v x‖ := calc
    ‖x‖ = ‖displacement (-v) (displacement v x)‖ :=
      congrArg norm (displacement_inverse v x).symm
    _ ≤ ‖displacement (-v)‖ * ‖displacement v x‖ :=
      ContinuousLinearMap.le_opNorm (displacement (-v)) (displacement v x)
    _ ≤ 1 * ‖displacement v x‖ :=
      mul_le_mul_of_nonneg_right (displacement_bound (-v)) (norm_nonneg _)
    _ = ‖displacement v x‖ := one_mul _
  exact le_antisymm hu hl

/-- Actual unitary on the ENTIRE original Fock; no orthogonal-complement
extension or zero-phase surrogate is substituted. -/
def displacementUnitary (v : OneParticle) : Fock ≃ₗᵢ[ℂ] Fock where
  toLinearEquiv :=
    { toLinearMap := (displacement v).toLinearMap
      invFun := displacement (-v)
      left_inv := displacement_inverse v
      right_inv := by intro x; simpa using displacement_inverse (-v) x }
  norm_map' := displacement_norm v

theorem displacement_adjoint (v : OneParticle) :
    (displacement v).adjoint = displacement (-v) := by
  exact (displacementUnitary v).adjoint_eq_symm

theorem coherent_zero : coherent (0 : OneParticle) = P6648.vacuumFock := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    simp only [coherent_apply, coherentCoordinate, Nat.factorial_zero,
      Nat.cast_one, Real.sqrt_one, one_div_one, Complex.ofReal_one,
      one_smul, P6648.vacuumFock, lp.single_apply, Pi.single_eq_same]
    rfl
  | succ n =>
    have hz : diagonal (n+1) (0 : OneParticle) = 0 := by
      simpa using diagonal_smul (n+1) (0 : ℂ) (0 : OneParticle)
    simp [coherent_apply, coherentCoordinate, hz, P6648.vacuumFock, lp.single_apply]

theorem coherent_source_pairing (z : OneParticle) (s : P6614.SpinTwoSource) :
    inner ℂ (coherent z) (P6648.sourceFock s) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        inner ℂ (diagonal 2 z) (P6645.sourceDegreeTwo s) := by
  rw [P6648.sourceFock, lp.inner_single_right, coherent_apply, coherentCoordinate,
    inner_smul_left]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, mul_one, Complex.conj_ofReal]

def fieldVector (hbar a : ℝ) (h : OneParticle) : OneParticle :=
  (Complex.I * ((a * Real.sqrt hbar : ℝ) : ℂ)) • h

theorem weyl_eq_displacement (hbar a : ℝ) (h : OneParticle) :
    weyl hbar a h = displacement (fieldVector hbar a h) := rfl

theorem fieldVector_norm_sq (hbar a : ℝ) (hhbar : 0 < hbar) (h : OneParticle) :
    ‖fieldVector hbar a h‖^2 = hbar * a^2 * ‖h‖^2 := by
  simp only [fieldVector, norm_smul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Real.sq_sqrt hhbar.le]
  ring

theorem weyl_vacuum (hbar a : ℝ) (hhbar : 0 < hbar) (h : OneParticle) :
    inner ℂ P6648.vacuumFock (weyl hbar a h P6648.vacuumFock) =
      (Real.exp (-(hbar*a^2*‖h‖^2)/2) : ℂ) := by
  rw [weyl_eq_displacement, ← coherent_zero, displacement_coherent,
    displacedCoherent, inner_smul_right, coherent_gram]
  simp only [displacementCoefficient, inner_zero_left, inner_zero_right,
    zero_add, sub_zero, Complex.exp_zero, mul_one]
  rw [fieldVector_norm_sq hbar a hhbar]
  exact (Complex.ofReal_exp _).symm

/-- EXACT actual finite-a degree-two cross term. No Gaussian matrix-element
field, source factorization, target response or limit is assumed. -/
theorem weyl_vacuum_source (hbar a : ℝ) (hhbar : 0 < hbar)
    (h : OneParticle) (s : P6614.SpinTwoSource) :
    inner ℂ P6648.vacuumFock (weyl hbar a h (P6648.sourceFock s)) =
      ((-hbar*a^2 / Real.sqrt 2 : ℝ) : ℂ) *
        (Real.exp (-(hbar*a^2*‖h‖^2)/2) : ℂ) *
          inner ℂ (diagonal 2 h) (P6645.sourceDegreeTwo s) := by
  rw [weyl_eq_displacement, ← ContinuousLinearMap.adjoint_inner_left,
    displacement_adjoint, ← coherent_zero, displacement_coherent,
    displacedCoherent, inner_smul_left, coherent_source_pairing]
  simp only [displacementCoefficient, add_zero, zero_add, inner_zero_right,
    sub_zero, norm_neg, Complex.star_def,
    ← Complex.exp_conj, Complex.conj_ofReal]
  rw [fieldVector_norm_sq hbar a hhbar]
  have hv : -fieldVector hbar a h =
      (-Complex.I * ((a*Real.sqrt hbar : ℝ) : ℂ)) • h := by
    simp [fieldVector, neg_smul]
  rw [hv, diagonal_smul, inner_smul_left]
  simp only [Complex.star_def, map_pow, map_mul,
    map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_pow,
    Complex.I_sq, Complex.ofReal_exp]
  have hs : (((Real.sqrt hbar : ℝ) : ℂ))^2 = (hbar : ℂ) := by
    exact_mod_cast Real.sq_sqrt hhbar.le
  push_cast
  simp only [mul_pow, hs, neg_div]
  ring

theorem weyl_adjoint (hbar a : ℝ) (h : OneParticle) :
    (weyl hbar a h).adjoint = weyl hbar (-a) h := by
  rw [weyl_eq_displacement, weyl_eq_displacement, displacement_adjoint]
  congr 1
  simp [fieldVector, neg_smul]

/-- Physical real spacetime-test profile with the original Fourier phase and
root-energy divisor. The ordinary momentum measure already contains (2π)^-3.
No extra Fourier normalization or source parameter is introduced. -/
def realTestValue (f : P6648.SpacetimeTest) (k : Space) : ℂ :=
  (∫ x : P6614.Coord, (f.value x : ℂ) *
    star (P6614.physicalPhase (P6648.onShell k) x)) / (P6645.rootEnergy k : ℂ)

/-- Real compact tests have L2 profiles by the rapid-decay/infrared argument
in §4. The fallback keeps the constructor total; the membership theorem is an
explicit unpaid FORMAL edge, never a supplied target/metric equation. -/
def realTestProfile (f : P6648.SpacetimeTest) : OneParticle := by
  classical
  exact if h : MemLp (realTestValue f) 2 momentumMeasure then h.toLp (realTestValue f) else 0

theorem realTestProfile_ae (f : P6648.SpacetimeTest)
    (h : MemLp (realTestValue f) 2 momentumMeasure) :
    (realTestProfile f : Space → ℂ) =ᵐ[momentumMeasure] realTestValue f := by
  simp only [realTestProfile, dif_pos h]
  exact MemLp.coeFn_toLp h

/-- Bounded symmetric difference; the use of the actual adjoint makes
self-adjointness independent of an unproved Weyl inverse theorem. -/
def squareDifference (hbar a : ℝ) (h : OneParticle) : Observable :=
  (1 / a^2 : ℂ) •
    ((2 : ℂ) • ContinuousLinearMap.id ℂ Fock - weyl hbar a h - (weyl hbar a h).adjoint)

def polarizedDifference (hbar a : ℝ) (f g : OneParticle) : Observable :=
  (1/4 : ℂ) • (squareDifference hbar a (f+g) - squareDifference hbar a (f-g))

def vacuumValue (A : Observable) : ℝ := (inner ℂ P6648.vacuumFock (A P6648.vacuumFock)).re

def center (A : Observable) : Observable :=
  A - (vacuumValue A : ℂ) • ContinuousLinearMap.id ℂ Fock

theorem center_vacuum_source (A : Observable) (s : P6614.SpinTwoSource) :
    inner ℂ P6648.vacuumFock (center A (P6648.sourceFock s)) =
      inner ℂ P6648.vacuumFock (A (P6648.sourceFock s)) := by
  simp only [center, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right,
    P6648.vacuum_source_orthogonal, mul_zero, sub_zero]

/-- Literal SAME-source bounded quadratic cross term, before any CK test,
spacetime limit, native consumer, or metric response is selected. -/
theorem squareDifference_vacuum_source (hbar a : ℝ) (hhbar : 0 < hbar)
    (ha : a ≠ 0) (h : OneParticle) (s : P6614.SpinTwoSource) :
    inner ℂ P6648.vacuumFock
        (center (squareDifference hbar a h) (P6648.sourceFock s)) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ) *
        (Real.exp (-(hbar*a^2*‖h‖^2)/2) : ℂ) *
          inner ℂ (diagonal 2 h) (P6645.sourceDegreeTwo s) := by
  rw [center_vacuum_source]
  simp only [squareDifference, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    inner_smul_right, inner_sub_right, P6648.vacuum_source_orthogonal,
    mul_zero, zero_sub]
  rw [weyl_adjoint, weyl_vacuum_source hbar a hhbar,
    weyl_vacuum_source hbar (-a) hhbar]
  simp only [neg_sq]
  have hr : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hrc : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast hr
  have har : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hsr : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one]
  have hc : (2 : ℂ) / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    apply (div_eq_iff hsr).mpr
    simpa only [pow_two] using hrc.symm
  have hcoef : (1/(a : ℂ)^2) *
      (2*((hbar : ℂ)*(a : ℂ)^2/(Real.sqrt 2 : ℂ))) =
        (Real.sqrt 2 : ℂ)*(hbar : ℂ) := by
    calc
      _ = (2/(Real.sqrt 2 : ℂ))*(hbar : ℂ) := by
        field_simp [har, hsr]
        <;> ring
      _ = _ := by rw [hc]
  calc
    _ = ((1/(a : ℂ)^2)*(2*((hbar : ℂ)*(a : ℂ)^2/(Real.sqrt 2 : ℂ)))) *
        (Real.exp (-(hbar*a^2*‖h‖^2)/2) : ℂ) *
          inner ℂ (diagonal 2 h) (P6645.sourceDegreeTwo s) := by ring
    _ = _ := by rw [hcoef]

theorem diagonal_norm (n : ℕ) (h : OneParticle) : ‖diagonal n h‖ = ‖h‖^n := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), diagonal_inner, inner_self_eq_norm_sq_to_K]
  change Real.sqrt ((((‖h‖ : ℂ)^2)^n).re) = ‖h‖^n
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hp : (‖h‖^2)^n = (‖h‖^n)^2 := by
    calc
      _ = ‖h‖^(2*n) := (pow_mul ‖h‖ 2 n).symm
      _ = ‖h‖^(n*2) := by rw [Nat.mul_comm 2 n]
      _ = _ := pow_mul ‖h‖ n 2
  rw [hp, Real.sqrt_sq (pow_nonneg (norm_nonneg h) n)]

theorem actual_pair_diagonal_bound (s : P6614.SpinTwoSource) (h : OneParticle) :
    ‖inner ℂ (diagonal 2 h) (P6645.sourceDegreeTwo s)‖ ≤ ‖h‖^2 := by
  have hb := norm_inner_le_norm (𝕜 := ℂ) (diagonal 2 h) (P6645.sourceDegreeTwo s)
  simpa only [diagonal_norm, P6645.sourceDegreeTwo_norm, mul_one] using hb

theorem gaussian_damping_bound (t : ℝ) (ht : 0 ≤ t) :
    |Real.exp (-t)-1| ≤ t := by
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hl := Real.add_one_le_exp (-t)
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

private theorem actual_annihilate_zero (h : OneParticle) (x : symmetricPower 0) :
    annihilateFinite h (DFinsupp.single 0 x) = 0 := by
  simp [annihilateFinite, lowerDegree, DFinsupp.lsum_single]

private theorem actual_annihilate_succ (h : OneParticle) (n : ℕ)
    (x : symmetricPower (n+1)) :
    annihilateFinite h (DFinsupp.single (n+1) x) =
      DFinsupp.single n (annihilateDegree n h x) := by
  simp only [annihilateFinite, DFinsupp.lsum_single, lowerDegree,
    LinearMap.comp_apply, DFinsupp.lsingle_apply, ContinuousLinearMap.coe_coe]

/-- The Gaussian square is pinned to the ACTUAL P6648 normal ordered form,
including its sqrt(hbar), sqrt(2) and existing root-energy conventions. -/
theorem actual_wick_diagonal_cross (hbar : ℝ) (hhbar : 0 < hbar)
    (h : OneParticle) (s : P6614.SpinTwoSource) :
    P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ) *
        inner ℂ (diagonal 2 h) (P6645.sourceDegreeTwo s) := by
  have hcreate : createDegree 1 h (createDegree 0 h P6645.vacuumDegree) =
      (Real.sqrt 2 : ℂ) • diagonal 2 h := by
    delta P6645.vacuumDegree
    rw [ActualQuadraticFieldLaw.create_sym]
    norm_num only [Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_smul]
    rw [ActualQuadraticFieldLaw.create_sym]
    norm_num only [Nat.cast_one, one_add_one_eq_two]
    congr 1
  have hcore : P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s) =
      (hbar : ℂ) * inner ℂ P6645.vacuumDegree
        (annihilateDegree 0 h (annihilateDegree 1 h (P6645.sourceDegreeTwo s))) := by
    simp only [P6648.wickQuadratic, P6648.field_normalization hbar hhbar,
      P6648.vacuumFinite, P6648.sourceFinite, actual_annihilate_zero,
      actual_annihilate_succ, map_zero, finiteEmbedding,
      DFinsupp.lsum_single, lp.lsingle_apply, lp.inner_single_left,
      lp.single_apply, Pi.single_eq_same, inner_zero_left, inner_zero_right,
      add_zero]
  rw [hcore]
  delta annihilateDegree
  rw [ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, hcreate, inner_smul_left]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

theorem squareDifference_actual_wick_return (hbar a : ℝ) (hhbar : 0 < hbar)
    (ha : a ≠ 0) (h : OneParticle) (s : P6614.SpinTwoSource) :
    inner ℂ P6648.vacuumFock
        (center (squareDifference hbar a h) (P6648.sourceFock s)) =
      (Real.exp (-(hbar*a^2*‖h‖^2)/2) : ℂ) *
        P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s) := by
  rw [squareDifference_vacuum_source hbar a hhbar ha,
    actual_wick_diagonal_cross hbar hhbar]
  ring

/-- Actual source cross convergence; the limit value is the existing actual
Wick form, never a new desired response field. -/
theorem squareDifference_actual_wick_tendsto (hbar : ℝ) (hhbar : 0 < hbar)
    (h : OneParticle) (s : P6614.SpinTwoSource) (a : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => inner ℂ P6648.vacuumFock
      (center (squareDifference hbar (a n) h) (P6648.sourceFock s))) atTop
        (𝓝 (P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s))) := by
  have hp : Tendsto (fun n => -(hbar*(a n)^2*‖h‖^2)/2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
      neg_zero, zero_div] using
        ((((ht.pow 2).const_mul hbar).mul_const (‖h‖^2)).neg.div_const 2)
  have he := (Real.continuous_exp.continuousAt.tendsto.comp hp)
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp he
  have hw := hc.mul_const
    (P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s))
  convert hw using 1
  · funext n
    exact squareDifference_actual_wick_return hbar (a n) hhbar (ha n) h s
  · simp

theorem actual_wick_diagonal_bound (hbar : ℝ) (hhbar : 0 < hbar)
    (h : OneParticle) (s : P6614.SpinTwoSource) :
    ‖P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s)‖ ≤
      Real.sqrt 2*hbar*‖h‖^2 := by
  rw [actual_wick_diagonal_cross hbar hhbar, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hhbar.le)]
  exact mul_le_mul_of_nonneg_left (actual_pair_diagonal_bound s h)
    (mul_nonneg (Real.sqrt_nonneg _) hhbar.le)

/-- Quantitative law UNIFORM over the entire original admitted source family.
The profile may vary at each stage; its explicit fourth norm pays that loss. -/
theorem squareDifference_actual_wick_error (hbar a : ℝ) (hhbar : 0 < hbar)
    (ha : a ≠ 0) (h : OneParticle) (s : P6614.SpinTwoSource) :
    ‖inner ℂ P6648.vacuumFock
        (center (squareDifference hbar a h) (P6648.sourceFock s)) -
          P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s)‖ ≤
      (Real.sqrt 2/2)*hbar^2*a^2*‖h‖^4 := by
  let t := hbar*a^2*‖h‖^2/2
  let z := P6648.wickQuadratic hbar h h P6648.vacuumFinite (P6648.sourceFinite s)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have he : ‖(Real.exp (-t) : ℂ)-1‖ ≤ t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact gaussian_damping_bound t ht
  have hz : ‖z‖ ≤ Real.sqrt 2*hbar*‖h‖^2 := actual_wick_diagonal_bound hbar hhbar h s
  rw [squareDifference_actual_wick_return hbar a hhbar ha, neg_div]
  change ‖(Real.exp (-t) : ℂ)*z-z‖ ≤ _
  rw [show (Real.exp (-t) : ℂ)*z-z = ((Real.exp (-t) : ℂ)-1)*z by ring,
    norm_mul]
  calc
    _ ≤ t*(Real.sqrt 2*hbar*‖h‖^2) :=
      mul_le_mul he hz (norm_nonneg _) ht
    _ = _ := by dsimp [t]; ring

theorem squareDifference_selfAdjoint (hbar a : ℝ) (h : OneParticle) :
    IsSelfAdjoint (squareDifference hbar a h) := by
  change star ((1 / a^2 : ℂ) •
      ((2 : ℂ) • (1 : Observable) - weyl hbar a h - star (weyl hbar a h))) =
    (1 / a^2 : ℂ) •
      ((2 : ℂ) • (1 : Observable) - weyl hbar a h - star (weyl hbar a h))
  simp only [star_smul, star_sub, star_star, star_one, Complex.star_def,
    map_div₀, map_pow, map_one, Complex.conj_ofReal, Complex.conj_ofNat]
  abel

theorem polarizedDifference_selfAdjoint (hbar a : ℝ) (f g : OneParticle) :
    IsSelfAdjoint (polarizedDifference hbar a f g) := by
  change star (polarizedDifference hbar a f g) = polarizedDifference hbar a f g
  have hp : star (squareDifference hbar a (f+g)) = squareDifference hbar a (f+g) :=
    squareDifference_selfAdjoint hbar a (f+g)
  have hm : star (squareDifference hbar a (f-g)) = squareDifference hbar a (f-g) :=
    squareDifference_selfAdjoint hbar a (f-g)
  simp only [polarizedDifference, star_smul, star_sub, hp, hm,
    Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]

theorem center_selfAdjoint (A : Observable) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (center A) := by
  have hs : star A = A := hA
  change star (A - (vacuumValue A : ℂ) • (1 : Observable)) =
    A - (vacuumValue A : ℂ) • (1 : Observable)
  simp only [star_sub, star_smul, star_one, hs, Complex.star_def, Complex.conj_ofReal]

theorem center_vacuum_real (A : Observable) : vacuumValue (center A) = 0 := by
  have hn : inner ℂ P6648.vacuumFock P6648.vacuumFock = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, P6648.vacuumFock_norm]
    norm_num
  simp only [vacuumValue, center, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_right, inner_smul_right, hn, mul_one, Complex.sub_re,
    Complex.ofReal_re, sub_self]

theorem center_vacuum (A : Observable) (hA : IsSelfAdjoint A) :
    inner ℂ P6648.vacuumFock (center A P6648.vacuumFock) = 0 := by
  have hn : inner ℂ P6648.vacuumFock P6648.vacuumFock = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, P6648.vacuumFock_norm]
    norm_num
  have hr : (vacuumValue A : ℂ) =
      inner ℂ P6648.vacuumFock (A P6648.vacuumFock) :=
    hA.isSymmetric.coe_re_inner_self_apply P6648.vacuumFock
  simp only [center, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, hn, mul_one, hr,
    sub_self]

/-- A finite quadrature datum, frozen before choosing a source. It contains
only two actual one-particle profiles and a real quadrature/stress coefficient. -/
structure QuadraticTerm where
  coefficient : ℝ
  left : OneParticle
  right : OneParticle

def rawPacket (hbar a : ℝ) (terms : List QuadraticTerm) : Observable :=
  (terms.map (fun q => (q.coefficient : ℂ) •
    polarizedDifference hbar a q.left q.right)).sum

def boundedPacket (hbar a : ℝ) (terms : List QuadraticTerm) : Observable :=
  center (rawPacket hbar a terms)

theorem rawPacket_selfAdjoint (hbar a : ℝ) (terms : List QuadraticTerm) :
    IsSelfAdjoint (rawPacket hbar a terms) := by
  change star (rawPacket hbar a terms) = rawPacket hbar a terms
  induction terms with
  | nil => simp only [rawPacket, List.map_nil, List.sum_nil, star_zero]
  | cons q qs ih =>
    have hq : star (polarizedDifference hbar a q.left q.right) =
        polarizedDifference hbar a q.left q.right :=
      polarizedDifference_selfAdjoint hbar a q.left q.right
    change star ((q.coefficient : ℂ) • polarizedDifference hbar a q.left q.right +
      rawPacket hbar a qs) =
        (q.coefficient : ℂ) • polarizedDifference hbar a q.left q.right + rawPacket hbar a qs
    simp only [star_add, star_smul, hq, ih, Complex.star_def, Complex.conj_ofReal]

theorem boundedPacket_selfAdjoint (hbar a : ℝ) (terms : List QuadraticTerm) :
    IsSelfAdjoint (boundedPacket hbar a terms) :=
  center_selfAdjoint _ (rawPacket_selfAdjoint hbar a terms)

theorem boundedPacket_vacuum_real (hbar a : ℝ) (terms : List QuadraticTerm) :
    vacuumValue (boundedPacket hbar a terms) = 0 := center_vacuum_real _

theorem boundedPacket_vacuum (hbar a : ℝ) (terms : List QuadraticTerm) :
    inner ℂ P6648.vacuumFock
      (boundedPacket hbar a terms P6648.vacuumFock) = 0 :=
  center_vacuum _ (rawPacket_selfAdjoint hbar a terms)

/-- The source-free fourth-moment budget used by the analytic damping bound. -/
def fourthBudget (terms : List QuadraticTerm) : ℝ :=
  (terms.map (fun q => |q.coefficient| *
    (‖q.left+q.right‖^4 + ‖q.left-q.right‖^4))).sum

def differenceStep (hbar : ℝ) (d : ℕ) (terms : List QuadraticTerm) : ℝ :=
  1 / (((d : ℝ)+1) * (1+|hbar|) * (1+fourthBudget terms))

theorem fourthBudget_nonneg (terms : List QuadraticTerm) : 0 ≤ fourthBudget terms := by
  induction terms with
  | nil => simp [fourthBudget]
  | cons q qs ih =>
    simp only [fourthBudget, List.map_cons, List.sum_cons] at *
    positivity

theorem differenceStep_pos (hbar : ℝ) (d : ℕ) (terms : List QuadraticTerm) :
    0 < differenceStep hbar d terms := by
  have h := fourthBudget_nonneg terms
  unfold differenceStep
  positivity

/-- Actual all-source applicability of the exhausting annuli. -/
theorem source_support_in_later_annulus (s : P6614.SpinTwoSource)
    (d : ℕ) (hd : P6648.sourceAnnulus s ≤ d) (u : Space × Space)
    (hu : P6645.weightedSource s u ≠ 0) :
    u.1 ∈ P6648.annulus d ∧ u.2 ∈ P6648.annulus d := by
  have hs := P6648.sourceAnnulus_support s u hu
  exact ⟨P6648.annulus_mono hd hs.1, P6648.annulus_mono hd hs.2⟩

theorem source_support_eventually (s : P6614.SpinTwoSource) :
    ∀ᶠ d : ℕ in atTop, ∀ u : Space × Space,
      P6645.weightedSource s u ≠ 0 →
        u.1 ∈ P6648.annulus d ∧ u.2 ∈ P6648.annulus d := by
  filter_upwards [eventually_ge_atTop (P6648.sourceAnnulus s)] with d hd
  intro u hu
  exact source_support_in_later_annulus s d hd u hu

end SixBirdsQGGR.Continuum.P6716

end
