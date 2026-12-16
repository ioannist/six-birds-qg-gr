import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualMasslessFockWick
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-! P6648 complete SOURCE PROPOSAL, not a compiler receipt. Its P6645
source-admission dependency is ROOT-qualified by the P6650 receipt. This module uses the actual
single-species Fock and finite-core ladders, constructs a common dense
annular-profile/source-pair form domain, and returns the improved-stress
first-variation distribution to the ORIGINAL pointwise smooth stress density.
No point stress operator or all-domain pointwise smoothness is asserted. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open UniformSpace
open scoped ENNReal NNReal TensorProduct InnerProductSpace Topology BigOperators ContDiff

namespace SixBirdsQGGR.Continuum.P6648
open SixBirdsQGGR.Literature
open ActualPhysicalSourceKernel
open ActualFiniteModeFockIdentification hiding OneParticle
open DimensionIndependentPhysicalSectors hiding finiteEmbedding

private theorem complex_star_real (a : ℝ) : star (a : ℂ) = (a : ℂ) := by
  exact Complex.conj_ofReal a
private theorem complex_star_I : star Complex.I = -Complex.I := by
  exact Complex.conj_I
private theorem complex_star_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) : star (inner ℂ u v) = inner ℂ v u := by
  exact inner_conj_symm v u
private theorem complex_star_re (z : ℂ) : (star z).re = z.re := by
  exact Complex.conj_re z
private theorem complex_star_integral (F : P6614.Coord → ℂ) :
    star (∫ x : P6614.Coord, F x) = ∫ x : P6614.Coord, star (F x) := by
  exact (integral_conj (𝕜 := ℂ)).symm

private theorem local_sign_none : P6614.sign none = -1 := rfl
private theorem local_sign_some (i : Fin 3) : P6614.sign (some i) = 1 := rfl
private theorem local_total_none (u : Space × Space) :
    P6624.totalMomentum u none = ‖u.1‖+‖u.2‖ := rfl
private theorem local_total_some (u : Space × Space) (i : Fin 3) :
    P6624.totalMomentum u (some i) = u.1 i+u.2 i := rfl

private def local_total_map (u : Space × Space) : P6614.Coord
  | none => ‖u.1‖+‖u.2‖
  | some i => u.1 i+u.2 i
private theorem actual_total_map_equal : P6624.totalMomentum = local_total_map := by
  funext u i
  cases i <;> rfl

attribute [local irreducible] P6624.totalMomentum

def vacuumFinite : FiniteFock := DFinsupp.single 0 P6645.vacuumDegree
def sourceFinite (s : P6614.SpinTwoSource) : FiniteFock :=
  DFinsupp.single 2 (P6645.sourceDegreeTwo s)
def vacuumFock : SymmetricFock := lp.single 2 0 P6645.vacuumDegree
def sourceFock (s : P6614.SpinTwoSource) : SymmetricFock :=
  lp.single 2 2 (P6645.sourceDegreeTwo s)

theorem vacuumFinite_embedding : finiteEmbedding vacuumFinite = vacuumFock := by
  simp only [vacuumFinite, vacuumFock, finiteEmbedding, DFinsupp.lsum_single, lp.lsingle_apply]
theorem sourceFinite_embedding (s : P6614.SpinTwoSource) :
    finiteEmbedding (sourceFinite s) = sourceFock s := by
  simp only [sourceFinite, sourceFock, finiteEmbedding, DFinsupp.lsum_single, lp.lsingle_apply]

private theorem vacuumDegree_norm : ‖P6645.vacuumDegree‖ = 1 := by
  change ‖symTensor 0 (fun i : Fin 0 => Fin.elim0 i)‖ = 1
  have hi : inner ℂ (symTensor 0 (fun i : Fin 0 => Fin.elim0 i))
      (symTensor 0 (fun i : Fin 0 => Fin.elim0 i)) = 1 := by
    simp only [symTensor, Nat.factorial_zero, Nat.cast_one, one_div_one,
      one_smul, Fintype.sum_unique, complete_pure_inner, Finset.univ_eq_empty,
      Finset.prod_empty]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hi]
  norm_num

theorem vacuumFock_norm : ‖vacuumFock‖ = 1 := by
  rw [vacuumFock, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), vacuumDegree_norm]
theorem sourceFock_norm (s : P6614.SpinTwoSource) : ‖sourceFock s‖ = 1 := by
  rw [sourceFock, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), P6645.sourceDegreeTwo_norm]
theorem vacuum_source_orthogonal (s : P6614.SpinTwoSource) :
    inner ℂ vacuumFock (sourceFock s) = 0 := by
  simp [vacuumFock, sourceFock, lp.inner_single_left, lp.single_apply]

def normalization (e : ℝ) : ℝ := 1 / Real.sqrt (1+e^2)
def stateFinite (s : P6614.SpinTwoSource) (e : ℝ) : FiniteFock :=
  (normalization e : ℂ) • (vacuumFinite + (e : ℂ) • sourceFinite s)
def stateFock (s : P6614.SpinTwoSource) (e : ℝ) : SymmetricFock :=
  (normalization e : ℂ) • (vacuumFock + (e : ℂ) • sourceFock s)

theorem stateFinite_embedding (s : P6614.SpinTwoSource) (e : ℝ) :
    finiteEmbedding (stateFinite s e) = stateFock s e := by
  simp only [stateFinite, stateFock, map_smul, map_add,
    vacuumFinite_embedding, sourceFinite_embedding]

theorem stateFock_norm (s : P6614.SpinTwoSource) (e : ℝ) : ‖stateFock s e‖ = 1 := by
  have he : 0 < 1+e^2 := by positivity
  have hz : RCLike.re (0 : ℂ) = 0 := rfl
  have hn : ‖vacuumFock + (e : ℂ) • sourceFock s‖^2 = 1+e^2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, vacuum_source_orthogonal, mul_zero,
      hz, norm_smul, vacuumFock_norm, sourceFock_norm]
    simp only [Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs, one_pow]
    ring
  have hs : ‖stateFock s e‖^2 = 1 := by
    simp only [stateFock, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hn]
    unfold normalization
    rw [one_div_pow, Real.sq_sqrt he.le]
    field_simp [he.ne']
  nlinarith [norm_nonneg (stateFock s e)]

theorem stateFock_smooth (s : P6614.SpinTwoSource) : ContDiff ℝ ∞ (stateFock s) := by
  have hn : ContDiff ℝ ∞ normalization := by
    have hp : ContDiff ℝ ∞ (fun e : ℝ => 1+e^2) :=
      contDiff_const.add (contDiff_id.pow 2)
    have hs : ContDiff ℝ ∞ (fun e : ℝ => Real.sqrt (1+e^2)) :=
      hp.sqrt (fun e => (show 0 < 1+e^2 by positivity).ne')
    change ContDiff ℝ ∞ (fun e : ℝ => 1 / Real.sqrt (1+e^2))
    simpa only [one_div] using
      hs.inv (fun e => (Real.sqrt_pos.mpr (show 0 < 1+e^2 by positivity)).ne')
  have hc : ContDiff ℝ ∞ (fun e : ℝ => (normalization e : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hn
  have hi : ContDiff ℝ ∞ (fun e : ℝ => (e : ℂ)) := Complex.ofRealCLM.contDiff
  exact hc.smul (contDiff_const.add (hi.smul contDiff_const))

private theorem normalization_derivative : HasDerivAt normalization 0 0 := by
  have hp : HasDerivAt (fun e : ℝ => 1+e^2) 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) 1).add ((hasDerivAt_id (0 : ℝ)).pow 2) using 1 <;> norm_num
  have h := (hp.sqrt (by norm_num)).inv (by norm_num)
  unfold normalization
  simp only [one_div]
  convert h using 1 <;> norm_num

theorem stateFock_first_jet (s : P6614.SpinTwoSource) :
    HasDerivAt (stateFock s) (sourceFock s) 0 := by
  have hn := normalization_derivative.ofReal_comp
  have hi := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hv := (hasDerivAt_const (0 : ℝ) vacuumFock).add (hi.smul_const (sourceFock s))
  have h := hn.smul hv
  convert h using 1 <;> norm_num [normalization]

/- Actual finite-core annihilators; their all-degree commutation is the
checked single-species degree law lifted through the actual DFinsupp core. -/
private theorem annihilate_single_zero (h : OneParticle) (x : symmetricPower 0) :
    annihilateFinite h (DFinsupp.single 0 x) = 0 := by
  simp [annihilateFinite, lowerDegree, DFinsupp.lsum_single]
private theorem annihilate_single_succ (h : OneParticle) (n : ℕ) (x : symmetricPower (n+1)) :
    annihilateFinite h (DFinsupp.single (n+1) x) =
      DFinsupp.single n (annihilateDegree n h x) := by
  simp only [annihilateFinite, DFinsupp.lsum_single, lowerDegree,
    LinearMap.comp_apply, DFinsupp.lsingle_apply, ContinuousLinearMap.coe_coe]

theorem annihilateFinite_commute (f g : OneParticle) :
    (annihilateFinite f).comp (annihilateFinite g) =
      (annihilateFinite g).comp (annihilateFinite f) := by
  apply DFinsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro x
  cases n with
  | zero => simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply,
      annihilate_single_zero, map_zero]
  | succ n =>
    cases n with
    | zero => simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply,
        annihilate_single_succ, annihilate_single_zero]
    | succ n =>
      simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, annihilate_single_succ]
      have h := congrArg (fun L : symmetricPower (n+2) →L[ℂ] symmetricPower n => L x)
        (ActualQuadraticFieldLaw.annihilate_annihilate_degree n f g)
      exact congrArg (fun y : symmetricPower n => (DFinsupp.single n y : FiniteFock)) h

/- A fixed support predicate, independent of the stress/readout. The common
domain below must earn this predicate on its concrete compact generators. -/
def agreesOn (A : Set Space) (f g : OneParticle) : Prop :=
  ∀ᵐ k ∂momentumMeasure, k ∈ A → f k = g k
def localized (A : Set Space) (v : FiniteFock) : Prop :=
  ∀ f g : OneParticle, agreesOn A f g → annihilateFinite f v = annihilateFinite g v

theorem localized_zero (A : Set Space) : localized A 0 := by
  intro f g h
  simp only [map_zero]
theorem localized_add {A : Set Space} {u v : FiniteFock}
    (hu : localized A u) (hv : localized A v) : localized A (u+v) := by
  intro f g h
  rw [map_add, map_add, hu f g h, hv f g h]
theorem localized_smul {A : Set Space} {v : FiniteFock}
    (hv : localized A v) (a : ℂ) : localized A (a • v) := by
  intro f g h
  rw [map_smul, map_smul, hv f g h]
theorem localized_mono {A B : Set Space} (hAB : A ⊆ B) {v : FiniteFock}
    (hv : localized A v) : localized B v := by
  intro f g h
  apply hv f g
  filter_upwards [h] with k hk hA
  exact hk (hAB hA)

private theorem double_annihilator_agree {A : Set Space} {v : FiniteFock}
    (hv : localized A v) {f f' g g' : OneParticle}
    (hf : agreesOn A f f') (hg : agreesOn A g g') :
    annihilateFinite f (annihilateFinite g v) =
      annihilateFinite f' (annihilateFinite g' v) := by
  have hc (a b : OneParticle) : annihilateFinite a (annihilateFinite b v) =
      annihilateFinite b (annihilateFinite a v) := by
    exact congrArg (fun L : FiniteFock →ₗ[ℂ] FiniteFock => L v) (annihilateFinite_commute a b)
  calc
    _ = annihilateFinite f (annihilateFinite g' v) := by rw [hv g g' hg]
    _ = annihilateFinite g' (annihilateFinite f v) := hc _ _
    _ = annihilateFinite g' (annihilateFinite f' v) := by rw [hv f f' hf]
    _ = _ := hc _ _

/-- Normal-ordered quadratic form, defined from the actual annihilators,
their actual Fock embedding and adjoint pairing BEFORE any stress readout. -/
def wickQuadratic (hbar : ℝ) (f g : OneParticle) (u v : FiniteFock) : ℂ :=
  (Real.sqrt hbar : ℂ)^2 *
    (inner ℂ (finiteEmbedding u)
        (finiteEmbedding (annihilateFinite f (annihilateFinite g v))) +
      inner ℂ (finiteEmbedding (annihilateFinite f (annihilateFinite g u)))
        (finiteEmbedding v) +
      inner ℂ (finiteEmbedding (annihilateFinite f u))
        (finiteEmbedding (annihilateFinite g v)) +
      inner ℂ (finiteEmbedding (annihilateFinite g u))
        (finiteEmbedding (annihilateFinite f v)))

theorem wickQuadratic_hermitian (hbar : ℝ) (f g : OneParticle) (u v : FiniteFock) :
    star (wickQuadratic hbar f g v u) = wickQuadratic hbar f g u v := by
  simp only [wickQuadratic, star_mul', star_pow, star_add, Complex.star_def, Complex.conj_ofReal,
    inner_conj_symm]
  ring

theorem field_normalization (hbar : ℝ) (hhbar : 0 < hbar) : (Real.sqrt hbar : ℂ)^2 = (hbar : ℂ) := by
  exact_mod_cast Real.sq_sqrt hhbar.le

theorem wickQuadratic_symmetric (hbar : ℝ) (f g : OneParticle) (u v : FiniteFock) :
    wickQuadratic hbar f g u v = wickQuadratic hbar g f u v := by
  have hc (w : FiniteFock) : annihilateFinite f (annihilateFinite g w) =
      annihilateFinite g (annihilateFinite f w) :=
    congrArg (fun L : FiniteFock →ₗ[ℂ] FiniteFock => L w) (annihilateFinite_commute f g)
  unfold wickQuadratic
  rw [hc u, hc v]
  ring

def cutoffField (hbar : ℝ) (f : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  (Real.sqrt hbar : ℂ) • (annihilateFinite f + createFinite f)
def normalOrderedProduct (hbar : ℝ) (f g : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  (Real.sqrt hbar : ℂ)^2 •
    ((annihilateFinite f).comp (annihilateFinite g) +
      (createFinite f).comp (createFinite g) +
      (createFinite f).comp (annihilateFinite g) +
      (createFinite g).comp (annihilateFinite f))

theorem wickQuadratic_local {A : Set Space} {u v : FiniteFock}
    (hu : localized A u) (hv : localized A v) (hbar : ℝ)
    {f f' g g' : OneParticle} (hf : agreesOn A f f') (hg : agreesOn A g g') :
    wickQuadratic hbar f g u v = wickQuadratic hbar f' g' u v := by
  have huv := double_annihilator_agree hv hf hg
  have huu := double_annihilator_agree hu hf hg
  have huf := hu f f' hf
  have hvf := hv f f' hf
  have hug := hu g g' hg
  have hvg := hv g g' hg
  exact congrArg (fun z : ℂ => (Real.sqrt hbar : ℂ)^2 * z)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (congrArg (fun z : FiniteFock => inner ℂ (finiteEmbedding u) (finiteEmbedding z)) huv)
          (congrArg (fun z : FiniteFock => inner ℂ (finiteEmbedding z) (finiteEmbedding v)) huu))
        (congrArg₂ (fun a b : FiniteFock => inner ℂ (finiteEmbedding a) (finiteEmbedding b)) huf hvg))
      (congrArg₂ (fun a b : FiniteFock => inner ℂ (finiteEmbedding a) (finiteEmbedding b)) hug hvf))

def annulus (N : ℕ) : Set Space :=
  {k | 1/((N : ℝ)+1) ≤ ‖k‖ ∧ ‖k‖ ≤ (N : ℝ)+1}

theorem annulus_mono {N M : ℕ} (h : N ≤ M) : annulus N ⊆ annulus M := by
  intro k hk
  have hn : 0 < (N : ℝ)+1 := by positivity
  have hnm : (N : ℝ)+1 ≤ (M : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ h
  exact ⟨(one_div_le_one_div_of_le hn hnm).trans hk.1, hk.2.trans hnm⟩

private theorem annulus_closed (N : ℕ) : IsClosed (annulus N) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
private theorem annulus_measurable (N : ℕ) : MeasurableSet (annulus N) :=
  (annulus_closed N).measurableSet
private theorem annulus_compact (N : ℕ) : IsCompact (annulus N) := by
  apply (isCompact_closedBall (0 : Space) ((N : ℝ)+1)).of_isClosed_subset (annulus_closed N)
  intro k hk
  simpa only [Metric.mem_closedBall, dist_zero_right] using hk.2
private theorem annulus_nonzero {N : ℕ} {k : Space} (hk : k ∈ annulus N) : k ≠ 0 := by
  intro h
  have hp : 0 < 1/((N : ℝ)+1) := by positivity
  have hb : 1/((N : ℝ)+1) ≤ ‖k‖ := hk.1
  rw [h, norm_zero] at hb
  linarith

private theorem total_denominator (u : Space × Space) :
    P6614.waveDenominator (P6624.totalMomentum u) =
      (‖u.1‖+‖u.2‖)^2-‖u.1+u.2‖^2 := by
  rw [actual_total_map_equal]
  unfold P6614.waveDenominator local_total_map
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply]

private theorem pair_denominator_upper (u : Space × Space) :
    P6614.waveDenominator (P6624.totalMomentum u) ≤ 4*‖u.1‖*‖u.2‖ := by
  rw [total_denominator]
  have h := abs_le.mp (abs_real_inner_le_norm u.1 u.2)
  have hn := norm_add_sq_real u.1 u.2
  nlinarith [h.1]

/-- The original compact timelike chi earns an annular source support;
this is not a new selected-source or energy-domain hypothesis. -/
theorem source_annulus_exists (s : P6614.SpinTwoSource) :
    ∃ N : ℕ, ∀ u : Space × Space, P6624.pairSource s u ≠ 0 →
      u.1 ∈ annulus N ∧ u.2 ∈ annulus N := by
  obtain ⟨P0, hP0⟩ := s.nonzero
  have hne : (tsupport s.chi).Nonempty := ⟨P0, subset_tsupport s.chi hP0⟩
  have hD : Continuous P6614.waveDenominator := by unfold P6614.waveDenominator; fun_prop (maxSteps := 500)
  obtain ⟨Q, hQ, hmin⟩ := s.compact.exists_isMinOn hne hD.continuousOn
  let delta := P6614.waveDenominator Q
  have hd : 0 < delta := (s.timelike Q hQ).2
  obtain ⟨B, hB⟩ := s.compact.exists_bound_of_continuousOn
    (continuous_apply (none : P6614.Index)).continuousOn
  let E := |B|+1
  have hE : 0 < E := by dsimp [E]; positivity
  let eps := delta/(4*E)
  have heps : 0 < eps := div_pos hd (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max E (1/eps))
  have hNE : E ≤ (N : ℝ)+1 := by linarith [le_max_left E (1/eps)]
  have hNi : 1/eps ≤ (N : ℝ)+1 := by linarith [le_max_right E (1/eps)]
  have hNp : 0 < (N : ℝ)+1 := by positivity
  have hsmall : 1/((N : ℝ)+1) ≤ eps := by
    apply (div_le_iff₀ hNp).mpr
    have hm := (div_le_iff₀ heps).mp hNi
    nlinarith
  refine ⟨N, ?_⟩
  intro u hu
  have hc : s.chi (P6624.totalMomentum u) ≠ 0 := by
    intro h
    exact hu (by simp [P6624.pairSource, h])
  have hs : P6624.totalMomentum u ∈ tsupport s.chi := subset_tsupport s.chi hc
  have he := hB (P6624.totalMomentum u) hs
  have hsum : ‖u.1‖+‖u.2‖ ≤ E := by
    have hb : ‖u.1‖+‖u.2‖ ≤ B := by
      simpa only [local_total_none, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using he
    dsimp [E]
    linarith [le_abs_self B]
  have hk : ‖u.1‖ ≤ E := by linarith [norm_nonneg u.2]
  have hp : ‖u.2‖ ≤ E := by linarith [norm_nonneg u.1]
  have hlow : delta ≤ 4*‖u.1‖*‖u.2‖ := (hmin hs).trans (pair_denominator_upper u)
  have hklo : eps ≤ ‖u.1‖ := by
    dsimp [eps]
    apply (div_le_iff₀ (show 0 < 4*E by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg u.1)]
  have hplo : eps ≤ ‖u.2‖ := by
    dsimp [eps]
    apply (div_le_iff₀ (show 0 < 4*E by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hk (norm_nonneg u.2)]
  exact ⟨⟨hsmall.trans hklo, hk.trans hNE⟩, ⟨hsmall.trans hplo, hp.trans hNE⟩⟩

def sourceAnnulus (s : P6614.SpinTwoSource) : ℕ := Classical.choose (source_annulus_exists s)
theorem sourceAnnulus_support (s : P6614.SpinTwoSource) (u : Space × Space)
    (hu : P6645.weightedSource s u ≠ 0) :
    u.1 ∈ annulus (sourceAnnulus s) ∧ u.2 ∈ annulus (sourceAnnulus s) := by
  apply Classical.choose_spec (source_annulus_exists s) u
  intro h
  exact hu (by simp [P6645.weightedSource, h])

def supported (N : ℕ) (f : OneParticle) : Prop :=
  ∀ᵐ k ∂momentumMeasure, k ∉ annulus N → f k = 0

private theorem inner_local {N : ℕ} {f g p : OneParticle}
    (hp : supported N p) (hfg : agreesOn (annulus N) f g) :
    inner ℂ f p = inner ℂ g p := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp, hfg] with k hk he
  by_cases hA : k ∈ annulus N
  · rw [he hA]
  · simp only [hk hA, inner_zero_right]

private theorem pure_localized (N n : ℕ) (p : Fin n → OneParticle)
    (hp : ∀ i, supported N (p i)) :
    localized (annulus N) (DFinsupp.single n (ActualQuadraticFieldLaw.symVector p)) := by
  intro f g hfg
  cases n with
  | zero => simp only [annihilate_single_zero]
  | succ n =>
    rw [annihilate_single_succ, annihilate_single_succ,
      ActualQuadraticFieldLaw.annihilate_sym, ActualQuadraticFieldLaw.annihilate_sym]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_local (hp i) hfg]

private theorem create_zero_vacuum (p : Fin 1 → OneParticle) :
    createDegree 0 (p 0) P6645.vacuumDegree = ActualQuadraticFieldLaw.symVector p := by
  unfold P6645.vacuumDegree
  rw [ActualQuadraticFieldLaw.create_sym]
  norm_num only [Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_smul]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem source_annihilator_localized (s : P6614.SpinTwoSource)
    {f g : OneParticle} (hfg : agreesOn (annulus (sourceAnnulus s)) f g) :
    annihilateDegree 1 f (P6645.sourceDegreeTwo s) =
      annihilateDegree 1 g (P6645.sourceDegreeTwo s) := by
  have hp (t : OneParticle) :
      inner ℂ (createDegree 0 t P6645.vacuumDegree)
        (annihilateDegree 1 f (P6645.sourceDegreeTwo s)) =
      inner ℂ (createDegree 0 t P6645.vacuumDegree)
        (annihilateDegree 1 g (P6645.sourceDegreeTwo s)) := by
    rw [P6645.sourceDegreeTwo_one_annihilator_pairing,
      P6645.sourceDegreeTwo_one_annihilator_pairing]
    congr 1
    apply integral_congr_ae
    filter_upwards [
      (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae hfg]
      with u hu
    by_cases hF : P6645.weightedSource s u = 0
    · simp only [hF, mul_zero]
    · rw [hu (sourceAnnulus_support s u hF).1]
  have hs := ActualQuadraticFieldLaw.symmetric_ext 1
    (innerSL ℂ (annihilateDegree 1 f (P6645.sourceDegreeTwo s)))
    (innerSL ℂ (annihilateDegree 1 g (P6645.sourceDegreeTwo s))) (by
      intro p
      have h := hp (p 0)
      rw [create_zero_vacuum p] at h
      simpa only [Complex.star_def, inner_conj_symm, innerSL_apply_apply] using congrArg star h)
  apply ext_inner_right ℂ
  intro z
  exact congrArg (fun L : symmetricPower 1 →L[ℂ] ℂ => L z) hs

theorem sourceFinite_localized (s : P6614.SpinTwoSource) :
    localized (annulus (sourceAnnulus s)) (sourceFinite s) := by
  intro f g hfg
  unfold sourceFinite
  rw [annihilate_single_succ, annihilate_single_succ, source_annihilator_localized s hfg]

/- The common domain is fixed by concrete compact-profile and actual-source
generators, not by a supplied Wick or stabilization field. -/
def compactGenerators : Set FiniteFock :=
  {v | ∃ N n, ∃ p : Fin n → OneParticle, (∀ i, supported N (p i)) ∧
    v = DFinsupp.single n (ActualQuadraticFieldLaw.symVector p)}
def commonDomain : Submodule ℂ FiniteFock :=
  Submodule.span ℂ (compactGenerators ∪ Set.range sourceFinite)

theorem compactPure_mem (N n : ℕ) (p : Fin n → OneParticle)
    (hp : ∀ i, supported N (p i)) :
    DFinsupp.single n (ActualQuadraticFieldLaw.symVector p) ∈ commonDomain :=
  Submodule.subset_span (Or.inl ⟨N, n, p, hp, rfl⟩)

theorem vacuumFinite_mem : vacuumFinite ∈ commonDomain := by
  apply Submodule.subset_span
  left
  refine ⟨0, 0, (fun i : Fin 0 => Fin.elim0 i), ?_, rfl⟩
  intro i
  exact Fin.elim0 i
theorem sourceFinite_mem (s : P6614.SpinTwoSource) : sourceFinite s ∈ commonDomain :=
  Submodule.subset_span (Or.inr ⟨s, rfl⟩)

theorem stateFinite_mem (s : P6614.SpinTwoSource) (e : ℝ) : stateFinite s e ∈ commonDomain := by
  exact commonDomain.smul_mem _
    (commonDomain.add_mem vacuumFinite_mem (commonDomain.smul_mem _ (sourceFinite_mem s)))

theorem commonDomain_localized {v : FiniteFock} (hv : v ∈ commonDomain) :
    ∃ N, localized (annulus N) v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, rfl⟩
    · obtain ⟨N, n, p, hp, rfl⟩ := hx
      exact ⟨N, pure_localized N n p hp⟩
    · exact ⟨sourceAnnulus s, sourceFinite_localized s⟩
  | zero => exact ⟨0, localized_zero _⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨N, hN⟩ := ihx
    obtain ⟨M, hM⟩ := ihy
    exact ⟨max N M, localized_add
      (localized_mono (annulus_mono (le_max_left _ _)) hN)
      (localized_mono (annulus_mono (le_max_right _ _)) hM)⟩
  | smul a x hx ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, localized_smul hN a⟩

def vacuumDomain : commonDomain := ⟨vacuumFinite, vacuumFinite_mem⟩
def sourceDomain (s : P6614.SpinTwoSource) : commonDomain := ⟨sourceFinite s, sourceFinite_mem s⟩
def stateDomain (s : P6614.SpinTwoSource) (e : ℝ) : commonDomain :=
  ⟨stateFinite s e, stateFinite_mem s e⟩

private theorem momentum_ae_nonzero : ∀ᵐ k ∂momentumMeasure, k ≠ (0 : Space) := by
  delta momentumMeasure
  exact Measure.ae_smul_measure ((volume : Measure Space).ae_ne 0) _

private theorem eventually_annulus {k : Space} (hk : k ≠ 0) :
    ∀ᶠ N : ℕ in atTop, k ∈ annulus N := by
  have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖k‖ (1/‖k‖))
  have hu : ‖k‖ ≤ (N : ℝ)+1 := by linarith [le_max_left ‖k‖ (1/‖k‖)]
  have hi : 1/‖k‖ ≤ (N : ℝ)+1 := by linarith [le_max_right ‖k‖ (1/‖k‖)]
  have hl : 1/((N : ℝ)+1) ≤ ‖k‖ := by
    apply (div_le_iff₀ (show 0 < (N : ℝ)+1 by positivity)).mpr
    have h := (div_le_iff₀ hp).mp hi
    nlinarith
  exact Filter.eventually_atTop.2 ⟨N, fun M hM => annulus_mono hM ⟨hl, hu⟩⟩

def truncateProfile (N : ℕ) (f : OneParticle) : OneParticle :=
  (MemLp.indicator (annulus_measurable N) (Lp.memLp f)).toLp ((annulus N).indicator f)
private theorem truncateProfile_ae (N : ℕ) (f : OneParticle) :
    (truncateProfile N f : Space → ℂ) =ᵐ[momentumMeasure] (annulus N).indicator f := by
  change (((MemLp.indicator (annulus_measurable N) (Lp.memLp f)).toLp
    ((annulus N).indicator (f : Space → ℂ))) : Space → ℂ) =ᵐ[momentumMeasure] _
  exact MemLp.coeFn_toLp (μ := momentumMeasure) (p := 2)
    (f := (annulus N).indicator (f : Space → ℂ))
    (MemLp.indicator (annulus_measurable N) (Lp.memLp f))
theorem truncateProfile_supported (N : ℕ) (f : OneParticle) : supported N (truncateProfile N f) := by
  filter_upwards [truncateProfile_ae N f] with k hk hA
  rw [hk, Set.indicator_of_notMem hA]

private theorem l2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def f f)
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner f f)] at h
  simpa (config := {congrConsts := false}) only
    [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h

theorem truncateProfile_tendsto (f : OneParticle) : Tendsto (fun N => truncateProfile N f) atTop (𝓝 f) := by
  have hInt := tendsto_integral_of_dominated_convergence (μ := momentumMeasure)
    (F := fun N k => ‖(annulus N)ᶜ.indicator f k‖^2) (f := fun _ => (0 : ℝ))
    (fun k => ‖f k‖^2)
    (fun N => (((Lp.stronglyMeasurable f).indicator (annulus_measurable N).compl).norm.pow 2).aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (by
      intro N
      exact Filter.Eventually.of_forall (fun k => by
        by_cases hk : k ∈ annulus N
        · simp [hk]
        · simp [hk, abs_of_nonneg (sq_nonneg ‖f k‖)]))
    (by
      filter_upwards [momentum_ae_nonzero] with k hk
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_annulus hk] with N hN
      simp [hN])
  have he (N : ℕ) : ‖truncateProfile N f - f‖^2 =
      ∫ k, ‖(annulus N)ᶜ.indicator f k‖^2 ∂momentumMeasure := by
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (truncateProfile N f) f, truncateProfile_ae N f] with k hs ht
    rw [hs, Pi.sub_apply, ht]
    by_cases hk : k ∈ annulus N <;> simp [hk]
  have hsq : Tendsto (fun N => ‖truncateProfile N f - f‖^2) atTop (𝓝 (0 : ℝ)) := by
    have hfun : (fun N => ‖truncateProfile N f - f‖^2) =
        (fun N => ∫ k, ‖(annulus N)ᶜ.indicator f k‖^2 ∂momentumMeasure) := funext he
    rw [hfun]
    simpa only [integral_zero] using hInt
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm, dist_eq_norm] using hn

private theorem symVector_continuous (n : ℕ) :
    Continuous (ActualQuadraticFieldLaw.symVector (n := n)) := by
  induction n with
  | zero =>
    have he : ActualQuadraticFieldLaw.symVector (n := 0) =
        (fun _ => ActualQuadraticFieldLaw.symVector (fun i : Fin 0 => Fin.elim0 i)) := by
      funext p
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he]
    exact continuous_const
  | succ n ih =>
    have ht : Continuous (fun p : Fin (n+1) → OneParticle => fun i : Fin n => p i.succ) := by
      exact continuous_pi (fun i => continuous_apply i.succ)
    have hc : Continuous (fun p : Fin (n+1) → OneParticle =>
        (Real.sqrt (n+1 : ℝ) : ℂ)⁻¹ •
          (ActualQuadraticFieldLaw.creatorFamily n (p 0))
            (ActualQuadraticFieldLaw.symVector (fun i => p i.succ))) :=
      continuous_const.smul
        (((ActualQuadraticFieldLaw.creatorFamily n).continuous.comp (continuous_apply 0)).clm_apply
          (ih.comp ht))
    convert hc using 1
    funext p
    rw [ActualQuadraticFieldLaw.creatorFamily_apply, ActualQuadraticFieldLaw.create_sym]
    have hroot : (Real.sqrt (n+1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < n+1 by positivity)).ne'
    rw [smul_smul, inv_mul_cancel₀ hroot, one_smul]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => rfl) i

private theorem pure_fock_mem_closure (n : ℕ) (p : Fin n → OneParticle) :
    lp.single 2 n (ActualQuadraticFieldLaw.symVector p) ∈
      (commonDomain.map finiteEmbedding).topologicalClosure := by
  have hp : Tendsto (fun N => fun i : Fin n => truncateProfile N (p i)) atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr (fun i => truncateProfile_tendsto (p i))
  have hc := ((lp.singleContinuousLinearMap ℂ (fun n => symmetricPower n) 2 n).continuous.comp
    (symVector_continuous n)).continuousAt.tendsto.comp hp
  apply (Submodule.isClosed_topologicalClosure (commonDomain.map finiteEmbedding)).mem_of_tendsto hc
  apply Filter.Eventually.of_forall
  intro N
  apply Submodule.le_topologicalClosure
  refine ⟨DFinsupp.single n
    (ActualQuadraticFieldLaw.symVector (fun i => truncateProfile N (p i))), ?_, ?_⟩
  · apply Submodule.subset_span
    left
    exact ⟨N, n, (fun i => truncateProfile N (p i)),
      (fun i => truncateProfile_supported N (p i)), rfl⟩
  · simp only [finiteEmbedding, DFinsupp.lsum_single, lp.lsingle_apply,
      lp.singleContinuousLinearMap_apply, Function.comp_def]

/-- The concrete domain's actual Fock image is dense. The proof uses
annular L2 truncation and the existing closed pure-sector span, not an
all-n product-kernel onto theorem or a supplied density field. -/
theorem commonDomain_dense : (commonDomain.map finiteEmbedding).topologicalClosure = ⊤ := by
  let K := (commonDomain.map finiteEmbedding).topologicalClosure
  have hK : IsClosed (K : Set SymmetricFock) := Submodule.isClosed_topologicalClosure _
  have hsingle (n : ℕ) (v : symmetricPower n) : lp.single 2 n v ∈ K := by
    let Q : CompletedPower n →L[ℂ] SymmetricFock :=
      (lp.singleContinuousLinearMap ℂ (fun k => symmetricPower k) 2 n).comp
        (symmetricPower n).orthogonalProjection
    let M := K.comap Q.toLinearMap
    have hM : IsClosed (M : Set (CompletedPower n)) := hK.preimage Q.continuous
    have hs : Submodule.span ℂ (Set.range (symTensor n)) ≤ M := by
      apply Submodule.span_le.mpr
      rintro z ⟨p, rfl⟩
      change Q (symTensor n p) ∈ K
      have hp : (symmetricPower n).orthogonalProjection (symTensor n p) =
          ActualQuadraticFieldLaw.symVector p :=
        (symmetricPower n).orthogonalProjection_mem_subspace_eq_self (ActualQuadraticFieldLaw.symVector p)
      change lp.single 2 n ((symmetricPower n).orthogonalProjection (symTensor n p)) ∈ K
      rw [hp]
      exact pure_fock_mem_closure n p
    have hs' : symmetricPower n ≤ M := Submodule.topologicalClosure_minimal _ hs hM
    have hv := hs' v.property
    change lp.single 2 n ((symmetricPower n).orthogonalProjection (v : CompletedPower n)) ∈ K at hv
    rw [(symmetricPower n).orthogonalProjection_mem_subspace_eq_self v] at hv
    exact hv
  apply top_unique
  intro v _
  apply hK.mem_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) v)
  exact Filter.Eventually.of_forall (fun F => K.sum_mem (fun i _ => hsingle i (v i)))

/- Independent massless field jets. The cutoff is a momentum annulus;
there is no source, stress or Fourier-answer parameter in these data. -/
inductive FieldJet where
  | scalar
  | first (mu : P6614.Index)
  | second (mu nu : P6614.Index)

def onShell (k : Space) : P6614.Coord
  | none => ‖k‖
  | some i => k i
def jetMultiplier : FieldJet → Space → ℂ
  | .scalar, _ => 1
  | .first mu, k => -Complex.I * (P6624.lowerMomentum k mu : ℂ)
  | .second mu nu, k => -(P6624.lowerMomentum k mu * P6624.lowerMomentum k nu : ℝ)
def fieldTest (j : FieldJet) (x : P6614.Coord) (k : Space) : ℂ :=
  jetMultiplier j k * star (P6614.physicalPhase (onShell k) x) /
    (P6645.rootEnergy k : ℂ)

private theorem jetMultiplier_continuous (j : FieldJet) : Continuous (jetMultiplier j) := by
  cases j with
  | scalar => exact continuous_const
  | first mu => cases mu <;> unfold jetMultiplier <;> delta P6624.lowerMomentum <;> fun_prop (maxSteps := 500)
  | second mu nu =>
    cases mu <;> cases nu <;> unfold jetMultiplier <;> delta P6624.lowerMomentum <;> fun_prop (maxSteps := 500)
private theorem onShell_continuous : Continuous onShell := by
  apply continuous_pi
  intro mu
  cases mu <;> unfold onShell <;> fun_prop (maxSteps := 500)
private theorem phase_continuous (x : P6614.Coord) :
    Continuous (fun k : Space => P6614.physicalPhase (onShell k) x) := by
  have ho (a : P6614.Index) : Continuous (fun k : Space => onShell k a) :=
    (continuous_apply a).comp onShell_continuous
  unfold P6614.physicalPhase
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_finset_sum _ (fun a _ => (continuous_const.mul (ho a)).mul continuous_const))).mul continuous_const)
private theorem root_continuous : Continuous (fun k : Space => (P6645.rootEnergy k : ℂ)) := by
  unfold P6645.rootEnergy
  fun_prop (maxSteps := 500)
private theorem fieldTest_measurable (j : FieldJet) (x : P6614.Coord) :
    Measurable (fieldTest j x) :=
  ((jetMultiplier_continuous j).mul (phase_continuous x).star).measurable.div
    root_continuous.measurable
private theorem fieldTest_continuousOn (j : FieldJet) (N : ℕ) (x : P6614.Coord) :
    ContinuousOn (fieldTest j x) (annulus N) := by
  apply ((jetMultiplier_continuous j).mul (phase_continuous x).star).continuousOn.div
    root_continuous.continuousOn
  intro k hk
  have hp : 0 < P6645.rootEnergy k := Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (norm_pos_iff.mpr (annulus_nonzero hk)))
  exact_mod_cast hp.ne'

private theorem annulus_measure_finite (N : ℕ) : momentumMeasure (annulus N) < ⊤ := by
  apply lt_of_le_of_lt (measure_mono ?_) (ActualPhysicalModeCompression.cutBall_finite ((N : ℝ)+1))
  intro k hk
  change dist k 0 ≤ 2*((N : ℝ)+1)
  rw [dist_zero_right]
  linarith [hk.2]

private theorem fieldTest_memLp (j : FieldJet) (N : ℕ) (x : P6614.Coord) :
    MemLp ((annulus N).indicator (fieldTest j x)) 2 momentumMeasure := by
  letI : IsFiniteMeasure (momentumMeasure.restrict (annulus N)) :=
    ⟨by simpa using annulus_measure_finite N⟩
  obtain ⟨B, hB⟩ := (annulus_compact N).exists_bound_of_continuousOn (fieldTest_continuousOn j N x)
  apply (memLp_indicator_iff_restrict (annulus_measurable N)).mpr
  apply MemLp.of_bound (fieldTest_measurable j x).aestronglyMeasurable.restrict B
  filter_upwards [ae_restrict_mem (annulus_measurable N)] with k hk
  exact hB k hk

def cutoffTest (j : FieldJet) (N : ℕ) (x : P6614.Coord) : OneParticle :=
  (fieldTest_memLp j N x).toLp ((annulus N).indicator (fieldTest j x))
theorem cutoffTest_ae (j : FieldJet) (N : ℕ) (x : P6614.Coord) :
    (cutoffTest j N x : Space → ℂ) =ᵐ[momentumMeasure]
      (annulus N).indicator (fieldTest j x) :=
  MemLp.coeFn_toLp (fieldTest_memLp j N x)

theorem cutoffTest_agrees (j : FieldJet) (x : P6614.Coord) {N R S : ℕ}
    (hR : N ≤ R) (hS : N ≤ S) :
    agreesOn (annulus N) (cutoffTest j R x) (cutoffTest j S x) := by
  filter_upwards [cutoffTest_ae j R x, cutoffTest_ae j S x] with k hr hs hk
  rw [hr, hs, Set.indicator_of_mem (annulus_mono hR hk),
    Set.indicator_of_mem (annulus_mono hS hk)]

def cutoffWick (hbar : ℝ) (j l : FieldJet) (N : ℕ) (x : P6614.Coord)
    (u v : FiniteFock) : ℂ :=
  wickQuadratic hbar (cutoffTest j N x) (cutoffTest l N x) u v

theorem cutoffWick_stabilizes {N R S : ℕ} {u v : FiniteFock}
    (hu : localized (annulus N) u) (hv : localized (annulus N) v)
    (hR : N ≤ R) (hS : N ≤ S) (hbar : ℝ) (j l : FieldJet) :
    ∀ x : P6614.Coord, cutoffWick hbar j l R x u v = cutoffWick hbar j l S x u v := by
  intro x
  exact wickQuadratic_local hu hv hbar (cutoffTest_agrees j x hR hS) (cutoffTest_agrees l x hR hS)

def localizationRadius (u : commonDomain) : ℕ := Classical.choose (commonDomain_localized u.property)
private theorem localizationRadius_spec (u : commonDomain) :
    localized (annulus (localizationRadius u)) u.val :=
  Classical.choose_spec (commonDomain_localized u.property)
def commonRadius (u v : commonDomain) : ℕ := max (localizationRadius u) (localizationRadius v)
private theorem commonRadius_spec (u v : commonDomain) :
    localized (annulus (commonRadius u v)) u.val ∧ localized (annulus (commonRadius u v)) v.val :=
  ⟨localized_mono (annulus_mono (le_max_left _ _)) (localizationRadius_spec u),
    localized_mono (annulus_mono (le_max_right _ _)) (localizationRadius_spec v)⟩

/-- One cutoff-independent form on the concrete dense compact-profile
domain. The radius is selected from proved actual support locality, with
no source/readout answer in its definition. -/
def wickForm (hbar : ℝ) (j l : FieldJet) (x : P6614.Coord) (u v : commonDomain) : ℂ :=
  cutoffWick hbar j l (commonRadius u v) x u.val v.val

theorem wickForm_eventually_cutoff (hbar : ℝ) (j l : FieldJet) (u v : commonDomain) :
    ∀ R ≥ commonRadius u v, ∀ x,
      cutoffWick hbar j l R x u.val v.val = wickForm hbar j l x u v := by
  intro R hR x
  exact cutoffWick_stabilizes (commonRadius_spec u v).1 (commonRadius_spec u v).2
    hR le_rfl hbar j l x

theorem wickForm_eq_cutoff {N : ℕ} (hbar : ℝ) (j l : FieldJet) (u v : commonDomain)
    (hu : localized (annulus N) u.val) (hv : localized (annulus N) v.val) :
    ∀ x, wickForm hbar j l x u v = cutoffWick hbar j l N x u.val v.val := by
  intro x
  let R := max N (commonRadius u v)
  have h1 := cutoffWick_stabilizes (commonRadius_spec u v).1 (commonRadius_spec u v).2
    (show commonRadius u v ≤ R from le_max_right _ _) le_rfl hbar j l x
  have h2 := cutoffWick_stabilizes hu hv (show N ≤ R from le_max_left _ _) le_rfl hbar j l x
  exact h1.symm.trans h2

theorem wickForm_hermitian (hbar : ℝ) (j l : FieldJet) (x : P6614.Coord) (u v : commonDomain) :
    star (wickForm hbar j l x v u) = wickForm hbar j l x u v := by
  have hr : commonRadius v u = commonRadius u v := Nat.max_comm _ _
  simp only [wickForm, hr, cutoffWick]
  exact wickQuadratic_hermitian hbar _ _ _ _

private theorem physicalPhase_norm (P x : P6614.Coord) : ‖P6614.physicalPhase P x‖ = 1 := by
  unfold P6614.physicalPhase
  exact Complex.norm_exp_ofReal_mul_I _
private theorem fieldTest_norm_eq (j : FieldJet) (x y : P6614.Coord) (k : Space) :
    ‖fieldTest j x k‖ = ‖fieldTest j y k‖ := by
  simp only [fieldTest, norm_div, norm_mul, norm_star, physicalPhase_norm, mul_one]
private theorem fieldTest_x_continuous (j : FieldJet) (k : Space) :
    Continuous (fun x : P6614.Coord => fieldTest j x k) := by
  unfold fieldTest P6614.physicalPhase
  fun_prop (maxSteps := 500)

theorem cutoffTest_continuous (j : FieldJet) (N : ℕ) : Continuous (cutoffTest j N) := by
  apply continuous_iff_continuousAt.mpr
  intro x0
  let F (x : P6614.Coord) (k : Space) :=
    ‖(annulus N).indicator (fieldTest j x) k - (annulus N).indicator (fieldTest j x0) k‖^2
  let bound (k : Space) := 4*‖(annulus N).indicator (fieldTest j x0) k‖^2
  have hi : Integrable bound momentumMeasure :=
    ((memLp_two_iff_integrable_sq_norm (fieldTest_memLp j N x0).aestronglyMeasurable).mp
      (fieldTest_memLp j N x0)).const_mul 4
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := momentumMeasure)
    (l := 𝓝 x0) (F := F) (f := fun _ => (0 : ℝ)) bound
    (Filter.Eventually.of_forall (fun x =>
      ((((fieldTest_measurable j x).stronglyMeasurable.indicator (annulus_measurable N)).sub
        ((fieldTest_measurable j x0).stronglyMeasurable.indicator (annulus_measurable N))).norm.pow 2).aestronglyMeasurable))
    (by
      apply Filter.Eventually.of_forall
      intro x
      apply Filter.Eventually.of_forall
      intro k
      dsimp [F, bound]
      by_cases hk : k ∈ annulus N
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        have hn := norm_sub_le (fieldTest j x k) (fieldTest j x0 k)
        rw [fieldTest_norm_eq j x x0 k] at hn
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (fieldTest j x k - fieldTest j x0 k)]
      · simp [hk]) hi
    (Filter.Eventually.of_forall (fun k => by
      have hc : Continuous (fun x : P6614.Coord => F x k) := by
        dsimp [F]
        by_cases hk : k ∈ annulus N
        · simpa only [Set.indicator_of_mem hk] using
            ((fieldTest_x_continuous j k).sub continuous_const).norm.pow 2
        · simp only [Set.indicator_of_notMem hk, sub_self, norm_zero, zero_pow]
          exact continuous_const
      simpa [F] using (hc.tendsto x0)))
  have he (x : P6614.Coord) : ‖cutoffTest j N x - cutoffTest j N x0‖^2 =
      ∫ k, F x k ∂momentumMeasure := by
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cutoffTest j N x) (cutoffTest j N x0),
      cutoffTest_ae j N x, cutoffTest_ae j N x0] with k hs hx h0
    rw [hs, Pi.sub_apply, hx, h0]
  have hs : Tendsto (fun x => ‖cutoffTest j N x - cutoffTest j N x0‖^2) (𝓝 x0) (𝓝 (0 : ℝ)) := by
    have hf : (fun x => ‖cutoffTest j N x - cutoffTest j N x0‖^2) =
        (fun x => ∫ k, F x k ∂momentumMeasure) := funext he
    rw [hf]
    simpa only [integral_zero] using hd
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm, dist_eq_norm] using hn

private theorem finiteEmbedding_single (n : ℕ) (x : symmetricPower n) :
    finiteEmbedding (DFinsupp.single n x) = lp.single 2 n x := by
  simp only [finiteEmbedding, DFinsupp.lsum_single, lp.lsingle_apply]

private theorem annihilateFock_continuous (v : FiniteFock) :
    Continuous (fun f : OneParticle => finiteEmbedding (annihilateFinite f v)) := by
  classical
  refine DFinsupp.induction (p := fun v =>
    Continuous (fun f : OneParticle => finiteEmbedding (annihilateFinite f v))) v ?_ ?_
  · simpa only [map_zero] using (continuous_const : Continuous (fun _ : OneParticle => (0 : SymmetricFock)))
  · intro n x v hn hx ih
    have hs : Continuous (fun f : OneParticle => finiteEmbedding (annihilateFinite f (DFinsupp.single n x))) := by
      cases n with
      | zero => simpa only [annihilate_single_zero, map_zero] using
          (continuous_const : Continuous (fun _ : OneParticle => (0 : SymmetricFock)))
      | succ n =>
        have h := (lp.singleContinuousLinearMap ℂ (fun k => symmetricPower k) 2 n).continuous.comp
          (((ContinuousLinearMap.adjoint :
            (symmetricPower n →L[ℂ] symmetricPower (n+1)) ≃ₗᵢ⋆[ℂ]
              (symmetricPower (n+1) →L[ℂ] symmetricPower n)).continuous.comp
            (ActualQuadraticFieldLaw.creatorFamily n).continuous).clm_apply
            (continuous_const : Continuous (fun _ : OneParticle => x)))
        simp only [annihilate_single_succ, finiteEmbedding_single,
          lp.singleContinuousLinearMap_apply]
        delta annihilateDegree
        simpa only [ActualQuadraticFieldLaw.creatorFamily_apply, Function.comp_def] using h
    simpa only [map_add] using hs.add ih

private theorem twiceAnnihilateFock_continuous (v : FiniteFock) :
    Continuous (fun p : OneParticle × OneParticle =>
      finiteEmbedding (annihilateFinite p.1 (annihilateFinite p.2 v))) := by
  classical
  refine DFinsupp.induction (p := fun v => Continuous (fun p : OneParticle × OneParticle =>
    finiteEmbedding (annihilateFinite p.1 (annihilateFinite p.2 v)))) v ?_ ?_
  · simpa only [map_zero] using (continuous_const : Continuous (fun _ : OneParticle × OneParticle => (0 : SymmetricFock)))
  · intro n x v hn hx ih
    have hs : Continuous (fun p : OneParticle × OneParticle =>
        finiteEmbedding (annihilateFinite p.1 (annihilateFinite p.2 (DFinsupp.single n x)))) := by
      cases n with
      | zero => simpa only [annihilate_single_zero, map_zero] using
          (continuous_const : Continuous (fun _ : OneParticle × OneParticle => (0 : SymmetricFock)))
      | succ n =>
        cases n with
        | zero => simpa only [annihilate_single_succ, annihilate_single_zero, map_zero] using
            (continuous_const : Continuous (fun _ : OneParticle × OneParticle => (0 : SymmetricFock)))
        | succ n =>
          have ha (k : ℕ) : Continuous (fun h : OneParticle => (createDegree k h).adjoint) := by
            exact ContinuousLinearMap.adjoint.continuous.comp
              ((ActualQuadraticFieldLaw.creatorFamily k).continuous.congr
                (fun h => ActualQuadraticFieldLaw.creatorFamily_apply k h))
          have h := (lp.singleContinuousLinearMap ℂ (fun k => symmetricPower k) 2 n).continuous.comp
            ((ha n).comp continuous_fst |>.clm_apply
              (((ha (n+1)).comp continuous_snd).clm_apply
                (continuous_const : Continuous (fun _ : OneParticle × OneParticle => x))))
          simp only [annihilate_single_succ, finiteEmbedding_single,
            lp.singleContinuousLinearMap_apply]
          delta annihilateDegree
          simpa only [Function.comp_def] using h
    simpa only [map_add] using hs.add ih

theorem cutoffWick_continuous (hbar : ℝ) (j l : FieldJet) (N : ℕ) (u v : FiniteFock) :
    Continuous (fun x => cutoffWick hbar j l N x u v) := by
  have hj := cutoffTest_continuous j N
  have hl := cutoffTest_continuous l N
  have hdv := (twiceAnnihilateFock_continuous v).comp (hj.prodMk hl)
  have hdu := (twiceAnnihilateFock_continuous u).comp (hj.prodMk hl)
  have hju := (annihilateFock_continuous u).comp hj
  have hlu := (annihilateFock_continuous u).comp hl
  have hjv := (annihilateFock_continuous v).comp hj
  have hlv := (annihilateFock_continuous v).comp hl
  exact continuous_const.mul
    (((continuous_const.inner hdv).add (hdu.inner continuous_const)).add
      (hju.inner hlv) |>.add (hlu.inner hjv))

theorem wickForm_continuous (hbar : ℝ) (j l : FieldJet) (u v : commonDomain) :
    Continuous (fun x => wickForm hbar j l x u v) :=
  cutoffWick_continuous hbar j l (commonRadius u v) u.val v.val

/- The actual canonical stress and distributional conformal improvement
are fixed here from the ladder forms, before their source readout. -/
def eta (mu nu : P6614.Index) : ℝ := if mu = nu then P6614.sign mu else 0
def canonicalForm (hbar : ℝ) (mu nu : P6614.Index) (x : P6614.Coord)
    (u v : commonDomain) : ℂ :=
  (wickForm hbar (.first mu) (.first nu) x u v +
      wickForm hbar (.first nu) (.first mu) x u v)/2 -
    ((eta mu nu/2 : ℝ) : ℂ) *
      ∑ a : P6614.Index, (P6614.sign a : ℂ) * wickForm hbar (.first a) (.first a) x u v

structure SpacetimeTest where
  value : P6614.Coord → ℝ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value

def testFirst (f : SpacetimeTest) (mu : P6614.Index) (x : P6614.Coord) : ℝ :=
  fderiv ℝ f.value x (P6614.basis mu)
def testSecond (f : SpacetimeTest) (mu nu : P6614.Index) (x : P6614.Coord) : ℝ :=
  fderiv ℝ (testFirst f mu) x (P6614.basis nu)
def improvementTest (f : SpacetimeTest) (mu nu : P6614.Index) (x : P6614.Coord) : ℝ :=
  eta mu nu * (∑ a : P6614.Index, P6614.sign a * testSecond f a a x) - testSecond f mu nu x

private theorem testFirst_smooth (f : SpacetimeTest) (mu : P6614.Index) :
    ContDiff ℝ ∞ (testFirst f mu) :=
  (f.smooth.fderiv_right (by simp)).clm_apply contDiff_const
private theorem testSecond_smooth (f : SpacetimeTest) (mu nu : P6614.Index) :
    ContDiff ℝ ∞ (testSecond f mu nu) :=
  ((testFirst_smooth f mu).fderiv_right (by simp)).clm_apply contDiff_const
private theorem testSecond_support (f : SpacetimeTest) (mu nu : P6614.Index) :
    tsupport (testSecond f mu nu) ⊆ tsupport f.value :=
  (tsupport_fderiv_apply_subset ℝ (P6614.basis nu)).trans
    (tsupport_fderiv_apply_subset ℝ (P6614.basis mu))
private theorem improvementTest_continuous (f : SpacetimeTest) (mu nu : P6614.Index) :
    Continuous (improvementTest f mu nu) := by
  have h (a b : P6614.Index) := (testSecond_smooth f a b).continuous
  exact (continuous_const.mul (continuous_finset_sum _ (fun a _ => continuous_const.mul (h a a)))).sub (h mu nu)
private theorem improvementTest_compact (f : SpacetimeTest) (mu nu : P6614.Index) :
    HasCompactSupport (improvementTest f mu nu) := by
  apply f.compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro x hx
    by_contra hn
    have hz (a b : P6614.Index) : testSecond f a b x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (testSecond_support f a b h))
    exact hx (by simp [improvementTest, hz])
  · exact isClosed_tsupport _

theorem canonicalForm_continuous (hbar : ℝ) (mu nu : P6614.Index) (u v : commonDomain) :
    Continuous (fun x => canonicalForm hbar mu nu x u v) := by
  exact (((wickForm_continuous hbar (.first mu) (.first nu) u v).add
    (wickForm_continuous hbar (.first nu) (.first mu) u v)).div_const 2).sub
      (continuous_const.mul (continuous_finset_sum _ (fun a _ => continuous_const.mul
        (wickForm_continuous hbar (.first a) (.first a) u v))))

theorem canonicalSmear_integrable (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (u v : commonDomain) :
    Integrable (fun x => f.value x • canonicalForm hbar mu nu x u v) (volume : Measure P6614.Coord) :=
  (canonicalForm_continuous hbar mu nu u v).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    f.smooth.continuous f.compact
theorem improvementSmear_integrable (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (u v : commonDomain) :
    Integrable (fun x => improvementTest f mu nu x • wickForm hbar .scalar .scalar x u v)
      (volume : Measure P6614.Coord) :=
  (wickForm_continuous hbar .scalar .scalar u v).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (improvementTest_continuous f mu nu) (improvementTest_compact f mu nu)

/-- Genuine spacetime-smeared improved conformal stress quadratic form.
The improvement is the distributional derivative of the ACTUAL scalar
Wick form, with the compact test derivatives earned above. -/
def improvedStressSmear (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (u v : commonDomain) : ℂ :=
  (∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x u v) +
    (1/6 : ℂ) * ∫ x : P6614.Coord, improvementTest f mu nu x • wickForm hbar .scalar .scalar x u v

def stressExpectation (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (s : P6614.SpinTwoSource) (e : ℝ) : ℝ :=
  (improvedStressSmear hbar f mu nu (stateDomain s e) (stateDomain s e)).re

private theorem onShell_lower (k : Space) (mu : P6614.Index) :
    P6614.sign mu * onShell k mu = P6624.lowerMomentum k mu := by
  cases mu <;> simp only [local_sign_none, local_sign_some, onShell] <;>
    delta P6624.lowerMomentum <;> ring

private theorem phase_path (k : Space) (x : P6614.Coord) (mu : P6614.Index) (t : ℝ) :
    P6614.physicalPhase (onShell k) (x+t • P6614.basis mu) =
      P6614.physicalPhase (onShell k) x *
        Complex.exp (((t*P6624.lowerMomentum k mu : ℝ) : ℂ)*Complex.I) := by
  have hlin : (∑ a, P6614.sign a * onShell k a * (x+t • P6614.basis mu) a) =
      (∑ a, P6614.sign a * onShell k a * x a) + t*P6624.lowerMomentum k mu := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    simp [P6614.basis, Pi.single_apply, mul_ite, ite_mul, onShell_lower]
    ring
  unfold P6614.physicalPhase
  rw [hlin, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The first field jet is the actual directional derivative of the
Fourier field kernel, including the lowered time component and root. -/
theorem fieldTest_directional (k : Space) (x : P6614.Coord) (mu : P6614.Index) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => fieldTest .scalar (x+t • P6614.basis mu) k)
      (fieldTest (.first mu) (x+t0 • P6614.basis mu) k) t0 := by
  let c : ℂ := (P6624.lowerMomentum k mu : ℂ)*Complex.I
  have h := (((hasDerivAt_id t0).ofReal_comp.mul_const c).cexp.const_mul
    (P6614.physicalPhase (onShell k) x)).star.div_const (P6645.rootEnergy k : ℂ)
  convert h using 1
  · funext t
    simp only [fieldTest, jetMultiplier, one_mul, phase_path,
      Complex.ofReal_mul, mul_assoc, c, id_eq]
  · simp only [fieldTest, jetMultiplier, phase_path, Complex.ofReal_mul,
      star_mul', starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re, Complex.conj_ofReal, Complex.conj_I, c, id_eq, Complex.ofReal_one, star_one]
    ring

/-- Genuine weak Hilbert derivative of the cutoff field profile against
EVERY original one-particle vector. Domination is earned on the fixed
annulus; no derivative/limit exchange is assumed. -/
theorem cutoffTest_weak_derivative (N : ℕ) (g : OneParticle) (x : P6614.Coord)
    (mu : P6614.Index) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => inner ℂ g (cutoffTest .scalar N (x+t • P6614.basis mu)))
      (inner ℂ g (cutoffTest (.first mu) N (x+t0 • P6614.basis mu))) t0 := by
  let F (t : ℝ) (k : Space) := star (g k) *
    (annulus N).indicator (fieldTest .scalar (x+t • P6614.basis mu)) k
  let F' (t : ℝ) (k : Space) := star (g k) *
    (annulus N).indicator (fieldTest (.first mu) (x+t • P6614.basis mu)) k
  let B (k : Space) := ‖g k‖ * ‖(annulus N).indicator (fieldTest (.first mu) 0) k‖
  have hB : Integrable B momentumMeasure :=
    (Lp.memLp g).norm.integrable_mul (fieldTest_memLp (.first mu) N 0).norm
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := momentumMeasure) (F := F) (F' := F') (bound := B)
    (Metric.ball_mem_nhds t0 (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun t =>
      ((Lp.stronglyMeasurable g).star.mul
        ((fieldTest_measurable .scalar _).stronglyMeasurable.indicator (annulus_measurable N))).aestronglyMeasurable))
    ((Lp.memLp g).star.integrable_mul (fieldTest_memLp .scalar N _))
    (((Lp.stronglyMeasurable g).star.mul
      ((fieldTest_measurable (.first mu) _).stronglyMeasurable.indicator
        (annulus_measurable N))).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun k t ht => by
      dsimp [F', B]
      rw [norm_mul]
      change ‖star (g k)‖ * _ ≤ _
      rw [norm_star]
      by_cases hk : k ∈ annulus N
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk,
          fieldTest_norm_eq (.first mu) _ 0 k]
      · simp only [Set.indicator_of_notMem hk, norm_zero, mul_zero, le_refl])) hB
    (Filter.Eventually.of_forall (fun k t ht => by
      dsimp [F, F']
      by_cases hk : k ∈ annulus N
      · simp only [Set.indicator_of_mem hk]
        exact (fieldTest_directional k x mu t).const_mul (star (g k))
      · simp only [Set.indicator_of_notMem hk, mul_zero]
        exact hasDerivAt_const t 0))).2
  have h0 (t : ℝ) : inner ℂ g (cutoffTest .scalar N (x+t • P6614.basis mu)) =
      ∫ k, F t k ∂momentumMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cutoffTest_ae .scalar N (x+t • P6614.basis mu)] with k hk
    simp only [hk, RCLike.inner_apply', starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re, F]
  have h1 : inner ℂ g (cutoffTest (.first mu) N (x+t0 • P6614.basis mu)) =
      ∫ k, F' t0 k ∂momentumMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cutoffTest_ae (.first mu) N (x+t0 • P6614.basis mu)] with k hk
    simp only [hk, RCLike.inner_apply', starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re, F']
  rw [h1]
  convert hd using 1
  exact funext h0

local instance shellSFinite : SFinite P6624.massShellMeasure := by
  delta P6624.massShellMeasure
  infer_instance
local instance momentumSFinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance

def masslessCutoffTest (j : FieldJet) (N : ℕ) (x : P6614.Coord) : P6642.MasslessL2 :=
  P6642.masslessHilbertTransport.symm (cutoffTest j N x)

theorem masslessCutoffTest_ae (j : FieldJet) (N : ℕ) (x : P6614.Coord) :
    (masslessCutoffTest j N x : Space → ℂ) =ᵐ[P6624.massShellMeasure]
      (annulus N).indicator (fun k => jetMultiplier j k * star (P6614.physicalPhase (onShell k) x)) := by
  filter_upwards [P6642.masslessHilbertTransport_symm_ae (cutoffTest j N x),
    P6642.massless_ac_momentum.ae_eq (cutoffTest_ae j N x)] with k hi hc
  change (P6642.masslessHilbertTransport.symm (cutoffTest j N x) : Space → ℂ) k = _
  rw [hi, hc]
  by_cases hk : k ∈ annulus N
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    have hq : (P6645.rootEnergy k : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr
        (mul_pos (by norm_num) (norm_pos_iff.mpr (annulus_nonzero hk)))).ne'
    change (P6645.rootEnergy k : ℂ) *
      (jetMultiplier j k * star (P6614.physicalPhase (onShell k) x) / (P6645.rootEnergy k : ℂ)) = _
    field_simp [hq] <;> ring
  · simp only [Set.indicator_of_notMem hk, mul_zero]

private theorem phase_pair (u : Space × Space) (x : P6614.Coord) :
    P6614.physicalPhase (onShell u.1) x * P6614.physicalPhase (onShell u.2) x =
      P6614.physicalPhase (P6624.totalMomentum u) x := by
  have hs : (∑ a, P6614.sign a * P6624.totalMomentum u a * x a) =
      (∑ a, P6614.sign a * onShell u.1 a * x a) +
        (∑ a, P6614.sign a * onShell u.2 a * x a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [actual_total_map_equal]
    cases a <;> simp only [onShell, local_total_map,
      local_sign_none, local_sign_some, PiLp.add_apply] <;> ring
  unfold P6614.physicalPhase
  rw [hs, Complex.ofReal_add, add_mul, Complex.exp_add]

/- This kernel is derived from the independently fixed Fourier field
jets and actual source. Its slot order follows the actual adjoints. -/
def jetKernel (s : P6614.SpinTwoSource) (j l : FieldJet) (x : P6614.Coord)
    (u : Space × Space) : ℂ :=
  star (jetMultiplier l u.1) * star (jetMultiplier j u.2) *
    (P6624.pairSource s u : ℂ) * P6614.physicalPhase (P6624.totalMomentum u) x

private theorem physical_jet_integrand (s : P6614.SpinTwoSource) (j l : FieldJet)
    (x : P6614.Coord) {R : ℕ} (hR : sourceAnnulus s ≤ R) :
    (fun u : Space × Space => star (masslessCutoffTest l R x u.1) *
      star (masslessCutoffTest j R x u.2) * (P6624.pairSource s u : ℂ))
      =ᵐ[P6624.massShellMeasure.prod P6624.massShellMeasure] jetKernel s j l x := by
  filter_upwards [
    (Measure.quasiMeasurePreserving_fst (μ := P6624.massShellMeasure) (ν := P6624.massShellMeasure)).ae
      (masslessCutoffTest_ae l R x),
    (Measure.quasiMeasurePreserving_snd (μ := P6624.massShellMeasure) (ν := P6624.massShellMeasure)).ae
      (masslessCutoffTest_ae j R x)] with u h1 h2
  by_cases hF : P6624.pairSource s u = 0
  · simp [hF, jetKernel]
  · have hA := Classical.choose_spec (source_annulus_exists s) u hF
    rw [h1, h2, Set.indicator_of_mem (annulus_mono hR hA.1),
      Set.indicator_of_mem (annulus_mono hR hA.2)]
    simp only [star_mul', star_star]
    unfold jetKernel
    rw [← phase_pair]
    ring

theorem jetKernel_integrable (s : P6614.SpinTwoSource) (j l : FieldJet) (x : P6614.Coord) :
    Integrable (jetKernel s j l x) (P6624.massShellMeasure.prod P6624.massShellMeasure) :=
  (P6645.physical_contraction_integrable s
    (masslessCutoffTest l (sourceAnnulus s) x) (masslessCutoffTest j (sourceAnnulus s) x)).congr
      (physical_jet_integrand s j l x le_rfl)

private theorem wickQuadratic_vacuum_source (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (f g : OneParticle) :
    wickQuadratic hbar f g vacuumFinite (sourceFinite s) =
      (hbar : ℂ) * inner ℂ P6645.vacuumDegree
        (annihilateDegree 0 f (annihilateDegree 1 g (P6645.sourceDegreeTwo s))) := by
  simp only [wickQuadratic, field_normalization hbar hhbar, vacuumFinite, sourceFinite,
    annihilate_single_zero, annihilate_single_succ, map_zero, finiteEmbedding_single,
    lp.inner_single_left, lp.single_apply, Pi.single_eq_same, inner_zero_left,
    inner_zero_right, add_zero]

private theorem vacuum_localized (N : ℕ) : localized (annulus N) vacuumFinite := by
  intro f g h
  simp only [vacuumFinite, annihilate_single_zero]

/-- Actual pointwise vacuum/source Wick matrix element, earned from the
cutoff-independent form and genuine massless annihilator contraction. -/
theorem wickForm_vacuum_source (hbar : ℝ) (hhbar : 0 < hbar) (s : P6614.SpinTwoSource)
    (j l : FieldJet) (x : P6614.Coord) :
    wickForm hbar j l x vacuumDomain (sourceDomain s) =
      ((Real.sqrt 2 * hbar : ℝ) : ℂ) *
        ∫ u, jetKernel s j l x u ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
  rw [wickForm_eq_cutoff hbar j l vacuumDomain (sourceDomain s)
    (vacuum_localized (sourceAnnulus s)) (sourceFinite_localized s)]
  unfold cutoffWick
  dsimp only [vacuumDomain, sourceDomain]
  rw [wickQuadratic_vacuum_source hbar hhbar]
  have hf : cutoffTest j (sourceAnnulus s) x =
      P6642.masslessHilbertTransport (masslessCutoffTest j (sourceAnnulus s) x) :=
    (P6642.masslessHilbertTransport.apply_symm_apply _).symm
  have hg : cutoffTest l (sourceAnnulus s) x =
      P6642.masslessHilbertTransport (masslessCutoffTest l (sourceAnnulus s) x) :=
    (P6642.masslessHilbertTransport.apply_symm_apply _).symm
  rw [hf, hg, P6645.sourceDegreeTwo_massless_contraction]
  rw [integral_congr_ae (physical_jet_integrand s j l x le_rfl)]
  push_cast
  ring

private theorem future_measurable : MeasurableSet P6624.future := by
  apply IsOpen.measurableSet
  unfold P6624.future P6624.spatial
  exact isOpen_lt (by fun_prop (maxSteps := 500)) (continuous_apply none)
private instance finiteAngularMeasure : IsFiniteMeasure P6624.angularMeasure := by
  unfold P6624.angularMeasure
  infer_instance
private theorem angularY_integrable : Integrable (fun n : P6624.Sphere => (P6624.angularY (n : Space) : ℂ))
    P6624.angularMeasure := by
  have h : Continuous (fun n : P6624.Sphere => (P6624.angularY (n : Space) : ℂ)) := by
    unfold P6624.angularY
    fun_prop (maxSteps := 500)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem scalar_pair_integral_zero (s : P6614.SpinTwoSource) (x : P6614.Coord) :
    (∫ u, jetKernel s .scalar .scalar x u
      ∂P6624.massShellMeasure.prod P6624.massShellMeasure) = 0 := by
  let Q : Space × Space → ℂ := fun u =>
    ((P6614.sourceNormalization s * P6624.angularY (P6624.relativeDirection u) : ℝ) : ℂ) *
      P6614.physicalPhase (P6624.totalMomentum u) x
  have htotal : Measurable P6624.totalMomentum := by
    rw [actual_total_map_equal]
    apply measurable_pi_lambda
    intro i
    cases i with
    | none =>
      change Measurable (fun u : Space × Space => ‖u.1‖+‖u.2‖)
      fun_prop (maxSteps := 500)
    | some j =>
      change Measurable (fun u : Space × Space => u.1 j+u.2 j)
      fun_prop (maxSteps := 500)
  have hY : Measurable (fun u : Space × Space => P6624.angularY (P6624.relativeDirection u)) := by
    delta P6624.angularY
    unfold P6624.relativeDirection P6624.inverseMomentum P6624.pairDiscriminant
    fun_prop (maxSteps := 500)
  have hphase : Measurable (fun P : P6614.Coord => P6614.physicalPhase P x) := by
    unfold P6614.physicalPhase
    fun_prop (maxSteps := 500)
  have hQ : StronglyMeasurable Q := by
    exact ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hY)).mul
      (hphase.comp htotal)).stronglyMeasurable
  have hpoint : jetKernel s .scalar .scalar x =
      fun u => s.chi (P6624.totalMomentum u) • Q u := by
    funext u
    simp only [jetKernel, jetMultiplier, star_one, one_mul, Q, P6624.pairSource,
      Complex.real_smul]
    push_cast
    ring
  rw [hpoint, P6624.same_source_kernel_integral s Q hQ]
  have he : (fun v : P6614.Coord × P6624.Sphere => s.chi v.1 • Q (P6624.boostedPair v))
      =ᵐ[P6624.momentumAngularMeasure]
        (fun v => ((P6614.sourceNormalization s * s.chi v.1 : ℝ) : ℂ) *
          P6614.physicalPhase v.1 x * (P6624.angularY (v.2 : Space) : ℂ)) := by
    have hf : ∀ᵐ v ∂P6624.momentumAngularMeasure, v.1 ∈ P6624.future := by
      rw [P6624.momentumAngularMeasure]
      apply (Measure.ae_prod_iff_ae_ae (future_measurable.preimage measurable_fst)).mpr
      filter_upwards [ae_restrict_mem future_measurable] with P hP
      exact Filter.Eventually.of_forall (fun _ => hP)
    filter_upwards [hf] with v hv
    simp only [Q, P6624.relativeDirection_boostedPair hv v.2,
      P6624.totalMomentum_boostedPair hv v.2, Complex.real_smul]
    push_cast
    ring
  rw [integral_congr_ae he]
  change P6614.phaseSpaceConstant •
    (∫ v : P6614.Coord × P6624.Sphere,
      (((P6614.sourceNormalization s * s.chi v.1 : ℝ) : ℂ) * P6614.physicalPhase v.1 x) *
        (P6624.angularY (v.2 : Space) : ℂ)
      ∂((volume : Measure P6614.Coord).restrict P6624.future).prod P6624.angularMeasure) = 0
  rw [integral_prod_mul
    (fun P : P6614.Coord => ((P6614.sourceNormalization s * s.chi P : ℝ) : ℂ) * P6614.physicalPhase P x)
    (fun n : P6624.Sphere => (P6624.angularY (n : Space) : ℂ))]
  have hY : (∫ n : P6624.Sphere, (P6624.angularY (n : Space) : ℂ) ∂P6624.angularMeasure) = 0 := by
    rw [integral_complex_ofReal, P6628.quadrupole_mean]
    rfl
  rw [hY, mul_zero, smul_zero]

theorem scalar_vacuum_source_zero (hbar : ℝ) (hhbar : 0 < hbar) (s : P6614.SpinTwoSource) :
    ∀ x : P6614.Coord, wickForm hbar .scalar .scalar x vacuumDomain (sourceDomain s) = 0 := by
  intro x
  rw [wickForm_vacuum_source hbar hhbar, scalar_pair_integral_zero, mul_zero]

private theorem create_single (f : OneParticle) (n : ℕ) (x : symmetricPower n) :
    createFinite f (DFinsupp.single n x) = DFinsupp.single (n+1) (createDegree n f x) := by
  simp only [createFinite, DFinsupp.lsum_single, LinearMap.comp_apply, DFinsupp.lsingle_apply, ContinuousLinearMap.coe_coe]

private theorem create_adjoint_single (f : OneParticle) (n m : ℕ)
    (x : symmetricPower n) (y : symmetricPower m) :
    inner ℂ (finiteEmbedding (createFinite f (DFinsupp.single n x)))
      (finiteEmbedding (DFinsupp.single m y)) =
      inner ℂ (finiteEmbedding (DFinsupp.single n x))
        (finiteEmbedding (annihilateFinite f (DFinsupp.single m y))) := by
  cases m with
  | zero => simp [create_single, annihilate_single_zero, finiteEmbedding_single,
      map_zero, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  | succ m =>
    by_cases h : n = m
    · subst m
      simpa only [create_single, annihilate_single_succ, finiteEmbedding_single,
        lp.inner_single_left, lp.single_apply, Pi.single_eq_same] using
          (ContinuousLinearMap.adjoint_inner_right (createDegree n f) x y).symm
    · have hs : n+1 ≠ m+1 := fun he => h (Nat.succ.inj he)
      simp [create_single, annihilate_single_succ, finiteEmbedding_single,
        lp.inner_single_left, lp.single_apply, h, hs]

theorem createFinite_adjoint (f : OneParticle) (u v : FiniteFock) :
    inner ℂ (finiteEmbedding (createFinite f u)) (finiteEmbedding v) =
      inner ℂ (finiteEmbedding u) (finiteEmbedding (annihilateFinite f v)) := by
  classical
  refine DFinsupp.induction (p := fun u => ∀ v : FiniteFock,
    inner ℂ (finiteEmbedding (createFinite f u)) (finiteEmbedding v) =
      inner ℂ (finiteEmbedding u) (finiteEmbedding (annihilateFinite f v))) u ?_ ?_ v
  · intro v
    simp only [map_zero, inner_zero_left]
  · intro n x u hn hx ihu v
    have hs : inner ℂ (finiteEmbedding (createFinite f (DFinsupp.single n x))) (finiteEmbedding v) =
        inner ℂ (finiteEmbedding (DFinsupp.single n x)) (finiteEmbedding (annihilateFinite f v)) := by
      refine DFinsupp.induction (p := fun v =>
        inner ℂ (finiteEmbedding (createFinite f (DFinsupp.single n x))) (finiteEmbedding v) =
          inner ℂ (finiteEmbedding (DFinsupp.single n x)) (finiteEmbedding (annihilateFinite f v))) v ?_ ?_
      · simp only [map_zero, inner_zero_right]
      · intro m y v hm hy ihv
        simp only [map_add, inner_add_right]
        rw [create_adjoint_single, ihv]
    simp only [map_add, inner_add_left]
    rw [hs, ihu v]

theorem annihilateFinite_adjoint (f : OneParticle) (u v : FiniteFock) :
    inner ℂ (finiteEmbedding u) (finiteEmbedding (createFinite f v)) =
      inner ℂ (finiteEmbedding (annihilateFinite f u)) (finiteEmbedding v) := by
  have h := congrArg star (createFinite_adjoint f v u)
  simpa only [starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re, inner_conj_symm] using h

/-- Literal normal-order operator return on the actual finite core. -/
theorem normalOrderedProduct_pairing (hbar : ℝ) (f g : OneParticle) (u v : FiniteFock) :
    inner ℂ (finiteEmbedding u) (finiteEmbedding (normalOrderedProduct hbar f g v)) =
      wickQuadratic hbar f g u v := by
  simp only [normalOrderedProduct, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.comp_apply, map_smul, map_add, inner_smul_right, inner_add_right]
  rw [annihilateFinite_adjoint f u (createFinite g v),
    annihilateFinite_adjoint g (annihilateFinite f u) v,
    annihilateFinite_adjoint f u (annihilateFinite g v),
    annihilateFinite_adjoint g u (annihilateFinite f v)]
  have hc := congrArg (fun L : FiniteFock →ₗ[ℂ] FiniteFock => L u) (annihilateFinite_commute g f)
  change annihilateFinite g (annihilateFinite f u) = annihilateFinite f (annihilateFinite g u) at hc
  rw [hc]
  rfl

theorem finiteCore_ccr (f g : OneParticle) :
    (annihilateFinite f).comp (createFinite g) -
      (createFinite g).comp (annihilateFinite f) =
        inner ℂ f g • LinearMap.id := by
  apply DFinsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro x
  cases n with
  | zero =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, DFinsupp.lsingle_apply,
      create_single, annihilate_single_succ, annihilate_single_zero, map_zero,
      sub_zero, LinearMap.smul_apply, LinearMap.id_apply]
    have h := congrArg (fun L : symmetricPower 0 →L[ℂ] symmetricPower 0 => L x)
      (ActualQuadraticFieldLaw.degree_ccr_zero f g)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, DFinsupp.single_smul] using
        congrArg (fun y : symmetricPower 0 => (DFinsupp.single 0 y : FiniteFock)) h
  | succ n =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, DFinsupp.lsingle_apply,
      create_single, annihilate_single_succ, LinearMap.smul_apply, LinearMap.id_apply]
    have h := congrArg (fun L : symmetricPower (n+1) →L[ℂ] symmetricPower (n+1) => L x)
      (ActualQuadraticFieldLaw.degree_ccr_succ n f g)
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      DFinsupp.single_sub, DFinsupp.single_smul] using
        congrArg (fun y : symmetricPower (n+1) => (DFinsupp.single (n+1) y : FiniteFock)) h

theorem cutoffField_normal_ordering (hbar : ℝ) (f g : OneParticle) :
    (cutoffField hbar f).comp (cutoffField hbar g) =
      normalOrderedProduct hbar f g +
        ((Real.sqrt hbar : ℂ)^2 * inner ℂ f g) • LinearMap.id := by
  have hc : (annihilateFinite f).comp (createFinite g) =
      inner ℂ f g • LinearMap.id + (createFinite g).comp (annihilateFinite f) := by
    apply LinearMap.ext
    intro v
    have h := congrArg (fun L : FiniteFock →ₗ[ℂ] FiniteFock => L v) (finiteCore_ccr f g)
    change annihilateFinite f (createFinite g v) - createFinite g (annihilateFinite f v) =
      inner ℂ f g • v at h
    change annihilateFinite f (createFinite g v) = inner ℂ f g • v + createFinite g (annihilateFinite f v)
    exact sub_eq_iff_eq_add.mp h
  simp only [cutoffField, normalOrderedProduct, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.add_comp, LinearMap.comp_add, hc, smul_add, smul_smul, pow_two]
  module

/-- Actual vacuum subtraction with the earned sqrt(hbar)^2 coefficient. -/
theorem wickQuadratic_is_vacuum_subtracted (hbar : ℝ) (hhbar : 0 < hbar)
    (f g : OneParticle) (u v : FiniteFock) :
    wickQuadratic hbar f g u v =
      inner ℂ (finiteEmbedding u)
        (finiteEmbedding (cutoffField hbar f (cutoffField hbar g v))) -
      (hbar : ℂ) * inner ℂ f g * inner ℂ (finiteEmbedding u) (finiteEmbedding v) := by
  have h := congrArg (fun L : FiniteFock →ₗ[ℂ] FiniteFock => L v) (cutoffField_normal_ordering hbar f g)
  change cutoffField hbar f (cutoffField hbar g v) =
    normalOrderedProduct hbar f g v + ((Real.sqrt hbar : ℂ)^2 * inner ℂ f g) • v at h
  rw [h, map_add, map_smul, inner_add_right, inner_smul_right,
    normalOrderedProduct_pairing, field_normalization hbar hhbar]
  ring

private theorem lower_pair_sum (u : Space × Space) :
    (∑ a : P6614.Index, P6614.sign a * P6624.lowerMomentum u.1 a * P6624.lowerMomentum u.2 a) =
      P6624.masslessInner u.1 u.2 := by
  delta P6624.lowerMomentum P6624.masslessInner
  simp [Fintype.sum_option, local_sign_none, local_sign_some,
    PiLp.inner_apply, dotProduct, mul_comm]

private theorem first_jet_kernel (s : P6614.SpinTwoSource) (x : P6614.Coord)
    (mu nu : P6614.Index) (u : Space × Space) :
    jetKernel s (.first mu) (.first nu) x u =
      -((P6624.pairSource s u * P6624.lowerMomentum u.1 nu *
        P6624.lowerMomentum u.2 mu : ℝ) : ℂ) * P6614.physicalPhase (P6624.totalMomentum u) x := by
  simp only [jetKernel, jetMultiplier, star_mul', star_neg, starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re,
    Complex.conj_I, Complex.conj_ofReal, neg_neg]
  push_cast
  calc
    _ = (Complex.I^2) * ((P6624.pairSource s u * P6624.lowerMomentum u.1 nu *
        P6624.lowerMomentum u.2 mu : ℝ) : ℂ) * P6614.physicalPhase (P6624.totalMomentum u) x := by push_cast; ring
    _ = _ := by rw [Complex.I_sq]; push_cast; ring

def canonicalKernel (s : P6614.SpinTwoSource) (x : P6614.Coord) (mu nu : P6614.Index)
    (u : Space × Space) : ℂ :=
  (jetKernel s (.first mu) (.first nu) x u + jetKernel s (.first nu) (.first mu) x u)/2 -
    ((eta mu nu/2 : ℝ) : ℂ) * ∑ a : P6614.Index,
      (P6614.sign a : ℂ) * jetKernel s (.first a) (.first a) x u

private theorem canonicalKernel_eq (s : P6614.SpinTwoSource) (x : P6614.Coord)
    (mu nu : P6614.Index) : canonicalKernel s x mu nu = P6624.stressKernel s x mu nu := by
  funext u
  have hsum : (∑ a : P6614.Index, (P6614.sign a : ℂ) * jetKernel s (.first a) (.first a) x u) =
      -((P6624.pairSource s u * P6624.masslessInner u.1 u.2 : ℝ) : ℂ) *
        P6614.physicalPhase (P6624.totalMomentum u) x := by
    simp only [first_jet_kernel]
    calc
      _ = -((P6624.pairSource s u : ℂ) *
          ∑ a : P6614.Index, ((P6614.sign a * P6624.lowerMomentum u.1 a *
            P6624.lowerMomentum u.2 a : ℝ) : ℂ)) * P6614.physicalPhase (P6624.totalMomentum u) x := by
        simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
        push_cast
        simp only [Fintype.sum_option, Fin.sum_univ_succ]
        ring
      _ = _ := by rw [← Complex.ofReal_sum, lower_pair_sum]; push_cast; ring
  unfold canonicalKernel P6624.stressKernel P6624.canonicalStressBracket
  rw [first_jet_kernel, first_jet_kernel, hsum]
  unfold eta
  push_cast
  ring

private theorem canonicalKernel_integral (s : P6614.SpinTwoSource) (x : P6614.Coord)
    (mu nu : P6614.Index) :
    (∫ u, canonicalKernel s x mu nu u ∂P6624.massShellMeasure.prod P6624.massShellMeasure) =
      ((∫ u, jetKernel s (.first mu) (.first nu) x u ∂P6624.massShellMeasure.prod P6624.massShellMeasure) +
        (∫ u, jetKernel s (.first nu) (.first mu) x u ∂P6624.massShellMeasure.prod P6624.massShellMeasure))/2 -
      ((eta mu nu/2 : ℝ) : ℂ) * ∑ a : P6614.Index, (P6614.sign a : ℂ) *
        ∫ u, jetKernel s (.first a) (.first a) x u ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
  have hi (a b : P6614.Index) := jetKernel_integrable s (.first a) (.first b) x
  have hs : Integrable (fun u : Space × Space => ∑ a : P6614.Index,
      (P6614.sign a : ℂ) * jetKernel s (.first a) (.first a) x u)
      (P6624.massShellMeasure.prod P6624.massShellMeasure) :=
    integrable_finset_sum _ (fun a _ => (hi a a).const_mul _)
  unfold canonicalKernel
  simp only [div_eq_mul_inv]
  rw [integral_sub
      (f := fun u => (jetKernel s (.first mu) (.first nu) x u + jetKernel s (.first nu) (.first mu) x u) * (2 : ℂ)⁻¹)
      (g := fun u => (((eta mu nu * (2 : ℝ)⁻¹) : ℝ) : ℂ) * ∑ a : P6614.Index, (P6614.sign a : ℂ) * jetKernel s (.first a) (.first a) x u)
      ((hi mu nu |>.add (hi nu mu)).mul_const _) (hs.const_mul _),
    integral_mul_const, integral_add (hi mu nu) (hi nu mu), integral_const_mul,
    integral_finset_sum _ (fun a _ => (hi a a).const_mul _)]
  simp only [integral_const_mul]

theorem canonicalForm_vacuum_source (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (x : P6614.Coord) (mu nu : P6614.Index) :
    canonicalForm hbar mu nu x vacuumDomain (sourceDomain s) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ) *
        ∫ u, P6624.stressKernel s x mu nu u ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
  have hsum : (∑ a : P6614.Index, (P6614.sign a : ℂ) *
      (((Real.sqrt 2*hbar : ℝ) : ℂ) *
        ∫ u, jetKernel s (.first a) (.first a) x u ∂P6624.massShellMeasure.prod P6624.massShellMeasure)) =
      ((Real.sqrt 2*hbar : ℝ) : ℂ) * ∑ a : P6614.Index, (P6614.sign a : ℂ) *
        ∫ u, jetKernel s (.first a) (.first a) x u ∂P6624.massShellMeasure.prod P6624.massShellMeasure := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  conv_rhs => rw [← canonicalKernel_eq s x mu nu, canonicalKernel_integral]
  unfold canonicalForm
  simp only [wickForm_vacuum_source hbar hhbar s]
  rw [hsum]
  ring

/-- Actual first-variation density, defined from the operator cross term
before comparison with the existing Fourier readout. -/
def variationDensity (hbar : ℝ) (s : P6614.SpinTwoSource) (x : P6614.Coord)
    (mu nu : P6614.Index) : ℝ :=
  2 * (canonicalForm hbar mu nu x vacuumDomain (sourceDomain s)).re

theorem variationDensity_eq_stress (hbar : ℝ) (hhbar : 0 < hbar) (s : P6614.SpinTwoSource)
    (x : P6614.Coord) (mu nu : P6614.Index) :
    variationDensity hbar s x mu nu = P6614.stress s hbar x mu nu := by
  calc
    _ = 2 * ((((Real.sqrt 2*hbar : ℝ) : ℂ) *
        ∫ u, P6624.stressKernel s x mu nu u ∂P6624.massShellMeasure.prod P6624.massShellMeasure).re) :=
      congrArg (fun z : ℂ => 2*z.re) (canonicalForm_vacuum_source hbar hhbar s x mu nu)
    _ = 2*Real.sqrt 2*hbar *
        (∫ u, P6624.stressKernel s x mu nu u ∂P6624.massShellMeasure.prod P6624.massShellMeasure).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    _ = _ := (P6628.actual_stress_physical_pair s hbar x mu nu).symm

theorem variationDensity_smooth (hbar : ℝ) (hhbar : 0 < hbar) (s : P6614.SpinTwoSource)
    (mu nu : P6614.Index) : ContDiff ℝ ∞ (fun x => variationDensity hbar s x mu nu) := by
  simpa only [variationDensity_eq_stress hbar hhbar s] using P6614.actual_stress_smooth s hbar mu nu

theorem improvement_vacuum_source_zero (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (f : SpacetimeTest) (mu nu : P6614.Index) :
    (∫ x : P6614.Coord, improvementTest f mu nu x •
      wickForm hbar .scalar .scalar x vacuumDomain (sourceDomain s)) = 0 := by
  simp only [scalar_vacuum_source_zero hbar hhbar s, smul_zero, integral_zero]

private theorem wickQuadratic_add_left (hbar : ℝ) (f g : OneParticle) (u u' v : FiniteFock) :
    wickQuadratic hbar f g (u+u') v = wickQuadratic hbar f g u v + wickQuadratic hbar f g u' v := by
  simp only [wickQuadratic, map_add, inner_add_left, inner_add_right]
  ring
private theorem wickQuadratic_add_right (hbar : ℝ) (f g : OneParticle) (u v v' : FiniteFock) :
    wickQuadratic hbar f g u (v+v') = wickQuadratic hbar f g u v + wickQuadratic hbar f g u v' := by
  simp only [wickQuadratic, map_add, inner_add_left, inner_add_right]
  ring
private theorem wickQuadratic_smul_left (hbar : ℝ) (f g : OneParticle) (a : ℂ) (u v : FiniteFock) :
    wickQuadratic hbar f g (a • u) v = star a * wickQuadratic hbar f g u v := by
  simp only [wickQuadratic, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re]
  ring
private theorem wickQuadratic_smul_right (hbar : ℝ) (f g : OneParticle) (a : ℂ) (u v : FiniteFock) :
    wickQuadratic hbar f g u (a • v) = a * wickQuadratic hbar f g u v := by
  simp only [wickQuadratic, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re]
  ring
private theorem wickQuadratic_vacuum_zero (hbar : ℝ) (f g : OneParticle) :
    wickQuadratic hbar f g vacuumFinite vacuumFinite = 0 := by
  simp only [wickQuadratic, vacuumFinite, annihilate_single_zero, map_zero,
    inner_zero_left, inner_zero_right, add_zero, mul_zero]

theorem cutoffField_vacuum_contraction (hbar : ℝ) (hhbar : 0 < hbar) (f g : OneParticle) :
    inner ℂ vacuumFock
      (finiteEmbedding (cutoffField hbar f (cutoffField hbar g vacuumFinite))) =
        (hbar : ℂ) * inner ℂ f g := by
  have h := wickQuadratic_is_vacuum_subtracted hbar hhbar f g vacuumFinite vacuumFinite
  rw [wickQuadratic_vacuum_zero, vacuumFinite_embedding,
    inner_self_eq_norm_sq_to_K, vacuumFock_norm] at h
  simpa using (sub_eq_zero.mp h.symm)

/-- Wick subtraction uses the vacuum expectation of the SAME actual fields. -/
theorem wickQuadratic_vacuum_subtraction (hbar : ℝ) (hhbar : 0 < hbar)
    (f g : OneParticle) (u v : FiniteFock) :
    wickQuadratic hbar f g u v =
      inner ℂ (finiteEmbedding u)
        (finiteEmbedding (cutoffField hbar f (cutoffField hbar g v))) -
      inner ℂ vacuumFock
        (finiteEmbedding (cutoffField hbar f (cutoffField hbar g vacuumFinite))) *
          inner ℂ (finiteEmbedding u) (finiteEmbedding v) := by
  rw [cutoffField_vacuum_contraction hbar hhbar]
  exact wickQuadratic_is_vacuum_subtracted hbar hhbar f g u v

theorem wickForm_symmetric (hbar : ℝ) (j l : FieldJet) (x : P6614.Coord)
    (u v : commonDomain) : wickForm hbar j l x u v = wickForm hbar l j x u v := by
  exact wickQuadratic_symmetric hbar _ _ _ _

theorem canonicalForm_normal_product (hbar : ℝ) (mu nu : P6614.Index) (x : P6614.Coord)
    (u v : commonDomain) :
    canonicalForm hbar mu nu x u v =
      wickForm hbar (.first mu) (.first nu) x u v - ((eta mu nu/2 : ℝ) : ℂ) *
        ∑ a : P6614.Index, (P6614.sign a : ℂ) * wickForm hbar (.first a) (.first a) x u v := by
  unfold canonicalForm
  rw [wickForm_symmetric hbar (.first nu) (.first mu)]
  ring

private theorem normalization_sq (e : ℝ) : normalization e ^ 2 = 1/(1+e^2) := by
  unfold normalization
  rw [one_div_pow, Real.sq_sqrt (by positivity)]

private theorem wickQuadratic_state_polynomial (hbar : ℝ) (f g : OneParticle)
    (s : P6614.SpinTwoSource) (e : ℝ) :
    wickQuadratic hbar f g (stateFinite s e) (stateFinite s e) =
      ((1/(1+e^2) : ℝ) : ℂ) *
        ((e : ℂ)*wickQuadratic hbar f g vacuumFinite (sourceFinite s) +
          (e : ℂ)*wickQuadratic hbar f g (sourceFinite s) vacuumFinite +
          ((e^2 : ℝ) : ℂ)*wickQuadratic hbar f g (sourceFinite s) (sourceFinite s)) := by
  have hc : (normalization e : ℂ)^2 = ((1/(1+e^2) : ℝ) : ℂ) := by
    exact_mod_cast normalization_sq e
  simp only [stateFinite, wickQuadratic_smul_left, wickQuadratic_smul_right,
    wickQuadratic_add_left, wickQuadratic_add_right, starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re, Complex.conj_ofReal,
    wickQuadratic_vacuum_zero]
  calc
    _ = (normalization e : ℂ)^2 *
        ((e : ℂ)*wickQuadratic hbar f g vacuumFinite (sourceFinite s) +
          (e : ℂ)*wickQuadratic hbar f g (sourceFinite s) vacuumFinite +
          ((e^2 : ℝ) : ℂ)*wickQuadratic hbar f g (sourceFinite s) (sourceFinite s)) := by
      push_cast
      ring
    _ = _ := by rw [hc]

private theorem state_localized (s : P6614.SpinTwoSource) (e : ℝ) :
    localized (annulus (sourceAnnulus s)) (stateFinite s e) :=
  localized_smul (localized_add (vacuum_localized _) (localized_smul (sourceFinite_localized s) (e : ℂ)))
    (normalization e : ℂ)

theorem wickForm_state_polynomial (hbar : ℝ) (j l : FieldJet)
    (s : P6614.SpinTwoSource) (e : ℝ) (x : P6614.Coord) :
    wickForm hbar j l x (stateDomain s e) (stateDomain s e) =
      ((1/(1+e^2) : ℝ) : ℂ) *
        ((e : ℂ)*wickForm hbar j l x vacuumDomain (sourceDomain s) +
          (e : ℂ)*wickForm hbar j l x (sourceDomain s) vacuumDomain +
          ((e^2 : ℝ) : ℂ)*wickForm hbar j l x (sourceDomain s) (sourceDomain s)) := by
  rw [wickForm_eq_cutoff hbar j l (stateDomain s e) (stateDomain s e)
      (state_localized s e) (state_localized s e),
    wickForm_eq_cutoff hbar j l vacuumDomain (sourceDomain s)
      (vacuum_localized (sourceAnnulus s)) (sourceFinite_localized s),
    wickForm_eq_cutoff hbar j l (sourceDomain s) vacuumDomain
      (sourceFinite_localized s) (vacuum_localized (sourceAnnulus s)),
    wickForm_eq_cutoff hbar j l (sourceDomain s) (sourceDomain s)
      (sourceFinite_localized s) (sourceFinite_localized s)]
  exact wickQuadratic_state_polynomial hbar _ _ s e

theorem canonicalForm_state_polynomial (hbar : ℝ) (s : P6614.SpinTwoSource)
    (e : ℝ) (x : P6614.Coord) (mu nu : P6614.Index) :
    canonicalForm hbar mu nu x (stateDomain s e) (stateDomain s e) =
      ((1/(1+e^2) : ℝ) : ℂ) *
        ((e : ℂ)*canonicalForm hbar mu nu x vacuumDomain (sourceDomain s) +
          (e : ℂ)*canonicalForm hbar mu nu x (sourceDomain s) vacuumDomain +
          ((e^2 : ℝ) : ℂ)*canonicalForm hbar mu nu x (sourceDomain s) (sourceDomain s)) := by
  unfold canonicalForm
  simp only [wickForm_state_polynomial, mul_add, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  simp only [Fintype.sum_option, Fin.sum_univ_succ]
  ring

private theorem weighted_polynomial_integral {A B C : P6614.Coord → ℂ} (w : P6614.Coord → ℝ)
    (hA : Integrable (fun x => w x • A x)) (hB : Integrable (fun x => w x • B x))
    (hC : Integrable (fun x => w x • C x)) (a b c : ℂ) :
    (∫ x, w x • (a*A x+b*B x+c*C x)) =
      a*(∫ x, w x • A x)+b*(∫ x, w x • B x)+c*(∫ x, w x • C x) := by
  have he : (fun x => w x • (a*A x+b*B x+c*C x)) =
      (fun x => a*(w x • A x)+b*(w x • B x)+c*(w x • C x)) := by
    funext x
    simp only [Complex.real_smul]
    ring
  rw [he]
  calc
    _ = (∫ x, a*(w x • A x)+b*(w x • B x)) + (∫ x, c*(w x • C x)) :=
      integral_add ((hA.const_mul a).add (hB.const_mul b)) (hC.const_mul c)
    _ = ((∫ x, a*(w x • A x)) + (∫ x, b*(w x • B x))) + (∫ x, c*(w x • C x)) :=
      congrArg (fun z : ℂ => z + (∫ x, c*(w x • C x)))
        (integral_add (hA.const_mul a) (hB.const_mul b))
    _ = _ := by simp only [integral_const_mul]

theorem improvedStressSmear_state_polynomial (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (s : P6614.SpinTwoSource) (e : ℝ) :
    improvedStressSmear hbar f mu nu (stateDomain s e) (stateDomain s e) =
      ((1/(1+e^2) : ℝ) : ℂ) *
        ((e : ℂ)*improvedStressSmear hbar f mu nu vacuumDomain (sourceDomain s) +
          (e : ℂ)*improvedStressSmear hbar f mu nu (sourceDomain s) vacuumDomain +
          ((e^2 : ℝ) : ℂ)*improvedStressSmear hbar f mu nu (sourceDomain s) (sourceDomain s)) := by
  let a : ℂ := ((1/(1+e^2) : ℝ) : ℂ) * (e : ℂ)
  let c : ℂ := ((1/(1+e^2) : ℝ) : ℂ) * ((e^2 : ℝ) : ℂ)
  have hc := weighted_polynomial_integral f.value
    (canonicalSmear_integrable hbar f mu nu vacuumDomain (sourceDomain s))
    (canonicalSmear_integrable hbar f mu nu (sourceDomain s) vacuumDomain)
    (canonicalSmear_integrable hbar f mu nu (sourceDomain s) (sourceDomain s)) a a c
  have hs := weighted_polynomial_integral (improvementTest f mu nu)
    (improvementSmear_integrable hbar f mu nu vacuumDomain (sourceDomain s))
    (improvementSmear_integrable hbar f mu nu (sourceDomain s) vacuumDomain)
    (improvementSmear_integrable hbar f mu nu (sourceDomain s) (sourceDomain s)) a a c
  have hce : (∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x (stateDomain s e) (stateDomain s e)) =
      a*(∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x vacuumDomain (sourceDomain s)) +
      a*(∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x (sourceDomain s) vacuumDomain) +
      c*(∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x (sourceDomain s) (sourceDomain s)) := by
    rw [← hc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change f.value x • canonicalForm hbar mu nu x (stateDomain s e) (stateDomain s e) = _
      rw [canonicalForm_state_polynomial]
      dsimp [a, c]
      ring)
  have hse : (∫ x : P6614.Coord, improvementTest f mu nu x •
      wickForm hbar .scalar .scalar x (stateDomain s e) (stateDomain s e)) =
      a*(∫ x : P6614.Coord, improvementTest f mu nu x •
        wickForm hbar .scalar .scalar x vacuumDomain (sourceDomain s)) +
      a*(∫ x : P6614.Coord, improvementTest f mu nu x •
        wickForm hbar .scalar .scalar x (sourceDomain s) vacuumDomain) +
      c*(∫ x : P6614.Coord, improvementTest f mu nu x •
        wickForm hbar .scalar .scalar x (sourceDomain s) (sourceDomain s)) := by
    rw [← hs]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change improvementTest f mu nu x • wickForm hbar .scalar .scalar x (stateDomain s e) (stateDomain s e) = _
      rw [wickForm_state_polynomial]
      dsimp [a, c]
      ring)
  unfold improvedStressSmear
  rw [hce, hse]
  dsimp [a, c]
  ring

private theorem canonicalForm_hermitian (hbar : ℝ) (mu nu : P6614.Index) (x : P6614.Coord)
    (u v : commonDomain) : star (canonicalForm hbar mu nu x v u) = canonicalForm hbar mu nu x u v := by
  simp only [canonicalForm, star_sub, star_div₀, star_add, star_mul', star_sum,
    starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re, Complex.conj_ofReal, star_ofNat, wickForm_hermitian]

theorem improvedStressSmear_hermitian (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (u v : commonDomain) :
    star (improvedStressSmear hbar f mu nu v u) = improvedStressSmear hbar f mu nu u v := by
  have hc : star (∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x v u) =
      ∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x u v := by
    rw [complex_star_integral]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      simp only [Complex.real_smul, star_mul', starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re,
        Complex.conj_ofReal, canonicalForm_hermitian])
  have hs : star (∫ x : P6614.Coord, improvementTest f mu nu x • wickForm hbar .scalar .scalar x v u) =
      ∫ x : P6614.Coord, improvementTest f mu nu x • wickForm hbar .scalar .scalar x u v := by
    rw [complex_star_integral]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      simp only [Complex.real_smul, star_mul', starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re,
        Complex.conj_ofReal, wickForm_hermitian])
  simp only [improvedStressSmear, star_add, star_mul', star_div₀, star_one, star_ofNat, hc, hs, complex_star_real]

theorem stressExpectation_polynomial (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (s : P6614.SpinTwoSource) (e : ℝ) :
    stressExpectation hbar f mu nu s e =
      (2*e*(improvedStressSmear hbar f mu nu vacuumDomain (sourceDomain s)).re +
        e^2*(improvedStressSmear hbar f mu nu (sourceDomain s) (sourceDomain s)).re)/(1+e^2) := by
  have hh : improvedStressSmear hbar f mu nu (sourceDomain s) vacuumDomain =
      star (improvedStressSmear hbar f mu nu vacuumDomain (sourceDomain s)) :=
    (improvedStressSmear_hermitian hbar f mu nu (sourceDomain s) vacuumDomain).symm
  rw [stressExpectation, improvedStressSmear_state_polynomial, hh]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, Complex.conj_re, complex_star_re]
  ring

theorem stressExpectation_hasDerivAt_cross (hbar : ℝ) (f : SpacetimeTest) (mu nu : P6614.Index)
    (s : P6614.SpinTwoSource) :
    HasDerivAt (stressExpectation hbar f mu nu s)
      (2*(improvedStressSmear hbar f mu nu vacuumDomain (sourceDomain s)).re) 0 := by
  let A := (improvedStressSmear hbar f mu nu vacuumDomain (sourceDomain s)).re
  let B := (improvedStressSmear hbar f mu nu (sourceDomain s) (sourceDomain s)).re
  have hn : HasDerivAt (fun e : ℝ => 2*e*A+e^2*B) (2*A) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const A).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const B) using 1 <;> norm_num
  have hd : HasDerivAt (fun e : ℝ => 1+e^2) 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) 1).add ((hasDerivAt_id (0 : ℝ)).pow 2) using 1 <;> norm_num
  have h := hn.div hd (by norm_num)
  have he : stressExpectation hbar f mu nu s = (fun e : ℝ => (2*e*A+e^2*B)/(1+e^2)) := by
    funext e
    exact stressExpectation_polynomial hbar f mu nu s e
  rw [he]
  simpa [A, B] using h

theorem improved_cross_density (hbar : ℝ) (hhbar : 0 < hbar) (s : P6614.SpinTwoSource)
    (f : SpacetimeTest) (mu nu : P6614.Index) :
    2*(improvedStressSmear hbar f mu nu vacuumDomain (sourceDomain s)).re =
      ∫ x : P6614.Coord, f.value x * P6614.stress s hbar x mu nu := by
  rw [improvedStressSmear, improvement_vacuum_source_zero hbar hhbar, mul_zero, add_zero]
  change 2 * RCLike.re (∫ x : P6614.Coord, f.value x • canonicalForm hbar mu nu x vacuumDomain (sourceDomain s)) = _
  rw [← integral_re (𝕜 := ℂ) (canonicalSmear_integrable hbar f mu nu vacuumDomain (sourceDomain s)),
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change 2 * (f.value x • canonicalForm hbar mu nu x vacuumDomain (sourceDomain s)).re =
      f.value x * P6614.stress s hbar x mu nu
    have h := variationDensity_eq_stress hbar hhbar s x mu nu
    change 2 * (canonicalForm hbar mu nu x vacuumDomain (sourceDomain s)).re =
      P6614.stress s hbar x mu nu at h
    calc
      _ = f.value x * (2 * (canonicalForm hbar mu nu x vacuumDomain (sourceDomain s)).re) := by
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        ring
      _ = _ := congrArg (fun a : ℝ => f.value x*a) h)

/-- The actual normalized Fock family's improved-stress distribution has
the ORIGINAL pointwise smooth P6614 stress as its first-variation density.
Every compact smooth spacetime test is retained. -/
theorem actual_improved_stress_first_variation (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (f : SpacetimeTest) (mu nu : P6614.Index) :
    HasDerivAt (stressExpectation hbar f mu nu s)
      (∫ x : P6614.Coord, f.value x * P6614.stress s hbar x mu nu) 0 := by
  exact Eq.mp
    (congrArg (fun a : ℝ => HasDerivAt (stressExpectation hbar f mu nu s) a 0)
      (improved_cross_density hbar hhbar s f mu nu))
    (stressExpectation_hasDerivAt_cross hbar f mu nu s)

/-- The return is pointwise: no different continuous density can represent
the same tested first variation. This rules out stopping at an unrelated
weak equality or changing the comparison readout. -/
theorem actual_improved_stress_unique_density (hbar : ℝ) (hhbar : 0 < hbar)
    (s : P6614.SpinTwoSource) (mu nu : P6614.Index) (d : P6614.Coord → ℝ)
    (hd : Continuous d)
    (hrep : ∀ f : SpacetimeTest,
      HasDerivAt (stressExpectation hbar f mu nu s) (∫ x : P6614.Coord, f.value x*d x) 0) :
    ∀ x, d x = P6614.stress s hbar x mu nu := by
  have hs : Continuous (fun x => P6614.stress s hbar x mu nu) :=
    (P6614.actual_stress_smooth s hbar mu nu).continuous
  have he : d =ᵐ[(volume : Measure P6614.Coord)] (fun x => P6614.stress s hbar x mu nu) := by
    apply ae_eq_of_integral_contDiff_smul_eq hd.locallyIntegrable hs.locallyIntegrable
    intro g hg hc
    let f : SpacetimeTest := ⟨g, hg, hc⟩
    have h := (hrep f).unique (actual_improved_stress_first_variation hbar hhbar s f mu nu)
    simpa only [f, smul_eq_mul] using h
  have hfun : d = (fun x => P6614.stress s hbar x mu nu) :=
    (hd.ae_eq_iff_eq (volume : Measure P6614.Coord) hs).mp he
  exact fun x => congrFun hfun x

private theorem createFinite_smear_add (f g : OneParticle) :
    createFinite (f+g) = createFinite f + createFinite g := by
  apply DFinsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, LinearMap.add_apply, create_single,
    ActualQuadraticFieldLaw.createDegree_add, ContinuousLinearMap.add_apply, DFinsupp.single_add]
private theorem createFinite_smear_smul (a : ℂ) (f : OneParticle) :
    createFinite (a • f) = a • createFinite f := by
  apply DFinsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, LinearMap.smul_apply, create_single,
    ActualQuadraticFieldLaw.createDegree_smul, ContinuousLinearMap.smul_apply, DFinsupp.single_smul]

private theorem createFock_continuous (v : FiniteFock) :
    Continuous (fun f : OneParticle => finiteEmbedding (createFinite f v)) := by
  classical
  refine DFinsupp.induction (p := fun v =>
    Continuous (fun f : OneParticle => finiteEmbedding (createFinite f v))) v ?_ ?_
  · simpa only [map_zero] using (continuous_const : Continuous (fun _ : OneParticle => (0 : SymmetricFock)))
  · intro n x v hn hx ih
    have hs := (lp.singleContinuousLinearMap ℂ (fun k => symmetricPower k) 2 (n+1)).continuous.comp
      ((ActualQuadraticFieldLaw.creatorFamily n).continuous.clm_apply
        (continuous_const : Continuous (fun _ : OneParticle => x)))
    have hs' : Continuous (fun f : OneParticle => finiteEmbedding (createFinite f (DFinsupp.single n x))) := by
      simpa only [create_single, finiteEmbedding_single, lp.singleContinuousLinearMap_apply,
        ActualQuadraticFieldLaw.creatorFamily_apply] using hs
    simpa only [map_add] using hs'.add ih

private def createFockFamily (v : FiniteFock) : OneParticle →L[ℂ] SymmetricFock where
  toFun f := finiteEmbedding (createFinite f v)
  map_add' f g := by rw [createFinite_smear_add, LinearMap.add_apply, map_add]
  map_smul' a f := by
    rw [createFinite_smear_smul, LinearMap.smul_apply, map_smul]
    rfl
  cont := createFock_continuous v

private theorem cutoffTest_weak_functional (N : ℕ) (L : OneParticle →L[ℂ] ℂ)
    (x : P6614.Coord) (mu : P6614.Index) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => L (cutoffTest .scalar N (x+t • P6614.basis mu)))
      (L (cutoffTest (.first mu) N (x+t0 • P6614.basis mu))) t0 := by
  simpa only [InnerProductSpace.toDual_symm_apply] using
    cutoffTest_weak_derivative N ((InnerProductSpace.toDual ℂ OneParticle).symm L) x mu t0

/-- Actual weak derivative of the cutoff field itself, on EVERY finite
particle matrix element. The derivative jets are not declared readout
fields: this follows from the actual Hilbert profile derivative, Riesz
duality, creation and its proved adjoint. -/
theorem cutoffField_weak_derivative (hbar : ℝ) (N : ℕ) (u v : FiniteFock)
    (x : P6614.Coord) (mu : P6614.Index) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => inner ℂ (finiteEmbedding u)
      (finiteEmbedding (cutoffField hbar (cutoffTest .scalar N (x+t • P6614.basis mu)) v)))
      (inner ℂ (finiteEmbedding u)
        (finiteEmbedding (cutoffField hbar (cutoffTest (.first mu) N (x+t0 • P6614.basis mu)) v))) t0 := by
  let Lc : OneParticle →L[ℂ] ℂ := (innerSL ℂ (finiteEmbedding u)).comp (createFockFamily v)
  let La : OneParticle →L[ℂ] ℂ := (innerSL ℂ (finiteEmbedding v)).comp (createFockFamily u)
  have hp (f : OneParticle) : inner ℂ (finiteEmbedding u) (finiteEmbedding (cutoffField hbar f v)) =
      (Real.sqrt hbar : ℂ) * (star (La f)+Lc f) := by
    simp only [cutoffField, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
      inner_smul_right, inner_add_right]
    rw [← createFinite_adjoint f u v]
    change (Real.sqrt hbar : ℂ) *
      (inner ℂ (finiteEmbedding (createFinite f u)) (finiteEmbedding v) +
        inner ℂ (finiteEmbedding u) (finiteEmbedding (createFinite f v))) = _
    simp only [La, Lc, ContinuousLinearMap.comp_apply, createFockFamily,
      inner_conj_symm, starRingEnd_apply, complex_star_real, complex_star_I, complex_star_inner, complex_star_re,
      innerSL_apply_apply]
    rfl
  have hc := cutoffTest_weak_functional N Lc x mu t0
  have ha := (cutoffTest_weak_functional N La x mu t0).star
  have h := (ha.add hc).const_mul (Real.sqrt hbar : ℂ)
  have he : (fun t : ℝ => inner ℂ (finiteEmbedding u)
      (finiteEmbedding (cutoffField hbar (cutoffTest .scalar N (x+t • P6614.basis mu)) v))) =
      (fun t : ℝ => (Real.sqrt hbar : ℂ) *
        (star (La (cutoffTest .scalar N (x+t • P6614.basis mu))) +
          Lc (cutoffTest .scalar N (x+t • P6614.basis mu)))) := funext (fun t => hp _)
  rw [he, hp]
  exact h

end SixBirdsQGGR.Continuum.P6648

end
