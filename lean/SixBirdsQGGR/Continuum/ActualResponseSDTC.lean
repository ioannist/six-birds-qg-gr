import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic
import SixBirdsNeedles.XiCore.Residual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import SixBirdsNeedles.XiCore.DataProcessing
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open SixBirdsNeedles.XiCore
noncomputable section

/- Existing source import: SixBirdsDualityConfinement.DualityConfinement.ConcreteCore -/
/-! Concrete real Hilbert-space operators underlying self-dual trace confinement. -/
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.ConcreteCore
open Filter InnerProductSpace
open scoped Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Anti-invariant projection of an isometric involution. -/
noncomputable def pminus (S : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Y - S.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem pminus_apply (S : Y ≃ₗᵢ[ℝ] Y) (v : Y) :
    pminus S v = (1 / 2 : ℝ) • (v - S v) := rfl

theorem pminus_anti (S : Y ≃ₗᵢ[ℝ] Y) (hS : Function.Involutive S) (v : Y) :
    S (pminus S v) = -pminus S v := by
  simp only [pminus_apply, map_smul, map_sub, hS v]
  rw [← neg_sub, smul_neg]

theorem pminus_eq_self (S : Y ≃ₗᵢ[ℝ] Y) {v : Y} (hv : S v = -v) :
    pminus S v = v := by
  simp only [pminus_apply, hv, sub_neg_eq_add, ← two_smul ℝ v, smul_smul]
  norm_num

theorem pminus_idempotent (S : Y ≃ₗᵢ[ℝ] Y) (hS : Function.Involutive S) :
    (pminus S).comp (pminus S) = pminus S := by
  ext v
  exact pminus_eq_self S (pminus_anti S hS v)

theorem pminus_range (S : Y ≃ₗᵢ[ℝ] Y) (hS : Function.Involutive S) (v : Y) :
    v ∈ LinearMap.range (pminus S).toLinearMap ↔ S v = -v := by
  constructor
  · rintro ⟨w, rfl⟩
    exact pminus_anti S hS w
  · intro hv
    exact ⟨v, pminus_eq_self S hv⟩

theorem pminus_symmetric (S : Y ≃ₗᵢ[ℝ] Y) (hS : Function.Involutive S) :
    (pminus S).IsSymmetric := by
  intro v w
  change inner ℝ (pminus S v) w = inner ℝ v (pminus S w)
  have hs : inner ℝ (S v) w = inner ℝ v (S w) := by
    simpa only [hS w] using S.inner_map_map v (S w)
  simp only [pminus_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, hs]

/-- The residual is orthogonal to the entire anti-invariant eigenspace. -/
theorem pminus_orthogonal (S : Y ≃ₗᵢ[ℝ] Y) (hS : Function.Involutive S)
    (v w : Y) (hw : S w = -w) : inner ℝ (v - pminus S v) w = 0 := by
  have hs : inner ℝ (pminus S v) w = inner ℝ v (pminus S w) :=
    pminus_symmetric S hS v w
  rw [inner_sub_left, hs, pminus_eq_self S hw, sub_self]

theorem pminus_selfAdjoint [CompleteSpace Y] (S : Y ≃ₗᵢ[ℝ] Y)
    (hS : Function.Involutive S) : IsSelfAdjoint (pminus S) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (pminus_symmetric S hS)

/-- The actual anti-invariant readout, with no separation built into it. -/
noncomputable def psiMinus {X : Type*} (S : Y ≃ₗᵢ[ℝ] Y) (psi : X → Y) : X → Y :=
  fun x => pminus S (psi x)

theorem psiMinus_equivariant {X : Type*} (J : X → X) (S : Y ≃ₗᵢ[ℝ] Y)
    (hS : Function.Involutive S) (psi : X → Y) (heq : ∀ x, psi (J x) = S (psi x))
    (x : X) : psiMinus S psi (J x) = -psiMinus S psi x := by
  simp only [psiMinus, pminus_apply, heq, hS (psi x)]
  rw [← neg_sub, smul_neg]

theorem psiMinus_fixed {X : Type*} (J : X → X) (S : Y ≃ₗᵢ[ℝ] Y)
    (hS : Function.Involutive S) (psi : X → Y) (heq : ∀ x, psi (J x) = S (psi x))
    {x : X} (hx : J x = x) : psiMinus S psi x = 0 := by
  have h := psiMinus_equivariant J S hS psi heq x
  rw [hx] at h
  have hh : (2 : ℝ) • psiMinus S psi x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

variable [FiniteDimensional ℝ Y]

/-- Ordinary linear trace as a linear functional on continuous operators. -/
noncomputable def opTrace : (Y →L[ℝ] Y) →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ Y).comp (ContinuousLinearMap.coeLM ℝ)

@[simp] theorem opTrace_rankOne (v : Y) :
    opTrace (rankOne ℝ v v) = ‖v‖ ^ 2 := by
  exact (trace_rankOne v v).trans (real_inner_self_eq_norm_sq v)

theorem positive_trace_nonneg {T : Y →L[ℝ] Y} (hT : T.IsPositive) :
    0 ≤ opTrace T := by
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hT
  simp only [map_sum, opTrace_rankOne]
  exact Finset.sum_nonneg fun i _ => sq_nonneg ‖u i‖

theorem positive_trace_zero {T : Y →L[ℝ] Y} (hT : T.IsPositive)
    (hz : opTrace T = 0) : T = 0 := by
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hT
  simp only [map_sum, opTrace_rankOne] at hz
  have hu : ∀ i : Fin m, u i = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖u i‖)).mp hz i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  simp [hu]

theorem trace_mono {A B : Y →L[ℝ] Y} (h : (B - A).IsPositive) :
    opTrace A ≤ opTrace B := by
  have hh := positive_trace_nonneg h
  simpa only [map_sub, sub_nonneg] using hh

/-- Positive trace squeeze for actual operators and an actual limit. -/
theorem cone_squeeze {A : Y →L[ℝ] Y} (hA : A.IsPositive)
    (B : ℕ → Y →L[ℝ] Y) (hdom : ∀ n, (B n - A).IsPositive)
    (hlim : Tendsto (fun n => opTrace (B n)) atTop (𝓝 0)) : A = 0 := by
  apply positive_trace_zero hA
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Eventually.of_forall fun n => trace_mono (hdom n)))
    (positive_trace_nonneg hA)

omit [FiniteDimensional ℝ Y] in
theorem conjugation_positive {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [CompleteSpace Y]
    {T : Z →L[ℝ] Z} (hT : T.IsPositive) (iota : Z →L[ℝ] Y) :
    (iota.comp (T.comp iota.adjoint)).IsPositive :=
  hT.conj_adjoint iota

omit [FiniteDimensional ℝ Y] in
theorem conjugation_mono {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [CompleteSpace Y]
    {A B : Z →L[ℝ] Z} (h : (B - A).IsPositive) (iota : Z →L[ℝ] Y) :
    (iota.comp (B.comp iota.adjoint) - iota.comp (A.comp iota.adjoint)).IsPositive := by
  simpa only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    using conjugation_positive h iota

/-- Moving spaces may depend on the stage. Positivity of moving `A`, `B` and
of the tail is unnecessary once the two domination inequalities are supplied. -/
theorem exhaustive_squeeze [CompleteSpace Y]
    {A_X : Y →L[ℝ] Y} (hX : A_X.IsPositive)
    {Z : ℕ → Type*} [∀ n, NormedAddCommGroup (Z n)]
    [∀ n, InnerProductSpace ℝ (Z n)] [∀ n, FiniteDimensional ℝ (Z n)]
    (iota : ∀ n, Z n →L[ℝ] Y) (A B : ∀ n, Z n →L[ℝ] Z n)
    (T : ℕ → Y →L[ℝ] Y)
    (hdom : ∀ n, (B n - A n).IsPositive)
    (hex : ∀ n, ((iota n).comp ((A n).comp (iota n).adjoint) + T n - A_X).IsPositive)
    (hlim : Tendsto (fun n => opTrace ((iota n).comp ((B n).comp (iota n).adjoint)) +
      opTrace (T n)) atTop (𝓝 0)) : A_X = 0 := by
  apply cone_squeeze hX (fun n => (iota n).comp ((B n).comp (iota n).adjoint) + T n)
  · intro n
    have hh := (conjugation_mono (hdom n) (iota n)).add (hex n)
    convert hh using 1
    abel
  · simpa only [map_add] using hlim

end SixBirdsQGGR.Continuum.ActualResponseSDTC.ConcreteCore


/- Existing source import: SixBirdsNeedles.MainCore.Douglas -/
/-! Contractive Douglas factorization on Hilbert spaces, with no finite-dimensional
or closed-range assumption. The factor is constructed on the closure of the source range. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
open SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Restrict the codomain to the closure of the represented range. -/
def closureRangeMap (W : E →L[𝕜] F) : E →ₗ[𝕜] W.range.topologicalClosure :=
  W.toLinearMap.codRestrict W.range.topologicalClosure
    (fun x => W.range.le_topologicalClosure ⟨x, rfl⟩)

omit [CompleteSpace E] [CompleteSpace F] in
theorem closureRangeMap_dense (W : E →L[𝕜] F) : DenseRange (closureRangeMap W) := by
  change DenseRange (Set.inclusion subset_closure ∘ Set.rangeFactorization W)
  exact ((denseRange_inclusion_iff subset_closure).2 (Set.Subset.refl _)).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

/-- Extend the dominated map from range W to its closure, then project onto that closure. -/
def douglasFactor (V : E →L[𝕜] G) (W : E →L[𝕜] F) : F →L[𝕜] G :=
  (V.toLinearMap.extendOfNorm (closureRangeMap W)) ∘L W.range.topologicalClosure.orthogonalProjection

omit [CompleteSpace E] in
/-- The norm-domination premise constructs a bounded factor, not merely a kernel inclusion. -/
theorem douglasFactor_apply (V : E →L[𝕜] G) (W : E →L[𝕜] F)
    (h : ∀ x, ‖V x‖ ≤ ‖W x‖) (x : E) : douglasFactor V W (W x) = V x := by
  have hnorm : ∃ c : ℝ, ∀ x, ‖V.toLinearMap x‖ ≤ c * ‖closureRangeMap W x‖ :=
    ⟨1, by simpa using h⟩
  have hp : W.range.topologicalClosure.orthogonalProjection (W x) = closureRangeMap W x :=
    W.range.topologicalClosure.orthogonalProjection_mem_subspace_eq_self (closureRangeMap W x)
  change V.toLinearMap.extendOfNorm (closureRangeMap W)
    (W.range.topologicalClosure.orthogonalProjection (W x)) = V x
  rw [hp]
  exact LinearMap.extendOfNorm_eq (closureRangeMap_dense W) hnorm x

omit [CompleteSpace E] in
/-- The constructed factor has norm at most one. -/
theorem douglasFactor_norm (V : E →L[𝕜] G) (W : E →L[𝕜] F)
    (h : ∀ x, ‖V x‖ ≤ ‖W x‖) : ‖douglasFactor V W‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  have he := LinearMap.norm_extendOfNorm_apply_le (f := V.toLinearMap)
    (e := closureRangeMap W) (closureRangeMap_dense W) 1 (by simpa using h)
    (W.range.topologicalClosure.orthogonalProjection y)
  calc
    ‖douglasFactor V W y‖ ≤ ‖W.range.topologicalClosure.orthogonalProjection y‖ := by
      simpa only [one_mul] using he
    _ ≤ 1 * ‖y‖ := by simpa only [one_mul] using
      W.range.topologicalClosure.norm_orthogonalProjection_apply_le y

/-- Domination of squared responses is equivalent to pointwise norm domination. -/
theorem adjoint_gram_domination_iff (V : E →L[𝕜] G) (W : E →L[𝕜] F) :
    Loewner (V† ∘L V) (W† ∘L W) ↔ ∀ x, ‖V x‖ ≤ ‖W x‖ := by
  simp only [Loewner, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact forall_congr' fun x => sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Full bounded-Hilbert-space Douglas equivalence, including nonclosed ranges. -/
theorem douglas_domination (V : E →L[𝕜] G) (W : E →L[𝕜] F) :
    Loewner (V† ∘L V) (W† ∘L W) ↔ ∃ T : F →L[𝕜] G, ‖T‖ ≤ 1 ∧ V = T ∘L W := by
  rw [adjoint_gram_domination_iff]
  constructor
  · intro h
    refine ⟨douglasFactor V W, douglasFactor_norm V W h, ?_⟩
    ext x
    exact (douglasFactor_apply V W h x).symm
  · rintro ⟨T, hT, rfl⟩ x
    calc
      ‖(T ∘L W) x‖ ≤ ‖T‖ * ‖W x‖ := T.le_opNorm (W x)
      _ ≤ 1 * ‖W x‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg (W x))
      _ = ‖W x‖ := one_mul _

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsNeedles.MainCore.Ledger -/
/-! Positive object ledgers constructed as Bochner integrals of rank-one operators.
The measure and response are genuine, not finite-weight surrogates. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
open SixBirdsNeedles.XiCore InnerProductSpace
variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The actual positive object ledger of a response. -/
def objectLedger (μ : Measure X) (f : X → Y) : Y →L[ℝ] Y :=
  ∫ x, rankOne ℝ (f x) (f x) ∂μ

omit [CompleteSpace Y] in
/-- Square-integrable strongly measurable readouts give an integrable operator field. -/
theorem integrable_rankOne (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    Integrable (fun x => rankOne ℝ (f x) (f x)) μ := by
  have hc : Continuous (fun y : Y => rankOne ℝ y y) :=
    (rankOne ℝ).continuous.clm_apply continuous_id
  apply hL2.mono' (hc.comp_aestronglyMeasurable hf)
  filter_upwards [] with x
  simp [pow_two]

omit [CompleteSpace Y] in
/-- The L2 condition is exactly Bochner integrability of the positive rank-one field. -/
theorem integrable_rankOne_iff (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) :
    Integrable (fun x => rankOne ℝ (f x) (f x)) μ ↔
      Integrable (fun x => ‖f x‖ ^ 2) μ := by
  constructor
  · intro h
    simpa only [norm_rankOne, ← pow_two] using h.norm
  · exact integrable_rankOne μ f hf

/-- Each quadratic readout of the operator is the integral of a squared scalar response. -/
theorem objectLedger_quadratic (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (y : Y) :
    ⟪y, objectLedger μ f y⟫_ℝ = ∫ x, ⟪y, f x⟫_ℝ ^ 2 ∂μ := by
  have hr := integrable_rankOne μ f hf hL2
  have he : Integrable (fun x => rankOne ℝ (f x) (f x) y) μ :=
    (ContinuousLinearMap.apply ℝ Y y).integrable_comp hr
  rw [objectLedger, ContinuousLinearMap.integral_apply hr, ← integral_inner (𝕜 := ℝ) he y]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [rankOne_apply, inner_smul_right, real_inner_comm, pow_two]

/-- Bilinear readouts commute with the Bochner integral. -/
theorem objectLedger_inner (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (y z : Y) :
    ⟪y, objectLedger μ f z⟫_ℝ = ∫ x, ⟪y, f x⟫_ℝ * ⟪z, f x⟫_ℝ ∂μ := by
  have hr := integrable_rankOne μ f hf hL2
  have he : Integrable (fun x => rankOne ℝ (f x) (f x) z) μ :=
    (ContinuousLinearMap.apply ℝ Y z).integrable_comp hr
  rw [objectLedger, ContinuousLinearMap.integral_apply hr, ← integral_inner (𝕜 := ℝ) he y]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [rankOne_apply, inner_smul_right, real_inner_comm, mul_comm]

/-- The constructed positive ledger is symmetric, not merely quadratically nonnegative. -/
theorem objectLedger_symmetric (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    (objectLedger μ f).IsSymmetric := by
  intro y z
  change ⟪objectLedger μ f y, z⟫_ℝ = ⟪y, objectLedger μ f z⟫_ℝ
  rw [real_inner_comm z (objectLedger μ f y)]
  simp only [objectLedger_inner μ f hf hL2]
  congr 1
  ext x
  exact mul_comm _ _

/-- The constructed ledger has nonnegative quadratic forms. -/
theorem objectLedger_nonneg (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    Loewner 0 (objectLedger μ f) := by
  intro y
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero, RCLike.re_to_real]
  rw [objectLedger_quadratic μ f hf hL2]
  exact integral_nonneg (fun x => sq_nonneg (⟪y, f x⟫_ℝ))

/-- Positivity, including the symmetric part required over the real field, is constructed. -/
theorem objectLedger_positive (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    (objectLedger μ f).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨objectLedger_symmetric μ f hf hL2, ?_⟩
  intro y
  simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero, RCLike.re_to_real,
    real_inner_comm y] using objectLedger_nonneg μ f hf hL2 y

omit [CompleteSpace Y] in
/-- Scalar coordinate energies are integrable; this is derived from the operator integral. -/
theorem integrable_coordinate_square (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (y : Y) :
    Integrable (fun x => ⟪y, f x⟫_ℝ ^ 2) μ := by
  have hr := integrable_rankOne μ f hf hL2
  have he : Integrable (fun x => rankOne ℝ (f x) (f x) y) μ :=
    (ContinuousLinearMap.apply ℝ Y y).integrable_comp hr
  have h := Integrable.const_inner (𝕜 := ℝ) y he
  simpa only [rankOne_apply, inner_smul_right, real_inner_comm y, pow_two] using h

/-- Positive trace in an orthonormal basis, valued in ENNReal so divergence is not hidden. -/
def positiveTrace {ι : Type*} (b : HilbertBasis ι ℝ Y) (A : Y →L[ℝ] Y) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ⟪b i, A (b i)⟫_ℝ

omit [CompleteSpace Y] in
/-- Parseval, expressed in the positive extended reals used for trace and Tonelli. -/
theorem parseval_ennreal {ι : Type*} (b : HilbertBasis ι ℝ Y) (y : Y) :
    (∑' i, ENNReal.ofReal (⟪b i, y⟫_ℝ ^ 2)) = ENNReal.ofReal (‖y‖ ^ 2) := by
  have hs : Summable (fun i => ⟪b i, y⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm y, pow_two] using b.summable_inner_mul_inner y y
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs]
  congr 1
  simpa only [real_inner_comm y, pow_two, real_inner_self_eq_norm_sq] using
    b.tsum_inner_mul_inner y y

omit [CompleteSpace Y] in
/-- A separable set of responses uses only countably many coordinates of any Hilbert basis. -/
theorem separable_coordinate_support {ι : Type*} (b : HilbertBasis ι ℝ Y)
    {t : Set Y} (ht : TopologicalSpace.IsSeparable t) :
    ∃ I : Set ι, I.Countable ∧ ∀ y ∈ t, ∀ i ∉ I, ⟪b i, y⟫_ℝ = 0 := by
  classical
  obtain ⟨d, hd, htd⟩ := ht
  letI : Countable d := hd.to_subtype
  have hc (y : Y) : (Function.support (fun i => ⟪b i, y⟫_ℝ)).Countable := by
    convert (b.summable_inner_mul_inner y y).countable_support using 1
    ext i
    simp [Function.mem_support, real_inner_comm y]
  let I : Set ι := ⋃ y : d, Function.support (fun i => ⟪b i, (y : Y)⟫_ℝ)
  refine ⟨I, Set.countable_iUnion (fun y => hc y), ?_⟩
  intro y hy i hi
  have hd0 : d ⊆ {z | ⟪b i, z⟫_ℝ = 0} := by
    intro z hz
    by_contra hne
    exact hi (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hne⟩)
  exact closure_minimal hd0 (isClosed_eq (by fun_prop) continuous_const) (htd hy)

/-- Tonelli proves the trace identity on a countable Hilbert basis, including infinite rank. -/
theorem objectLedger_trace_countable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  simp only [positiveTrace, objectLedger_quadratic μ f hf hL2]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (integrable_coordinate_square μ f hf hL2 _)
    (Eventually.of_forall fun x => sq_nonneg _)]
  rw [← lintegral_tsum (fun i =>
    (integrable_coordinate_square μ f hf hL2 (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  simp_rw [parseval_ennreal]

/-- The trace identity on an arbitrary Hilbert space. Strong measurability supplies a
common countable coordinate support, so the use of Tonelli does not assume ambient separability. -/
theorem objectLedger_trace {ι : Type*} (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  classical
  obtain ⟨t, ht, hft⟩ := hf.isSeparable_ae_range
  obtain ⟨I, hI, hzero⟩ := separable_coordinate_support b ht
  letI : Countable I := hI.to_subtype
  have hsupport : Function.support
      (fun i => ENNReal.ofReal ⟪b i, objectLedger μ f (b i)⟫_ℝ) ⊆ I := by
    intro i hi
    by_contra hin
    apply hi
    dsimp only
    rw [objectLedger_quadratic μ f hf hL2]
    have hz : (∫ x, ⟪b i, f x⟫_ℝ ^ 2 ∂μ) = 0 := by
      calc
        _ = ∫ _x : X, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hft] with x hx
          simp [hzero (f x) hx i hin]
        _ = 0 := integral_zero _ _
    simp [hz]
  unfold positiveTrace
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  simp only [objectLedger_quadratic μ f hf hL2]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (integrable_coordinate_square μ f hf hL2 _)
    (Eventually.of_forall fun x => sq_nonneg _)]
  rw [← lintegral_tsum (fun i : I =>
    (integrable_coordinate_square μ f hf hL2 (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [hft] with x hx
  have hs : Function.support (fun i => ENNReal.ofReal (⟪b i, f x⟫_ℝ ^ 2)) ⊆ I := by
    intro i hi
    by_contra hin
    apply hi
    simp [hzero (f x) hx i hin]
  rw [tsum_subtype_eq_of_support_subset hs]
  exact parseval_ennreal b (f x)

/-- The constructed ledger's positive trace is independent of the chosen Hilbert basis. -/
theorem objectLedger_trace_basis_independent {ι κ : Type*}
    (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = positiveTrace c (objectLedger μ f) := by
  rw [objectLedger_trace b μ f hf hL2, objectLedger_trace c μ f hf hL2]

/-- Square integrability proves finiteness of the positive trace. -/
theorem objectLedger_trace_ne_top {ι : Type*} (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) ≠ ⊤ := by
  rw [objectLedger_trace b μ f hf hL2,
    ← ofReal_integral_eq_lintegral_ofReal hL2 (Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- In finite dimension, the positive trace agrees with Mathlib's ordinary operator trace. -/
theorem positiveTrace_eq_finite_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Y) (A : Y →L[ℝ] Y) (hA : Loewner 0 A) :
    positiveTrace b.toHilbertBasis A = ENNReal.ofReal (LinearMap.trace ℝ Y A.toLinearMap) := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b, positiveTrace, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · simp (config := {congrConsts := false}) only [OrthonormalBasis.coe_toHilbertBasis, ContinuousLinearMap.coe_coe]
  · intro i _
    simpa using hA (b i)

/-- The usual real-valued trace identity for finite response spaces. -/
theorem objectLedger_trace_finite {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Y) (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    LinearMap.trace ℝ Y (objectLedger μ f).toLinearMap = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b]
  change (∑ i, ⟪b i, objectLedger μ f (b i)⟫_ℝ) = _
  simp_rw [objectLedger_quadratic μ f hf hL2]
  rw [← integral_finset_sum Finset.univ (fun i _ => integrable_coordinate_square μ f hf hL2 (b i))]
  apply integral_congr_ae
  filter_upwards [] with x
  simpa only [real_inner_comm (f x), pow_two, real_inner_self_eq_norm_sq] using
    b.sum_inner_mul_inner (f x) (f x)

/-- Ledger collapse detects the readout even in a nonseparable ambient Hilbert space.
Strong measurability supplies an essentially separable range; no countable ambient basis is assumed. -/
theorem objectLedger_zero_iff_general (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    objectLedger μ f = 0 ↔ ∀ᵐ x ∂μ, f x = 0 := by
  constructor
  · intro hz
    have hi (y : Y) : ∀ᵐ x ∂μ, ⟪y, f x⟫_ℝ = 0 := by
      have hq : (∫ x, ⟪y, f x⟫_ℝ ^ 2 ∂μ) = 0 := by
        rw [← objectLedger_quadratic μ f hf hL2 y, hz]
        simp
      have he := (integral_eq_zero_iff_of_nonneg
        (fun x => sq_nonneg (⟪y, f x⟫_ℝ)) (integrable_coordinate_square μ f hf hL2 y)).mp hq
      simpa only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff] using he
    obtain ⟨t, ht, hft⟩ := hf.isSeparable_ae_range
    apply ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht _ hft
    intro c
    simpa only [InnerProductSpace.toDual_symm_apply, Filter.EventuallyEq, Pi.zero_apply] using
      hi ((InnerProductSpace.toDual ℝ Y).symm c)
  · intro h
    unfold objectLedger
    calc
      (∫ x, rankOne ℝ (f x) (f x) ∂μ) = ∫ _x : X, (0 : Y →L[ℝ] Y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        exact rankOne_eq_zero.mpr (Or.inl hx)
      _ = 0 := integral_zero _ _

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsNeedles.MainCore.Confinement -/
/-! Measure-theoretic confinement and genuine limiting domination in a fixed Hilbert response. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
open SixBirdsNeedles.XiCore
variable {X Y ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- The positive trace is monotone in quadratic order. -/
theorem positiveTrace_mono (b : HilbertBasis ι ℝ Y) {A B : Y →L[ℝ] Y}
    (h : Loewner A B) : positiveTrace b A ≤ positiveTrace b B :=
  ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (h (b i))

/-- Zero trace means zero readout almost everywhere, not merely cancellation. -/
theorem objectLedger_trace_zero_iff (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = 0 ↔ ∀ᵐ x ∂μ, f x = 0 := by
  rw [objectLedger_trace b μ f hf hL2,
    lintegral_eq_zero_iff' hL2.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  simp only [Filter.EventuallyEq, Pi.zero_apply, ENNReal.ofReal_eq_zero,
    sq_nonpos_iff, norm_eq_zero]

/-- Operator collapse and almost-everywhere vanishing are equivalent for the constructed ledger. -/
theorem objectLedger_zero_iff (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    objectLedger μ f = 0 ↔ ∀ᵐ x ∂μ, f x = 0 := by
  constructor
  · intro h
    apply (objectLedger_trace_zero_iff b μ f hf hL2).mp
    simp [h, positiveTrace]
  · intro h
    unfold objectLedger
    calc
      (∫ x, InnerProductSpace.rankOne ℝ (f x) (f x) ∂μ) = ∫ _x : X, (0 : Y →L[ℝ] Y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        exact InnerProductSpace.rankOne_eq_zero.mpr (Or.inl hx)
      _ = 0 := integral_zero _ _

/-- Separation only needs to hold almost everywhere on the declared visible measure. -/
theorem separation_confinement (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x) (hzero : objectLedger μ f = 0) :
    μ {x | J x ≠ x} = 0 := by
  have hz := (objectLedger_zero_iff b μ f hf hL2).mp hzero
  have hfix : ∀ᵐ x ∂μ, J x = x := by
    filter_upwards [hz, hsep] with x hx hs
    exact hs.mp hx
  exact ae_iff.mp hfix

/-- Any positive-mass atom is pointwise confined; finite positive-weight ledgers are a special case. -/
theorem positive_atom_confined (μ : Measure X) (J : X → X)
    (hconf : μ {x | J x ≠ x} = 0) (x : X) (hx : 0 < μ {x}) : J x = x := by
  by_contra h
  have hs : {x} ⊆ {y | J y ≠ y} := by
    intro y hy
    simpa only [Set.mem_singleton_iff.mp hy] using h
  have : μ {x} ≤ μ {y | J y ≠ y} := measure_mono hs
  rw [hconf] at this
  exact (not_le_of_gt hx) this

/-- Quantitative separation gives an actual measure bound via Markov's inequality.
The set can in particular be the points at least epsilon away from the fixed locus. -/
theorem quantitative_confinement (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (s : Set X) {m : ℝ} (hm : 0 < m)
    (hsep : ∀ x ∈ s, m ≤ ‖f x‖) :
    μ s ≤ positiveTrace b (objectLedger μ f) / ENNReal.ofReal (m ^ 2) := by
  rw [objectLedger_trace b μ f hf hL2]
  have hs : s ⊆ {x | ENNReal.ofReal (m ^ 2) ≤ ENNReal.ofReal (‖f x‖ ^ 2)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hm.le (hsep x hx) 2)
  exact (measure_mono hs).trans (meas_ge_le_lintegral_div
    hL2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (by simp [hm.ne']) ENNReal.ofReal_ne_top)

/-- Domination by a genuine sequence of vanishing trace budgets forces the fixed object ledger to zero. -/
theorem ledger_squeeze (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (B : ℕ → Y →L[ℝ] Y)
    (hdom : ∀ n, Loewner (objectLedger μ f) (B n))
    (hlim : Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0)) :
    objectLedger μ f = 0 := by
  have hz : positiveTrace b (objectLedger μ f) = 0 := by
    apply le_antisymm _ (zero_le _)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => positiveTrace_mono b (hdom n))
  exact (objectLedger_zero_iff b μ f hf hL2).mpr
    ((objectLedger_trace_zero_iff b μ f hf hL2).mp hz)

/-- Full fixed-ledger confinement, with the original measure and fixed locus in the conclusion. -/
theorem duality_confinement_master (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x) (B : ℕ → Y →L[ℝ] Y)
    (hdom : ∀ n, Loewner (objectLedger μ f) (B n))
    (hlim : Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0)) :
    μ {x | J x ≠ x} = 0 :=
  separation_confinement b μ f J hf hL2 hsep (ledger_squeeze b μ f hf hL2 B hdom hlim)

omit [CompleteSpace Y] in
/-- Positive traces add without cancellation or ENNReal clipping. -/
theorem positiveTrace_add (b : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) :
    positiveTrace b (A + B) = positiveTrace b A + positiveTrace b B := by
  have ha (y : Y) : 0 ≤ ⟪y, A y⟫_ℝ := by simpa using hA y
  have hb (y : Y) : 0 ≤ ⟪y, B y⟫_ℝ := by simpa using hB y
  simp only [positiveTrace, ContinuousLinearMap.add_apply, inner_add_right,
    ENNReal.ofReal_add (ha _) (hb _), ENNReal.tsum_add]

/-- Moving stage spaces may have different dimensions. The ambient return and tail are explicit;
the proof controls the original fixed ledger, not just a disappearing finite window. -/
theorem exhaustive_ledger_squeeze {Yn : ℕ → Type*}
    [∀ n, NormedAddCommGroup (Yn n)] [∀ n, InnerProductSpace ℝ (Yn n)]
    [∀ n, CompleteSpace (Yn n)] (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (A B : ∀ n, Yn n →L[ℝ] Yn n) (iota : ∀ n, Yn n →L[ℝ] Y)
    (Tail : ℕ → Y →L[ℝ] Y)
    (hB : ∀ n, Loewner 0 (B n)) (hTail : ∀ n, Loewner 0 (Tail n))
    (hstage : ∀ n, Loewner (A n) (B n))
    (hexhaust : ∀ n, Loewner (objectLedger μ f)
      (iota n ∘L A n ∘L (iota n)† + Tail n))
    (hlim : Tendsto (fun n => positiveTrace b (iota n ∘L B n ∘L (iota n)†) +
      positiveTrace b (Tail n)) atTop (𝓝 0)) :
    objectLedger μ f = 0 := by
  have hp (n : ℕ) : Loewner 0 (iota n ∘L B n ∘L (iota n)†) := by
    intro y
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left (iota n)] using
      hB n (((iota n)†) y)
  apply ledger_squeeze b μ f hf hL2 (fun n => iota n ∘L B n ∘L (iota n)† + Tail n)
  · intro n y
    have hs := hstage n (((iota n)†) y)
    have he := hexhaust n y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      map_add, ← ContinuousLinearMap.adjoint_inner_left (iota n)] at he ⊢
    linarith
  · simpa only [positiveTrace_add b _ _ (hp _) (hTail _)] using hlim

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsNeedles.MainCore.TraceBudget -/
/-! Exact optimization of the scalar Young trace budget, including zero endpoints. -/
noncomputable section
open Filter
open scoped Topology
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

/-- Scalar trace of the weighted source/bridge budget. -/
def youngTrace (a b t : ℝ) : ℝ := (1 + t) * a + (1 + t⁻¹) * b

private theorem young_square_identity (x y t : ℝ) (ht : t ≠ 0) :
    t * (youngTrace (x ^ 2) (y ^ 2) t - (x + y) ^ 2) = (x * t - y) ^ 2 := by
  unfold youngTrace
  field_simp
  ring

/-- Sharp lower bound for every admissible splitting parameter. -/
theorem youngTrace_lower {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ youngTrace a b t := by
  have hi := young_square_identity (Real.sqrt a) (Real.sqrt b) t ht.ne'
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hi
  have hn := sq_nonneg (Real.sqrt a * t - Real.sqrt b)
  nlinarith

/-- When both contributions are positive the best split is attained at sqrt(b)/sqrt(a). -/
theorem youngTrace_optimum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.sqrt b / Real.sqrt a ∧
    youngTrace a b (Real.sqrt b / Real.sqrt a) = (Real.sqrt a + Real.sqrt b) ^ 2 := by
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have ht := div_pos hsb hsa
  refine ⟨ht, ?_⟩
  have hi := young_square_identity (Real.sqrt a) (Real.sqrt b)
    (Real.sqrt b / Real.sqrt a) ht.ne'
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at hi
  have hz : Real.sqrt a * (Real.sqrt b / Real.sqrt a) - Real.sqrt b = 0 := by
    field_simp
    ring
  rw [hz] at hi
  nlinarith

/-- The infimum formula includes boundary cases where no positive finite minimizer exists. -/
theorem optimized_trace_infimum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sInf (Set.range (fun t : {t : ℝ // 0 < t} => youngTrace a b t)) =
      (Real.sqrt a + Real.sqrt b) ^ 2 := by
  let values := Set.range (fun t : {t : ℝ // 0 < t} => youngTrace a b t)
  have hbounded : BddBelow values := ⟨(Real.sqrt a + Real.sqrt b) ^ 2, by
    rintro x ⟨t, rfl⟩
    exact youngTrace_lower ha hb t.property⟩
  apply le_antisymm
  · let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have he : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
    have hupper (n : ℕ) : sInf values ≤ (Real.sqrt (a + e n) + Real.sqrt (b + e n)) ^ 2 := by
      have ha' : 0 < a + e n := add_pos_of_nonneg_of_pos ha (he n)
      have hb' : 0 < b + e n := add_pos_of_nonneg_of_pos hb (he n)
      obtain ⟨ht, hopt⟩ := youngTrace_optimum ha' hb'
      let t := Real.sqrt (b + e n) / Real.sqrt (a + e n)
      have hle : youngTrace a b t ≤ youngTrace (a + e n) (b + e n) t := by
        dsimp [youngTrace]
        have ht' : 0 < t := ht
        gcongr <;> linarith [he n]
      exact (csInf_le hbounded (show youngTrace a b t ∈ values from ⟨⟨t, ht⟩, rfl⟩)).trans
        (hle.trans_eq hopt)
    have he0 : Tendsto e atTop (𝓝 0) := by
      simpa [e, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ha0 : Tendsto (fun n => a + e n) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add he0
    have hb0 : Tendsto (fun n => b + e n) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).add he0
    have ht := (ha0.sqrt.add hb0.sqrt).pow 2
    have ht' : Tendsto (fun n => (Real.sqrt (a + e n) + Real.sqrt (b + e n)) ^ 2)
        atTop (𝓝 ((Real.sqrt a + Real.sqrt b) ^ 2)) := by simpa using ht
    exact ge_of_tendsto ht' (Eventually.of_forall hupper)
  · apply le_csInf (show values.Nonempty from ⟨youngTrace a b 1, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩)
    rintro x ⟨t, rfl⟩
    exact youngTrace_lower ha hb t.property

/-- Vanishing source and bridge traces force the optimized scalar budget to vanish. -/
theorem optimized_trace_tendsto_zero (a b : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt (a n) + Real.sqrt (b n)) ^ 2) atTop (𝓝 0) := by
  simpa using (ha.sqrt.add hb.sqrt).pow 2

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsNeedles.XiCore.Bridges -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.XiCore
variable {𝕜 E E' F F' G G' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G'] [FiniteDimensional 𝕜 G']
local instance Bridges_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Bridges_complete_EPrime : CompleteSpace E' := FiniteDimensional.complete 𝕜 E'
local instance Bridges_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Bridges_complete_FPrime : CompleteSpace F' := FiniteDimensional.complete 𝕜 F'
local instance Bridges_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance Bridges_complete_GPrime : CompleteSpace G' := FiniteDimensional.complete 𝕜 G'

theorem xi_schur (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi D L = gram D - (D ∘L L†) ∘L pinv (gram L) ∘L (D ∘L L†)† := by
  simp only [xi, decoder, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- Joint currency determines Xi, independently of a representation of the carrier. -/
theorem xi_eq_of_currencies (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (D' : E' →L[𝕜] G) (L' : E' →L[𝕜] F)
    (hD : gram D' = gram D) (hL : gram L' = gram L)
    (hDL : D' ∘L L'† = D ∘L L†) : xi D' L' = xi D L := by
  simp only [xi_schur, hD, hL, hDL]

/-- Exact bridge under the full manuscript's separate transported-currency hypotheses.
The Schur transport and the pseudoinverse comparison are conclusions of the proof. -/
theorem exact_reducing_bridge (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (D' : E' →L[𝕜] G') (L' : E' →L[𝕜] F')
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hA : Faithful A L)
    (hD : gram D' = B ∘L gram D ∘L B†)
    (hL : gram L' = A ∘L gram L ∘L A†)
    (hDL : D' ∘L L'† = B ∘L D ∘L L† ∘L A†) :
    xi D' L' = B ∘L xi D L ∘L B† := by
  have hc : D' ∘L L'† = (B ∘L D) ∘L (A ∘L L)† := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc] using hDL
  rw [xi_eq_of_currencies (B ∘L D) (A ∘L L) D' L'
    (hD.trans (gram_comp B D).symm) (hL.trans (gram_comp A L).symm) hc,
    dissolving_post_processing, faithful_native_equality D L A hA]

/-- Scalar Young estimate including the actual mixed term. -/
theorem norm_add_sq_young (x y : E) {t : ℝ} (ht : 0 < t) :
    ‖x + y‖ ^ 2 ≤ (1 + t) * ‖x‖ ^ 2 + (1 + t⁻¹) * ‖y‖ ^ 2 := by
  have hn : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hs := sq_nonneg (t * ‖x‖ - ‖y‖)
  have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have haux : 2 * ‖x‖ * ‖y‖ ≤ t * ‖x‖ ^ 2 + t⁻¹ * ‖y‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith [sq_nonneg ‖y‖]
  nlinarith

/-- Young's operator bound does not assume that currencies add. -/
theorem gram_add_young (X Y : E →L[𝕜] G) {t : ℝ} (ht : 0 < t) :
    Loewner (gram (X + Y)) (((1 + t : ℝ) : 𝕜) • gram X +
      ((1 + t⁻¹ : ℝ) : 𝕜) • gram Y) := by
  intro z
  rw [gram_quadratic]
  simp only [map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    zero_add, zero_mul, sub_zero, gram_quadratic]
  exact norm_add_sq_young ((X†) z) ((Y†) z) ht

/-- The corrected defective-probe estimate, valid without cross-term cancellation. -/
theorem residual_add_young (D R : E →L[𝕜] G) (L : E →L[𝕜] F) {t : ℝ} (ht : 0 < t) :
    Loewner (xi (D + R) L) (((1 + t : ℝ) : 𝕜) • xi D L +
      ((1 + t⁻¹ : ℝ) : 𝕜) • xi R L) := by
  simp only [projection_identity, residualMap, ContinuousLinearMap.add_comp]
  exact gram_add_young _ _ ht

/-- Defective bridge from the actual sum of target and error probes. -/
theorem defective_bridge (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (D' R : E' →L[𝕜] G') (L' : E' →L[𝕜] F')
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hA : Faithful A L)
    (hD : gram D' = B ∘L gram D ∘L B†)
    (hL : gram L' = A ∘L gram L ∘L A†)
    (hDL : D' ∘L L'† = B ∘L D ∘L L† ∘L A†) {t : ℝ} (ht : 0 < t) :
    Loewner (xi (D' + R) L') (((1 + t : ℝ) : 𝕜) • (B ∘L xi D L ∘L B†) +
      ((1 + t⁻¹ : ℝ) : 𝕜) • xi R L') := by
  have h := residual_add_young D' R L' ht
  rw [exact_reducing_bridge D L D' L' A B hA hD hL hDL] at h
  exact h

/-- An isometric carrier restriction preserves a probe currency when it retains
all of that probe's adjoint image. This condition rules out discarded blind spots. -/
theorem isometry_preserves_probe (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G)
    (hD : D†.range ≤ U.toContinuousLinearMap.range) :
    gram (D ∘L U.toContinuousLinearMap) = gram D := by
  have hu : U.toContinuousLinearMap† ∘L U.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E' :=
    U.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp U.norm_map
  have hd : U.toContinuousLinearMap ∘L U.toContinuousLinearMap† ∘L D† = D† := by
    ext z
    obtain ⟨x, hx⟩ := hD ⟨z, rfl⟩
    change U x = (D†) z at hx
    change U ((U.toContinuousLinearMap†) ((D†) z)) = (D†) z
    rw [← hx]
    have hh := congrArg (fun T : E' →L[𝕜] E' => T x) hu
    change (U.toContinuousLinearMap†) (U x) = x at hh
    rw [hh]
  simp only [gram, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [hd]

omit [FiniteDimensional 𝕜 G] in
/-- Retaining the native adjoint image also preserves all target/native cross currencies. -/
theorem isometry_preserves_cross (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hL : L†.range ≤ U.toContinuousLinearMap.range) :
    (D ∘L U.toContinuousLinearMap) ∘L (L ∘L U.toContinuousLinearMap)† = D ∘L L† := by
  have hu : U.toContinuousLinearMap† ∘L U.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E' :=
    U.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp U.norm_map
  ext z
  obtain ⟨x, hx⟩ := hL ⟨z, rfl⟩
  change U x = (L†) z at hx
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  rw [← hx]
  have hh := congrArg (fun T : E' →L[𝕜] E' => T x) hu
  change (U.toContinuousLinearMap†) (U x) = x at hh
  rw [hh]
  rfl

/-- A geometric sufficient condition for exact residual transfer. All currency identities
are derived, rather than supplied; non-surjective isometries are allowed. -/
theorem geometric_reducing_bridge (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hD : D†.range ≤ U.toContinuousLinearMap.range)
    (hL : L†.range ≤ U.toContinuousLinearMap.range) :
    xi (D ∘L U.toContinuousLinearMap) (L ∘L U.toContinuousLinearMap) = xi D L :=
  xi_eq_of_currencies D L _ _ (isometry_preserves_probe U D hD)
    (isometry_preserves_probe U L hL) (isometry_preserves_cross U D L hL)

end SixBirdsQGGR.Continuum.ActualResponseSDTC.XiCore

end

/- Existing source import: SixBirdsNeedles.MainCore.DefectBudget -/
/-! Constructed Young budgets, their actual operator traces, and nondegenerate splitting limits. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
open SixBirdsNeedles.XiCore SixBirdsQGGR.Continuum.ActualResponseSDTC.XiCore
variable {X Y ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A positive split is always defined after adding a positive regularizer to both traces. -/
def regularizedSplit (a b delta : ℝ) : ℝ := Real.sqrt (b + delta) / Real.sqrt (a + delta)

theorem regularized_split_bound {a b delta : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < delta) :
    0 < regularizedSplit a b delta ∧
      youngTrace a b (regularizedSplit a b delta) ≤
        (Real.sqrt (a + delta) + Real.sqrt (b + delta)) ^ 2 := by
  obtain ⟨ht, heq⟩ := youngTrace_optimum (add_pos_of_nonneg_of_pos ha hd)
    (add_pos_of_nonneg_of_pos hb hd)
  refine ⟨ht, ?_⟩
  calc
    youngTrace a b (regularizedSplit a b delta) ≤
        youngTrace (a + delta) (b + delta) (regularizedSplit a b delta) := by
      dsimp [youngTrace]
      have hpos : 0 < regularizedSplit a b delta := ht
      gcongr <;> linarith
    _ = _ := heq

/-- An explicit admissible splitting sequence, including zero traces, whose actual costs vanish. -/
theorem regularized_split_vanishes (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (halim : Tendsto a atTop (𝓝 0)) (hblim : Tendsto b atTop (𝓝 0)) :
    let t := fun n => regularizedSplit (a n) (b n) (1 / ((n : ℝ) + 1))
    (∀ n, 0 < t n) ∧ Tendsto (fun n => youngTrace (a n) (b n) (t n)) atTop (𝓝 0) := by
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < delta n := by dsimp [delta]; positivity
  have hbnd := fun n => regularized_split_bound (ha n) (hb n) (hd n)
  refine ⟨fun n => (hbnd n).1, ?_⟩
  have hdlim : Tendsto delta atTop (𝓝 0) := by
    simpa [delta, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu : Tendsto (fun n => (Real.sqrt (a n + delta n) + Real.sqrt (b n + delta n)) ^ 2)
      atTop (𝓝 0) := by
    simpa using ((halim.add hdlim).sqrt.add (hblim.add hdlim).sqrt).pow 2
  apply squeeze_zero _ (fun n => (hbnd n).2) hu
  intro n
  dsimp [youngTrace]
  have ht := (hbnd n).1
  exact add_nonneg (mul_nonneg (by linarith) (ha n))
    (mul_nonneg (by positivity) (hb n))

/-- The actual operator-valued source/error Young budget. -/
def youngBudget (A B : Y →L[ℝ] Y) (t : ℝ) : Y →L[ℝ] Y :=
  (1 + t) • A + (1 + t⁻¹) • B

omit [CompleteSpace Y] in
theorem positiveTrace_smul (b : HilbertBasis ι ℝ Y) (A : Y →L[ℝ] Y)
    {c : ℝ} (hc : 0 ≤ c) :
    positiveTrace b (c • A) = ENNReal.ofReal c * positiveTrace b A := by
  simp only [positiveTrace, ContinuousLinearMap.smul_apply, inner_smul_right,
    ENNReal.ofReal_mul hc, ENNReal.tsum_mul_left]

omit [CompleteSpace Y] in
/-- Trace of the operator split, retaining both coefficients and any infinite contribution. -/
theorem youngBudget_trace (b : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) {t : ℝ} (ht : 0 < t) :
    positiveTrace b (youngBudget A B t) =
      ENNReal.ofReal (1 + t) * positiveTrace b A +
      ENNReal.ofReal (1 + t⁻¹) * positiveTrace b B := by
  have hca : 0 ≤ 1 + t := by linarith
  have hcb : 0 ≤ 1 + t⁻¹ := by positivity
  have hsmul (S : Y →L[ℝ] Y) (hS : Loewner 0 S) (c : ℝ) (hc : 0 ≤ c) : Loewner 0 (c • S) := by
    intro y
    have hs : 0 ≤ ⟪y, S y⟫_ℝ := by simpa using hS y
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero,
      ContinuousLinearMap.smul_apply, inner_smul_right, RCLike.re_to_real] using mul_nonneg hc hs
  rw [youngBudget, positiveTrace_add b _ _ (hsmul A hA _ hca) (hsmul B hB _ hcb),
    positiveTrace_smul b A hca, positiveTrace_smul b B hcb]

omit [CompleteSpace Y] in
/-- For finite nonnegative traces this is exactly the scalar objective previously optimized. -/
theorem youngBudget_trace_real (basis : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hatr : positiveTrace basis A = ENNReal.ofReal a)
    (hbtr : positiveTrace basis B = ENNReal.ofReal b) (ht : 0 < t) :
    positiveTrace basis (youngBudget A B t) = ENNReal.ofReal (youngTrace a b t) := by
  rw [youngBudget_trace basis A B hA hB ht, hatr, hbtr]
  have hc : 0 ≤ 1 + t := by linarith
  have hd : 0 ≤ 1 + t⁻¹ := by positivity
  simp only [youngTrace, ENNReal.ofReal_add (mul_nonneg hc ha) (mul_nonneg hd hb),
    ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hd]

omit [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- L2 responses are closed under actual addition, with the mixed term paid. -/
theorem integrable_norm_sq_add (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    Integrable (fun x => ‖f x + g x‖ ^ 2) μ := by
  apply ((hf2.add hg2).const_mul 2).mono' ((hf.add hg).norm.pow 2)
  filter_upwards [] with x
  have h := norm_add_sq_young (f x) (g x) (t := 1) zero_lt_one
  simp only [inv_one] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖f x + g x‖ ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)
  nlinarith

/-- The operator Young inequality is derived for the actual sum of response fields. -/
theorem objectLedger_add_young (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    {t : ℝ} (ht : 0 < t) :
    Loewner (objectLedger μ (fun x => f x + g x))
      (youngBudget (objectLedger μ f) (objectLedger μ g) t) := by
  intro y
  have hfg : AEStronglyMeasurable (fun x => f x + g x) μ := hf.add hg
  have hfg2 := integrable_norm_sq_add μ f g hf hg hf2 hg2
  change ⟪y, objectLedger μ (fun x => f x + g x) y⟫_ℝ ≤ _
  rw [objectLedger_quadratic μ _ hfg hfg2]
  simp only [youngBudget, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_smul_right, RCLike.re_to_real, objectLedger_quadratic μ f hf hf2,
    objectLedger_quadratic μ g hg hg2]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_coordinate_square μ f hf hf2 y).const_mul _)
      ((integrable_coordinate_square μ g hg hg2 y).const_mul _)]
  have hcoord : Integrable (fun x => (⟪y, f x⟫_ℝ + ⟪y, g x⟫_ℝ) ^ 2) μ := by
    simpa only [inner_add_right] using integrable_coordinate_square μ _ hfg hfg2 y
  apply integral_mono hcoord
    (((integrable_coordinate_square μ f hf hf2 y).const_mul (1 + t)).add
      ((integrable_coordinate_square μ g hg hg2 y).const_mul (1 + t⁻¹)))
  intro x
  have h := norm_add_sq_young (⟪y, f x⟫_ℝ) (⟪y, g x⟫_ℝ) ht
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The scalar objective is nonnegative on its actual admissible domain. -/
theorem youngTrace_nonneg {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    0 ≤ youngTrace a b t := by
  unfold youngTrace
  exact add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by positivity) hb)

omit [CompleteSpace Y] in
/-- The sharp scalar infimum is the infimum of the traces of the actual operator budgets. -/
theorem optimized_operator_trace (basis : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hatr : positiveTrace basis A = ENNReal.ofReal a)
    (hbtr : positiveTrace basis B = ENNReal.ofReal b) :
    sInf (Set.range (fun t : {t : ℝ // 0 < t} =>
      (positiveTrace basis (youngBudget A B t)).toReal)) = (Real.sqrt a + Real.sqrt b) ^ 2 := by
  have heq : (fun t : {t : ℝ // 0 < t} => (positiveTrace basis (youngBudget A B t)).toReal) =
      (fun t : {t : ℝ // 0 < t} => youngTrace a b t) := by
    funext t
    rw [youngBudget_trace_real basis A B hA hB ha hb hatr hbtr t.property,
      ENNReal.toReal_ofReal (youngTrace_nonneg ha hb t.property)]
  rw [heq]
  exact optimized_trace_infimum ha hb

/-- Primitive source/error readouts and separate budgets derive the full defected ledger bound. -/
theorem split_ledger_budget (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (A B : Y →L[ℝ] Y) (hA : Loewner (objectLedger μ f) A)
    (hB : Loewner (objectLedger μ g) B) {t : ℝ} (ht : 0 < t) :
    Loewner (objectLedger μ (fun x => f x + g x)) (youngBudget A B t) := by
  intro y
  have hs := objectLedger_add_young μ f g hf hg hf2 hg2 ht y
  have ha := hA y
  have hb := hB y
  simp only [youngBudget, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_smul_right, RCLike.re_to_real] at hs ha hb ⊢
  have hca : 0 ≤ 1 + t := by linarith
  have hcb : 0 ≤ 1 + t⁻¹ := by positivity
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left ha hca) (mul_le_mul_of_nonneg_left hb hcb))

/-- The actual regularized operator budgets tend to zero and confine the original object measure.
Both trace sequences may hit zero; no nonexistent finite minimizer is selected. -/
theorem optimized_budget_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x)
    (A B : ℕ → Y →L[ℝ] Y) (hA : ∀ n, Loewner 0 (A n)) (hB : ∀ n, Loewner 0 (B n))
    (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hatr : ∀ n, positiveTrace basis (A n) = ENNReal.ofReal (a n))
    (hbtr : ∀ n, positiveTrace basis (B n) = ENNReal.ofReal (b n))
    (halim : Tendsto a atTop (𝓝 0)) (hblim : Tendsto b atTop (𝓝 0))
    (hdom : ∀ n t, 0 < t → Loewner (objectLedger μ f) (youngBudget (A n) (B n) t)) :
    μ {x | J x ≠ x} = 0 := by
  let t := fun n => regularizedSplit (a n) (b n) (1 / ((n : ℝ) + 1))
  obtain ⟨ht, hlim⟩ := regularized_split_vanishes a b ha hb halim hblim
  apply duality_confinement_master basis μ f J hf hf2 hsep
    (fun n => youngBudget (A n) (B n) (t n)) (fun n => hdom n _ (ht n))
  have heq : (fun n => positiveTrace basis (youngBudget (A n) (B n) (t n))) =
      (fun n => ENNReal.ofReal (youngTrace (a n) (b n) (t n))) := by
    funext n
    exact youngBudget_trace_real basis (A n) (B n) (hA n) (hB n) (ha n) (hb n)
      (hatr n) (hbtr n) (ht n)
  rw [heq]
  simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsNeedles.MainCore.PositiveFactor -/
/-! General positive operators admit Hilbert-space Gram factors. The construction
completes the actual positive energy seminorm, including its null directions;
no inverse, lower coercivity bound, or closed range is required. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
universe u
/-- A separate algebraic copy, before imposing the energy seminorm. -/
def PositiveEnergyCopy (Y : Type u) := Y

instance PositiveEnergyCopy.instAddCommGroup (Y : Type u) [AddCommGroup Y] :
    AddCommGroup (PositiveEnergyCopy Y) := inferInstanceAs (AddCommGroup Y)

instance PositiveEnergyCopy.instModule (Y : Type u) [AddCommGroup Y] [Module ℝ Y] :
    Module ℝ (PositiveEnergyCopy Y) := inferInstanceAs (Module ℝ Y)

variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- To prove a property of every positive operator it suffices to prove it for
Hilbert-space Gram operators. The energy completion constructs the factor. -/
theorem positive_gram_induction (P : (Y →L[ℝ] Y) → Prop)
    (hgram : ∀ (Z : Type u) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
      (J : Y →L[ℝ] Z), P (J† ∘L J))
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) : P A := by
  let core : PreInnerProductSpace.Core ℝ (PositiveEnergyCopy Y) := {
    inner := fun x y => inner ℝ (E := Y) x (A y)
    conj_inner_symm := by
      intro x y
      change inner ℝ (E := Y) y (A x) = inner ℝ (E := Y) x (A y)
      rw [real_inner_comm]
      exact hA.inner_left_eq_inner_right (x : Y) (y : Y)
    re_inner_nonneg := fun x => hA.re_inner_nonneg_right (x : Y)
    add_left := by
      intro x y z
      exact inner_add_left (E := Y) x y (A z)
    smul_left := by
      intro x y r
      exact inner_smul_left (E := Y) x (A y) r }
  letI : PreInnerProductSpace.Core ℝ (PositiveEnergyCopy Y) := core
  letI : SeminormedAddCommGroup (PositiveEnergyCopy Y) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (PositiveEnergyCopy Y) _ _ _ core
  letI : InnerProductSpace ℝ (PositiveEnergyCopy Y) := InnerProductSpace.ofCore core
  let Z := UniformSpace.Completion (PositiveEnergyCopy Y)
  let J₀ : Y →ₗ[ℝ] Z := {
    toFun := fun x => UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y) x
    map_add' := by
      intro x y
      exact map_add (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y)) x y
    map_smul' := by
      intro r x
      exact map_smul (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y)) r x }
  have hbound (x : Y) : ‖J₀ x‖ ≤ (‖A‖ + 1) * ‖x‖ := by
    change ‖UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y) x‖ ≤ _
    simp only [UniformSpace.Completion.coe_toComplL]
    rw [UniformSpace.Completion.norm_coe]
    change Real.sqrt ⟪x, A x⟫_ℝ ≤ _
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have ha : ‖A‖ ≤ (‖A‖ + 1) ^ 2 := by nlinarith [norm_nonneg A, sq_nonneg ‖A‖]
    calc
      ⟪x, A x⟫_ℝ ≤ ‖x‖ * ‖A x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (‖A‖ + 1) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ = ((‖A‖ + 1) * ‖x‖) ^ 2 := by ring
  let J := J₀.mkContinuous (‖A‖ + 1) hbound
  have he : J† ∘L J = A := by
    ext y
    apply ext_inner_left ℝ
    intro x
    change ⟪x, (J†) (J y)⟫_ℝ = ⟪x, A y⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact UniformSpace.Completion.inner_coe (𝕜 := ℝ) (E := PositiveEnergyCopy Y) x y
  rw [← he]
  exact hgram Z J

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsNeedles.MainCore.PositiveTrace -/
/-! Basis-independent extended positive trace for arbitrary bounded positive
operators, with quantitative transport and isometric inclusion identities. -/
noncomputable section
open scoped InnerProduct InnerProductSpace ENNReal
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
variable {Y Z ι κ : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

theorem positiveTrace_gram_swap (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (J : Y →L[ℝ] Z) : positiveTrace b (J† ∘L J) = positiveTrace c (J ∘L J†) := by
  calc
    positiveTrace b (J† ∘L J) = ∑' i, ∑' j, ENNReal.ofReal (⟪c j, J (b i)⟫_ℝ ^ 2) := by
      simp_rw [parseval_ennreal]
      simp only [positiveTrace, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    _ = ∑' j, ∑' i, ENNReal.ofReal (⟪b i, (J†) (c j)⟫_ℝ ^ 2) := by
      rw [ENNReal.tsum_comm]
      congr 1
      funext j
      congr 1
      funext i
      rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    _ = positiveTrace c (J ∘L J†) := by
      simp_rw [parseval_ennreal]
      unfold positiveTrace
      apply tsum_congr
      intro j
      congr 1
      change ‖(J†) (c j)‖ ^ 2 = ⟪c j, J ((J†) (c j))⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left J ((J†) (c j)) (c j),
        real_inner_self_eq_norm_sq]

theorem positiveTrace_factor_basis_independent {κ' : Type*}
    (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ' ℝ Y) (J : Y →L[ℝ] Z) :
    positiveTrace b (J† ∘L J) = positiveTrace c (J† ∘L J) := by
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℝ Z
  rw [positiveTrace_gram_swap b d J, positiveTrace_gram_swap c d J]

/-- Positive trace is basis independent for every bounded positive operator,
including infinite trace, without a pre-supplied Gram factor. -/
theorem positiveTrace_basis_independent (b : HilbertBasis ι ℝ Y)
    (c : HilbertBasis κ ℝ Y) (A : Y →L[ℝ] Y) (hA : A.IsPositive) :
    positiveTrace b A = positiveTrace c A := by
  apply positive_gram_induction (fun A => positiveTrace b A = positiveTrace c A) ?_ A hA
  intro H _ _ _ J
  exact positiveTrace_factor_basis_independent b c J

theorem positiveTrace_gram (b : HilbertBasis ι ℝ Y) (J : Y →L[ℝ] Z) :
    positiveTrace b (J† ∘L J) = ∑' i, ENNReal.ofReal (‖J (b i)‖ ^ 2) := by
  simp only [positiveTrace, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem positiveTrace_coGram (c : HilbertBasis κ ℝ Z) (J : Y →L[ℝ] Z) :
    positiveTrace c (J ∘L J†) = ∑' i, ENNReal.ofReal (‖(J†) (c i)‖ ^ 2) := by
  unfold positiveTrace
  apply tsum_congr
  intro i
  congr 1
  change ⟪c i, J ((J†) (c i))⟫_ℝ = ‖(J†) (c i)‖ ^ 2
  rw [← ContinuousLinearMap.adjoint_inner_left J ((J†) (c i)) (c i),
    real_inner_self_eq_norm_sq]

/-- General trace transport pays exactly the squared operator norm. Extended
traces retain the zero-map/infinite-source boundary rather than applying toReal. -/
theorem positiveTrace_transport_le (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) (T : Y →L[ℝ] Z) :
    positiveTrace c (T ∘L A ∘L T†) ≤ ENNReal.ofReal (‖T‖ ^ 2) * positiveTrace b A := by
  apply positive_gram_induction
    (fun A => positiveTrace c (T ∘L A ∘L T†) ≤
      ENNReal.ofReal (‖T‖ ^ 2) * positiveTrace b A) ?_ A hA
  intro H _ _ _ J
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℝ H
  have he : T ∘L (J† ∘L J) ∘L T† = (J ∘L T†)† ∘L (J ∘L T†) := by
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  rw [he, positiveTrace_gram_swap c d (J ∘L T†), positiveTrace_gram_swap b d J,
    positiveTrace_coGram, positiveTrace_coGram, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply]
  rw [← ENNReal.ofReal_mul (sq_nonneg ‖T‖)]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖T ((J†) (d i))‖ ^ 2 ≤ (‖T‖ * ‖(J†) (d i)‖) ^ 2 := by
      gcongr
      exact T.le_opNorm _
    _ = ‖T‖ ^ 2 * ‖(J†) (d i)‖ ^ 2 := mul_pow _ _ _

/-- An isometric inclusion preserves trace exactly, even when it is not onto
and even when the positive trace is infinite. -/
theorem positiveTrace_isometry (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) (T : Y →ₗᵢ[ℝ] Z) :
    positiveTrace c (T.toContinuousLinearMap ∘L A ∘L T.toContinuousLinearMap†) =
      positiveTrace b A := by
  apply positive_gram_induction
    (fun A => positiveTrace c (T.toContinuousLinearMap ∘L A ∘L T.toContinuousLinearMap†) =
      positiveTrace b A) ?_ A hA
  intro H _ _ _ J
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℝ H
  have he : T.toContinuousLinearMap ∘L (J† ∘L J) ∘L T.toContinuousLinearMap† =
      (J ∘L T.toContinuousLinearMap†)† ∘L (J ∘L T.toContinuousLinearMap†) := by
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  rw [he, positiveTrace_gram_swap c d (J ∘L T.toContinuousLinearMap†),
    positiveTrace_gram_swap b d J, positiveTrace_coGram, positiveTrace_coGram]
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, T.norm_map]

/-- Finite positive trace survives every bounded transport. -/
theorem positiveTrace_transport_ne_top (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Z)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) (hfinite : positiveTrace b A ≠ ⊤)
    (T : Y →L[ℝ] Z) : positiveTrace c (T ∘L A ∘L T†) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (positiveTrace_transport_le b c A hA T)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite

/-- Positive extended trace is faithful on all bounded positive operators.
The energy factor and density of the basis supply the implication to A=0. -/
theorem positiveTrace_zero_iff (b : HilbertBasis ι ℝ Y)
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) : positiveTrace b A = 0 ↔ A = 0 := by
  apply positive_gram_induction (fun A => positiveTrace b A = 0 ↔ A = 0) ?_ A hA
  intro H _ _ _ J
  constructor
  · intro hz
    rw [positiveTrace_gram, ENNReal.tsum_eq_zero] at hz
    have hb (i : ι) : J (b i) = 0 := by
      have hi := ENNReal.ofReal_eq_zero.mp (hz i)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (J (b i))])
    have hs : Submodule.span ℝ (Set.range b) ≤ J.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hb i
    have htop : ⊤ ≤ J.ker := by
      rw [← b.dense_span]
      exact (Submodule.span ℝ (Set.range b)).topologicalClosure_minimal hs J.isClosed_ker
    have hj : J = 0 := by
      ext x
      exact htop (Submodule.mem_top)
    simp [hj]
  · intro hz
    simp [hz, positiveTrace]

omit [CompleteSpace Y] in
/-- The identity has infinite positive trace on every infinite Hilbert basis. -/
theorem positiveTrace_identity_infinite [Infinite ι] (b : HilbertBasis ι ℝ Y) :
    positiveTrace b (ContinuousLinearMap.id ℝ Y) = ⊤ := by
  have hi (i : ι) : ⟪b i, b i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
    norm_num
  simp only [positiveTrace, ContinuousLinearMap.id_apply, hi, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

omit [CompleteSpace Y] in
/-- A rank-one positive budget has its exact finite trace in any Hilbert basis. -/
theorem positiveTrace_rankOne (b : HilbertBasis ι ℝ Y) (y : Y) :
    positiveTrace b (InnerProductSpace.rankOne ℝ y y) = ENNReal.ofReal (‖y‖ ^ 2) := by
  simpa only [positiveTrace, InnerProductSpace.rankOne_apply, inner_smul_right,
    real_inner_comm y, pow_two] using parseval_ennreal b y

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsNeedles.MainCore.Exhaustion -/
/-! Ambient exhaustion from actual responses and strongly convergent contractions.
The error ledger is constructed, its trace limit is proved from L2 convergence,
and the mixed term is paid before returning to the original object measure. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
open SixBirdsNeedles.XiCore SixBirdsQGGR.Continuum.ActualResponseSDTC.XiCore
variable {X Y Z ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

omit [CompleteSpace Y] [CompleteSpace Z] in
/-- Bounded linear response transport preserves the actual L2 integrability contract. -/
theorem integrable_norm_sq_clm (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (T : Y →L[ℝ] Z) : Integrable (fun x => ‖T (f x)‖ ^ 2) μ := by
  apply (hf2.const_mul (‖T‖ ^ 2)).mono' ((T.continuous.comp_aestronglyMeasurable hf).norm.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖T (f x)‖ ^ 2 ≤ (‖T‖ * ‖f x‖) ^ 2 := by
      gcongr
      exact T.le_opNorm (f x)
    _ = ‖T‖ ^ 2 * ‖f x‖ ^ 2 := mul_pow _ _ _

/-- The ledger of the actual transported response is the operator congruence.
This holds for arbitrary complete real Hilbert spaces, not just finite windows. -/
theorem objectLedger_transport (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (T : Y →L[ℝ] Z) :
    objectLedger μ (fun x => T (f x)) = T ∘L objectLedger μ f ∘L T† := by
  have hTf := T.continuous.comp_aestronglyMeasurable hf
  have hTf2 := integrable_norm_sq_clm μ f hf hf2 T
  ext z
  apply ext_inner_left ℝ
  intro y
  simp only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    objectLedger_inner μ _ hTf hTf2, objectLedger_inner μ f hf hf2]

omit [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- The actual approximation error has a positive integrable ledger. -/
theorem integrable_norm_sq_error (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    Integrable (fun x => ‖f x - g x‖ ^ 2) μ := by
  simpa only [sub_eq_add_neg, norm_neg] using
    integrable_norm_sq_add μ f (fun x => -g x) hf hg.neg hf2 (by simpa using hg2)

/-- Every L2 approximation constructs the ambient Young bound, including the mixed term. -/
theorem approximation_ledger_bound (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    Loewner (objectLedger μ f)
      (youngBudget (objectLedger μ g) (objectLedger μ (fun x => f x - g x)) t) := by
  simpa only [add_sub_cancel] using objectLedger_add_young μ g (fun x => f x - g x)
    hg (hf.sub hg) hg2 (integrable_norm_sq_error μ f g hf hg hf2 hg2) ht

/-- L2 approximation error controls the exact trace of the constructed error ledger. -/
theorem error_ledger_trace (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    positiveTrace basis (objectLedger μ (fun x => f x - g x)) =
      ENNReal.ofReal (∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  rw [objectLedger_trace basis μ (fun x => f x - g x) (hf.sub hg)
    (integrable_norm_sq_error μ f g hf hg hf2 hg2)]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_sq_error μ f g hf hg hf2 hg2)
    (Eventually.of_forall fun x => sq_nonneg _)).symm

omit [CompleteSpace Y] in
/-- Strongly convergent contractions give L2 convergence of the actual errors.
The estimate is dominated by 4‖f‖²; neither finite rank nor a countable ambient
Hilbert basis is assumed. -/
theorem contraction_error_L2_tendsto (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (P : ℕ → Y →L[ℝ] Y) (hP : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (hconv : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 y)) :
    Tendsto (fun n => ∫ x, ‖f x - P n (f x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖f x - P n (f x)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [] with x
    simpa using ((tendsto_const_nhds (x := f x)).sub (hconv (f x))).norm.pow 2
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖‖f x - P n (f x)‖ ^ 2‖ ≤ 4 * ‖f x‖ ^ 2 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : ‖f x - P n (f x)‖ ≤ 2 * ‖f x‖ :=
      (norm_sub_le _ _).trans (by linarith [hP n (f x)])
    calc
      ‖f x - P n (f x)‖ ^ 2 ≤ (2 * ‖f x‖) ^ 2 := by gcongr
      _ = 4 * ‖f x‖ ^ 2 := by ring
  simpa using tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f x‖ ^ 2)
    (fun n => (hf.sub ((P n).continuous.comp_aestronglyMeasurable hf)).norm.pow 2)
    (hf2.const_mul 4) hb hlim

/-- The tail trace limit is derived from strong convergence and L2 domination. -/
theorem contraction_error_trace_tendsto (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (P : ℕ → Y →L[ℝ] Y) (hP : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (hconv : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 y)) :
    Tendsto (fun n => positiveTrace basis
      (objectLedger μ (fun x => f x - P n (f x)))) atTop (𝓝 0) := by
  simp_rw [error_ledger_trace basis μ f _ hf
    ((P _).continuous.comp_aestronglyMeasurable hf) hf2 (integrable_norm_sq_clm μ f hf hf2 (P _))]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
    (contraction_error_L2_tendsto μ f hf hf2 P hP hconv)

/-- A positive splitting schedule even when the error energy is exactly zero. -/
def exhaustionSplit (b : ℝ) (n : ℕ) : ℝ := Real.sqrt b + 1 / ((n : ℝ) + 1)

theorem exhaustionSplit_pos (b : ℝ) (n : ℕ) : 0 < exhaustionSplit b n := by
  unfold exhaustionSplit
  positivity

/-- Quantitative tail cost: the regularizer does not worsen b + sqrt(b). -/
theorem exhaustionSplit_tail_bound {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (1 + (exhaustionSplit b n)⁻¹) * b ≤ b + Real.sqrt b := by
  have ht := exhaustionSplit_pos b n
  have hm : b ≤ Real.sqrt b * exhaustionSplit b n := by
    dsimp [exhaustionSplit]
    rw [mul_add, ← pow_two, Real.sq_sqrt hb]
    exact le_add_of_nonneg_right (by positivity)
  have hdiv : b / exhaustionSplit b n ≤ Real.sqrt b := (div_le_iff₀ ht).mpr hm
  calc
    (1 + (exhaustionSplit b n)⁻¹) * b = b + b / exhaustionSplit b n := by ring
    _ ≤ b + Real.sqrt b := add_le_add le_rfl hdiv

theorem exhaustionSplit_tendsto_zero (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => exhaustionSplit (b n) n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa [add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [exhaustionSplit] using hb.sqrt.add hd

theorem exhaustionSplit_tail_tendsto_zero (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hlim : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => (1 + (exhaustionSplit (b n) n)⁻¹) * b n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => mul_nonneg
    (add_nonneg zero_le_one (inv_nonneg.mpr (exhaustionSplit_pos (b n) n).le)) (hb n))
    (fun n => exhaustionSplit_tail_bound (hb n) n)
  simpa using hlim.add hlim.sqrt

/-- The paid ambient error operator, formed from the original response error. -/
def approximationTail (μ : Measure X) (f g : X → Y) (t : ℝ) : Y →L[ℝ] Y :=
  (1 + t⁻¹) • objectLedger μ (fun x => f x - g x)

theorem approximationTail_positive (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    (approximationTail μ f g t).IsPositive :=
  (objectLedger_positive μ _ (hf.sub hg) (integrable_norm_sq_error μ f g hf hg hf2 hg2)).smul_of_nonneg
    (c := 1 + t⁻¹) (by positivity)

/-- Exact tail trace, so an application can insert its own quantitative L2 rate. -/
theorem approximationTail_trace (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    positiveTrace basis (approximationTail μ f g t) =
      ENNReal.ofReal ((1 + t⁻¹) * ∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  rw [approximationTail, positiveTrace_smul basis _ (by positivity),
    error_ledger_trace basis μ f g hf hg hf2 hg2, ENNReal.ofReal_mul (by positivity)]

/-- Every genuine L2 approximation gives a positive ambient tail tending to zero.
Both the tail and splitting schedule are constructed from its error integrals. -/
theorem L2_approximation_exhaustion (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (g : ℕ → X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : ∀ n, Integrable (fun x => ‖g n x‖ ^ 2) μ)
    (herr : Tendsto (fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
    let t := fun n => exhaustionSplit (b n) n
    (∀ n, 0 < t n ∧ (approximationTail μ f (g n) (t n)).IsPositive ∧
      Loewner (objectLedger μ f)
        ((1 + t n) • objectLedger μ (g n) + approximationTail μ f (g n) (t n)) ∧
      positiveTrace basis (approximationTail μ f (g n) (t n)) ≤
        ENNReal.ofReal (b n + Real.sqrt (b n))) ∧
    Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n => positiveTrace basis (approximationTail μ f (g n) (t n))) atTop (𝓝 0) := by
  dsimp only
  let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
  have hb : ∀ n, 0 ≤ b n := fun n => integral_nonneg (fun x => sq_nonneg _)
  have ht := fun n => exhaustionSplit_pos (b n) n
  refine ⟨?_, exhaustionSplit_tendsto_zero b herr, ?_⟩
  · intro n
    refine ⟨ht n, approximationTail_positive μ f (g n) hf (hg n) hf2 (hg2 n) (ht n),
      approximation_ledger_bound μ f (g n) hf (hg n) hf2 (hg2 n) (ht n), ?_⟩
    rw [approximationTail_trace basis μ f (g n) hf (hg n) hf2 (hg2 n) (ht n)]
    exact ENNReal.ofReal_le_ofReal (exhaustionSplit_tail_bound (hb n) n)
  · have he (n : ℕ) : positiveTrace basis (approximationTail μ f (g n) (exhaustionSplit (b n) n)) =
        ENNReal.ofReal ((1 + (exhaustionSplit (b n) n)⁻¹) * b n) :=
      approximationTail_trace basis μ f (g n) hf (hg n) hf2 (hg2 n) (ht n)
    change Tendsto (fun n => positiveTrace basis
      (approximationTail μ f (g n) (exhaustionSplit (b n) n))) atTop (𝓝 0)
    simp_rw [he]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (exhaustionSplit_tail_tendsto_zero b hb herr)

/-- Dense monotone closed subspaces construct exhaustion; a tail limit is not an input. -/
theorem projection_exhaustion (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (U : ℕ → Submodule ℝ Y) [∀ n, (U n).HasOrthogonalProjection]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure) :
    let g := fun n x => (U n).starProjection (f x)
    let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
    let t := fun n => exhaustionSplit (b n) n
    (∀ n, 0 < t n ∧ (approximationTail μ f (g n) (t n)).IsPositive ∧
      Loewner (objectLedger μ f)
        ((1 + t n) • objectLedger μ (g n) + approximationTail μ f (g n) (t n)) ∧
      positiveTrace basis (approximationTail μ f (g n) (t n)) ≤
        ENNReal.ofReal (b n + Real.sqrt (b n))) ∧
    Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n => positiveTrace basis (approximationTail μ f (g n) (t n))) atTop (𝓝 0) := by
  apply L2_approximation_exhaustion basis μ f (fun n x => (U n).starProjection (f x)) hf
    (fun n => (U n).starProjection.continuous.comp_aestronglyMeasurable hf) hf2
    (fun n => integrable_norm_sq_clm μ f hf hf2 (U n).starProjection)
  exact contraction_error_L2_tendsto μ f hf hf2 (fun n => (U n).starProjection)
    (fun n y => (U n).norm_starProjection_apply_le y)
    (fun y => Submodule.starProjection_tendsto_self U hU y hdense)

/-- The actual ledger on a closed window returns by its inclusion, with no
assumed ambient transfer identity. Finite-dimensional windows are included. -/
theorem projection_window_ledger (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (U : Submodule ℝ Y) [CompleteSpace U] :
    objectLedger μ (fun x => U.starProjection (f x)) = U.subtypeL ∘L
      objectLedger μ (fun x => U.orthogonalProjection (f x)) ∘L U.subtypeL† := by
  exact objectLedger_transport μ (fun x => U.orthogonalProjection (f x))
    (U.orthogonalProjection.continuous.comp_aestronglyMeasurable hf)
    (integrable_norm_sq_clm μ f hf hf2 U.orthogonalProjection) U.subtypeL

/-- Actual L2 approximation and local source bounds give confinement on the
original measure. The ambient mixed-term bound and tail trace are derived. -/
theorem L2_approximation_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (g : ℕ → X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : ∀ n, Integrable (fun x => ‖g n x‖ ^ 2) μ)
    (herr : Tendsto (fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x)
    (A : ℕ → Y →L[ℝ] Y) (hstage : ∀ n, Loewner (objectLedger μ (g n)) (A n))
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (htrace : ∀ n, positiveTrace basis (A n) = ENNReal.ofReal (a n))
    (halim : Tendsto a atTop (𝓝 0)) : μ {x | J x ≠ x} = 0 := by
  let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
  let B := fun n => objectLedger μ (fun x => f x - g n x)
  have hA (n : ℕ) : Loewner 0 (A n) := fun y =>
    (objectLedger_nonneg μ (g n) (hg n) (hg2 n) y).trans (hstage n y)
  have hB (n : ℕ) : Loewner 0 (B n) :=
    objectLedger_nonneg μ _ (hf.sub (hg n))
      (integrable_norm_sq_error μ f (g n) hf (hg n) hf2 (hg2 n))
  apply optimized_budget_confinement basis μ f J hf hf2 hsep A B hA hB a b ha
    (fun n => integral_nonneg (fun x => sq_nonneg _)) htrace
    (fun n => error_ledger_trace basis μ f (g n) hf (hg n) hf2 (hg2 n)) halim herr
  intro n t ht
  simpa only [add_sub_cancel] using split_ledger_budget μ (g n) (fun x => f x - g n x)
    (hg n) (hf.sub (hg n)) (hg2 n)
    (integrable_norm_sq_error μ f (g n) hf (hg n) hf2 (hg2 n))
    (A n) (B n) (hstage n) (fun _ => le_rfl) ht

/-- A complete constructive moving-window endpoint. Monotonicity and density
give the tail limit; local operator inequalities return by the actual inclusion.
Only the local transported source trace must still be supplied by the application. -/
theorem projection_window_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x)
    (U : ℕ → Submodule ℝ Y) [∀ n, CompleteSpace (U n)]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure)
    (B : ∀ n, U n →L[ℝ] U n)
    (hstage : ∀ n, Loewner (objectLedger μ (fun x => (U n).orthogonalProjection (f x))) (B n))
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (htrace : ∀ n, positiveTrace basis ((U n).subtypeL ∘L B n ∘L (U n).subtypeL†) =
      ENNReal.ofReal (a n)) (halim : Tendsto a atTop (𝓝 0)) : μ {x | J x ≠ x} = 0 := by
  apply L2_approximation_confinement basis μ f (fun n x => (U n).starProjection (f x)) J hf
    (fun n => (U n).starProjection.continuous.comp_aestronglyMeasurable hf) hf2
    (fun n => integrable_norm_sq_clm μ f hf hf2 (U n).starProjection)
    (contraction_error_L2_tendsto μ f hf hf2 (fun n => (U n).starProjection)
      (fun n y => (U n).norm_starProjection_apply_le y)
      (fun y => Submodule.starProjection_tendsto_self U hU y hdense))
    hsep (fun n => (U n).subtypeL ∘L B n ∘L (U n).subtypeL†) ?_ a ha htrace halim
  intro n
  rw [projection_window_ledger μ f hf hf2]
  intro y
  simpa only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left] using
    hstage n ((ContinuousLinearMap.adjoint (U n).subtypeL) y)

/-- A finite-stage quantitative bound on the original object measure. The error
contribution is its actual L2 integral, and the source/error mixed term is paid. -/
theorem approximation_quantitative_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (A : Y →L[ℝ] Y) (hstage : Loewner (objectLedger μ g) A)
    {a : ℝ} (ha : 0 ≤ a) (htrace : positiveTrace basis A = ENNReal.ofReal a)
    (s : Set X) {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hsep : ∀ x ∈ s, m ≤ ‖f x‖) :
    μ s ≤ ENNReal.ofReal (youngTrace a (∫ x, ‖f x - g x‖ ^ 2 ∂μ) t) /
      ENNReal.ofReal (m ^ 2) := by
  let B := objectLedger μ (fun x => f x - g x)
  have hB : Loewner 0 B := objectLedger_nonneg μ _ (hf.sub hg)
    (integrable_norm_sq_error μ f g hf hg hf2 hg2)
  have hA : Loewner 0 A := fun y => (objectLedger_nonneg μ g hg hg2 y).trans (hstage y)
  have hdom : Loewner (objectLedger μ f) (youngBudget A B t) := by
    simpa only [add_sub_cancel] using split_ledger_budget μ g (fun x => f x - g x)
      hg (hf.sub hg) hg2 (integrable_norm_sq_error μ f g hf hg hf2 hg2)
      A B hstage (fun _ => le_rfl) ht
  have he := youngBudget_trace_real basis A B hA hB ha
    (integral_nonneg (fun x => sq_nonneg (‖f x - g x‖))) htrace
    (error_ledger_trace basis μ f g hf hg hf2 hg2) ht
  apply (quantitative_confinement basis μ f hf hf2 s hm hsep).trans
  rw [← he]
  exact ENNReal.div_le_div_right (positiveTrace_mono basis hdom) _

end SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore

end

/- Existing source import: SixBirdsDualityConfinement.DualityConfinement.ConcreteHilbert -/
/-! Concrete self-dual trace confinement on arbitrary complete real Hilbert spaces.
The operator is the norm-Bochner integral of the anti-invariant rank-one field.
Square integrability and a.e. strong measurability are explicit hypotheses;
separation, domination and decay remain explicit application inputs. Neither
ambient separability nor measurability of the involution is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsQGGR.Continuum.ActualResponseSDTC.ConcreteHilbert
open ConcreteCore
open SixBirdsQGGR.Continuum.ActualResponseSDTC.MainCore
open SixBirdsNeedles.XiCore SixBirdsQGGR.Continuum.ActualResponseSDTC.XiCore
variable {X Y ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The paper's anti-invariant Hilbert-space ledger. -/
def ledger (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) : Y →L[ℝ] Y :=
  objectLedger μ (psiMinus S ψ)

/-- Positive trace class is represented by positivity and finite extended trace. -/
def PositiveTraceClass (b : HilbertBasis ι ℝ Y) (A : Y →L[ℝ] Y) : Prop :=
  A.IsPositive ∧ positiveTrace b A < ⊤

/-- The trace-class representation does not depend on the Hilbert basis. -/
theorem positiveTraceClass_basis_iff {κ : Type*} (b : HilbertBasis ι ℝ Y)
    (c : HilbertBasis κ ℝ Y) (A : Y →L[ℝ] Y) :
    PositiveTraceClass b A ↔ PositiveTraceClass c A := by
  constructor
  · rintro ⟨hA, hb⟩
    exact ⟨hA, by simpa only [← positiveTrace_basis_independent b c A hA] using hb⟩
  · rintro ⟨hA, hc⟩
    exact ⟨hA, by simpa only [positiveTrace_basis_independent b c A hA] using hc⟩

omit [CompleteSpace Y] in
/-- A.e. strong measurability of the original readout suffices. -/
theorem psiMinus_aestronglyMeasurable (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y)
    (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ) :
    AEStronglyMeasurable (psiMinus S ψ) μ :=
  (pminus S).continuous.comp_aestronglyMeasurable hψ

/-- L4.3: positivity of the actual norm-Bochner ledger. -/
theorem ledger_positive (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y)
    (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ) :
    (ledger μ S ψ).IsPositive :=
  objectLedger_positive μ _ (psiMinus_aestronglyMeasurable μ S ψ hψ) hL2

/-- L4.3: every matrix coefficient is the corresponding scalar integral. -/
theorem ledger_inner (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y)
    (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ) (h k : Y) :
    ⟪ledger μ S ψ h, k⟫_ℝ =
      ∫ x, ⟪psiMinus S ψ x, h⟫_ℝ * ⟪psiMinus S ψ x, k⟫_ℝ ∂μ := by
  simpa only [ledger, real_inner_comm, mul_comm] using
    objectLedger_inner μ _ (psiMinus_aestronglyMeasurable μ S ψ hψ) hL2 k h

/-- L4.3: the extended trace equals the finite total squared readout energy. -/
theorem ledger_trace (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ) :
    positiveTrace b (ledger μ S ψ) = ENNReal.ofReal (∫ x, ‖psiMinus S ψ x‖ ^ 2 ∂μ) := by
  rw [ledger, objectLedger_trace b μ _ (psiMinus_aestronglyMeasurable μ S ψ hψ) hL2,
    ← ofReal_integral_eq_lintegral_ofReal hL2 (Eventually.of_forall fun x => sq_nonneg _)]

/-- L4.3: the ledger is positive trace class in every Hilbert basis. -/
theorem ledger_traceClass (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ) :
    PositiveTraceClass b (ledger μ S ψ) := by
  refine ⟨ledger_positive μ S ψ hψ hL2, ?_⟩
  rw [ledger_trace b μ S ψ hψ hL2]
  exact ENNReal.ofReal_lt_top

/-- T5.1 and T7.1 converse: operator collapse is equivalent to a.e. readout vanishing. -/
theorem ledger_zero_iff (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y)
    (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ) :
    ledger μ S ψ = 0 ↔ ∀ᵐ x ∂μ, psiMinus S ψ x = 0 :=
  objectLedger_zero_iff_general μ _ (psiMinus_aestronglyMeasurable μ S ψ hψ) hL2

/-- T5.1: separation converts zero readout to fixedness for the original measure.
The fixed locus and its complement need not be measurable. -/
theorem separation_confinement (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y)
    (J : X → X) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, psiMinus S ψ x = 0 ↔ J x = x) (hz : ledger μ S ψ = 0) :
    (∀ᵐ x ∂μ, J x = x) ∧ μ {x | J x ≠ x} = 0 := by
  have hr := (ledger_zero_iff μ S ψ hψ hL2).mp hz
  have hfix : ∀ᵐ x ∂μ, J x = x := by
    filter_upwards [hr, hsep] with x hx hs
    exact hs.mp hx
  exact ⟨hfix, ae_iff.mp hfix⟩

/-- T5.1, atom form: a positive-mass singleton sees zero readout pointwise. -/
theorem atom_readout_of_zero (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y)
    (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (hz : ledger μ S ψ = 0) (x : X) (hx : 0 < μ {x}) : psiMinus S ψ x = 0 := by
  have hr := (ledger_zero_iff μ S ψ hψ hL2).mp hz
  have hn : μ {y | psiMinus S ψ y ≠ 0} = 0 := ae_iff.mp hr
  by_contra h
  have hs : {x} ⊆ {y | psiMinus S ψ y ≠ 0} := by
    intro y hy
    simpa only [Set.mem_singleton_iff.mp hy] using h
  have hle : μ {x} ≤ μ {y | psiMinus S ψ y ≠ 0} := measure_mono hs
  rw [hn] at hle
  exact (not_le_of_gt hx) hle

/-- T5.1, atom form with pointwise qualitative separation. -/
theorem atom_fixed_of_zero (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y)
    (J : X → X) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (hz : ledger μ S ψ = 0) (x : X) (hx : 0 < μ {x})
    (hsep : psiMinus S ψ x = 0 ↔ J x = x) : J x = x :=
  hsep.mp (atom_readout_of_zero μ S ψ hψ hL2 hz x hx)

/-- T5.2: outer-measure confinement on an arbitrary threshold set.
The estimate is valid for every extended-real threshold, including zero. -/
theorem quantitative_threshold (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (δ : X → ℝ≥0∞) (ε : ℝ≥0∞) {m : ℝ} (hm : 0 < m)
    (hsep : ∀ x, ε ≤ δ x → m ≤ ‖psiMinus S ψ x‖) :
    μ {x | ε ≤ δ x} ≤ positiveTrace b (ledger μ S ψ) / ENNReal.ofReal (m ^ 2) :=
  quantitative_confinement b μ _ (psiMinus_aestronglyMeasurable μ S ψ hψ) hL2
    {x | ε ≤ δ x} hm hsep

/-- T5.2: distance-to-fixed-locus instance, with distance infinity to an empty locus.
No Borel compatibility, measurability or nonemptiness of the fixed locus is needed. -/
theorem quantitative_distance [MetricSpace X] (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (J : X → X)
    (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (ε : ℝ≥0∞) {m : ℝ} (hm : 0 < m)
    (hsep : ∀ x, ε ≤ Metric.infEDist x {y | J y = y} → m ≤ ‖psiMinus S ψ x‖) :
    μ {x | ε ≤ Metric.infEDist x {y | J y = y}} ≤
      positiveTrace b (ledger μ S ψ) / ENNReal.ofReal (m ^ 2) :=
  quantitative_threshold b μ S ψ hψ hL2 _ ε hm hsep

/-- T6.2: Douglas factorization on complete real Hilbert spaces, including nonclosed ranges. -/
theorem douglas_factorization {H K₁ K₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℝ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℝ K₂] [CompleteSpace K₂]
    (V : H →L[ℝ] K₁) (W : H →L[ℝ] K₂) :
    Loewner (V.adjoint ∘L V) (W.adjoint ∘L W) ↔
      ∃ T : K₂ →L[ℝ] K₁, ‖T‖ ≤ 1 ∧ V = T ∘L W :=
  douglas_domination V W

omit [CompleteSpace Y] in
/-- Positive bounded operators are nonnegative in the paper's quadratic order. -/
theorem positive_loewner_zero {A : Y →L[ℝ] Y} (hA : A.IsPositive) : Loewner 0 A := by
  intro y
  simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero] using
    hA.re_inner_nonneg_right y

/-- T7.1: vanishing positive-trace domination collapses the actual fixed ledger. -/
theorem ledger_master (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (B : ℕ → Y →L[ℝ] Y) (_hB : ∀ n, (B n).IsPositive)
    (hdom : ∀ n, Loewner (ledger μ S ψ) (B n))
    (hlim : Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0)) :
    ledger μ S ψ = 0 ∧ (∀ᵐ x ∂μ, psiMinus S ψ x = 0) := by
  have hz := ledger_squeeze b μ _ (psiMinus_aestronglyMeasurable μ S ψ hψ) hL2 B hdom hlim
  exact ⟨hz, (ledger_zero_iff μ S ψ hψ hL2).mp hz⟩

/-- T7.1 with a.e. qualitative separation, retaining all fixed-ledger conclusions. -/
theorem ledger_master_fixed (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (J : X → X) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, psiMinus S ψ x = 0 ↔ J x = x)
    (B : ℕ → Y →L[ℝ] Y) (hB : ∀ n, (B n).IsPositive)
    (hdom : ∀ n, Loewner (ledger μ S ψ) (B n))
    (hlim : Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0)) :
    ledger μ S ψ = 0 ∧ (∀ᵐ x ∂μ, psiMinus S ψ x = 0) ∧
      (∀ᵐ x ∂μ, J x = x) ∧ μ {x | J x ≠ x} = 0 := by
  obtain ⟨hz, hr⟩ := ledger_master b μ S ψ hψ hL2 B hB hdom hlim
  exact ⟨hz, hr, separation_confinement μ S ψ J hψ hL2 hsep hz⟩

omit [CompleteSpace Y] in
/-- T7.1 converse needs no integrability or measurability hypotheses. -/
theorem ledger_zero_of_ae (μ : Measure X) (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y)
    (hz : ∀ᵐ x ∂μ, psiMinus S ψ x = 0) : ledger μ S ψ = 0 := by
  unfold ledger objectLedger
  calc
    _ = ∫ _x : X, (0 : Y →L[ℝ] Y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      exact InnerProductSpace.rankOne_eq_zero.mpr (Or.inl hx)
    _ = 0 := integral_zero _ _

omit [CompleteSpace Y] in
/-- The explicit zero budget satisfies positivity, quadratic domination and trace decay. -/
theorem zero_budget_records (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hz : ledger μ S ψ = 0) :
    (∀ _n : ℕ, (0 : Y →L[ℝ] Y).IsPositive ∧ Loewner (ledger μ S ψ) 0) ∧
      Tendsto (fun _ : ℕ => positiveTrace b (0 : Y →L[ℝ] Y)) atTop (𝓝 0) := by
  refine ⟨fun _ => ⟨ContinuousLinearMap.isPositive_zero, ?_⟩, ?_⟩
  · rw [hz]
    exact fun _ => le_rfl
  · simp [positiveTrace]

/-- T7.1 and its converse characterize the existence of positive vanishing budget records. -/
theorem ledger_records_iff (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ) :
    (∃ B : ℕ → Y →L[ℝ] Y, (∀ n, (B n).IsPositive) ∧
      (∀ n, Loewner (ledger μ S ψ) (B n)) ∧
      Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0)) ↔
      ∀ᵐ x ∂μ, psiMinus S ψ x = 0 := by
  constructor
  · rintro ⟨B, hB, hdom, hlim⟩
    exact (ledger_master b μ S ψ hψ hL2 B hB hdom hlim).2
  · intro hr
    have hz := ledger_zero_of_ae μ S ψ hr
    obtain ⟨hrecords, hlim⟩ := zero_budget_records b μ S ψ hz
    exact ⟨fun _ => 0, fun n => (hrecords n).1, fun n => (hrecords n).2, hlim⟩

omit [CompleteSpace Y] in
/-- Equivariance annihilates the anti-invariant readout on a.e. fixed points. -/
theorem psiMinus_zero_of_ae_fixed (μ : Measure X) (J : X → X) (S : Y ≃ₗᵢ[ℝ] Y)
    (hS : Function.Involutive S) (ψ : X → Y) (heq : ∀ x, ψ (J x) = S (ψ x))
    (hfix : ∀ᵐ x ∂μ, J x = x) : ∀ᵐ x ∂μ, psiMinus S ψ x = 0 := by
  filter_upwards [hfix] with x hx
  exact psiMinus_fixed J S hS ψ heq hx

omit [CompleteSpace Y] in
/-- T7.1 fixed-locus converse, without any measurability assumption on J. -/
theorem ledger_zero_of_ae_fixed (μ : Measure X) (J : X → X) (S : Y ≃ₗᵢ[ℝ] Y)
    (hS : Function.Involutive S) (ψ : X → Y) (heq : ∀ x, ψ (J x) = S (ψ x))
    (hfix : ∀ᵐ x ∂μ, J x = x) : ledger μ S ψ = 0 :=
  ledger_zero_of_ae μ S ψ (psiMinus_zero_of_ae_fixed μ J S hS ψ heq hfix)

/-- T8.2: ambient exhaustion with bounded inclusions and explicit positive tails.
No bases in the moving spaces, finite-dimensionality or isometry of iota are needed. -/
theorem ledger_exhaustive {Yn : ℕ → Type*}
    [∀ n, NormedAddCommGroup (Yn n)] [∀ n, InnerProductSpace ℝ (Yn n)]
    [∀ n, CompleteSpace (Yn n)] (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (A B : ∀ n, Yn n →L[ℝ] Yn n) (iota : ∀ n, Yn n →L[ℝ] Y)
    (T : ℕ → Y →L[ℝ] Y) (_hA : ∀ n, (A n).IsPositive)
    (hB : ∀ n, (B n).IsPositive) (hT : ∀ n, (T n).IsPositive)
    (hstage : ∀ n, Loewner (A n) (B n))
    (hexhaust : ∀ n, Loewner (ledger μ S ψ) (iota n ∘L A n ∘L (iota n).adjoint + T n))
    (hlim : Tendsto (fun n => positiveTrace b (iota n ∘L B n ∘L (iota n).adjoint) +
      positiveTrace b (T n)) atTop (𝓝 0)) :
    ledger μ S ψ = 0 ∧ (∀ᵐ x ∂μ, psiMinus S ψ x = 0) := by
  have hz := exhaustive_ledger_squeeze b μ _ (psiMinus_aestronglyMeasurable μ S ψ hψ)
    hL2 A B iota T (fun n => positive_loewner_zero (hB n))
    (fun n => positive_loewner_zero (hT n)) hstage hexhaust hlim
  exact ⟨hz, (ledger_zero_iff μ S ψ hψ hL2).mp hz⟩

/-- T8.2 with qualitative separation, on the original object measure. -/
theorem ledger_exhaustive_fixed {Yn : ℕ → Type*}
    [∀ n, NormedAddCommGroup (Yn n)] [∀ n, InnerProductSpace ℝ (Yn n)]
    [∀ n, CompleteSpace (Yn n)] (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (J : X → X) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, psiMinus S ψ x = 0 ↔ J x = x)
    (A B : ∀ n, Yn n →L[ℝ] Yn n) (iota : ∀ n, Yn n →L[ℝ] Y)
    (T : ℕ → Y →L[ℝ] Y) (hA : ∀ n, (A n).IsPositive)
    (hB : ∀ n, (B n).IsPositive) (hT : ∀ n, (T n).IsPositive)
    (hstage : ∀ n, Loewner (A n) (B n))
    (hexhaust : ∀ n, Loewner (ledger μ S ψ) (iota n ∘L A n ∘L (iota n).adjoint + T n))
    (hlim : Tendsto (fun n => positiveTrace b (iota n ∘L B n ∘L (iota n).adjoint) +
      positiveTrace b (T n)) atTop (𝓝 0)) :
    ledger μ S ψ = 0 ∧ (∀ᵐ x ∂μ, psiMinus S ψ x = 0) ∧
      (∀ᵐ x ∂μ, J x = x) ∧ μ {x | J x ≠ x} = 0 := by
  obtain ⟨hz, hr⟩ := ledger_exhaustive b μ S ψ hψ hL2 A B iota T hA hB hT hstage hexhaust hlim
  exact ⟨hz, hr, separation_confinement μ S ψ J hψ hL2 hsep hz⟩

omit [CompleteSpace Y] in
/-- Finite positive traces remain finite under source/error addition. -/
theorem positiveTrace_sum_ne_top (b : HilbertBasis ι ℝ Y) (K Es : Y →L[ℝ] Y)
    (hK : PositiveTraceClass b K) (hEs : PositiveTraceClass b Es) :
    positiveTrace b (K + Es) ≠ ⊤ := by
  rw [positiveTrace_add b K Es (positive_loewner_zero hK.1) (positive_loewner_zero hEs.1)]
  exact ENNReal.add_ne_top.mpr ⟨hK.2.ne, hEs.2.ne⟩

/-- P8.4: scalar optimization, including non-attained zero-component endpoints. -/
theorem scalar_budget_infimum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sInf (Set.range (fun t : {t : ℝ // 0 < t} => (1 + (t : ℝ)) * a + (1 + (t : ℝ)⁻¹) * b)) =
      (Real.sqrt a + Real.sqrt b) ^ 2 :=
  optimized_trace_infimum ha hb

omit [CompleteSpace Y] in
/-- P8.4: the infimum is taken over the traces of the actual operator budgets. -/
theorem optimized_budget_infimum (b : HilbertBasis ι ℝ Y) (K Es Eb : Y →L[ℝ] Y)
    (hK : PositiveTraceClass b K) (hEs : PositiveTraceClass b Es)
    (hEb : PositiveTraceClass b Eb) :
    sInf (Set.range (fun t : {t : ℝ // 0 < t} =>
      (positiveTrace b ((1 + (t : ℝ)) • (K + Es) + (1 + (t : ℝ)⁻¹) • Eb)).toReal)) =
      (Real.sqrt (positiveTrace b (K + Es)).toReal +
        Real.sqrt (positiveTrace b Eb).toReal) ^ 2 :=
  optimized_operator_trace b (K + Es) Eb (positive_loewner_zero (hK.1.add hEs.1))
    (positive_loewner_zero hEb.1) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal (positiveTrace_sum_ne_top b K Es hK hEs)).symm
    (ENNReal.ofReal_toReal hEb.2.ne).symm

/-- P8.4: all positive scalar splits imply the sharp optimized trace bound.
The finite-trace hypotheses precede every use of toReal. -/
theorem ledger_optimized_budget (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (K Es Eb : Y →L[ℝ] Y) (hK : PositiveTraceClass b K)
    (hEs : PositiveTraceClass b Es) (hEb : PositiveTraceClass b Eb)
    (hdom : ∀ t : ℝ, 0 < t →
      Loewner (ledger μ S ψ) ((1 + t) • (K + Es) + (1 + t⁻¹) • Eb)) :
    positiveTrace b (ledger μ S ψ) ≤ ENNReal.ofReal
      ((Real.sqrt (positiveTrace b (K + Es)).toReal + Real.sqrt (positiveTrace b Eb).toReal) ^ 2) ∧
    (positiveTrace b (ledger μ S ψ)).toReal ≤
      (Real.sqrt (positiveTrace b (K + Es)).toReal + Real.sqrt (positiveTrace b Eb).toReal) ^ 2 := by
  have hreal : (positiveTrace b (ledger μ S ψ)).toReal ≤
      (Real.sqrt (positiveTrace b (K + Es)).toReal + Real.sqrt (positiveTrace b Eb).toReal) ^ 2 := by
    rw [← optimized_budget_infimum b K Es Eb hK hEs hEb]
    apply le_csInf (Set.range_nonempty _)
    rintro u ⟨t, rfl⟩
    have htrace := youngBudget_trace_real b (K + Es) Eb
      (positive_loewner_zero (hK.1.add hEs.1)) (positive_loewner_zero hEb.1)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal (positiveTrace_sum_ne_top b K Es hK hEs)).symm
      (ENNReal.ofReal_toReal hEb.2.ne).symm t.property
    have hfinite : positiveTrace b (youngBudget (K + Es) Eb t) ≠ ⊤ := by
      rw [htrace]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.toReal_mono hfinite (positiveTrace_mono b (hdom t t.property))
  refine ⟨?_, hreal⟩
  calc
    positiveTrace b (ledger μ S ψ) = ENNReal.ofReal (positiveTrace b (ledger μ S ψ)).toReal :=
      (ENNReal.ofReal_toReal (ledger_traceClass b μ S ψ hψ hL2).2.ne).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- P8.4, sequence form: vanishing source and bridge trace budgets eliminate the ledger. -/
theorem ledger_budget_sequence (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (K Es Eb : ℕ → Y →L[ℝ] Y) (hK : ∀ n, PositiveTraceClass b (K n))
    (hEs : ∀ n, PositiveTraceClass b (Es n)) (hEb : ∀ n, PositiveTraceClass b (Eb n))
    (hdom : ∀ (n : ℕ) (t : ℝ), 0 < t → Loewner (ledger μ S ψ)
      ((1 + t) • (K n + Es n) + (1 + t⁻¹) • Eb n))
    (ha : Tendsto (fun n => (positiveTrace b (K n + Es n)).toReal) atTop (𝓝 0))
    (hb : Tendsto (fun n => (positiveTrace b (Eb n)).toReal) atTop (𝓝 0)) :
    ledger μ S ψ = 0 ∧ (∀ᵐ x ∂μ, psiMinus S ψ x = 0) := by
  have hlim := optimized_trace_tendsto_zero _ _ ha hb
  have hbound (n : ℕ) := (ledger_optimized_budget b μ S ψ hψ hL2
    (K n) (Es n) (Eb n) (hK n) (hEs n) (hEb n) (hdom n)).2
  have hzreal : (positiveTrace b (ledger μ S ψ)).toReal = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) ENNReal.toReal_nonneg
  have hztrace : positiveTrace b (ledger μ S ψ) = 0 := by
    rw [← ENNReal.ofReal_toReal (ledger_traceClass b μ S ψ hψ hL2).2.ne, hzreal,
      ENNReal.ofReal_zero]
  have hz := (positiveTrace_zero_iff b _ (ledger_positive μ S ψ hψ hL2)).mp hztrace
  exact ⟨hz, (ledger_zero_iff μ S ψ hψ hL2).mp hz⟩

/-- P8.4, sequence form with a.e. separation: the original measure is confined. -/
theorem ledger_budget_sequence_fixed (b : HilbertBasis ι ℝ Y) (μ : Measure X)
    (S : Y ≃ₗᵢ[ℝ] Y) (ψ : X → Y) (J : X → X) (hψ : AEStronglyMeasurable ψ μ)
    (hL2 : Integrable (fun x => ‖psiMinus S ψ x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, psiMinus S ψ x = 0 ↔ J x = x)
    (K Es Eb : ℕ → Y →L[ℝ] Y) (hK : ∀ n, PositiveTraceClass b (K n))
    (hEs : ∀ n, PositiveTraceClass b (Es n)) (hEb : ∀ n, PositiveTraceClass b (Eb n))
    (hdom : ∀ (n : ℕ) (t : ℝ), 0 < t → Loewner (ledger μ S ψ)
      ((1 + t) • (K n + Es n) + (1 + t⁻¹) • Eb n))
    (ha : Tendsto (fun n => (positiveTrace b (K n + Es n)).toReal) atTop (𝓝 0))
    (hb : Tendsto (fun n => (positiveTrace b (Eb n)).toReal) atTop (𝓝 0)) :
    ledger μ S ψ = 0 ∧ (∀ᵐ x ∂μ, psiMinus S ψ x = 0) ∧
      (∀ᵐ x ∂μ, J x = x) ∧ μ {x | J x ≠ x} = 0 := by
  obtain ⟨hz, hr⟩ := ledger_budget_sequence b μ S ψ hψ hL2 K Es Eb hK hEs hEb hdom ha hb
  exact ⟨hz, hr, separation_confinement μ S ψ J hψ hL2 hsep hz⟩

end SixBirdsQGGR.Continuum.ActualResponseSDTC.ConcreteHilbert

end

end
