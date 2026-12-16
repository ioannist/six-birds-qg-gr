import SixBirdsQGGR.Continuum.NativeCommonFourierEnvelope
import SixBirdsQGGR.Continuum.C2D3CompletedFieldReturn
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.DenselyOrdered

/-!
P6550 / original V2.C3.BRACKETS. SOURCE ONLY. No compiler run in this lane.
One actual countable interval-subtype probability/L2 adapter, instantiated
with NativeCommonFourierEnvelope.delta. ROOT owns qualification and axioms.
No probability, support, endpoint-nullity or desired isometry is a record
field. No C∞ series-homeomorphism, differential-domain or C3 claim follows
from the coefficient product alone. The entire original native K is retained.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualCoefficientBrick

abbrev Interval (r : ℝ) := ↥(Set.Icc (-r) r)

/-- Unnormalized Lebesgue on the CLOSED INTERVAL SUBTYPE. -/
def intervalBase (r : ℝ) : Measure (Interval r) :=
  (volume : Measure ℝ).comap ((↑) : Interval r → ℝ)

/-- Literal normalized subtype Lebesgue, not a full-support measure on ℝ. -/
def intervalProbability (r : ℝ) : Measure (Interval r) :=
  (ENNReal.ofReal (2*r))⁻¹ • intervalBase r

theorem intervalBase_univ (r : ℝ) :
    intervalBase r Set.univ = ENNReal.ofReal (2*r) := by
  unfold intervalBase
  rw [comap_subtype_coe_apply measurableSet_Icc]
  have hi : ((↑) : Interval r → ℝ) '' (Set.univ : Set (Interval r)) =
      Set.Icc (-r) r := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩, Set.mem_univ _, rfl⟩
  rw [hi, Real.volume_Icc]
  congr 1
  ring

theorem intervalProbability_isProbability (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (intervalProbability r) := by
  constructor
  rw [intervalProbability, Measure.smul_apply, intervalBase_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top

/-- Exact ambient pushforward identifies this with normalized restricted
Lebesgue. It does not assert ambient open positivity outside the interval. -/
theorem intervalProbability_map_coe (r : ℝ) :
    (intervalProbability r).map ((↑) : Interval r → ℝ) =
      (ENNReal.ofReal (2*r))⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-r) r) := by
  rw [intervalProbability, Measure.map_smul, intervalBase,
    map_comap_subtype_coe measurableSet_Icc]

/-- The endpoints belong to the support too: every nonempty RELATIVE open
set meets the genuine interval interior, by closure(Ioo)=Icc. -/
theorem intervalBase_isOpenPos (r : ℝ) (hr : 0 < r) :
    (intervalBase r).IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩
  unfold intervalBase
  rw [comap_subtype_coe_apply measurableSet_Icc]
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  have hxcl : (x : ℝ) ∈ closure (Set.Ioo (-r) r) := by
    rw [closure_Ioo (ne_of_lt (show -r < r by linarith))]
    exact x.property
  have hn : (V ∩ Set.Ioo (-r) r).Nonempty :=
    mem_closure_iff.mp hxcl V hV hx
  have hp : 0 < (volume : Measure ℝ) (V ∩ Set.Ioo (-r) r) :=
    (hV.inter isOpen_Ioo).measure_pos volume hn
  have himage : ((↑) : Interval r → ℝ) ''
      (((↑) : Interval r → ℝ) ⁻¹' V) = V ∩ Set.Icc (-r) r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.property⟩
    · rintro ⟨hyV,hyI⟩
      exact ⟨⟨y,hyI⟩,hyV,rfl⟩
  rw [himage]
  exact ne_of_gt (hp.trans_le (measure_mono (by
    intro y hy
    exact ⟨hy.1, Ioo_subset_Icc_self hy.2⟩)))

theorem intervalProbability_isOpenPos (r : ℝ) (hr : 0 < r) :
    (intervalProbability r).IsOpenPosMeasure := by
  letI : (intervalBase r).IsOpenPosMeasure := intervalBase_isOpenPos r hr
  exact Measure.isOpenPosMeasure_smul (intervalBase r)
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

theorem intervalProbability_singleton (r : ℝ) (x : Interval r) :
    intervalProbability r {x} = 0 := by
  rw [intervalProbability, Measure.smul_apply, intervalBase,
    comap_subtype_coe_apply measurableSet_Icc]
  simp (config := {congrConsts := false}) only [Set.image_singleton, measure_singleton, smul_zero]

instance intervalProbability_noAtoms (r : ℝ) : NoAtoms (intervalProbability r) :=
  ⟨intervalProbability_singleton r⟩

theorem intervalProbability_strict_ae (r : ℝ) (hr : 0 < r) :
    ∀ᵐ (x : Interval r) ∂intervalProbability r, -r < (x : ℝ) ∧ (x : ℝ) < r := by
  let lo : Interval r := ⟨-r,⟨le_rfl,by linarith⟩⟩
  let hi : Interval r := ⟨r,⟨by linarith,le_rfl⟩⟩
  filter_upwards [(intervalProbability r).ae_ne lo,
    (intervalProbability r).ae_ne hi] with x hlo hhi
  constructor
  · apply lt_of_le_of_ne x.property.1
    intro h
    apply hlo
    apply Subtype.ext
    exact h.symm
  · apply lt_of_le_of_ne x.property.2
    intro h
    apply hhi
    apply Subtype.ext
    exact h

abbrev Brick (radius : ℕ → ℝ) := (j : ℕ) → Interval (radius j)

/-- The ACTUAL countable product. Finite Measure.pi is used only for its
finite marginals. No probability assumptions are hidden in this definition. -/
def brickMeasure (radius : ℕ → ℝ) : Measure (Brick radius) :=
  Measure.infinitePi (fun j => intervalProbability (radius j))

theorem brickMeasure_isProbability (radius : ℕ → ℝ)
    (positive : ∀ j, 0 < radius j) : IsProbabilityMeasure (brickMeasure radius) := by
  letI : ∀ j, IsProbabilityMeasure (intervalProbability (radius j)) :=
    fun j => intervalProbability_isProbability (radius j) (positive j)
  unfold brickMeasure
  infer_instance

/-- One general finite-basic-cylinder argument proves full product support. -/
theorem brickMeasure_isOpenPos (radius : ℕ → ℝ)
    (positive : ∀ j, 0 < radius j) :
    (brickMeasure radius).IsOpenPosMeasure := by
  letI : ∀ j, IsProbabilityMeasure (intervalProbability (radius j)) :=
    fun j => intervalProbability_isProbability (radius j) (positive j)
  letI : ∀ j, (intervalProbability (radius j)).IsOpenPosMeasure :=
    fun j => intervalProbability_isOpenPos (radius j) (positive j)
  constructor
  rintro U hU ⟨a,ha⟩
  obtain ⟨I,s,hs,hsub⟩ := isOpen_pi_iff.mp hU a ha
  have hm : ∀ j ∈ I, MeasurableSet (s j) :=
    fun j hj => (hs j hj).1.measurableSet
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
  rw [brickMeasure, Measure.infinitePi_pi _ hm]
  rw [CanonicallyOrderedAdd.prod_pos]
  intro j hj
  exact (hs j hj).1.measure_pos (intervalProbability (radius j)) ⟨a j,(hs j hj).2⟩

theorem evaluation_measurePreserving (radius : ℕ → ℝ)
    (positive : ∀ j, 0 < radius j) (j : ℕ) :
    MeasurePreserving (Function.eval j) (brickMeasure radius)
      (intervalProbability (radius j)) := by
  letI : ∀ i, IsProbabilityMeasure (intervalProbability (radius i)) :=
    fun i => intervalProbability_isProbability (radius i) (positive i)
  exact measurePreserving_eval_infinitePi (fun i => intervalProbability (radius i)) j

/-- Countability enters ONCE here, after deriving the coordinate endpoint
null law from the actual normalized factors. -/
theorem all_coordinates_strict_ae (radius : ℕ → ℝ)
    (positive : ∀ j, 0 < radius j) :
    ∀ᵐ a ∂brickMeasure radius, ∀ j, -radius j < (a j : ℝ) ∧ (a j : ℝ) < radius j := by
  apply ae_all_iff.mpr
  intro j
  exact (evaluation_measurePreserving radius positive j).quasiMeasurePreserving.ae
    (intervalProbability_strict_ae (radius j) (positive j))

def finiteMeasure (radius : ℕ → ℝ) (I : Finset ℕ) :
    Measure ((j : I) → Interval (radius j.val)) :=
  Measure.pi (fun j : I => intervalProbability (radius j.val))

/-- ONE law for every finite subset, hence every coefficientPrefix. -/
theorem finite_restriction_measurePreserving (radius : ℕ → ℝ)
    (positive : ∀ j, 0 < radius j) (I : Finset ℕ) :
    MeasurePreserving I.restrict (brickMeasure radius) (finiteMeasure radius I) := by
  letI : ∀ j, IsProbabilityMeasure (intervalProbability (radius j)) :=
    fun j => intervalProbability_isProbability (radius j) (positive j)
  exact ⟨Finset.measurable_restrict I, Measure.infinitePi_map_restrict _⟩

def rangeFinEquiv (n : ℕ) : ↥(Finset.range n) ≃ Fin n where
  toFun j := ⟨j.val, Finset.mem_range.mp j.property⟩
  invFun j := ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  left_inv j := by apply Subtype.ext; rfl
  right_inv j := by apply Fin.ext; rfl

abbrev Prefix (radius : ℕ → ℝ) (n : ℕ) := (j : Fin n) → Interval (radius j.val)

def coefficientPrefix (radius : ℕ → ℝ) (n : ℕ) (a : Brick radius) : Prefix radius n :=
  fun j => a j.val

def prefixMeasure (radius : ℕ → ℝ) (n : ℕ) : Measure (Prefix radius n) :=
  Measure.pi (fun j : Fin n => intervalProbability (radius j.val))

theorem prefixMeasure_isProbability (radius : ℕ → ℝ)
    (positive : ∀ j, 0 < radius j) (n : ℕ) :
    IsProbabilityMeasure (prefixMeasure radius n) := by
  letI : ∀ j : Fin n, IsProbabilityMeasure (intervalProbability (radius j.val)) :=
    fun j => intervalProbability_isProbability (radius j.val) (positive j.val)
  unfold prefixMeasure
  infer_instance

/-- The exact Fin n coefficient coefficientPrefix, including n=0, not just an unnamed
isomorphic finite marginal. The radius of coordinate j never changes. -/
theorem prefix_measurePreserving (radius : ℕ → ℝ)
    (positive : ∀ j, 0 < radius j) (n : ℕ) :
    MeasurePreserving (coefficientPrefix radius n) (brickMeasure radius) (prefixMeasure radius n) := by
  letI : ∀ j, IsProbabilityMeasure (intervalProbability (radius j)) :=
    fun j => intervalProbability_isProbability (radius j) (positive j)
  let e := rangeFinEquiv n
  have hp : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun j : Fin n => Interval (radius j.val)) e) ∘
        (Finset.range n).restrict)
      (brickMeasure radius) (prefixMeasure radius n) :=
    (measurePreserving_piCongrLeft
      (fun j : Fin n => intervalProbability (radius j.val)) e).comp
        (finite_restriction_measurePreserving radius positive (Finset.range n))
  have heq :
      ((MeasurableEquiv.piCongrLeft (fun j : Fin n => Interval (radius j.val)) e) ∘
        (Finset.range n).restrict) = coefficientPrefix radius n := by
    funext a j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact MeasurableEquiv.piCongrLeft_apply_apply e
      (β := fun j : Fin n => Interval (radius j.val)) ((Finset.range n).restrict a) i
  rw [heq] at hp
  exact hp

section L2
variable (𝕜 K : Type*) [NormedField 𝕜] [NormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- All native/Bochner values are retained; no scalar-only or finite-rank
replacement of K is used for this Hilbert comparison. -/
def prefixPullback (radius : ℕ → ℝ) (positive : ∀ j, 0 < radius j) (n : ℕ) :
    Lp K 2 (prefixMeasure radius n) →ₗᵢ[𝕜] Lp K 2 (brickMeasure radius) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact Lp.compMeasurePreservingₗᵢ 𝕜 (coefficientPrefix radius n)
    (prefix_measurePreserving radius positive n)

theorem prefixPullback_norm (radius : ℕ → ℝ) (positive : ∀ j, 0 < radius j)
    (n : ℕ) (v : Lp K 2 (prefixMeasure radius n)) :
    ‖prefixPullback 𝕜 K radius positive n v‖ = ‖v‖ :=
  (prefixPullback 𝕜 K radius positive n).norm_map v

theorem prefixPullback_ae (radius : ℕ → ℝ) (positive : ∀ j, 0 < radius j)
    (n : ℕ) (v : Lp K 2 (prefixMeasure radius n)) :
    prefixPullback 𝕜 K radius positive n v =ᵐ[brickMeasure radius]
      v ∘ coefficientPrefix radius n := by
  exact Lp.coeFn_compMeasurePreserving v (prefix_measurePreserving radius positive n)

end L2

section ActualEnvelope
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
variable {T0 ell : ℝ} (c : Cutoff T0 ell) (modes : ℕ → Mode) (epsilon : ℝ)

abbrev actualRadius : ℕ → ℝ := NativeCommonFourierEnvelope.delta c modes epsilon
abbrev ActualBrick := Brick (actualRadius c modes epsilon)

/-- Inherit the literal old coefficient subtype's measurable structure. -/
instance actualCoefficientsMeasurableSpace :
    MeasurableSpace (NativeCommonFourierEnvelope.Coefficients c modes epsilon) := by
  unfold NativeCommonFourierEnvelope.Coefficients
  infer_instance

/-- Inherit the literal old coefficient subtype's product topology. -/
instance actualCoefficientsTopologicalSpace :
    TopologicalSpace (NativeCommonFourierEnvelope.Coefficients c modes epsilon) := by
  unfold NativeCommonFourierEnvelope.Coefficients
  infer_instance

instance actualCoefficientsBorelSpace :
    BorelSpace (NativeCommonFourierEnvelope.Coefficients c modes epsilon) := by
  unfold NativeCommonFourierEnvelope.Coefficients
  infer_instance

theorem actualRadius_positive (hepsilon : 0 < epsilon) :
    ∀ j, 0 < actualRadius c modes epsilon j :=
  fun j => (NativeCommonFourierEnvelope.delta_pointwise c modes hepsilon j).1

def toActualCoefficients (a : ActualBrick c modes epsilon) :
    NativeCommonFourierEnvelope.Coefficients c modes epsilon :=
  ⟨fun j => (a j).val, fun j => abs_le.mpr (a j).property⟩

def fromActualCoefficients (a : NativeCommonFourierEnvelope.Coefficients c modes epsilon) :
    ActualBrick c modes epsilon :=
  fun j => ⟨a.val j,abs_le.mp (a.property j)⟩

/-- This is ONLY the product-subtype / old coefficient-subtype equivalence.
It has no smooth-series or geometric assertion. -/
def actualCoefficientsEquiv : ActualBrick c modes epsilon ≃ᵐ
    NativeCommonFourierEnvelope.Coefficients c modes epsilon where
  toFun := toActualCoefficients c modes epsilon
  invFun := fromActualCoefficients c modes epsilon
  left_inv a := by funext j; apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; rfl
  measurable_toFun := by
    apply Measurable.subtype_mk
    exact measurable_pi_lambda _ (fun j =>
      measurable_subtype_coe.comp (measurable_pi_apply j))
  measurable_invFun := by
    apply measurable_pi_lambda
    intro j
    apply Measurable.subtype_mk
    exact (measurable_pi_apply j).comp measurable_subtype_coe

theorem toActualCoefficients_continuous :
    Continuous (toActualCoefficients c modes epsilon) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact continuous_subtype_val.comp (continuous_apply j)

/-- Actual probability on the EXISTING NativeCommonFourierEnvelope.Coefficients.
No envelope is altered and no cutoff-dependent coordinate radius is chosen. -/
def actualCoefficientMeasure :
    Measure (NativeCommonFourierEnvelope.Coefficients c modes epsilon) :=
  (brickMeasure (actualRadius c modes epsilon)).map (actualCoefficientsEquiv c modes epsilon)

theorem actualCoefficientMeasure_isProbability (hepsilon : 0 < epsilon) :
    IsProbabilityMeasure (actualCoefficientMeasure c modes epsilon) := by
  letI : IsProbabilityMeasure (brickMeasure (actualRadius c modes epsilon)) :=
    brickMeasure_isProbability _ (actualRadius_positive c modes epsilon hepsilon)
  exact Measure.isProbabilityMeasure_map (actualCoefficientsEquiv c modes epsilon).measurable.aemeasurable

theorem actualCoefficientMeasure_isOpenPos (hepsilon : 0 < epsilon) :
    (actualCoefficientMeasure c modes epsilon).IsOpenPosMeasure := by
  letI : (brickMeasure (actualRadius c modes epsilon)).IsOpenPosMeasure :=
    brickMeasure_isOpenPos _ (actualRadius_positive c modes epsilon hepsilon)
  exact (toActualCoefficients_continuous c modes epsilon).isOpenPosMeasure_map
    (actualCoefficientsEquiv c modes epsilon).surjective

theorem actualCoefficients_measurePreserving :
    MeasurePreserving (actualCoefficientsEquiv c modes epsilon)
      (brickMeasure (actualRadius c modes epsilon)) (actualCoefficientMeasure c modes epsilon) :=
  (actualCoefficientsEquiv c modes epsilon).measurable.measurePreserving _

theorem actualCoefficientMeasure_strict_ae (hepsilon : 0 < epsilon) :
    ∀ᵐ a ∂actualCoefficientMeasure c modes epsilon,
      ∀ j, -actualRadius c modes epsilon j < a.val j ∧
        a.val j < actualRadius c modes epsilon j := by
  have hi := (MeasurePreserving.symm (actualCoefficientsEquiv c modes epsilon)
    (actualCoefficients_measurePreserving c modes epsilon)).quasiMeasurePreserving.ae
      (all_coordinates_strict_ae _ (actualRadius_positive c modes epsilon hepsilon))
  exact hi

def actualPrefix (n : ℕ) (a : NativeCommonFourierEnvelope.Coefficients c modes epsilon) :
    Prefix (actualRadius c modes epsilon) n :=
  coefficientPrefix (actualRadius c modes epsilon) n (fromActualCoefficients c modes epsilon a)

theorem actualPrefix_measurePreserving (hepsilon : 0 < epsilon) (n : ℕ) :
    MeasurePreserving (actualPrefix c modes epsilon n) (actualCoefficientMeasure c modes epsilon)
      (prefixMeasure (actualRadius c modes epsilon) n) :=
  (prefix_measurePreserving _ (actualRadius_positive c modes epsilon hepsilon) n).comp
    (MeasurePreserving.symm (actualCoefficientsEquiv c modes epsilon)
      (actualCoefficients_measurePreserving c modes epsilon))

/-- Literal old native K, including its completed tensors, all Aux and BOTH
source registers. Only epsilon>0 is needed for probability and L2 admission. -/
def actualNativePullback (M : ℝ) (hM : 0 < M) (hepsilon : 0 < epsilon) (n : ℕ) :
    Lp (C2D3CompletedFieldReturn.K M hM) 2
        (prefixMeasure (actualRadius c modes epsilon) n) →ₗᵢ[ℂ]
      Lp (C2D3CompletedFieldReturn.K M hM) 2 (actualCoefficientMeasure c modes epsilon) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact Lp.compMeasurePreservingₗᵢ ℂ (actualPrefix c modes epsilon n)
    (actualPrefix_measurePreserving c modes epsilon hepsilon n)

theorem actualNativePullback_norm (M : ℝ) (hM : 0 < M) (hepsilon : 0 < epsilon)
    (n : ℕ) (v : Lp (C2D3CompletedFieldReturn.K M hM) 2
      (prefixMeasure (actualRadius c modes epsilon) n)) :
    ‖actualNativePullback c modes epsilon M hM hepsilon n v‖ = ‖v‖ :=
  (actualNativePullback c modes epsilon M hM hepsilon n).norm_map v

theorem actualNativePullback_ae (M : ℝ) (hM : 0 < M) (hepsilon : 0 < epsilon)
    (n : ℕ) (v : Lp (C2D3CompletedFieldReturn.K M hM) 2
      (prefixMeasure (actualRadius c modes epsilon) n)) :
    actualNativePullback c modes epsilon M hM hepsilon n v =ᵐ[actualCoefficientMeasure c modes epsilon]
      v ∘ actualPrefix c modes epsilon n := by
  exact Lp.coeFn_compMeasurePreserving v (actualPrefix_measurePreserving c modes epsilon hepsilon n)

/-- The already-checked native displacement admission, on the SAME unchanged
coefficient subtype. Smallness is a physical coefficientPrefix condition, not needed
for probability. The full original Fin n coefficientPrefix is retained. -/
theorem actual_prefix_native_admission (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1/8)
    (a : NativeCommonFourierEnvelope.Coefficients c modes epsilon) (n : ℕ) :
    NativePerturbationRegionReturn.fourierDisplacement c (1/2)
        (NativeCommonFourierEnvelope.prefixParameter c modes hepsilon hsmall a n) =
      NativeCutoffFourierPerturbation.displacement c (fun j : Fin n => modes j.val)
        (fun j : Fin n => (actualPrefix c modes epsilon n a j).val) :=
  NativeCommonFourierEnvelope.prefixParameter_displacement c modes hepsilon hsmall a n

end ActualEnvelope
end SixBirdsQGGR.Continuum.ActualCoefficientBrick

end
