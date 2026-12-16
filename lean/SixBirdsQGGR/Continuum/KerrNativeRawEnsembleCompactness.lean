import SixBirdsQGGR.Continuum.KerrNativeFullRegionalQuantumReturn
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
P5857. ORIGINAL V2.C2.JOINT / FAMILY. SOURCE ONLY; no compiler or axiom audit.
An infinite compact QUANTUM RAW COMPONENT in the strong ensemble lp^2 norm.
The original Ensemble amplitude, every complex phase, and all native source
and fixed-word history matrices are retained. A lossless Ensemble/lp adapter
is proved. The coordinate preparation bounds below are ADDITIONAL primitive
hypotheses, not coverage of the full original arbitrary-ensemble family.
No compactness of original raw geometric packets or physical admission follows.
The existing Ensemble structure has no topology instance; this file explicitly
constructs its strong lp^2 presentation, not a topology change to an old instance.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter
open scoped Classical Topology BigOperators InnerProductSpace ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeRawEnsembleCompactness
open C2KerrCornerAttachment C2KerrNativeCellQuantum C2KerrNativeMixedContinuum
open C2KerrNativeMeasurementLimit C2KerrNativeMixedMeasurement
open C2KerrNativeFullRegionalQuantumReturn

section Raw
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The entire countable purification amplitude, with its genuine norm topology. -/
abbrev Raw (F : Type*) [NormedAddCommGroup F] := lp (fun _ : ℕ => F) 2

def evaluation (i : ℕ) : Raw F →L[ℝ] F where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp lp.uniformContinuous_coe.continuous

theorem energy_summable (x : Raw F) : Summable (energy (fun i => x i)) := by
  change Summable (fun i => ‖x i‖^2)
  simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

theorem norm_sq_mass (x : Raw F) : ‖x‖ ^ 2 = mass (fun i => x i) := by
  change ‖x‖^2 = ∑' i, ‖x i‖^2
  simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

def toRaw (e : Ensemble F) : Raw F :=
  ⟨e.amplitude, by
    apply memℓp_gen
    simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (show Summable (fun i => ‖e.amplitude i‖^2) from e.summable_energy)⟩

theorem toRaw_unit (e : Ensemble F) : ‖toRaw e‖ = 1 := by
  have h : ‖toRaw e‖ ^ 2 = 1 := (norm_sq_mass (toRaw e)).trans e.mass_one
  nlinarith [norm_nonneg (toRaw e)]

def asEnsemble (x : Raw F) (hx : ‖x‖ = 1) : Ensemble F where
  amplitude i := x i
  summable_energy := energy_summable x
  mass_one := by rw [← norm_sq_mass x, hx]; norm_num

theorem asEnsemble_toRaw (e : Ensemble F) :
    asEnsemble (toRaw e) (toRaw_unit e) = e := by cases e; rfl

theorem toRaw_asEnsemble (x : Raw F) (hx : ‖x‖ = 1) :
    toRaw (asEnsemble x hx) = x := by apply Subtype.ext; rfl

/-- Proof fields have no data; neither adapter quotients phases or ensemble labels. -/
theorem toRaw_injective : Function.Injective (toRaw (F := F)) := by
  intro e f h
  have ha : e.amplitude = f.amplitude := congrArg (fun x : Raw F => fun i => x i) h
  cases e
  cases f
  cases ha
  rfl

def ensembleEquivUnitSphere : Ensemble F ≃ {x : Raw F // ‖x‖ = 1} where
  toFun e := ⟨toRaw e, toRaw_unit e⟩
  invFun x := asEnsemble x.val x.property
  left_inv := asEnsemble_toRaw
  right_inv x := Subtype.ext (toRaw_asEnsemble x.val x.property)

abbrev Interval := Set.Icc (-1 : ℝ) 1
abbrev Cube := ℕ → Interval

/-- Independent, summable preparation budget. In particular weight 0 = 1. -/
def weight (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

theorem weight_positive (i : ℕ) : 0 < weight i := by unfold weight; positivity
theorem weight_le_one (i : ℕ) : weight i ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
theorem weights_summable : Summable weight := by
  exact summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)

variable (u : ℕ → F) (hu : ∀ i, ‖u i‖ = 1)

def term (t : Cube) (i : ℕ) : Raw F :=
  lp.single 2 i ((weight i * (t i : ℝ)) • u i)

include hu in
theorem term_bound (t : Cube) (i : ℕ) : ‖term u t i‖ ≤ weight i := by
  rw [term, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_smul, hu i,
    mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (weight_positive i)]
  exact mul_le_of_le_one_right (weight_positive i).le
    (abs_le.mpr (t i).property)

include hu in
theorem terms_summable (t : Cube) : Summable (term u t) :=
  weights_summable.of_norm_bounded (term_bound u hu t)

def prepare (t : Cube) : Raw F := ∑' i, term u t i

include hu in
theorem prepare_continuous : Continuous (prepare u) := by
  change Continuous (fun t : Cube => ∑' i, term u t i)
  apply continuous_tsum _ weights_summable (fun i t => term_bound u hu t i)
  intro i
  exact (lp.isometry_single (E := fun _ : ℕ => F) (p := 2) i).continuous.comp
    ((continuous_const.mul ((continuous_apply i).subtype_val)).smul continuous_const)

include hu in
theorem prepare_apply (t : Cube) (i : ℕ) :
    prepare u t i = (weight i * (t i : ℝ)) • u i := by
  change evaluation i (∑' j, term u t j) = _
  rw [(evaluation i).map_tsum (terms_summable u hu t)]
  rw [tsum_eq_single i (fun j hj => by
    change (lp.single 2 j ((weight j * (t j : ℝ)) • u j) : Raw F) i = 0
    exact lp.single_apply_ne _ _ _ hj.symm)]
  change (lp.single 2 i ((weight i * (t i : ℝ)) • u i) : Raw F) i = _
  exact lp.single_apply_self _ _ _

/-- Primitive coordinate admission: a prescribed completed direction at each
ensemble slot, bounded real amplitude, with NO endpoint/limit in its definition.
Directions themselves are arbitrary COMPLEX vectors, including entangled tensors. -/
def preparationBox : Set (Raw F) :=
  {x | ∀ i, ∃ t : Interval, x i = (weight i * (t : ℝ)) • u i}

include hu in
theorem preparationBox_eq_range : preparationBox u = Set.range (prepare u) := by
  ext x
  constructor
  · intro hx
    choose t ht using hx
    refine ⟨t, ?_⟩
    apply Subtype.ext
    funext i
    exact (prepare_apply u hu t i).trans (ht i).symm
  · rintro ⟨t, rfl⟩ i
    exact ⟨t i, prepare_apply u hu t i⟩

include hu in
/-- Genuine compactness of the FULL raw lp^2 vectors, not density/readout compactness. -/
theorem preparationBox_compact : IsCompact (preparationBox u) := by
  letI : CompactSpace Interval := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [preparationBox_eq_range u hu]
  exact isCompact_range (prepare_continuous u hu)

def admitted : Set (Raw F) := {x | x ∈ preparationBox u ∧ ‖x‖ = 1}

include hu in
theorem admitted_closed : IsClosed (admitted u) :=
  (preparationBox_compact u hu).isClosed.inter
    (isClosed_eq continuous_norm continuous_const)

include hu in
theorem admitted_compact : IsCompact (admitted u) :=
  (preparationBox_compact u hu).of_isClosed_subset (admitted_closed u hu)
    (fun _ hx => hx.1)

include hu in
theorem primitive_coordinate_bound (x : Raw F) (hx : x ∈ preparationBox u) (i : ℕ) :
    ‖x i‖ ≤ weight i := by
  obtain ⟨t, ht⟩ := hx i
  rw [ht, norm_smul, hu i, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (weight_positive i)]
  exact mul_le_of_le_one_right (weight_positive i).le (abs_le.mpr t.property)

include hu in
/-- Uniform preparation tail, specified independently of every target/native limit.
The lp norm of the unretained purification amplitudes tends uniformly to zero. -/
theorem primitive_tail_bound (x : Raw F) (hx : x ∈ preparationBox u) (N : ℕ) :
    ‖x - ∑ i ∈ Finset.range N, lp.single 2 i (x i)‖ ≤
      ∑' i, weight (i + N) := by
  rw [preparationBox_eq_range u hu] at hx
  obtain ⟨t, rfl⟩ := hx
  have hs := terms_summable u hu t
  have hpartial : (∑ i ∈ Finset.range N, lp.single 2 i (prepare u t i)) =
      ∑ i ∈ Finset.range N, term u t i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [prepare_apply u hu]
    rfl
  have he : prepare u t - ∑ i ∈ Finset.range N, lp.single 2 i (prepare u t i) =
      ∑' i, term u t (i + N) := by
    rw [hpartial]
    change (∑' i, term u t i) - ∑ i ∈ Finset.range N, term u t i = _
    rw [← hs.sum_add_tsum_nat_add N]
    abel
  rw [he]
  exact tsum_of_norm_bounded (weights_summable.comp_injective (fun i j h => by omega)).hasSum
    (fun i => term_bound u hu t (i + N))

theorem primitive_tail_vanishes : Tendsto (fun N => ∑' i, weight (i + N)) atTop (𝓝 0) :=
  tendsto_sum_nat_add weight

/-- Explicit infinitely many norm-one inhabitants, not merely a compact empty set. -/
def pairPreparation (i : ℕ) : Raw F :=
  lp.single 2 0 ((Real.sqrt (1 - weight (i + 1)^2)) • u 0) +
    lp.single 2 (i + 1) ((weight (i + 1)) • u (i + 1))

include hu in
theorem pairPreparation_unit (i : ℕ) : ‖pairPreparation u i‖ = 1 := by
  let c : ℕ → F := fun j => if j = 0 then
    (Real.sqrt (1 - weight (i + 1)^2)) • u 0 else weight (i + 1) • u (i + 1)
  have he : pairPreparation u i = ∑ j ∈ ({0, i + 1} : Finset ℕ), lp.single 2 j (c j) := by
    simp (config := {congrConsts := false}) [pairPreparation, c, Finset.sum_pair (show 0 ≠ i + 1 by omega)]
  have hw := weight_le_one (i + 1)
  have hp := weight_positive (i + 1)
  have hnon : 0 ≤ 1 - weight (i + 1)^2 := by nlinarith
  have hn := lp.norm_sum_single (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    c ({0, i + 1} : Finset ℕ)
  rw [← he] at hn
  simp (config := {congrConsts := false}) only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  have hsq : ‖pairPreparation u i‖ ^ 2 = 1 := by
    rw [hn]
    simp (config := {congrConsts := false}) [c, Finset.sum_pair (show 0 ≠ i + 1 by omega), norm_smul, hu,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hp,
      Real.sq_sqrt hnon]
  nlinarith [norm_nonneg (pairPreparation u i)]

include hu in
theorem pairPreparation_admitted (i : ℕ) : pairPreparation u i ∈ admitted u := by
  refine ⟨?_, pairPreparation_unit u hu i⟩
  intro j
  by_cases hj : j = 0
  · subst j
    refine ⟨⟨Real.sqrt (1 - weight (i + 1)^2), ?_, ?_⟩, ?_⟩
    · linarith [Real.sqrt_nonneg (1 - weight (i + 1)^2)]
    · exact (Real.sqrt_le_one).mpr (by nlinarith [sq_nonneg (weight (i + 1))])
    · simp (config := {congrConsts := false}) [pairPreparation, lp.single_apply, weight]
  · by_cases hi : j = i + 1
    · subst j
      exact ⟨⟨1, by norm_num, le_rfl⟩, by simp (config := {congrConsts := false}) [pairPreparation, lp.single_apply]⟩
    · exact ⟨⟨0, by norm_num, by norm_num⟩, by simp (config := {congrConsts := false}) [pairPreparation, lp.single_apply, hj, hi]⟩

include hu in
theorem pairPreparation_injective : Function.Injective (pairPreparation u) := by
  intro i j hij
  by_contra hne
  have he := congrArg (fun x : Raw F => x (i + 1)) hij
  have hneq : i + 1 ≠ j + 1 := by omega
  simp (config := {congrConsts := false}) only [pairPreparation, lp.coeFn_add,
    Pi.add_apply, lp.single_apply, Pi.single_apply,
    show i + 1 ≠ 0 by omega, show 0 ≠ i + 1 by omega,
    hneq, hneq.symm, if_false, if_true, zero_add, add_zero] at he
  have hh := congrArg norm he
  rw [norm_smul, hu (i + 1), mul_one, Real.norm_eq_abs,
    abs_of_pos (weight_positive (i + 1)), norm_zero] at hh
  exact (weight_positive (i + 1)).ne' hh

/-- ORIGINAL-domain control: translating a normalized purification amplitude
to a fresh ensemble slot costs sqrt(2) in the declared RAW lp^2 norm. All are
valid original ensembles. A uniform preparation tail is additional content. -/
theorem original_slot_spikes_separated (v : F) (hv : ‖v‖ = 1)
    (i j : ℕ) (hij : i ≠ j) :
    ‖(lp.single 2 i v : Raw F) - lp.single 2 j v‖ ^ 2 = 2 := by
  let c : ℕ → F := fun k => if k = i then v else -v
  have he : (lp.single 2 i v : Raw F) - lp.single 2 j v =
      ∑ k ∈ ({i, j} : Finset ℕ), lp.single 2 k (c k) := by
    simp (config := {congrConsts := false}) [c, Finset.sum_pair hij, hij, hij.symm, lp.single_neg, sub_eq_add_neg]
  have hn := lp.norm_sum_single (p := 2)
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c ({i, j} : Finset ℕ)
  rw [← he] at hn
  norm_num [c, Finset.sum_pair hij, hij, hij.symm, hv,
    ENNReal.toReal_ofNat, Real.rpow_two] at hn
  exact hn

end Raw

section Native
variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]

abbrev NativeRaw := Raw (BulkField P Mat)

def nativeAmplitude (x : NativeRaw P Mat) (i : ℕ) : K P Mat :=
  bulkFieldEmbedding P Mat (x i)

theorem nativeAmplitude_supported (x : NativeRaw P Mat) (i : ℕ) :
    fieldBulk P Mat (nativeAmplitude P Mat x i) = nativeAmplitude P Mat x i :=
  fieldBulk_bulkFieldEmbedding P Mat (x i)

theorem native_source_coordinate_continuous (n i : ℕ) :
    Continuous (fun x : NativeRaw P Mat => sourceAmplitude P Mat (nativeAmplitude P Mat x) n i) :=
  (fieldIsometry P Mat n).toContinuousLinearMap.adjoint.continuous.comp
    ((bulkFieldEmbedding P Mat).continuous.comp (evaluation i).continuous)

theorem native_sourceMatrix_continuous (n N : ℕ) :
    Continuous (fun x : NativeRaw P Mat => sourceMatrix P Mat (nativeAmplitude P Mat x) n N) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro s
  have hformula (x : NativeRaw P Mat) :
      sourceMatrix P Mat (nativeAmplitude P Mat x) n N r s =
        ∑ i ∈ Finset.range N, sourceAmplitude P Mat (nativeAmplitude P Mat x) n i r *
          star (sourceAmplitude P Mat (nativeAmplitude P Mat x) n i s) := by
    simp (config := {congrConsts := false}) only [sourceMatrix, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply]
  have hr (i : ℕ) : Continuous (fun x : NativeRaw P Mat =>
      sourceAmplitude P Mat (nativeAmplitude P Mat x) n i r) :=
    (PiLp.continuous_apply 2 (fun _ : Source P Mat n => ℂ) r).comp (native_source_coordinate_continuous P Mat n i)
  have hs (i : ℕ) : Continuous (fun x : NativeRaw P Mat =>
      sourceAmplitude P Mat (nativeAmplitude P Mat x) n i s) :=
    (PiLp.continuous_apply 2 (fun _ : Source P Mat n => ℂ) s).comp (native_source_coordinate_continuous P Mat n i)
  have hc : Continuous (fun x : NativeRaw P Mat =>
      ∑ i ∈ Finset.range N, sourceAmplitude P Mat (nativeAmplitude P Mat x) n i r *
        star (sourceAmplitude P Mat (nativeAmplitude P Mat x) n i s)) :=
    continuous_finset_sum _ (fun i _ => (hr i).mul ((hs i).star))
  exact hc.congr (fun x => (hformula x).symm)

/-- ALL original select/reject words, with every original/null label retained.
Only UNNORMALIZED histories are asserted continuous across zero-probability strata. -/
theorem native_postMatrix_continuous (n N : ℕ) (w : List (Letter P)) :
    Continuous (fun x : NativeRaw P Mat => postMatrix P Mat (nativeAmplitude P Mat x) w n N) := by
  simp_rw (config := {congrConsts := false}) [postMatrix_actual_update]
  exact (continuous_const.mul (native_sourceMatrix_continuous P Mat n N)).mul continuous_const

abbrev HistoryData := (n : ℕ) → ℕ → List (Letter P) →
  CMatrix (Source P Mat n) (Source P Mat n)

abbrev SourceData := (n : ℕ) → ℕ → CMatrix (Source P Mat n) (Source P Mat n)

def sources (x : NativeRaw P Mat) : SourceData P Mat :=
  fun n N => sourceMatrix P Mat (nativeAmplitude P Mat x) n N

theorem sources_continuous : Continuous (sources P Mat) :=
  continuous_pi (fun n => continuous_pi (fun N => native_sourceMatrix_continuous P Mat n N))

def histories (x : NativeRaw P Mat) : HistoryData P Mat :=
  fun n N w => postMatrix P Mat (nativeAmplitude P Mat x) w n N

theorem histories_continuous : Continuous (histories P Mat) :=
  continuous_pi (fun n => continuous_pi (fun N =>
    continuous_pi (fun w => native_postMatrix_continuous P Mat n N w)))

/-- The RAW purification x is the FIRST retained coordinate. Hence histories
do not replace their witness or identify equal-density ensembles. -/
theorem retained_raw_history_compact (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsCompact ((fun x : NativeRaw P Mat =>
      (x, (sources P Mat x, histories P Mat x))) '' admitted u) :=
  (admitted_compact u hu).image
    (continuous_id.prodMk ((sources_continuous P Mat).prodMk (histories_continuous P Mat)))

theorem raw_history_validity_closed (u : ℕ → BulkField P Mat) (hu : ∀ i, ‖u i‖ = 1) :
    IsClosed {p : NativeRaw P Mat × (SourceData P Mat × HistoryData P Mat) |
      p.1 ∈ admitted u ∧ p.2.1 = sources P Mat p.1 ∧ p.2.2 = histories P Mat p.1} :=
  ((admitted_closed u hu).preimage continuous_fst).inter
    ((isClosed_eq continuous_snd.fst ((sources_continuous P Mat).comp continuous_fst)).inter
      (isClosed_eq continuous_snd.snd ((histories_continuous P Mat).comp continuous_fst)))

/-- Actual support applicability of the accepted full-regional prerequisite:
zero-weight auxiliary coordinates vanish after EVERY fixed original word,
without deleting ANY source row, column, label or protocol. -/
theorem original_zero_label_support (x : NativeRaw P Mat) (n N : ℕ)
    (w : List (Letter P)) (r s : Source P Mat n) (hr : zeroPosition P Mat n r) :
    postMatrix P Mat (nativeAmplitude P Mat x) w n N r s = 0 ∧
      postMatrix P Mat (nativeAmplitude P Mat x) w n N s r = 0 :=
  postMatrix_zero_label P Mat (nativeAmplitude P Mat x)
    (nativeAmplitude_supported P Mat x) w n N r s hr

/-- Same literal native matrices as the original Ensemble encoding, not a
surrogate state family. The entire original finite-word update is retained. -/
theorem original_matrix_protocol_identity (x : NativeRaw P Mat) (hx : ‖x‖ = 1)
    (n N : ℕ) (w : List (Letter P)) :
    let e := bulkFieldEnsemble P Mat (asEnsemble x hx)
    e.amplitude = nativeAmplitude P Mat x ∧
    outcomeMatrix P Mat e.amplitude w n N = sourceWordMatrix P Mat n w *
      normalizedSourceMatrix P Mat e.amplitude n N *
        (sourceWordMatrix P Mat n w).conjTranspose := by
  exact ⟨rfl, outcomeMatrix_actual_update P Mat _ w n N⟩

/-- Needed positive-input admission is EARNED on each actual original tail.
This does not claim a common threshold over every original Ensemble. -/
theorem actual_native_positive_tail (x : NativeRaw P Mat) (hx : ‖x‖ = 1)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    ∀ᶠ n in atTop, 0 < sourceMass P Mat (nativeAmplitude P Mat x) n (N n) :=
  sourceMass_eventually_positive P Mat (bulkFieldEnsemble P Mat (asEnsemble x hx))
    (bulkFieldEnsemble_supported P Mat (asEnsemble x hx)) N hN

end Native
end SixBirdsQGGR.Continuum.C2KerrNativeRawEnsembleCompactness
