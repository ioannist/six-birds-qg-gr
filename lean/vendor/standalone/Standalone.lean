import Lean.Util.CollectAxioms
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
SOURCE candidate for T9.NOISE; not a checked result until compiled and audited.

The final theorem uses a separate probability measure `μx x` for each target
`x : Bool`, and the same finite binary readout protocol under both measures.
No concentration estimate or decoder success is a hypothesis.  Independence,
measurability and each target's per-trial expectation bound are hypotheses.

`majorityFalse` returns true exactly for a strict majority of true votes.  Its
tie rule is false.  The real-valued scores below are exact binary indicators;
they are not rational approximations to an analytic probability statement.

The range theorem is also instantiated explicitly for the source-requested
`ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun`.
The final finite protocol uses the same source's finite-sum theorem, so it does
not require an independent infinite extension of the M actual trials.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

namespace SixBirdsQGGR.P644Noise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independence survives the *derived* centering by the individual means. -/
theorem centered_independent {ι : Type*} {μ : Measure Ω}
    {E : ι → Ω → ℝ} (hindep : iIndepFun E μ) :
    iIndepFun (fun i ω => E i ω - ∫ z, E i z ∂μ) μ := by
  simpa only [Function.comp_def] using
    (hindep.comp (fun i y => y - ∫ z, E i z ∂μ)
      (fun _ => measurable_id.sub_const _))

/-- Hoeffding's bounded-variable lemma gives c=1/4, rather than assuming it. -/
theorem bounded_centered_subgaussian {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Ω → ℝ} (hmeas : AEMeasurable E μ)
    (hbounded : ∀ᵐ ω ∂μ, E ω ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun ω => E ω - ∫ z, E z ∂μ) (1 / 4 : ℝ≥0) μ := by
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (a := (0 : ℝ)) (b := 1) hmeas hbounded
  norm_num at h
  exact h

/-- The exponent normalization uses M>0; the zero-trial denominator is avoided. -/
theorem hoeffding_exponent {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    -((M : ℝ) * (1 / 2 - δ)) ^ 2 /
        (2 * (M : ℝ) * ((1 / 4 : ℝ≥0) : ℝ)) =
      -2 * (M : ℝ) * (1 / 2 - δ) ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  change -((M : ℝ) * (1 / 2 - δ)) ^ 2 /
      (2 * (M : ℝ) * (1 / 4 : ℝ)) = _
  field_simp [hMne]
  <;> ring

/-- Explicit instantiation of the pinned range concentration theorem.

This auxiliary version has an independent N-indexed experiment and consumes
its first M trials.  The finite theorem below avoids that stronger premise.
-/
theorem boundedErrors_hoeffding_range {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ < 1 / 2)
    (E : ℕ → Ω → ℝ) (hindep : iIndepFun E μ)
    (hmeas : ∀ i < M, AEMeasurable (E i) μ)
    (hbounded : ∀ i < M, ∀ᵐ ω ∂μ, E i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i < M, (∫ ω, E i ω ∂μ) ≤ δ) :
    μ.real {ω | (M : ℝ) / 2 ≤ ∑ i ∈ Finset.range M, E i ω} ≤
      Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  have hsg : ∀ i < M,
      HasSubgaussianMGF (fun ω => E i ω - ∫ z, E i z ∂μ)
        (1 / 4 : ℝ≥0) μ :=
    fun i hi => bounded_centered_subgaussian (hmeas i hi) (hbounded i hi)
  have hε : 0 ≤ (M : ℝ) * (1 / 2 - δ) :=
    mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr (le_of_lt hδ))
  have htail :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (centered_independent hindep) (n := M) (c := (1 / 4 : ℝ≥0)) hsg hε
  rw [hoeffding_exponent hM δ] at htail
  have hmeans : (∑ i ∈ Finset.range M, ∫ z, E i z ∂μ) ≤ (M : ℝ) * δ := by
    calc
      (∑ i ∈ Finset.range M, ∫ z, E i z ∂μ) ≤ ∑ _i ∈ Finset.range M, δ :=
        Finset.sum_le_sum (fun i hi => hmean i (Finset.mem_range.mp hi))
      _ = (M : ℝ) * δ := by simp
  apply (measureReal_mono (μ := μ) ?_).trans htail
  intro ω hω
  change (M : ℝ) / 2 ≤ ∑ i ∈ Finset.range M, E i ω at hω
  change (M : ℝ) * (1 / 2 - δ) ≤
    ∑ i ∈ Finset.range M, (E i ω - ∫ z, E i z ∂μ)
  rw [Finset.sum_sub_distrib]
  nlinarith only [hω, hmeans]

/-- A finite M-trial Hoeffding bound under only finite-family independence.

The variables may be nonidentically distributed.  Their [0,1] bounds are a.e.;
their individual real expectations, rather than an equal-prior average, are
bounded above by δ.
-/
theorem boundedErrors_hoeffding_finite {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ < 1 / 2)
    (E : Fin M → Ω → ℝ) (hindep : iIndepFun E μ)
    (hmeas : ∀ i, AEMeasurable (E i) μ)
    (hbounded : ∀ i, ∀ᵐ ω ∂μ, E i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, (∫ ω, E i ω ∂μ) ≤ δ) :
    μ.real {ω | (M : ℝ) / 2 ≤ ∑ i, E i ω} ≤
      Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  have hsg : ∀ i : Fin M,
      HasSubgaussianMGF (fun ω => E i ω - ∫ z, E i z ∂μ)
        (1 / 4 : ℝ≥0) μ :=
    fun i => bounded_centered_subgaussian (hmeas i) (hbounded i)
  have hε : 0 ≤ (M : ℝ) * (1 / 2 - δ) :=
    mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr (le_of_lt hδ))
  have htail :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (centered_independent hindep) (s := Finset.univ)
      (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hsg i) hε
  -- This is the same finite-constant normalization used by the range source.
  have htail' :
      μ.real {ω | (M : ℝ) * (1 / 2 - δ) ≤
          ∑ i, (E i ω - ∫ z, E i z ∂μ)} ≤
        Real.exp (-((M : ℝ) * (1 / 2 - δ)) ^ 2 /
          (2 * (M : ℝ) * ((1 / 4 : ℝ≥0) : ℝ))) := by
    simpa [← mul_assoc] using htail
  rw [hoeffding_exponent hM δ] at htail'
  have hmeans : (∑ i : Fin M, ∫ z, E i z ∂μ) ≤ (M : ℝ) * δ := by
    calc
      (∑ i : Fin M, ∫ z, E i z ∂μ) ≤ ∑ _i : Fin M, δ :=
        Finset.sum_le_sum (fun i _ => hmean i)
      _ = (M : ℝ) * δ := by simp
  apply (measureReal_mono (μ := μ) ?_).trans htail'
  intro ω hω
  change (M : ℝ) / 2 ≤ ∑ i, E i ω at hω
  change (M : ℝ) * (1 / 2 - δ) ≤ ∑ i, (E i ω - ∫ z, E i z ∂μ)
  rw [Finset.sum_sub_distrib]
  nlinarith only [hω, hmeans]

/-- Exact true-vote indicator for the binary protocol alphabet. -/
def voteScore (b : Bool) : ℝ := if b then 1 else 0

/-- Actual trial error against target x, not a postulated error random variable. -/
def errorScore (x b : Bool) : ℝ := if b = x then 0 else 1

theorem errorScore_mem_Icc (x b : Bool) :
    errorScore x b ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : b = x <;> simp [errorScore, h]

theorem errorScore_false (b : Bool) : errorScore false b = voteScore b := by
  cases b <;> rfl

theorem errorScore_true (b : Bool) : errorScore true b = 1 - voteScore b := by
  cases b <;> norm_num [errorScore, voteScore]

def trueTotal {M : ℕ} (v : Fin M → Bool) : ℝ := ∑ i, voteScore (v i)
def errorTotal {M : ℕ} (x : Bool) (v : Fin M → Bool) : ℝ := ∑ i, errorScore x (v i)

/-- Specified majority decoder: true iff strictly more than M/2 votes are true. -/
def majorityFalse {M : ℕ} (v : Fin M → Bool) : Bool := by
  classical
  exact decide ((M : ℝ) / 2 < trueTotal v)

theorem majorityFalse_tie {M : ℕ} (v : Fin M → Bool)
    (htie : trueTotal v = (M : ℝ) / 2) : majorityFalse v = false := by
  simp [majorityFalse, htie]

theorem errorTotal_false {M : ℕ} (v : Fin M → Bool) :
    errorTotal false v = trueTotal v := by
  simp only [errorTotal, trueTotal, errorScore_false]

theorem errorTotal_true {M : ℕ} (v : Fin M → Bool) :
    errorTotal true v = (M : ℝ) - trueTotal v := by
  simp only [errorTotal, errorScore_true, Finset.sum_sub_distrib]
  simp [trueTotal, nsmul_eq_mul]

/-- At target false, ties are correct, so error requires strictly over M/2 errors. -/
theorem majorityFalse_error_false_iff {M : ℕ} (v : Fin M → Bool) :
    majorityFalse v ≠ false ↔ (M : ℝ) / 2 < errorTotal false v := by
  simp [majorityFalse, errorTotal_false]

/-- At target true, ties are errors, so the error threshold is at least M/2. -/
theorem majorityFalse_error_true_iff {M : ℕ} (v : Fin M → Bool) :
    majorityFalse v ≠ true ↔ (M : ℝ) / 2 ≤ errorTotal true v := by
  have hdec : majorityFalse v ≠ true ↔ ¬((M : ℝ) / 2 < trueTotal v) := by
    simp [majorityFalse]
  rw [hdec, errorTotal_true]
  constructor <;> intro h <;> linarith

/-- Actual decoder error is included in the uncentered indicator upper tail. -/
theorem majorityFalse_error_event_subset {M : ℕ} (x : Bool)
    (V : Fin M → Ω → Bool) :
    {ω | majorityFalse (fun i => V i ω) ≠ x} ⊆
      {ω | (M : ℝ) / 2 ≤ ∑ i, errorScore x (V i ω)} := by
  intro ω hω
  change (M : ℝ) / 2 ≤ errorTotal x (fun i => V i ω)
  cases x with
  | false => exact le_of_lt ((majorityFalse_error_false_iff _).mp hω)
  | true => exact (majorityFalse_error_true_iff _).mp hω

/-- Single conditioned experiment: concentration is derived for this decoder. -/
theorem majorityFalse_error_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (x : Bool) (V : Fin M → Ω → Bool)
    (hindep : iIndepFun V μ) (hmeas : ∀ i, AEMeasurable (V i) μ)
    (hmean : ∀ i, (∫ ω, errorScore x (V i ω) ∂μ) ≤ δ) :
    μ.real {ω | majorityFalse (fun i => V i ω) ≠ x} ≤
      Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  have hEindep : iIndepFun (fun i ω => errorScore x (V i ω)) μ := by
    simpa only [Function.comp_def] using
      (hindep.comp (fun _ => errorScore x) (fun _ => measurable_of_finite _))
  have hEmeas (i : Fin M) : AEMeasurable (fun ω => errorScore x (V i ω)) μ :=
    (measurable_of_finite (errorScore x)).comp_aemeasurable (hmeas i)
  have hbounded (i : Fin M) :
      ∀ᵐ ω ∂μ, errorScore x (V i ω) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ (fun ω => errorScore_mem_Icc x (V i ω))
  exact (measureReal_mono (μ := μ) (majorityFalse_error_event_subset x V)).trans
    (boundedErrors_hoeffding_finite hM hδ _ hEindep hEmeas hbounded hmean)

/-- Per-target conditional return, with a separate supplied probability measure
for each target.  V is one common finite binary readout protocol, not a choice
of measurement made after learning x.  No relation to an unconditioned prior,
Helstrom optimum, fragment grouping, or deterministic XIV is assumed/proved.
-/
theorem perTarget_majorityFalse_error_le {M : ℕ} (hM : 0 < M)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool)
    (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ x i, AEMeasurable (V i) (μx x))
    (hmean : ∀ x i, (∫ ω, errorScore x (V i ω) ∂μx x) ≤ δ) :
    ∀ x, (μx x).real {ω | majorityFalse (fun i => V i ω) ≠ x} ≤
      Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact majorityFalse_error_le hM hδ0 hδ x V (hindep x) (hmeas x) (hmean x)

end SixBirdsQGGR.P644Noise

#print axioms SixBirdsQGGR.P644Noise.boundedErrors_hoeffding_range
#print axioms SixBirdsQGGR.P644Noise.boundedErrors_hoeffding_finite
#print axioms SixBirdsQGGR.P644Noise.majorityFalse_error_event_subset
#print axioms SixBirdsQGGR.P644Noise.perTarget_majorityFalse_error_le

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let inventory : Array (Name × String) := #[(`SixBirdsQGGR.P644Noise.centered_independent, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.bounded_centered_subgaussian, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.hoeffding_exponent, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.boundedErrors_hoeffding_range, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.boundedErrors_hoeffding_finite, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.voteScore, "DEFINITION"),
    (`SixBirdsQGGR.P644Noise.errorScore, "DEFINITION"),
    (`SixBirdsQGGR.P644Noise.errorScore_mem_Icc, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.errorScore_false, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.errorScore_true, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.trueTotal, "DEFINITION"),
    (`SixBirdsQGGR.P644Noise.errorTotal, "DEFINITION"),
    (`SixBirdsQGGR.P644Noise.majorityFalse, "DEFINITION"),
    (`SixBirdsQGGR.P644Noise.majorityFalse_tie, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.errorTotal_false, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.errorTotal_true, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.majorityFalse_error_false_iff, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.majorityFalse_error_true_iff, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.majorityFalse_error_event_subset, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.majorityFalse_error_le, "THEOREM"),
    (`SixBirdsQGGR.P644Noise.perTarget_majorityFalse_error_le, "THEOREM")]
  let env ← getEnv
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P646 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | _ => "OTHER"
    unless actual == wanted do throwError "P646 wrong kind {n}"
    if info.isUnsafe || info.isPartial then throwError "P646 unsafe/partial {n}"
    logInfo m!"P646_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P646 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P646 unexpected axiom {n}"
  logInfo m!"P646_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P646_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
