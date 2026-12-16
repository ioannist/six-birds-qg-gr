import Lean.Util.CollectAxioms
import Standalone
import BinomialCount
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
SOURCE ONLY: compose the actual P644 real-majority and P650 Nat-majority
interfaces. Standalone is the accepted P644 producer. BinomialCount must be
the genuinely accepted P650 producer before any compilation of this consumer.

The common event below uses the computable Nat decoder. Its equality with the
real decoder is proved. A Bernoulli marginal law pays the actual mean-error
premise through the measurable error event, not through an assumed decoder
success or concentration field. The exact tail remains at the actual p_x;
only the Hoeffding bound uses a supplied upper bound delta.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace SixBirdsQGGR.P661NoiseComposition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two actual decoder constants agree on every finite transcript,
including the zero-length transcript. Both tie rules are false. -/
theorem decoder_eq {M : ℕ} (v : Fin M → Bool) :
    P650Binomial.majorityFalse v = P644Noise.majorityFalse v := by
  have hiff : P650Binomial.majorityFalse v = true ↔
      P644Noise.majorityFalse v = true := by
    simpa [P644Noise.majorityFalse, P644Noise.trueTotal, P644Noise.voteScore] using
      P650Binomial.majorityFalse_true_iff_real v
  cases hb : P650Binomial.majorityFalse v <;>
    cases hh : P644Noise.majorityFalse v <;> simp_all

/-- One actual error event, used by both the exact law and concentration. -/
def majorityError {M : ℕ} (x : Bool) (V : Fin M → Ω → Bool) : Set Ω :=
  {ω | P650Binomial.majorityFalse (fun i => V i ω) ≠ x}

theorem majorityError_eq_real_decoder {M : ℕ} (x : Bool)
    (V : Fin M → Ω → Bool) :
    majorityError x V = {ω | P644Noise.majorityFalse (fun i => V i ω) ≠ x} := by
  ext ω
  simp only [majorityError, Set.mem_setOf_eq, decoder_eq]

/-- The explicit finite error-count tail at the actual iid parameter p. -/
def binomialTail (M : ℕ) (x : Bool) (p : ℝ≥0) : ℝ≥0∞ :=
  ∑ k ∈ P650Binomial.tailIndices M x,
    ((p : ℝ≥0∞) ^ (k : ℕ) * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - (k : ℕ)) *
      (M.choose (k : ℕ) : ℝ≥0∞))

theorem errorScore_eq_errorBit (x b : Bool) :
    P644Noise.errorScore x b = if P650Binomial.errorBit x b then (1 : ℝ) else 0 := by
  cases x <;> cases b <;> norm_num [P644Noise.errorScore, P650Binomial.errorBit]

theorem errorScore_eq_indicator (x : Bool) (W : Ω → Bool) :
    (fun ω => P644Noise.errorScore x (W ω)) =
      {ω | P650Binomial.errorBit x (W ω) = true}.indicator (fun _ => (1 : ℝ)) := by
  funext ω
  rw [errorScore_eq_errorBit]
  cases h : P650Binomial.errorBit x (W ω) <;> simp [Set.indicator, h]

/-- Evaluate the actual measurable error event using only the supplied
one-coordinate Bernoulli pushforward law. No mean bound is assumed. -/
theorem errorBit_true_mass_of_law {μ : Measure Ω} (x : Bool)
    (p : ℝ≥0) (hp : p ≤ 1) (W : Ω → Bool) (hmeas : Measurable W)
    (hlaw : μ.map (fun ω => P650Binomial.errorBit x (W ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    μ {ω | P650Binomial.errorBit x (W ω) = true} = (p : ℝ≥0∞) := by
  have hE : Measurable (fun ω => P650Binomial.errorBit x (W ω)) :=
    (measurable_of_finite (P650Binomial.errorBit x)).comp hmeas
  calc
    μ {ω | P650Binomial.errorBit x (W ω) = true} =
        (μ.map (fun ω => P650Binomial.errorBit x (W ω))) {true} := by
      rw [Measure.map_apply hE (measurableSet_singleton true)]
      rfl
    _ = (PMF.bernoulli p hp).toMeasure {true} := by rw [hlaw]
    _ = (p : ℝ≥0∞) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
      simp [PMF.bernoulli_apply]

/-- The missing expectation bridge: the actual real 0/1 error integral is p,
derived from its Bernoulli marginal and the measurable indicator integral. -/
theorem expected_error_of_bernoulli {μ : Measure Ω} (x : Bool)
    (p : ℝ≥0) (hp : p ≤ 1) (W : Ω → Bool) (hmeas : Measurable W)
    (hlaw : μ.map (fun ω => P650Binomial.errorBit x (W ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    (∫ ω, P644Noise.errorScore x (W ω) ∂μ) = (p : ℝ) := by
  have hE : Measurable (fun ω => P650Binomial.errorBit x (W ω)) :=
    (measurable_of_finite (P650Binomial.errorBit x)).comp hmeas
  have hs : MeasurableSet {ω | P650Binomial.errorBit x (W ω) = true} :=
    (measurableSet_singleton true).preimage hE
  calc
    (∫ ω, P644Noise.errorScore x (W ω) ∂μ) =
        μ.real {ω | P650Binomial.errorBit x (W ω) = true} := by
      rw [errorScore_eq_indicator x W]
      exact integral_indicator_one hs
    _ = (p : ℝ) := by
      rw [measureReal_def, errorBit_true_mass_of_law x p hp W hmeas hlaw]
      exact ENNReal.coe_toReal p

/-- Exact count-law return on the very event used by the Nat decoder. -/
theorem majorityError_exact_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (x : Bool) (p : ℝ≥0) (hp : p ≤ 1)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    μ (majorityError x V) = binomialTail M x p := by
  exact P650Binomial.majorityFalse_exact_tail hM x p hp V hindep hmeas herrorlaw

/-- The probability-tail readout is finite, including p=0 and p=1. -/
theorem binomialTail_ne_top_of_experiment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (x : Bool) (p : ℝ≥0) (hp : p ≤ 1)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    binomialTail M x p ≠ ∞ := by
  rw [← majorityError_exact_tail hM x p hp V hindep hmeas herrorlaw]
  exact measure_ne_top μ _

/-- Explicit ENNReal-to-real return; this is the same probability event. -/
theorem majorityError_real_eq_tail_toReal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (x : Bool) (p : ℝ≥0) (hp : p ≤ 1)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    μ.real (majorityError x V) = (binomialTail M x p).toReal := by
  rw [measureReal_def, majorityError_exact_tail hM x p hp V hindep hmeas herrorlaw]

/-- The non-iid concentration adapter remains separate: it needs actual
individual mean bounds, but no common Bernoulli marginal law. -/
theorem majorityError_hoeffding_of_means {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (x : Bool) (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, AEMeasurable (V i) μ)
    (hmean : ∀ i, (∫ ω, P644Noise.errorScore x (V i ω) ∂μ) ≤ δ) :
    μ.real (majorityError x V) ≤ Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  rw [majorityError_eq_real_decoder x V]
  exact P644Noise.majorityFalse_error_le hM hδ0 hδ x V hindep hmeas hmean

/-- Exact finite tail and real concentration for ONE decoder error event.
The needed mean bound is derived from the actual Bernoulli error law and p≤δ;
it is not an extra assumption or a field containing the desired result. -/
theorem exact_tail_and_hoeffding {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (x : Bool) (p : ℝ≥0) (hp : p ≤ 1) (hpδ : (p : ℝ) ≤ δ)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    μ (majorityError x V) = binomialTail M x p ∧
      μ.real (majorityError x V) ≤ Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  constructor
  · exact majorityError_exact_tail hM x p hp V hindep hmeas herrorlaw
  · have hmean (i : Fin M) : (∫ ω, P644Noise.errorScore x (V i ω) ∂μ) ≤ δ := by
      rw [expected_error_of_bernoulli x p hp (V i) (hmeas i) (herrorlaw i)]
      exact hpδ
    exact majorityError_hoeffding_of_means hM hδ0 hδ x V hindep
      (fun i => (hmeas i).aemeasurable) hmean

/-- The exact tail's real value obeys the same bound, by explicit event return.
No stochastic replacement of p by δ inside the binomial formula is asserted. -/
theorem binomialTail_toReal_le_hoeffding {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (x : Bool) (p : ℝ≥0) (hp : p ≤ 1) (hpδ : (p : ℝ) ≤ δ)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    (binomialTail M x p).toReal ≤ Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  have hbound := (exact_tail_and_hoeffding hM hδ0 hδ x p hp hpδ V hindep hmeas herrorlaw).2
  rwa [majorityError_real_eq_tail_toReal hM x p hp V hindep hmeas herrorlaw] at hbound

/-- Shared protocol, separate supplied target measures, and actual iid error
parameters. Both conclusions concern the same majorityError x V event.
No physical conditioning, Helstrom-to-per-target or source-group adapter is
asserted; deterministic XIV is not used to infer stochastic independence. -/
theorem perTarget_exact_tail_and_hoeffding {M : ℕ} (hM : 0 < M)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1) (hpδ : ∀ x, (p x : ℝ) ≤ δ)
    (V : Fin M → Ω → Bool)
    (hindep : ∀ x, iIndepFun V (μx x)) (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ x i, (μx x).map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli (p x) (hp x)).toMeasure) :
    ∀ x, (μx x) (majorityError x V) = binomialTail M x (p x) ∧
      (μx x).real (majorityError x V) ≤ Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact exact_tail_and_hoeffding hM hδ0 hδ x (p x) (hp x) (hpδ x) V
    (hindep x) hmeas (herrorlaw x)

end SixBirdsQGGR.P661NoiseComposition

#print axioms SixBirdsQGGR.P661NoiseComposition.decoder_eq
#print axioms SixBirdsQGGR.P661NoiseComposition.expected_error_of_bernoulli
#print axioms SixBirdsQGGR.P661NoiseComposition.exact_tail_and_hoeffding
#print axioms SixBirdsQGGR.P661NoiseComposition.binomialTail_toReal_le_hoeffding
#print axioms SixBirdsQGGR.P661NoiseComposition.perTarget_exact_tail_and_hoeffding

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let inventory : Array (Name × String) := #[(`SixBirdsQGGR.P661NoiseComposition.decoder_eq, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.majorityError, "DEFINITION"),
    (`SixBirdsQGGR.P661NoiseComposition.majorityError_eq_real_decoder, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.binomialTail, "DEFINITION"),
    (`SixBirdsQGGR.P661NoiseComposition.errorScore_eq_errorBit, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.errorScore_eq_indicator, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.errorBit_true_mass_of_law, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.expected_error_of_bernoulli, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.majorityError_exact_tail, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.binomialTail_ne_top_of_experiment, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.majorityError_real_eq_tail_toReal, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.majorityError_hoeffding_of_means, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.exact_tail_and_hoeffding, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.binomialTail_toReal_le_hoeffding, "THEOREM"),
    (`SixBirdsQGGR.P661NoiseComposition.perTarget_exact_tail_and_hoeffding, "THEOREM")]
  let env ← getEnv
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P668 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | _ => "OTHER"
    unless actual == wanted do throwError "P668 wrong kind {n}"
    if info.isUnsafe || info.isPartial then throwError "P668 unsafe/partial {n}"
    logInfo m!"P668_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P668 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P668 unexpected axiom {n}"
  logInfo m!"P668_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P668_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
