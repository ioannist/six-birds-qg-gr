import Lean.Util.CollectAxioms
import HeterogeneousNoiseDomination
import BoolErrorLawCalibration
import NoiseDecoderComposition

/-!
SOURCE ONLY. The first two logical modules require genuine future accepted
producer objects and complete source/object closure binding before checking.
The theorem consumes actual individual error-probability (or mean) caps;
the Bernoulli parameters and marginal laws are derived by calibration.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace SixBirdsQGGR.P692GeneralNoise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Relate the user's actual mismatch event to the calibrated Bool event. -/
theorem errorEvent_eq_mismatch (x : Bool) (W : Ω → Bool) :
    P688BoolCalibration.errorEvent x W = {ω | W ω ≠ x} := by
  ext ω
  simp [P688BoolCalibration.errorEvent, P650Binomial.errorBit]

/-- Derive the native Bernoulli-domain bound from the real tolerance domain. -/
theorem realTolerance_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    (⟨δ, hδ0⟩ : ℝ≥0) ≤ 1 := by
  change δ ≤ 1
  exact hδ.le.trans (by norm_num)

/-- Arbitrary supplied experiment with only the actual individual mismatch
probability caps. The same majorityError event receives both conclusions. -/
theorem binomial_envelope_and_hoeffding_of_probability_caps
    (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (x : Bool)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ i, μ.real {ω | V i ω ≠ x} ≤ δ) :
    μ (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      μ.real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  let tolerance : ℝ≥0 := ⟨δ, hδ0⟩
  have htolerance : tolerance ≤ 1 := realTolerance_le_one hδ0 hδ
  have hcaps (i : Fin M) :
      μ.real (P688BoolCalibration.errorEvent x (V i)) ≤ (tolerance : ℝ) := by
    simpa only [errorEvent_eq_mismatch, tolerance] using hcap i
  obtain ⟨p, hpone, _hactual, hpcap, hlaw, _hmean, _hprob⟩ :=
    P688BoolCalibration.finiteFamily_calibration_of_probability_caps μ x V hmeas tolerance hcaps
  have hlaw' (i : Fin M) : μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli (p i) ((hpcap i).trans htolerance)).toMeasure := hlaw i
  have hbound := P683Heterogeneous.binomial_envelope_and_hoeffding hM x tolerance
    htolerance hδ p hpcap V hindep hmeas hlaw'
  simpa only [tolerance] using hbound

/-- Equivalent actual individual real-mean cap version; no error-law premise. -/
theorem binomial_envelope_and_hoeffding_of_mean_caps
    (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (x : Bool)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ i, (∫ ω, P644Noise.errorScore x (V i ω) ∂μ) ≤ δ) :
    μ (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      μ.real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  have hcaps (i : Fin M) : μ.real {ω | V i ω ≠ x} ≤ δ := by
    rw [← errorEvent_eq_mismatch x (V i),
      ← P688BoolCalibration.error_mean_eq_probability μ x (V i) (hmeas i)]
    exact hcap i
  exact binomial_envelope_and_hoeffding_of_probability_caps μ hM hδ0 hδ x V hindep hmeas hcaps

/-- One target-independent V, separately supplied probability experiments,
and only individual actual mismatch-probability caps for each target. -/
theorem perTarget_binomial_envelope_and_hoeffding_of_probability_caps
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ x i, (μx x).real {ω | V i ω ≠ x} ≤ δ) :
    ∀ x, (μx x) (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      (μx x).real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact binomial_envelope_and_hoeffding_of_probability_caps (μx x) hM hδ0 hδ x V
    (hindep x) hmeas (hcap x)

theorem perTarget_binomial_envelope_and_hoeffding_of_mean_caps
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ x i, (∫ ω, P644Noise.errorScore x (V i ω) ∂(μx x)) ≤ δ) :
    ∀ x, (μx x) (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      (μx x).real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact binomial_envelope_and_hoeffding_of_mean_caps (μx x) hM hδ0 hδ x V
    (hindep x) hmeas (hcap x)

end SixBirdsQGGR.P692GeneralNoise

#print axioms SixBirdsQGGR.P692GeneralNoise.binomial_envelope_and_hoeffding_of_probability_caps
#print axioms SixBirdsQGGR.P692GeneralNoise.binomial_envelope_and_hoeffding_of_mean_caps
#print axioms SixBirdsQGGR.P692GeneralNoise.perTarget_binomial_envelope_and_hoeffding_of_probability_caps
#print axioms SixBirdsQGGR.P692GeneralNoise.perTarget_binomial_envelope_and_hoeffding_of_mean_caps

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let inventory : Array (Name × String) := #[(`SixBirdsQGGR.P692GeneralNoise.errorEvent_eq_mismatch, "THEOREM"),
    (`SixBirdsQGGR.P692GeneralNoise.realTolerance_le_one, "THEOREM"),
    (`SixBirdsQGGR.P692GeneralNoise.binomial_envelope_and_hoeffding_of_probability_caps, "THEOREM"),
    (`SixBirdsQGGR.P692GeneralNoise.binomial_envelope_and_hoeffding_of_mean_caps, "THEOREM"),
    (`SixBirdsQGGR.P692GeneralNoise.perTarget_binomial_envelope_and_hoeffding_of_probability_caps, "THEOREM"),
    (`SixBirdsQGGR.P692GeneralNoise.perTarget_binomial_envelope_and_hoeffding_of_mean_caps, "THEOREM")]
  let env ← getEnv
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P710 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | _ => "OTHER"
    unless actual == wanted do throwError "P710 wrong kind {n}"
    if info.isUnsafe || info.isPartial then throwError "P710 unsafe/partial {n}"
    logInfo m!"P710_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P710 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P710 unexpected axiom {n}"
  logInfo m!"P710_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P710_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
