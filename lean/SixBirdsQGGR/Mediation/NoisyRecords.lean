import Lean.Util.CollectAxioms
import BornMeasureDecoder
import EmptyNoiseEndpoint
import NoiseDecoderComposition

/-! SOURCE candidate for SixBirdsQGGR.Mediation.NoisyRecords. The genuine
BornMeasureDecoder producer needs independent ACTUAL acceptance and Root's
receipt before this new qualified module is compiled. No owning file or
source/object alias is installed here.

The generic probability-space API and the constructed quantum Born experiment
are separate domains. Every trial/target error cap is explicit. Homogeneous
actual error probabilities yield an exact iid count law; heterogeneous caps
yield only the binomial upper envelope. All natural M include false ties. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder

noncomputable section

namespace SixBirdsQGGR.Mediation.NoisyRecords

universe u v

section Generic

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The existing finite error-count readout, with its bounded natural carrier. -/
def errorCount {M : ℕ} (x : Bool) (V : Fin M → Ω → Bool) (ω : Ω) : Fin (M + 1) :=
  P650Binomial.countFin (fun i => P650Binomial.errorBit x (V i ω))

theorem decoder_eq_real {M : ℕ} (v : Fin M → Bool) :
    P650Binomial.majorityFalse v = P644Noise.majorityFalse v :=
  P661NoiseComposition.decoder_eq v

/-- Arbitrary supplied target experiments, ONE common V, every individual cap.
The exact same event receives the native envelope and real analytic bound. -/
theorem perTarget_error_bounds {M : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ x i, (μx x).real {ω | V i ω ≠ x} ≤ δ) :
    ∀ x, (μx x) (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      (μx x).real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) :=
  P716EmptyNoise.perTarget_binomial_envelope_and_hoeffding_of_probability_caps
    hδ0 hδ μx hprob V hindep hmeas hcap

/-- Recognize the actual error law from its actual probability, not a supplied law. -/
theorem error_law_of_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) (hW : Measurable W)
    (p : ℝ≥0) (hp : p ≤ 1) (hactual : μ.real {ω | W ω ≠ x} = (p : ℝ)) :
    μ.map (fun ω => P650Binomial.errorBit x (W ω)) = (PMF.bernoulli p hp).toMeasure := by
  have hparameter : P688BoolCalibration.errorParameter μ x W = p := by
    apply NNReal.coe_injective
    rw [P688BoolCalibration.errorParameter_real, P692GeneralNoise.errorEvent_eq_mismatch]
    exact hactual
  simpa only [hparameter] using P688BoolCalibration.error_law μ x W hW

/-- All M, including zero, and all p in the CLOSED probability interval.
Actual identical wrong probabilities plus full independence derive the count law. -/
theorem iid_count_and_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} (x : Bool) (p : ℝ≥0) (hp : p ≤ 1)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (hactual : ∀ i, μ.real {ω | V i ω ≠ x} = (p : ℝ)) :
    μ.map (errorCount x V) = (PMF.binomial p hp M).toMeasure ∧
      μ (P661NoiseComposition.majorityError x V) = P661NoiseComposition.binomialTail M x p := by
  have hlaw (i : Fin M) : μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli p hp).toMeasure :=
    error_law_of_probability μ x (V i) (hmeas i) p hp (hactual i)
  have herrorIndep : iIndepFun (fun i ω => P650Binomial.errorBit x (V i ω)) μ := by
    simpa only [Function.comp_def] using
      (hindep.comp (fun _i => P650Binomial.errorBit x) (fun _i => measurable_of_finite _))
  have herrorMeas (i : Fin M) : Measurable (fun ω => P650Binomial.errorBit x (V i ω)) :=
    P688BoolCalibration.error_measurable x (V i) (hmeas i)
  constructor
  · exact P650Binomial.iid_countMap_eq_binomial p hp
      (fun i ω => P650Binomial.errorBit x (V i ω)) herrorIndep herrorMeas hlaw
  · cases M with
    | zero => exact P716EmptyNoise.majorityError_zero_exact_tail μ x V p
    | succ n =>
        exact P661NoiseComposition.majorityError_exact_tail (Nat.succ_pos n)
          x p hp V hindep hmeas hlaw

/-- Separate actual p_x, one common V, with probabilities equal within each target. -/
theorem perTarget_iid_count_and_tail {M : ℕ}
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1)
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hactual : ∀ x i, (μx x).real {ω | V i ω ≠ x} = (p x : ℝ)) :
    ∀ x, (μx x).map (errorCount x V) = (PMF.binomial (p x) (hp x) M).toMeasure ∧
      (μx x) (P661NoiseComposition.majorityError x V) =
        P661NoiseComposition.binomialTail M x (p x) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact iid_count_and_tail (μx x) x (p x) (hp x) V (hindep x) hmeas (hactual x)

/-- Exact iid count/tail at actual p_x, plus same-event concentration when p_x<=delta. -/
theorem perTarget_iid_exact_tail_and_hoeffding {M : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1) (hpδ : ∀ x, (p x : ℝ) ≤ δ)
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hactual : ∀ x i, (μx x).real {ω | V i ω ≠ x} = (p x : ℝ)) :
    ∀ x, (μx x).map (errorCount x V) = (PMF.binomial (p x) (hp x) M).toMeasure ∧
      (μx x) (P661NoiseComposition.majorityError x V) =
          P661NoiseComposition.binomialTail M x (p x) ∧
        (μx x).real (P661NoiseComposition.majorityError x V) ≤
          Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  have hexact := perTarget_iid_count_and_tail μx hprob p hp V hindep hmeas hactual
  have hbound := perTarget_error_bounds hδ0 hδ μx hprob V hindep hmeas
    (fun x i => (hactual x i).trans_le (hpδ x))
  exact fun x => ⟨(hexact x).1, (hexact x).2, (hbound x).2⟩

/-- Empty votes decode false: real error0 at false and1 at true, on ANY carrier. -/
theorem empty_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (V : Fin 0 → Ω → Bool) :
    μ.real (P661NoiseComposition.majorityError x V) = if x then (1 : ℝ) else 0 :=
  P716EmptyNoise.majorityError_zero_real μ x V

end Generic

section Born

variable {M : ℕ} {H : Fin M → Type v}
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (ρ : Bool → ∀ i, Density (H i))
  (E : ∀ i, Bool → CMatrix (H i) (H i))
  (hE : ∀ i b, (E i b).PosSemidef)
  (hcomplete : ∀ i, E i false + E i true = 1)

/-- Constructed quantum law, same whole table measure, shared V, derived errors. -/
theorem born_probability_model :
    (∀ i, Measurable (P776BornMeasureDecoder.votes M i)) ∧
      ∀ x,
        IsProbabilityMeasure (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x) ∧
        P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x =
          (P776BornMeasureDecoder.bornPMF ρ E hE hcomplete x).toMeasure ∧
        (∀ y, (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).real {y} =
          P768ProductBinaryBorn.bornMass (ρ x) E y) ∧
        iIndepFun (P776BornMeasureDecoder.votes M)
          (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x) ∧
        (∀ i, (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).real
          {y | P776BornMeasureDecoder.votes M i y ≠ x} =
            P768ProductBinaryBorn.localMass (ρ x) E i (!x)) := by
  refine ⟨P776BornMeasureDecoder.votes_measurable M, fun x => ?_⟩
  exact ⟨P776BornMeasureDecoder.targetMeasure_probability ρ E hE hcomplete x,
    P776BornMeasureDecoder.targetMeasure_eq_bornPMF ρ E hE hcomplete x,
    P776BornMeasureDecoder.targetMeasure_singleton_real ρ E hE hcomplete x,
    P776BornMeasureDecoder.votes_independent ρ E hE hcomplete x,
    P776BornMeasureDecoder.wrong_probability_real ρ E hE hcomplete x⟩

/-- Quantum probability/independence are built; EVERY actual Born cap is still explicit. -/
theorem born_caps_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hcap : ∀ x i, P768ProductBinaryBorn.localMass (ρ x) E i (!x) ≤ δ) :
    (∀ x, P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x =
      (P776BornMeasureDecoder.bornPMF ρ E hE hcomplete x).toMeasure) ∧
      ∀ x,
        P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x
            {y : P776BornMeasureDecoder.Outcome M | P650Binomial.majorityFalse y ≠ x} ≤
          P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
        (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).real
            {y : P776BornMeasureDecoder.Outcome M | P650Binomial.majorityFalse y ≠ x} ≤
          Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) :=
  P776BornMeasureDecoder.born_table_and_decoder ρ E hE hcomplete hδ0 hδ hcap

/-- Equal ACTUAL wrong Born masses derive iid count/tail on the SAME quantum measure. -/
theorem born_iid_count_and_tail (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1)
    (hactual : ∀ x i, P768ProductBinaryBorn.localMass (ρ x) E i (!x) = (p x : ℝ)) :
    ∀ x,
      (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).map
          (errorCount x (P776BornMeasureDecoder.votes M)) =
        (PMF.binomial (p x) (hp x) M).toMeasure ∧
      P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x
          (P661NoiseComposition.majorityError x (P776BornMeasureDecoder.votes M)) =
        P661NoiseComposition.binomialTail M x (p x) := by
  exact perTarget_iid_count_and_tail
    (fun x => P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x)
    (fun x => P776BornMeasureDecoder.targetMeasure_probability ρ E hE hcomplete x) p hp
    (P776BornMeasureDecoder.votes M)
    (fun x => P776BornMeasureDecoder.votes_independent ρ E hE hcomplete x)
    (P776BornMeasureDecoder.votes_measurable M)
    (fun x i => (P776BornMeasureDecoder.wrong_probability_real ρ E hE hcomplete x i).trans
      (hactual x i))

theorem born_iid_exact_tail_and_hoeffding {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1) (hpδ : ∀ x, (p x : ℝ) ≤ δ)
    (hactual : ∀ x i, P768ProductBinaryBorn.localMass (ρ x) E i (!x) = (p x : ℝ)) :
    ∀ x,
      (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).map
          (errorCount x (P776BornMeasureDecoder.votes M)) =
        (PMF.binomial (p x) (hp x) M).toMeasure ∧
      P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x
          (P661NoiseComposition.majorityError x (P776BornMeasureDecoder.votes M)) =
          P661NoiseComposition.binomialTail M x (p x) ∧
        (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).real
            (P661NoiseComposition.majorityError x (P776BornMeasureDecoder.votes M)) ≤
          Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  exact perTarget_iid_exact_tail_and_hoeffding hδ0 hδ
    (fun x => P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x)
    (fun x => P776BornMeasureDecoder.targetMeasure_probability ρ E hE hcomplete x)
    p hp hpδ (P776BornMeasureDecoder.votes M)
    (fun x => P776BornMeasureDecoder.votes_independent ρ E hE hcomplete x)
    (P776BornMeasureDecoder.votes_measurable M)
    (fun x i => (P776BornMeasureDecoder.wrong_probability_real ρ E hE hcomplete x i).trans
      (hactual x i))

end Born

end SixBirdsQGGR.Mediation.NoisyRecords

#print axioms SixBirdsQGGR.Mediation.NoisyRecords.perTarget_error_bounds
#print axioms SixBirdsQGGR.Mediation.NoisyRecords.error_law_of_probability
#print axioms SixBirdsQGGR.Mediation.NoisyRecords.iid_count_and_tail
#print axioms SixBirdsQGGR.Mediation.NoisyRecords.perTarget_iid_exact_tail_and_hoeffding
#print axioms SixBirdsQGGR.Mediation.NoisyRecords.born_probability_model
#print axioms SixBirdsQGGR.Mediation.NoisyRecords.born_caps_bounds
#print axioms SixBirdsQGGR.Mediation.NoisyRecords.born_iid_exact_tail_and_hoeffding

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Mediation.NoisyRecords do throwError "P795 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Mediation.NoisyRecords.errorCount, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.decoder_eq_real, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.perTarget_error_bounds, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.error_law_of_probability, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.iid_count_and_tail, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.perTarget_iid_count_and_tail, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.perTarget_iid_exact_tail_and_hoeffding, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.empty_error, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.born_probability_model, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.born_caps_bounds, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.born_iid_count_and_tail, "THEOREM"),
    (`SixBirdsQGGR.Mediation.NoisyRecords.born_iid_exact_tail_and_hoeffding, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P795 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P795 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P795 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P795 unsafe/partial {n}"
    logInfo m!"P795_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P795 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P795 unexpected axiom {n}"
  logInfo m!"P795_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P795_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P795_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

