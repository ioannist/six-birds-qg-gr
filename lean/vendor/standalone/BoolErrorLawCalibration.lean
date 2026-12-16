import Lean.Util.CollectAxioms
import NoiseDecoderComposition
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
SOURCE ONLY. Every actual measurable Bool reading on a supplied probability
space has a Bernoulli pushforward at its actual true-event probability. Apply
this recognition to mismatch bits, rather than assuming an additional error
marginal law. No independence, count law or concentration theorem is asserted.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace SixBirdsQGGR.P688BoolCalibration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Native parameter of an actual Bool event; probability finiteness will
justify recovery of its ENNReal value. -/
def boolParameter (μ : Measure Ω) (E : Ω → Bool) : ℝ≥0 :=
  (μ {ω | E ω = true}).toNNReal

theorem boolParameter_coe (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Ω → Bool) :
    (boolParameter μ E : ℝ≥0∞) = μ {ω | E ω = true} :=
  ENNReal.coe_toNNReal (measure_ne_top μ _)

theorem boolParameter_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Ω → Bool) :
    boolParameter μ E ≤ 1 := by
  have h : (boolParameter μ E : ℝ≥0∞) ≤ 1 := by
    rw [boolParameter_coe]
    exact prob_le_one
  exact_mod_cast h

/-- Actual distribution recognition by the two Bool singleton masses.
The false atom is the measurable complement of the true atom. -/
theorem bool_map_eq_bernoulli (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Bool) (hE : Measurable E) :
    μ.map E = (PMF.bernoulli (boolParameter μ E) (boolParameter_le_one μ E)).toMeasure := by
  have hs : MeasurableSet {ω | E ω = true} :=
    (measurableSet_singleton true).preimage hE
  have hfalse : {ω | E ω = false} = {ω | E ω = true}ᶜ := by
    ext ω
    cases E ω <;> simp
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply hE (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.bernoulli_apply]
  cases b <;> simp only [Bool.cond_false, Bool.cond_true,
    ENNReal.coe_sub, ENNReal.coe_one]
  · change μ {ω | E ω = false} = (1 : ℝ≥0∞) - (boolParameter μ E : ℝ≥0∞)
    rw [hfalse, measure_compl hs (measure_ne_top μ _), measure_univ, boolParameter_coe]
  · change μ {ω | E ω = true} = (boolParameter μ E : ℝ≥0∞)
    exact (boolParameter_coe μ E).symm

def errorEvent (x : Bool) (W : Ω → Bool) : Set Ω :=
  {ω | P650Binomial.errorBit x (W ω) = true}

def errorParameter (μ : Measure Ω) (x : Bool) (W : Ω → Bool) : ℝ≥0 :=
  boolParameter μ (fun ω => P650Binomial.errorBit x (W ω))

theorem error_measurable (x : Bool) (W : Ω → Bool) (hW : Measurable W) :
    Measurable (fun ω => P650Binomial.errorBit x (W ω)) :=
  (measurable_of_finite (P650Binomial.errorBit x)).comp hW

theorem errorEvent_measurable (x : Bool) (W : Ω → Bool) (hW : Measurable W) :
    MeasurableSet (errorEvent x W) :=
  (measurableSet_singleton true).preimage (error_measurable x W hW)

theorem errorParameter_coe (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) :
    (errorParameter μ x W : ℝ≥0∞) = μ (errorEvent x W) :=
  boolParameter_coe μ (fun ω => P650Binomial.errorBit x (W ω))

theorem errorParameter_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) : errorParameter μ x W ≤ 1 :=
  boolParameter_le_one μ (fun ω => P650Binomial.errorBit x (W ω))

/-- The parameter's real value is the ACTUAL error-event probability. -/
theorem errorParameter_real (μ : Measure Ω) (x : Bool) (W : Ω → Bool) :
    (errorParameter μ x W : ℝ) = μ.real (errorEvent x W) := rfl

/-- No marginal-law premise: it follows from the actual Bool reading. -/
theorem error_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) (hW : Measurable W) :
    μ.map (fun ω => P650Binomial.errorBit x (W ω)) =
      (PMF.bernoulli (errorParameter μ x W) (errorParameter_le_one μ x W)).toMeasure :=
  bool_map_eq_bernoulli μ _ (error_measurable x W hW)

/-- Apply the accepted P661 indicator-integral bridge to the DERIVED law. -/
theorem error_mean_eq_parameter (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) (hW : Measurable W) :
    (∫ ω, P644Noise.errorScore x (W ω) ∂μ) = (errorParameter μ x W : ℝ) :=
  P661NoiseComposition.expected_error_of_bernoulli x (errorParameter μ x W)
    (errorParameter_le_one μ x W) W hW (error_law μ x W hW)

theorem error_mean_eq_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) (hW : Measurable W) :
    (∫ ω, P644Noise.errorScore x (W ω) ∂μ) = μ.real (errorEvent x W) := by
  rw [error_mean_eq_parameter μ x W hW, errorParameter_real]

theorem probability_cap_iff (μ : Measure Ω) (x : Bool) (W : Ω → Bool) (δ : ℝ) :
    μ.real (errorEvent x W) ≤ δ ↔ (errorParameter μ x W : ℝ) ≤ δ := by
  rw [errorParameter_real]

theorem mean_cap_iff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) (hW : Measurable W) (δ : ℝ) :
    (∫ ω, P644Noise.errorScore x (W ω) ∂μ) ≤ δ ↔
      (errorParameter μ x W : ℝ) ≤ δ := by
  rw [error_mean_eq_parameter μ x W hW]

theorem nnreal_cap_iff_probability (μ : Measure Ω) (x : Bool) (W : Ω → Bool)
    (δ : ℝ≥0) :
    errorParameter μ x W ≤ δ ↔ μ.real (errorEvent x W) ≤ (δ : ℝ) := by
  rw [← errorParameter_real]
  constructor <;> intro h <;> exact_mod_cast h

theorem nnreal_cap_iff_event_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) (δ : ℝ≥0) :
    errorParameter μ x W ≤ δ ↔ μ (errorEvent x W) ≤ (δ : ℝ≥0∞) := by
  rw [← errorParameter_coe]
  constructor <;> intro h <;> exact_mod_cast h

theorem nnreal_cap_iff_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Bool) (W : Ω → Bool) (hW : Measurable W) (δ : ℝ≥0) :
    errorParameter μ x W ≤ δ ↔
      (∫ ω, P644Noise.errorScore x (W ω) ∂μ) ≤ (δ : ℝ) := by
  rw [error_mean_eq_parameter μ x W hW]
  constructor <;> intro h <;> exact_mod_cast h

/-- Actual parameters, actual laws and means for a finite family. Caps are
only the original individual real error-event probability caps. M=0 allowed. -/
theorem finiteFamily_calibration_of_probability_caps (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} (x : Bool) (V : Fin M → Ω → Bool) (hmeas : ∀ i, Measurable (V i))
    (δ : ℝ≥0) (hcap : ∀ i, μ.real (errorEvent x (V i)) ≤ (δ : ℝ)) :
    ∃ (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ 1),
      (∀ i, p i = errorParameter μ x (V i)) ∧
      (∀ i, p i ≤ δ) ∧
      (∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
        (PMF.bernoulli (p i) (hp i)).toMeasure) ∧
      (∀ i, (∫ ω, P644Noise.errorScore x (V i ω) ∂μ) = (p i : ℝ)) ∧
      (∀ i, (p i : ℝ) = μ.real (errorEvent x (V i))) := by
  refine ⟨fun i => errorParameter μ x (V i), fun i => errorParameter_le_one μ x (V i),
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (nnreal_cap_iff_probability μ x (V i) δ).mpr (hcap i)
  · intro i
    exact error_law μ x (V i) (hmeas i)
  · intro i
    exact error_mean_eq_parameter μ x (V i) (hmeas i)
  · intro i
    exact errorParameter_real μ x (V i)

theorem finiteFamily_calibration_of_mean_caps (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} (x : Bool) (V : Fin M → Ω → Bool) (hmeas : ∀ i, Measurable (V i))
    (δ : ℝ≥0) (hcap : ∀ i, (∫ ω, P644Noise.errorScore x (V i ω) ∂μ) ≤ (δ : ℝ)) :
    ∃ (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ 1),
      (∀ i, p i = errorParameter μ x (V i)) ∧
      (∀ i, p i ≤ δ) ∧
      (∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
        (PMF.bernoulli (p i) (hp i)).toMeasure) := by
  have hprob (i : Fin M) : μ.real (errorEvent x (V i)) ≤ (δ : ℝ) := by
    rw [← error_mean_eq_probability μ x (V i) (hmeas i)]
    exact hcap i
  obtain ⟨p, hp, hactual, hbound, hlaw, _hmean, _hprob⟩ :=
    finiteFamily_calibration_of_probability_caps μ x V hmeas δ hprob
  exact ⟨p, hp, hactual, hbound, hlaw⟩

/-- Separate supplied target measures, one common target-independent V.
No independence is needed or constructed for distribution recognition. -/
theorem perTarget_calibration_of_probability_caps {M : ℕ}
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hmeas : ∀ i, Measurable (V i))
    (δ : ℝ≥0) (hcap : ∀ x i, (μx x).real (errorEvent x (V i)) ≤ (δ : ℝ)) :
    ∃ (p : Bool → Fin M → ℝ≥0) (hp : ∀ x i, p x i ≤ 1),
      (∀ x i, p x i = errorParameter (μx x) x (V i)) ∧
      (∀ x i, p x i ≤ δ) ∧
      (∀ x i, (μx x).map (fun ω => P650Binomial.errorBit x (V i ω)) =
        (PMF.bernoulli (p x i) (hp x i)).toMeasure) ∧
      (∀ x i, (∫ ω, P644Noise.errorScore x (V i ω) ∂(μx x)) = (p x i : ℝ)) ∧
      (∀ x i, (p x i : ℝ) = (μx x).real (errorEvent x (V i))) := by
  let p : Bool → Fin M → ℝ≥0 := fun x i => errorParameter (μx x) x (V i)
  have hp (x : Bool) (i : Fin M) : p x i ≤ 1 := by
    letI : IsProbabilityMeasure (μx x) := hprob x
    exact errorParameter_le_one (μx x) x (V i)
  refine ⟨p, hp, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x i
    exact (nnreal_cap_iff_probability (μx x) x (V i) δ).mpr (hcap x i)
  · intro x i
    letI : IsProbabilityMeasure (μx x) := hprob x
    exact error_law (μx x) x (V i) (hmeas i)
  · intro x i
    letI : IsProbabilityMeasure (μx x) := hprob x
    exact error_mean_eq_parameter (μx x) x (V i) (hmeas i)
  · intro x i
    exact errorParameter_real (μx x) x (V i)

theorem perTarget_calibration_of_mean_caps {M : ℕ}
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hmeas : ∀ i, Measurable (V i))
    (δ : ℝ≥0) (hcap : ∀ x i,
      (∫ ω, P644Noise.errorScore x (V i ω) ∂(μx x)) ≤ (δ : ℝ)) :
    ∃ (p : Bool → Fin M → ℝ≥0) (hp : ∀ x i, p x i ≤ 1),
      (∀ x i, p x i = errorParameter (μx x) x (V i)) ∧
      (∀ x i, p x i ≤ δ) ∧
      (∀ x i, (μx x).map (fun ω => P650Binomial.errorBit x (V i ω)) =
        (PMF.bernoulli (p x i) (hp x i)).toMeasure) := by
  have hcaps (x : Bool) (i : Fin M) : (μx x).real (errorEvent x (V i)) ≤ (δ : ℝ) := by
    letI : IsProbabilityMeasure (μx x) := hprob x
    rw [← error_mean_eq_probability (μx x) x (V i) (hmeas i)]
    exact hcap x i
  obtain ⟨p, hp, hactual, hbound, hlaw, _hmean, _hprob⟩ :=
    perTarget_calibration_of_probability_caps μx hprob V hmeas δ hcaps
  exact ⟨p, hp, hactual, hbound, hlaw⟩

end SixBirdsQGGR.P688BoolCalibration

#print axioms SixBirdsQGGR.P688BoolCalibration.bool_map_eq_bernoulli
#print axioms SixBirdsQGGR.P688BoolCalibration.error_mean_eq_parameter
#print axioms SixBirdsQGGR.P688BoolCalibration.perTarget_calibration_of_probability_caps
#print axioms SixBirdsQGGR.P688BoolCalibration.perTarget_calibration_of_mean_caps

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let inventory : Array (Name × String) := #[(`SixBirdsQGGR.P688BoolCalibration.boolParameter, "DEFINITION"),
    (`SixBirdsQGGR.P688BoolCalibration.boolParameter_coe, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.boolParameter_le_one, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.bool_map_eq_bernoulli, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.errorEvent, "DEFINITION"),
    (`SixBirdsQGGR.P688BoolCalibration.errorParameter, "DEFINITION"),
    (`SixBirdsQGGR.P688BoolCalibration.error_measurable, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.errorEvent_measurable, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.errorParameter_coe, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.errorParameter_le_one, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.errorParameter_real, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.error_law, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.error_mean_eq_parameter, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.error_mean_eq_probability, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.probability_cap_iff, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.mean_cap_iff, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.nnreal_cap_iff_probability, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.nnreal_cap_iff_event_mass, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.nnreal_cap_iff_mean, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.finiteFamily_calibration_of_probability_caps, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.finiteFamily_calibration_of_mean_caps, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.perTarget_calibration_of_probability_caps, "THEOREM"),
    (`SixBirdsQGGR.P688BoolCalibration.perTarget_calibration_of_mean_caps, "THEOREM")]
  let env ← getEnv
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P694 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | _ => "OTHER"
    unless actual == wanted do throwError "P694 wrong kind {n}"
    if info.isUnsafe || info.isPartial then throwError "P694 unsafe/partial {n}"
    logInfo m!"P694_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P694 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P694 unexpected axiom {n}"
  logInfo m!"P694_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P694_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
