import Lean.Util.CollectAxioms
import ProductBinaryBorn
import EmptyNoiseEndpoint
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.ENNReal.BigOperators

/-! SOURCE ONLY. ProductBinaryBorn must first receive genuine actual acceptance;
no source-only producer is aliased or replaced. EmptyNoiseEndpoint and its
entire genuine accepted parent closure must also be reused without rebuilding.

One common Bool report space and coordinate protocol serve two target-indexed
product states. Measures, their Born atom identities, independence and actual
wrong-report probabilities are derived. Individual Born error caps remain
explicit inputs. No joint prior, physical preparation or Helstrom optimum is
inferred. All natural repetition counts include the false-tie empty decoder. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder

noncomputable section

namespace SixBirdsQGGR.P776BornMeasureDecoder

universe v

abbrev Outcome (M : ℕ) := Fin M → Bool

/-- A single target-independent report protocol. -/
def votes (M : ℕ) : Fin M → Outcome M → Bool := fun i y => y i

theorem votes_measurable (M : ℕ) (i : Fin M) : Measurable (votes M i) :=
  measurable_pi_apply i

theorem wrong_event_eq_preimage (M : ℕ) (x : Bool) (i : Fin M) :
    {y : Outcome M | votes M i y ≠ x} = (votes M i) ⁻¹' {(!x)} := by
  ext y
  cases x <;> cases hy : votes M i y <;> simp [hy]

/-- The imported decoder event is literally the error on the same whole report. -/
theorem majorityError_eq_report_error (M : ℕ) (x : Bool) :
    P661NoiseComposition.majorityError x (votes M) =
      {y : Outcome M | P650Binomial.majorityFalse y ≠ x} := rfl

section Experiments

variable {M : ℕ} {H : Fin M → Type v}
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (ρ : Bool → ∀ i, Density (H i))
  (E : ∀ i, Bool → CMatrix (H i) (H i))
  (hE : ∀ i b, (E i b).PosSemidef)
  (hcomplete : ∀ i, E i false + E i true = 1)

include hE hcomplete in
theorem local_weights_sum_one (x : Bool) (i : Fin M) :
    (∑ b : Bool, ENNReal.ofReal (P768ProductBinaryBorn.localMass (ρ x) E i b)) = 1 := by
  calc
    _ = ENNReal.ofReal (∑ b : Bool, P768ProductBinaryBorn.localMass (ρ x) E i b) :=
      (ENNReal.ofReal_sum_of_nonneg
        (fun b _ => P768ProductBinaryBorn.localMass_nonneg (ρ x) E hE i b)).symm
    _ = 1 := by rw [P768ProductBinaryBorn.localMass_sum_one (ρ x) E hcomplete i,
      ENNReal.ofReal_one]

/-- Local probabilities are the actual Born values, not supplied parameters. -/
def localPMF (x : Bool) (i : Fin M) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (P768ProductBinaryBorn.localMass (ρ x) E i b))
    (local_weights_sum_one ρ E hE hcomplete x i)

def localMeasure (x : Bool) (i : Fin M) : Measure Bool :=
  (localPMF ρ E hE hcomplete x i).toMeasure

theorem localMeasure_probability (x : Bool) (i : Fin M) :
    IsProbabilityMeasure (localMeasure ρ E hE hcomplete x i) := by
  unfold localMeasure
  infer_instance

theorem localMeasure_singleton (x : Bool) (i : Fin M) (b : Bool) :
    localMeasure ρ E hE hcomplete x i {b} =
      ENNReal.ofReal (P768ProductBinaryBorn.localMass (ρ x) E i b) := by
  exact PMF.toMeasure_apply_singleton (localPMF ρ E hE hcomplete x i) b
    (measurableSet_singleton b)

/-- The actual target experiments share the same outcome space and effects. -/
def targetMeasure (x : Bool) : Measure (Outcome M) :=
  Measure.pi (fun i => localMeasure ρ E hE hcomplete x i)

theorem targetMeasure_probability (x : Bool) :
    IsProbabilityMeasure (targetMeasure ρ E hE hcomplete x) := by
  unfold targetMeasure localMeasure
  infer_instance

theorem vote_marginal (x : Bool) (i : Fin M) :
    (targetMeasure ρ E hE hcomplete x).map (votes M i) =
      localMeasure ρ E hE hcomplete x i := by
  letI : ∀ i : Fin M, IsProbabilityMeasure (localMeasure ρ E hE hcomplete x i) :=
    fun i => localMeasure_probability ρ E hE hcomplete x i
  exact (measurePreserving_eval (fun i => localMeasure ρ E hE hcomplete x i) i).map_eq

/-- Full finite-family independence follows from the constructed product. -/
theorem votes_independent (x : Bool) :
    iIndepFun (votes M) (targetMeasure ρ E hE hcomplete x) := by
  letI : ∀ i : Fin M, IsProbabilityMeasure (localMeasure ρ E hE hcomplete x i) :=
    fun i => localMeasure_probability ρ E hE hcomplete x i
  simpa [votes, targetMeasure] using
    (ProbabilityTheory.iIndepFun_pi
      (μ := fun i => localMeasure ρ E hE hcomplete x i)
      (X := fun _i => (id : Bool → Bool)) (fun _i => measurable_id.aemeasurable))

theorem errors_measurable (x : Bool) (i : Fin M) :
    Measurable (fun y : Outcome M => P650Binomial.errorBit x (votes M i y)) :=
  (measurable_of_finite (P650Binomial.errorBit x)).comp (votes_measurable M i)

theorem errors_independent (x : Bool) :
    iIndepFun (fun i y => P650Binomial.errorBit x (votes M i y))
      (targetMeasure ρ E hE hcomplete x) := by
  simpa only [Function.comp_def] using
    ((votes_independent ρ E hE hcomplete x).comp (fun _i => P650Binomial.errorBit x)
      (fun _i => measurable_of_finite _))

/-- Native ENNReal atom identity on the actual full report carrier. -/
theorem targetMeasure_singleton (x : Bool) (y : Outcome M) :
    targetMeasure ρ E hE hcomplete x {y} =
      ENNReal.ofReal (P768ProductBinaryBorn.bornMass (ρ x) E y) := by
  letI : ∀ i : Fin M, IsProbabilityMeasure (localMeasure ρ E hE hcomplete x i) :=
    fun i => localMeasure_probability ρ E hE hcomplete x i
  calc
    _ = ∏ i, localMeasure ρ E hE hcomplete x i {y i} :=
      Measure.pi_singleton _ y
    _ = ∏ i, ENNReal.ofReal (P768ProductBinaryBorn.localMass (ρ x) E i (y i)) :=
      Finset.prod_congr rfl (fun i _ => localMeasure_singleton ρ E hE hcomplete x i (y i))
    _ = ENNReal.ofReal (∏ i, P768ProductBinaryBorn.localMass (ρ x) E i (y i)) :=
      (ENNReal.ofReal_prod_of_nonneg
        (fun i _ => P768ProductBinaryBorn.localMass_nonneg (ρ x) E hE i (y i))).symm
    _ = ENNReal.ofReal (P768ProductBinaryBorn.bornMass (ρ x) E y) :=
      congrArg ENNReal.ofReal (P768ProductBinaryBorn.bornMass_factor (ρ x) E hE y).symm

theorem targetMeasure_singleton_real (x : Bool) (y : Outcome M) :
    (targetMeasure ρ E hE hcomplete x).real {y} =
      P768ProductBinaryBorn.bornMass (ρ x) E y := by
  rw [measureReal_def, targetMeasure_singleton,
    ENNReal.toReal_ofReal (P768ProductBinaryBorn.bornMass_nonneg (ρ x) E hE y)]

include hE hcomplete in
theorem born_weights_sum_one (x : Bool) :
    (∑ y : Outcome M, ENNReal.ofReal (P768ProductBinaryBorn.bornMass (ρ x) E y)) = 1 := by
  calc
    _ = ENNReal.ofReal (∑ y : Outcome M, P768ProductBinaryBorn.bornMass (ρ x) E y) :=
      (ENNReal.ofReal_sum_of_nonneg
        (fun y _ => P768ProductBinaryBorn.bornMass_nonneg (ρ x) E hE y)).symm
    _ = 1 := by rw [P768ProductBinaryBorn.bornMass_sum_one (ρ x) E hcomplete,
      ENNReal.ofReal_one]

/-- The whole quantum table also defines its native finite PMF directly. -/
def bornPMF (x : Bool) : PMF (Outcome M) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (P768ProductBinaryBorn.bornMass (ρ x) E y))
    (born_weights_sum_one ρ E hE hcomplete x)

/-- The constructed product experiment is exactly the quantum-table measure. -/
theorem targetMeasure_eq_bornPMF (x : Bool) :
    targetMeasure ρ E hE hcomplete x = (bornPMF ρ E hE hcomplete x).toMeasure := by
  apply Measure.ext_of_singleton
  intro y
  exact (targetMeasure_singleton ρ E hE hcomplete x y).trans
    (PMF.toMeasure_apply_singleton (bornPMF ρ E hE hcomplete x) y
      (measurableSet_singleton y)).symm

theorem wrong_probability (x : Bool) (i : Fin M) :
    targetMeasure ρ E hE hcomplete x {y | votes M i y ≠ x} =
      ENNReal.ofReal (P768ProductBinaryBorn.localMass (ρ x) E i (!x)) := by
  rw [wrong_event_eq_preimage,
    ← Measure.map_apply (votes_measurable M i) (measurableSet_singleton (!x)),
    vote_marginal, localMeasure_singleton]

theorem wrong_probability_real (x : Bool) (i : Fin M) :
    (targetMeasure ρ E hE hcomplete x).real {y | votes M i y ≠ x} =
      P768ProductBinaryBorn.localMass (ρ x) E i (!x) := by
  rw [measureReal_def, wrong_probability,
    ENNReal.toReal_ofReal (P768ProductBinaryBorn.localMass_nonneg (ρ x) E hE i (!x))]

/-- Every trial cap is on its actual targetwise wrong-report Born value.
No iid hypothesis, supplied measure/law or average-error cap is introduced. -/
theorem perTarget_decoder_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hcap : ∀ x i, P768ProductBinaryBorn.localMass (ρ x) E i (!x) ≤ δ) :
    ∀ x,
      targetMeasure ρ E hE hcomplete x (P661NoiseComposition.majorityError x (votes M)) ≤
          P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
        (targetMeasure ρ E hE hcomplete x).real
            (P661NoiseComposition.majorityError x (votes M)) ≤
          Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  exact P716EmptyNoise.perTarget_binomial_envelope_and_hoeffding_of_probability_caps
    hδ0 hδ (fun x => targetMeasure ρ E hE hcomplete x)
    (fun x => targetMeasure_probability ρ E hE hcomplete x) (votes M)
    (fun x => votes_independent ρ E hE hcomplete x) (votes_measurable M)
    (fun x i => by
      rw [wrong_probability_real]
      exact hcap x i)

/-- Same quantum table, same actual report measure, same false-tie decoder event. -/
theorem born_table_and_decoder {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hcap : ∀ x i, P768ProductBinaryBorn.localMass (ρ x) E i (!x) ≤ δ) :
    (∀ x, targetMeasure ρ E hE hcomplete x = (bornPMF ρ E hE hcomplete x).toMeasure) ∧
      ∀ x,
        targetMeasure ρ E hE hcomplete x
            {y : Outcome M | P650Binomial.majorityFalse y ≠ x} ≤
            P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
          (targetMeasure ρ E hE hcomplete x).real
              {y : Outcome M | P650Binomial.majorityFalse y ≠ x} ≤
            Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  constructor
  · exact targetMeasure_eq_bornPMF ρ E hE hcomplete
  · simpa only [majorityError_eq_report_error] using
      perTarget_decoder_bounds ρ E hE hcomplete hδ0 hδ hcap

end Experiments

/-- At zero votes, the SAME constructed Born experiment errs with probability
zero for false and one for true. No success claim is made for the true target. -/
theorem empty_target_error {H : Fin 0 → Type v}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (ρ : Bool → ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef)
    (hcomplete : ∀ i, E i false + E i true = 1) (x : Bool) :
    (targetMeasure ρ E hE hcomplete x).real
        (P661NoiseComposition.majorityError x (votes 0)) = if x then (1 : ℝ) else 0 := by
  letI : IsProbabilityMeasure (targetMeasure ρ E hE hcomplete x) :=
    targetMeasure_probability ρ E hE hcomplete x
  exact P716EmptyNoise.majorityError_zero_real
    (targetMeasure ρ E hE hcomplete x) x (votes 0)

end SixBirdsQGGR.P776BornMeasureDecoder

#print axioms SixBirdsQGGR.P776BornMeasureDecoder.localMeasure_probability
#print axioms SixBirdsQGGR.P776BornMeasureDecoder.targetMeasure_singleton
#print axioms SixBirdsQGGR.P776BornMeasureDecoder.targetMeasure_eq_bornPMF
#print axioms SixBirdsQGGR.P776BornMeasureDecoder.votes_independent
#print axioms SixBirdsQGGR.P776BornMeasureDecoder.wrong_probability_real
#print axioms SixBirdsQGGR.P776BornMeasureDecoder.perTarget_decoder_bounds
#print axioms SixBirdsQGGR.P776BornMeasureDecoder.born_table_and_decoder
#print axioms SixBirdsQGGR.P776BornMeasureDecoder.empty_target_error

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `BornMeasureDecoder do throwError "P783 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.P776BornMeasureDecoder.Outcome, "DEFINITION"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.votes, "DEFINITION"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.votes_measurable, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.wrong_event_eq_preimage, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.majorityError_eq_report_error, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.local_weights_sum_one, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.localPMF, "DEFINITION"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.localMeasure, "DEFINITION"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.localMeasure_probability, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.localMeasure_singleton, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.targetMeasure, "DEFINITION"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.targetMeasure_probability, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.vote_marginal, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.votes_independent, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.errors_measurable, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.errors_independent, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.targetMeasure_singleton, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.targetMeasure_singleton_real, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.born_weights_sum_one, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.bornPMF, "DEFINITION"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.targetMeasure_eq_bornPMF, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.wrong_probability, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.wrong_probability_real, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.perTarget_decoder_bounds, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.born_table_and_decoder, "THEOREM"),
    (`SixBirdsQGGR.P776BornMeasureDecoder.empty_target_error, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P783 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P783 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P783 unsafe/partial {n}"
    logInfo m!"P783_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P783 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P783 unexpected axiom {n}"
  logInfo m!"P783_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P783_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

