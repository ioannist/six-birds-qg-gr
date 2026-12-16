import SixBirdsQGGR.Verdict.HeadlineJointObservation
import SixBirdsQGGR.Operational.HistoryIdentityOutput

/-! An exact operational return to the headline's original signed process
assay on the full represented switch source. Both laboratory slots use the
identity word. The final measurements retain both target and order outcomes.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker

namespace SixBirdsQGGR.Verdict.HeadlineStrictSampling
open Process ConcreteSemantics
open Operational.Experiments Operational.Experiments.Physical

private theorem cross_gamma (ψ : Qubit → ℂ) :
    (gamma WitnessModel.target)ᴴ * gamma ψ = (4 * ψ 0) • (1 : CMatrix Qubit Qubit) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gamma, WitnessModel.target, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring

private theorem projector_compression (ψ : Qubit → ℂ) (R : CMatrix Qubit Qubit) :
    (gamma WitnessModel.target)ᴴ * switch ψ R * gamma WitnessModel.target =
      (16 * (ψ 0 * star (ψ 0))) • R := by
  have adjoint :
      (gamma ψ)ᴴ * gamma WitnessModel.target = (4 * star (ψ 0)) • (1 : CMatrix Qubit Qubit) := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using
      congrArg Matrix.conjTranspose (cross_gamma ψ)
  calc
    _ = ((gamma WitnessModel.target)ᴴ * gamma ψ) * R *
        ((gamma ψ)ᴴ * gamma WitnessModel.target) := by simp only [switch, Matrix.mul_assoc]
    _ = _ := by
      rw [cross_gamma, adjoint, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul]
      congr 1
      ring

private theorem coherence_overlap (ψ : Qubit → ℂ) (R : CMatrix Qubit Qubit) :
    Matrix.trace (WitnessModel.coherent * switch ψ R) =
      (16 * (ψ 0 * star (ψ 0))) * Matrix.trace (WitnessModel.control.matrix * R) := by
  unfold WitnessModel.coherent
  change Matrix.trace ((gamma WitnessModel.target * WitnessModel.control.matrix *
    (gamma WitnessModel.target)ᴴ) * switch ψ R) = _
  rw [Matrix.mul_assoc (gamma WitnessModel.target * WitnessModel.control.matrix),
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm _ WitnessModel.control.matrix,
    projector_compression, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Four unconditioned outcome masses, using both local identity words and
the existing sharp final sector and interference readouts. -/
def event (p : Preparation) (f z : Qubit) : ℝ :=
  Operational.History.Protocols.probability p.data p.target [] [] () () .sector f .interference z

theorem complete_experiment (p : Preparation) :
    (∀ f z, 0 ≤ event p f z) ∧ (∑ f, ∑ z, event p f z) = 1 := by
  have hp : Operational.History.Positive p.data :=
    Operational.History.canonical_native_positive p.geometry
  constructor
  · intro f z
    exact Operational.History.Protocols.probability_nonnegative p.data hp p.target
      [] [] () () .sector f .interference z
  · letI : Unique (Operational.TrustedLab.Outcomes []) := inferInstanceAs (Unique Unit)
    simpa only [event, Fintype.sum_unique] using
      Operational.History.Protocols.probability_normalized p.data hp
      (Operational.History.canonical_native_normalized p.geometry) p.target p.normalized
      [] [] .sector .interference

open Operational.History in
private theorem event_value (p : Operational.Experiments.Preparation) :
    (event p 0 0 : ℂ) =
      (p.target 0 * star (p.target 0)) * Matrix.trace (WitnessModel.control.matrix * p.control.matrix) := by
  have hp : Positive p.data := canonical_native_positive p.geometry
  rw [event, Protocols.probability_born_return p.data hp,
    Operational.TrustedLab.empty_choi, ← Output.identity_choi, Protocols.sector_target, Protocols.plus_reading,
    Output.process_output_pairing, Output.identity_output, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, ← Operational.Experiments.Preparation.control_matrix]
  have targetTrace :
      Matrix.trace ((sectorDensity 0).matrix * Output.targetOuter p.target) =
        p.target 0 * star (p.target 0) := by
    simp [sectorDensity_entry, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Output.targetOuter]
  rw [targetTrace]

theorem witness_from_event (p : Preparation) :
    (WitnessModel.readout p.seed).re = (63/16 : ℝ) - 4 * event p 0 0 := by
  have h : WitnessModel.readout p.seed = (63/16 : ℂ) - 4 * (event p 0 0 : ℂ) := by
    rw [event_value]
    unfold WitnessModel.readout WitnessModel.witness WitnessModel.projector Preparation.seed
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      switch_trace _ p.normalized, Matrix.smul_mul, Matrix.trace_smul, coherence_overlap]
    simp only [smul_eq_mul]
    ring
  simpa [Complex.sub_re, Complex.mul_re] using congrArg Complex.re h

def assayPreparation (j : State OriginalTOPlusCore.model) : Preparation :=
  Nominal.source (OriginalTOPlusCore.JoinReturn.nominalOf j).val

/-- The payoff uses the actual state delivered by the original assay's own
preparation return, with every permitted target amplitude and bus density. -/
theorem same_original_assay (j : State OriginalTOPlusCore.model) :
    assayValue OriginalTOPlusCore.model OriginalTOPlusCore.assay j =
      (63/16 : ℝ) - 4 * event (assayPreparation j) 0 0 := by
  have h : (assayPreparation j).seed = j.val.2 :=
    (Nominal.source_matrix _).trans (OriginalTOPlusCore.JoinReturn.nominalOf_process j)
  rw [OriginalTOPlusCore.assay_original_trace, ← h]
  exact witness_from_event (assayPreparation j)

theorem split_pair_event_values :
    event (assayPreparation OriginalTOPlusCore.JoinReturn.coherent) 0 0 = 1 ∧
    event (assayPreparation OriginalTOPlusCore.JoinReturn.classical) 0 0 = 1/2 := by
  have c := same_original_assay OriginalTOPlusCore.JoinReturn.coherent
  have d := same_original_assay OriginalTOPlusCore.JoinReturn.classical
  rw [OriginalTOPlusCore.JoinReturn.actual_strict_values.1] at c
  rw [OriginalTOPlusCore.JoinReturn.actual_strict_values.2] at d
  exact ⟨by linarith, by linarith⟩

/-- These are the probability cutoffs certified by the two binomial tests.
The returned intervals contain the full signed assay, with distinct signs. -/
theorem strict_return (j k : State OriginalTOPlusCore.model)
    (hc : 197/200 ≤ event (assayPreparation j) 0 0)
    (hd : event (assayPreparation k) 0 0 ≤ 7/8) :
    assayValue OriginalTOPlusCore.model OriginalTOPlusCore.assay j ≤ -(1/400 : ℝ) ∧
      (7/16 : ℝ) ≤ assayValue OriginalTOPlusCore.model OriginalTOPlusCore.assay k := by
  rw [same_original_assay, same_original_assay]
  exact ⟨by linarith, by linarith⟩

/-- The paid 4096 original contexts remain in the ledger. The new identity
trials use the same conservative sixteen-call order trial charge. -/
theorem budget_with_strict_sampling (forceCost : ℕ) :
    HeadlineJointObservation.totalCharge forceCost + (544 + 128) * 16 ≤
      OriginalTOPlusCore.model.capacity ↔ forceCost ≤ 6 := by
  unfold HeadlineJointObservation.totalCharge
  rw [OriginalTOPlusCore.actual_assay_cost]
  change 65537 + 15 * 240 * 6 + 1536 * (1 + 14 + 2 + 3) + 400 * forceCost +
    (544 + 128) * 16 ≤ 131072 ↔ forceCost ≤ 6
  omega

end SixBirdsQGGR.Verdict.HeadlineStrictSampling

#print axioms SixBirdsQGGR.Verdict.HeadlineStrictSampling.complete_experiment
#print axioms SixBirdsQGGR.Verdict.HeadlineStrictSampling.witness_from_event
#print axioms SixBirdsQGGR.Verdict.HeadlineStrictSampling.same_original_assay
#print axioms SixBirdsQGGR.Verdict.HeadlineStrictSampling.split_pair_event_values
#print axioms SixBirdsQGGR.Verdict.HeadlineStrictSampling.strict_return
#print axioms SixBirdsQGGR.Verdict.HeadlineStrictSampling.budget_with_strict_sampling
