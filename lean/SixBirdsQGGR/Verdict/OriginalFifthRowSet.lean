import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalFourthRowSet
import SixBirdsQGGR.Verdict.OriginalWeakPhase
import SixBirdsQGGR.Verdict.SemanticsClosure

/-! The exact supported labels of the frozen all-negative seqAGBG row.
A fixed change of force calibration retains the same potential, coupling,
preparation domains, dynamics and two parents throughout the transport. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Verdict.OriginalFifthRowSet
open ConcreteSemantics

/-- A single, predetermined calibration for all three witnesses. The underlying
force law and the classifier's dimensionless threshold are the original ones. -/
def calibrated (m : Model) : Model :=
  {m with force := {m.force with forceUnit := 100 * m.force.forceUnit}}

theorem calibration_signal (m : Model) : forceSignal (calibrated m) = forceSignal m / 100 := by
  change |deriv m.force.potential m.force.separation| / (100 * m.force.forceUnit) =
    |deriv m.force.potential m.force.separation| / m.force.forceUnit / 100
  rw [div_div, mul_comm (100 : ℝ) m.force.forceUnit]

-- Use the underlying definitions so the generated matchers erase the unused
-- calibration argument when comparing preparation and certificate types.
set_option smartUnfolding false in
private theorem calibration_compatible (comparator : Comparator) (m : Model)
    (hm : m ∈ B (OriginalClassicalMediator.row comparator)) (force : forceSignal m = 1) :
    calibrated m ∈ B (OriginalNullWitness.row comparator) := by
  have threshold : forceSignal (calibrated m) + (1/1000 : ℝ) ≤ 1/40 := by
    rw [calibration_signal, force]
    norm_num
  obtain ⟨hadmit, ⟨hstructure, hnewton, hgenerator, htemporal, hhybrid⟩, _, hgie, hto, hcq⟩ := hm
  refine ⟨hadmit, ⟨hstructure, ?_, hgenerator, htemporal, hhybrid⟩, threshold, hgie, hto, hcq⟩
  obtain ⟨hcoupling, hmassA, hmassB, hsep, hunit, hpotential⟩ := hnewton
  exact ⟨hcoupling, hmassA, hmassB, hsep, mul_pos (by norm_num) hunit, hpotential⟩

set_option smartUnfolding false in
private theorem calibration_join (m : Model) (h : JoinPredicate m) :
    JoinPredicate (calibrated m) := by
  obtain ⟨shared, assay, data, matching, refinement, schedule, program, probe, sources,
    preparationCost, readoutCost, paid, unit, debit, recognizeQ, recognizeG, preparation,
    certificate⟩ := h
  cases assay with
  | mk entries =>
    exact ⟨shared, ⟨entries⟩, data, matching, refinement, schedule, program, probe, sources,
      preparationCost, readoutCost, paid, unit, debit, recognizeQ, recognizeG, preparation,
      certificate⟩

set_option smartUnfolding false in
private theorem calibration_shadows (m : Model) :
    (ShadowQPredicate m → ShadowQPredicate (calibrated m)) ∧
    (ShadowGPredicate m → ShadowGPredicate (calibrated m)) :=
  ⟨id, id⟩

theorem join_member (comparator : Comparator) : Label.join ∈ V (OriginalNullWitness.row comparator) :=
  ⟨calibrated OriginalFourthRowSet.joinModel,
    calibration_compatible comparator _ (OriginalFourthRowSet.actual_join_compatible comparator)
      PositivePackage.Physics.actual_force_signal,
    calibration_join _ OriginalFourthRowSet.actual_join⟩

theorem shadowQ_member (comparator : Comparator) :
    Label.shadowQ ∈ V (OriginalNullWitness.row comparator) :=
  ⟨calibrated OriginalClassicalMediator.model,
    calibration_compatible comparator _ (OriginalClassicalMediator.actual_compatible comparator)
      OriginalClassicalMediator.actual_force_signal,
    (calibration_shadows _).1 OriginalClassicalMediator.actual_ShadowQ⟩

theorem shadowG_member (comparator : Comparator) :
    Label.shadowG ∈ V (OriginalNullWitness.row comparator) :=
  ⟨calibrated OriginalFourthRowSet.shadowModel,
    calibration_compatible comparator _ (OriginalFourthRowSet.actual_shadow_compatible comparator)
      PositivePackage.Physics.actual_force_signal,
    (calibration_shadows _).2 OriginalFourthRowSet.actual_shadowG⟩

theorem actual_supported_exact (comparator : Comparator) :
    V (OriginalNullWitness.row comparator) = {Label.join, Label.shadowQ, Label.shadowG} := by
  apply Set.ext
  intro label
  constructor
  · intro supported
    cases label with
    | join => simp
    | shadowQ => simp
    | shadowG => simp
    | foreclosure =>
      obtain ⟨model, _, cert⟩ :=
        (existential_return (OriginalNullWitness.row comparator) Label.foreclosure).mp supported
      exact False.elim (OriginalNullWitness.no_foreclosure_certificate comparator model cert)
  · intro member
    cases label with
    | join => exact join_member comparator
    | shadowQ => exact shadowQ_member comparator
    | shadowG => exact shadowG_member comparator
    | foreclosure => simp at member

theorem actual_not_covered (comparator : Comparator) :
    ¬ semantics.Covered (OriginalNullWitness.row comparator) := by
  obtain ⟨first, second, _, distinct⟩ := OriginalClassicalMediator.actual_geometry_fibre_split
  exact Closure.not_covered_of_nondegenerate (OriginalNullWitness.row comparator)
    (calibrated OriginalClassicalMediator.model)
    (calibration_compatible comparator _ (OriginalClassicalMediator.actual_compatible comparator)
      OriginalClassicalMediator.actual_force_signal)
    ⟨first, second, distinct⟩ (OriginalNullWitness.original_foreclosure_refuted comparator)

/-- The null description, weak interaction and nonempty supported labels all
refer to the same frozen row. The earlier no-contact guard controls reporting. -/
theorem original_fifth_row_delivery (comparator : Comparator) :
    V (OriginalNullWitness.row comparator) = {Label.join, Label.shadowQ, Label.shadowG} ∧
    ¬ semantics.Covered (OriginalNullWitness.row comparator) ∧
    LawfulCompatible (OriginalNullWitness.row comparator) OriginalWeakPhase.model ∧
    semantics.report (OriginalNullWitness.row comparator) = .undetermined .noContact :=
  ⟨actual_supported_exact comparator, actual_not_covered comparator,
    OriginalWeakPhase.actual_lawful_compatible comparator,
    OriginalNullWitness.original_report_noContact comparator⟩

end SixBirdsQGGR.Verdict.OriginalFifthRowSet
end

#print axioms SixBirdsQGGR.Verdict.OriginalFifthRowSet.calibration_signal
#print axioms SixBirdsQGGR.Verdict.OriginalFifthRowSet.join_member
#print axioms SixBirdsQGGR.Verdict.OriginalFifthRowSet.shadowQ_member
#print axioms SixBirdsQGGR.Verdict.OriginalFifthRowSet.shadowG_member
#print axioms SixBirdsQGGR.Verdict.OriginalFifthRowSet.actual_supported_exact
#print axioms SixBirdsQGGR.Verdict.OriginalFifthRowSet.actual_not_covered
#print axioms SixBirdsQGGR.Verdict.OriginalFifthRowSet.original_fifth_row_delivery
