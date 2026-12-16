import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.SignedSAU
import SixBirdsQGGR.Process.TangentEnergy

/-! SOURCE ONLY: the existing native signed assay realizes the one-coordinate
supplement on the actual positive nominal family. Exact Born expectations are
not finite-shot outputs. No arbitrary-span physical realization is asserted. -/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder
namespace SixBirdsQGGR.Process.SignedSAULinearRepair
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal
open SixBirdsNeedles.XiCore

/-! Reuse the four actual accepted inherited structures, with no changed norm. -/
attribute [local instance] TangentEnergy.spaceNormedAddCommGroup
  TangentEnergy.spaceInnerProductSpace TangentEnergy.spaceFiniteDimensional
  TangentEnergy.spaceCompleteSpace

abbrev Carrier := SignedSAU.Carrier
abbrev Probe := EuclideanSpace ℝ (Fin 1)

def classicalOffset : ℝ := (WitnessModel.readout WitnessModel.classical).re

theorem classical_offset_value : classicalOffset = 31/16 := by
  unfold classicalOffset
  rw [WitnessModel.classical_value]
  norm_num

/-- The same original quantum/geometry/schedule fibers, not a replacement q. -/
theorem lower_fibers (n m : Carrier) :
    SignedSAU.lowerView n = SignedSAU.lowerView m ↔
      TangentEnergy.L (TangentEnergy.nativeVector n) =
        TangentEnergy.L (TangentEnergy.nativeVector m) := by
  simpa only [SignedSAU.lowerView] using TangentEnergy.original_q_schedule_fibers n m

/-- The affine offset is needed because nativeVector is a process difference. -/
theorem task_affine_return (n : Carrier) :
    SignedSAU.task n = classicalOffset + TangentEnergy.target (TangentEnergy.nativeVector n) := by
  have h := TangentEnergy.native_target_return n
  change Join.witness n = classicalOffset + TangentEnergy.target (TangentEnergy.nativeVector n)
  rw [h]
  unfold classicalOffset
  ring

theorem assay_affine_return (n : Carrier) :
    SignedSAU.expectation SignedSAU.actualAnswer n =
      classicalOffset + TangentEnergy.target (TangentEnergy.nativeVector n) := by
  rw [SignedSAU.actual_answer_task]
  exact task_affine_return n

theorem centered_target_return (n : Carrier) :
    TangentEnergy.target (TangentEnergy.nativeVector n) =
      SignedSAU.expectation SignedSAU.actualAnswer n - classicalOffset := by
  rw [SignedSAU.actual_answer_task]
  simpa only [SignedSAU.task,classicalOffset] using TangentEnergy.native_target_return n

/-- The supplement is the actual accepted one-row witness functional. -/
def supplement : TangentEnergy.Space →L[ℝ] Probe := TangentEnergy.D

/-- This value uses the existing native assay's full probability-table expectation. -/
def assayCoordinates (n : Carrier) : Probe :=
  TangentEnergy.scalarCoordinates
    (SignedSAU.expectation SignedSAU.actualAnswer n - classicalOffset)

theorem supplement_apply (x : TangentEnergy.Space) (i : Fin 1) :
    supplement x i = TangentEnergy.target x := TangentEnergy.D_apply x i

/-- The substantive native source-to-linear-supplement bridge, on every source. -/
theorem supplement_native_value (n : Carrier) :
    supplement (TangentEnergy.nativeVector n) = assayCoordinates n := by
  change TangentEnergy.scalarCoordinates (TangentEnergy.target (TangentEnergy.nativeVector n)) =
    TangentEnergy.scalarCoordinates (SignedSAU.expectation SignedSAU.actualAnswer n - classicalOffset)
  rw [centered_target_return]

theorem assay_coordinate (n : Carrier) (i : Fin 1) :
    assayCoordinates n i = SignedSAU.expectation SignedSAU.actualAnswer n - classicalOffset := by
  rw [← supplement_native_value n]
  exact (supplement_apply (TangentEnergy.nativeVector n) i).trans (centered_target_return n)

/-- A concrete one-output repair: its kernel is already contained in ker D. -/
theorem supplement_exact : xi TangentEnergy.D (joint TangentEnergy.L supplement) = 0 := by
  have h := exact_adequacy TangentEnergy.D (joint TangentEnergy.L supplement)
  apply (h.1.trans (h.2.1.trans h.2.2)).mpr
  intro x hx
  rw [ker_joint] at hx
  exact hx.2

theorem hidden_rank_one :
    MinimumRepair.hiddenRank TangentEnergy.L.toLinearMap TangentEnergy.D.toLinearMap = 1 :=
  TangentEnergy.hidden_rank_one

theorem any_exact_repair_at_least_one {m : ℕ}
    (M : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hz : xi TangentEnergy.D (joint TangentEnergy.L M) = 0) : 1 ≤ m :=
  TangentEnergy.every_exact_repair_at_least_one M hz

theorem attained_one_scalar_minimum :
    xi TangentEnergy.D (joint TangentEnergy.L supplement) = 0 ∧
      ∀ (m : ℕ) (M : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin m)),
        xi TangentEnergy.D (joint TangentEnergy.L M) = 0 → 1 ≤ m :=
  ⟨supplement_exact,fun _ M hz => any_exact_repair_at_least_one M hz⟩

/-- Supply the real native parent datum and the actual assay expectation value. -/
def observedAssay (n : Carrier) : WithLp 2 (TangentEnergy.H × Probe) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ TangentEnergy.H Probe).symm
    (TangentEnergy.L (TangentEnergy.nativeVector n),assayCoordinates n)

theorem observation_return (n : Carrier) :
    observedAssay n = joint TangentEnergy.L supplement (TangentEnergy.nativeVector n) := by
  unfold observedAssay
  rw [← supplement_native_value n]
  rfl

/-- Restore the original signed task, not its centered linear surrogate. -/
def repairedReadout (z : WithLp 2 (TangentEnergy.H × Probe)) : ℝ :=
  classicalOffset + (decoder TangentEnergy.D (joint TangentEnergy.L supplement) z) 0

theorem repaired_native_task (n : Carrier) :
    repairedReadout (observedAssay n) = SignedSAU.task n := by
  unfold repairedReadout
  rw [observation_return]
  simpa only [classicalOffset,SignedSAU.task] using
    TangentEnergy.native_exact_repair_return supplement supplement_exact n

theorem repaired_native_expectation (n : Carrier) :
    repairedReadout (observedAssay n) = SignedSAU.expectation SignedSAU.actualAnswer n := by
  rw [SignedSAU.actual_answer_task]
  exact repaired_native_task n

/-- Complete experimental data/protocol legality are inherited proved returns. -/
theorem native_assay_audits :
    SignedSAU.SourceAudit ∧ SignedSAU.OperationalAudit SignedSAU.actualAnswer ∧ SignedSAU.ScopeAudit :=
  ⟨SignedSAU.source_audit,SignedSAU.operational_audit,SignedSAU.scope_audit⟩

theorem complete_report_law (n : Carrier) (r : ProductFrame.Settings) :
    (∀ x y f : Qubit, 0 ≤ SignedSAU.actualAnswer.mass n r x y f) ∧
      (∑ x : Qubit, ∑ y : Qubit, ∑ f : Qubit, SignedSAU.actualAnswer.mass n r x y f) = 1 :=
  SignedSAU.operational_audit.reports n r

theorem native_probability_table (n : Carrier) (r : ProductFrame.Settings) (x y f : Qubit) :
    SignedSAU.actualAnswer.mass n r x y f =
      (MeasurementReturn.probability r x y f (positiveRepresent n).val).re :=
  SignedSAU.operational_audit.nativeMass n r x y f

theorem native_assay_budget (n : Carrier) :
    (OriginalStrictWitness.compiledBatchCalls n).length ≤
      Join.Funded.candidate.allowance (Join.schedule n) :=
  SignedSAU.operational_audit.budget n

/-- Both accepted layers now concern the SAME task/assay and a proved native value. -/
theorem certificate_and_attained_repair (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    SignedSAU.Certificate (SignedSAU.profile ε) SignedSAU.witnessBridge SignedSAU.actualAnswer ∧
      (∀ n : Carrier, supplement (TangentEnergy.nativeVector n) = assayCoordinates n) ∧
      xi TangentEnergy.D (joint TangentEnergy.L supplement) = 0 ∧
      MinimumRepair.hiddenRank TangentEnergy.L.toLinearMap TangentEnergy.D.toLinearMap = 1 ∧
      (∀ n : Carrier, repairedReadout (observedAssay n) =
        SignedSAU.expectation SignedSAU.actualAnswer n) :=
  ⟨SignedSAU.certificate ε h0 h1,supplement_native_value,supplement_exact,
    hidden_rank_one,repaired_native_expectation⟩

/-! Controls use the same signed assay, not a different positivity surrogate. -/
theorem coherent_assay_coordinate : assayCoordinates Join.coherent 0 = -2 := by
  rw [assay_coordinate,SignedSAU.actual_answer_task,SignedSAU.task_values.1,classical_offset_value]
  norm_num

theorem classical_assay_coordinate : assayCoordinates Join.classical 0 = 0 := by
  rw [assay_coordinate,SignedSAU.actual_answer_task,SignedSAU.task_values.2,classical_offset_value]
  norm_num

theorem same_lower_different_assay :
    TangentEnergy.L (TangentEnergy.nativeVector Join.coherent) =
        TangentEnergy.L (TangentEnergy.nativeVector Join.classical) ∧
      assayCoordinates Join.coherent ≠ assayCoordinates Join.classical := by
  refine ⟨(lower_fibers _ _).mp SignedSAU.lower_pair_equal,?_⟩
  intro h
  have he := congrArg (fun z : Probe => z 0) h
  change assayCoordinates Join.coherent 0 = assayCoordinates Join.classical 0 at he
  rw [coherent_assay_coordinate,classical_assay_coordinate] at he
  norm_num at he

theorem no_zero_output_repair :
    xi TangentEnergy.D (joint TangentEnergy.L
      (0 : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin 0))) ≠ 0 := by
  intro hz
  have h := any_exact_repair_at_least_one
    (0 : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin 0)) hz
  omega

theorem zero_score_not_native_linear_return :
    ¬ ∀ n : Carrier, SignedSAU.expectation SignedSAU.zeroScoreAnswer n =
      classicalOffset + TangentEnergy.target (TangentEnergy.nativeVector n) := by
  intro h
  have he := h Join.classical
  rw [SignedSAU.zero_score_value,← task_affine_return,SignedSAU.task_values.2] at he
  norm_num at he

end SixBirdsQGGR.Process.SignedSAULinearRepair

#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.lower_fibers
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.assay_affine_return
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.supplement_native_value
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.supplement_exact
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.attained_one_scalar_minimum
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.observation_return
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.repaired_native_expectation
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.native_assay_audits
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.certificate_and_attained_repair
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.same_lower_different_assay
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.no_zero_output_repair
#print axioms SixBirdsQGGR.Process.SignedSAULinearRepair.zero_score_not_native_linear_return

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.SignedSAULinearRepair do throwError "P927 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.Carrier, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.Probe, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.classicalOffset, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.classical_offset_value, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.lower_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.task_affine_return, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.assay_affine_return, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.centered_target_return, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.supplement, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.assayCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.supplement_apply, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.supplement_native_value, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.assay_coordinate, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.supplement_exact, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.hidden_rank_one, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.any_exact_repair_at_least_one, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.attained_one_scalar_minimum, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.observedAssay, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.observation_return, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.repairedReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.repaired_native_task, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.repaired_native_expectation, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.native_assay_audits, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.complete_report_law, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.native_probability_table, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.native_assay_budget, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.certificate_and_attained_repair, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.coherent_assay_coordinate, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.classical_assay_coordinate, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.same_lower_different_assay, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.no_zero_output_repair, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAULinearRepair.zero_score_not_native_linear_return, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P927 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P927 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P927 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P927 unsafe/partial {n}"
    logInfo m!"P927_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P927 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P927 unexpected axiom {n}"
  logInfo m!"P927_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P927_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P927_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

