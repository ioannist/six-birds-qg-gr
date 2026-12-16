import SixBirdsQGGR.Process.OriginalStrictWitness.CompiledAssayInventory
import SixBirdsQGGR.Process.OriginalStrictWitness.OriginalCanFailControls

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalStrictWitness
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal

/-- The same concrete debit ledger now indexes the actual compiled call list. -/
def compiledCallDebit (n:PositiveCarrier) (i:Fin (compiledBatchCalls n).length) :
 Fin CalibratedWitness.Assay.capacity :=
 Nominal.Join.Funded.debit
  (Fin.cast ((compiled_batch_cost n).trans Nominal.Join.Funded.invocation_count.symm) i)

theorem compiled_call_debit_injective (n:PositiveCarrier) : Function.Injective (compiledCallDebit n) := by
 intro i j he
 apply Fin.ext
 have hi:=Nominal.Join.Funded.debit_injective he
 exact congrArg (fun k:Fin Nominal.Join.Funded.invocations.length=>k.val) hi

theorem every_compiled_call_paid (n:PositiveCarrier) (i:Fin (compiledBatchCalls n).length) :
 compiledCallDebit n i∈Nominal.Join.Funded.debited := Nominal.Join.Funded.every_invocation_paid _

theorem actual_compiled_inventory_budget (n:PositiveCarrier) :
 (compiledBatchCalls n).length=Nominal.Join.Funded.debited.card ∧
 (compiledBatchCalls n).length≤Nominal.Join.Funded.candidate.allowance (Nominal.Join.schedule n) := by
 rw [compiled_batch_cost,Nominal.Join.Funded.debited_count]
 exact ⟨rfl,by change 20481≤32768;decide⟩

theorem source_preparation_positive (ψ:Sources.Target) (ρ:Sources.Control) (z:Unit) (c:Qubit) :
 0<geometry (Sources.prepare ψ ρ z).val c :=
 lt_of_le_of_ne (geometry_nonnegative _ _) (Ne.symm ((Sources.prepare ψ ρ z).property c))

/-- Original full strict-package endpoint on the declared positive common native
regime, with source/protocol/terminal expectation and actual-call budget returns. -/
theorem full_original_strict_package_native_landing :
 Nominal.Join.Funded.candidate.Certificate ∧ Nominal.Join.laws.Exact ∧
 (∀(ψ:Sources.Target)(ρ:Sources.Control)(z:Unit),
  (Sources.prepare ψ ρ z).val.val=state (initialPublic (inputPreparation ψ ρ))) ∧
 (∀n:PositiveCarrier,
  Nominal.Join.Funded.candidate.observable n=terminalProbe n ∧
  terminalProbe n=(WitnessModel.readout (positiveRepresent n).val).re ∧
  (compiledBatchCalls n).filterMap chargeCode=executedProgram ∧
  Nominal.Join.Funded.candidate.cost (Nominal.Join.schedule n)=(compiledBatchCalls n).length ∧
  (∀i:Fin (compiledBatchCalls n).length,compiledCallDebit n i∈Nominal.Join.Funded.debited) ∧
  (compiledBatchCalls n).length≤Nominal.Join.Funded.candidate.allowance (Nominal.Join.schedule n)) ∧
 (∀(n:PositiveCarrier)(r:ProductFrame.Settings),
  (∀a b f:Qubit,0≤contextMass n r a b f) ∧
  (∑a:Qubit,∑b:Qubit,∑f:Qubit,contextMass n r a b f)=1) ∧
 ¬FactorsOnImage (pair Nominal.Join.refinement Nominal.Join.schedule) terminalProbe := by
 refine ⟨original_strict_certificate,full_f51_return,prepared_input_state,?_,context_complete_reports,
  measured_q_schedule_nonfactor⟩
 intro n
 exact ⟨terminal_probe_candidate n,terminal_probe_trace n,compiled_batch_inventory n,
  candidate_cost_is_compiled_batch n,every_compiled_call_paid n,(actual_compiled_inventory_budget n).2⟩

theorem actual_runtime_original_context (n:PositiveCarrier) (r:ProductFrame.Settings) (a b f:Qubit) :
 Operational.Experiments.mass (compiledContext n r f).experiment
  (compiledLeftReport n r a f) (compiledRightReport n r b f) (compiledContext n r f).report=
 (MeasurementReturn.probability r a b f (positiveRepresent n).val).re := by
 rw [compiled_mass_return,context_mass_native_return]

theorem actual_runtime_zero_report (n:PositiveCarrier) (r:ProductFrame.Settings) (a b f:Qubit)
 (hz:contextMass n r a b f=0) :
 output (context n r) (a,()) (b,()) (FinalTomography.leaf r.2.2 f)=0 :=
 zero_report_has_zero_output n r a b f hz

/-- The measured canonical gap survives the actual original complete assay,
while the raw signed observable is not a probability. -/
theorem canonical_measured_strictness :
 terminalProbe Nominal.Join.coherent=-(1/16:ℝ) ∧ terminalProbe Nominal.Join.classical=31/16 ∧
 terminalProbe Nominal.Join.classical-terminalProbe Nominal.Join.coherent=2 ∧
 ¬0≤terminalProbe Nominal.Join.coherent := by
 obtain ⟨hc,hd,hg⟩:=actual_canonical_values
 exact ⟨hc,hd,hg,by rw [hc];norm_num⟩


theorem measured_probe_factors_join : Packages.FactorsOnImage positiveRepresent terminalProbe := by
 apply (Packages.factorsOnImage_iff_fiberConstant _ _).mpr
 intro n m he
 rw [terminal_probe_trace,terminal_probe_trace,he]

theorem underpaid_control : ¬Nominal.Join.Funded.unpaid.Certificate := Nominal.Join.Funded.unpaid_not_certificate

theorem fixed_target_fails_full_source_coverage (ψ:Sources.Target) :
 ¬Function.Surjective (fun p:Sources.Control×Unit=>Sources.prepare ψ p.1 p.2) :=
 Nominal.Join.Controls.fixed_target_not_surjective ψ

theorem fixed_control_fails_full_source_coverage (ρ:Sources.Control) :
 ¬Function.Surjective (fun p:Sources.Target×Unit=>Sources.prepare p.1 ρ p.2) :=
 Nominal.Join.Controls.fixed_control_not_surjective ρ

end SixBirdsQGGR.Process.OriginalStrictWitness
