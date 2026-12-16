import SixBirdsQGGR.Process.OriginalStrictWitness.PackageOperationalBridge
import SixBirdsQGGR.Process.SingleAlphabet

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalStrictWitness
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal

/-- The original certificate is a proved property of fully constructed data;
its probe is now returned to the actual terminal context family. -/
theorem original_strict_certificate : Nominal.Join.Funded.candidate.Certificate := Nominal.Join.Funded.certificate

theorem measured_strict_package :
 Nominal.Join.Funded.candidate.package.PackageJoin ∧
 Nominal.Join.Funded.candidate.sources.Independent Nominal.Join.Funded.candidate.package.qA
  Nominal.Join.Funded.candidate.package.qB ∧
 Nominal.Join.Funded.candidate.BudgetPaid ∧
 (∀n:PositiveCarrier,Nominal.Join.Funded.candidate.observable n=terminalProbe n) ∧
 StrictObservable quantumParent geometryParent terminalProbe ∧
 ¬FactorsOnImage Nominal.Join.refinement terminalProbe ∧
 ¬FactorsOnImage Nominal.Join.schedule terminalProbe := by
 have hf : terminalProbe=Nominal.Join.witness := by
  funext n
  exact terminal_probe_statistic n
 rw [hf]
 exact ⟨Nominal.Join.package_join,Sources.independent,Nominal.Join.Funded.budget_paid,
  Nominal.Join.Funded.observable_return,Nominal.Join.witness_strict,
  Nominal.Join.witness_not_refinement,Nominal.Join.witness_not_schedule⟩

theorem measured_q_schedule_nonfactor :
 ¬FactorsOnImage (pair Nominal.Join.refinement Nominal.Join.schedule) terminalProbe := by
 have hf : terminalProbe=Nominal.Join.witness := by
  funext n
  exact terminal_probe_statistic n
 rw [hf]
 exact Nominal.Join.witness_not_refinement_schedule

theorem actual_canonical_values :
 terminalProbe Nominal.Join.coherent=-(1/16:ℝ) ∧ terminalProbe Nominal.Join.classical=31/16 ∧
 terminalProbe Nominal.Join.classical-terminalProbe Nominal.Join.coherent=2 := by
 have hf : terminalProbe=Nominal.Join.witness := by
  funext n
  exact terminal_probe_statistic n
 rw [hf]
 exact ⟨Nominal.Join.coherent_witness,Nominal.Join.classical_witness,Nominal.Join.witness_gap⟩

theorem actual_cone_bound (n:PositiveCarrier) (hn:CausalCone (matrix n.val.val)) : 0≤terminalProbe n := by
 rw [terminal_probe_statistic]
 exact CalibratedWitness.statistic_cone_bound _ hn

theorem universal_exact_ldl_cone_return :
 (((63/64:ℂ) • (1:CMatrix Wire Wire)-orderedProjectionAB WitnessModel.projector).PosSemidef) ∧
 (((63/64:ℂ) • (1:CMatrix Wire Wire)-orderedProjectionBA WitnessModel.projector).PosSemidef) ∧
 (∀X:CMatrix Wire Wire,CausalCone X→0≤WitnessModel.readout X) :=
 ⟨WitnessDualReturn.dualAB_positive,WitnessDualReturn.dualBA_positive,WitnessDualReturn.cone_bound⟩

theorem imaginary_control_has_zero_gap :
 WitnessModel.imaginaryControl.matrix 0 1≠0 ∧
 WitnessModel.readout (switch WitnessModel.target WitnessModel.imaginaryControl.matrix)=
 WitnessModel.readout (dephase (switch WitnessModel.target WitnessModel.imaginaryControl.matrix)) :=
 ⟨WitnessModel.imaginary_control_has_coherence,WitnessModel.imaginary_zero_gap⟩

theorem diagonal_native_gap_control (ψ:Qubit→ℂ) (ρ:Density Qubit) (hρ:diagonalControl ρ.matrix=ρ.matrix) :
 WitnessMeasurement.measured (switch ψ ρ.matrix)-WitnessMeasurement.measured (dephase (switch ψ ρ.matrix))=0 ∧
 0≤WitnessMeasurement.measured (switch ψ ρ.matrix) :=
 ⟨SingleSectorControls.diagonal_witness_gap_zero ψ ρ hρ,SingleSectorControls.diagonal_witness_nonnegative ψ ρ hρ⟩

theorem literal_single_alphabet_control {α:Type} (c:Qubit) (f:State→α) :
 Fintype.card (InstrumentTrees.Leaves SingleAlphabet.oneLabelTree)=1 ∧
 Packages.FactorsOnImage (SingleAlphabet.singleQ c) (fun n=>f (SingleAlphabet.nativeState c n)) :=
 ⟨SingleAlphabet.one_label_card,SingleAlphabet.every_observable_factors_literal_parent c f⟩

theorem weighted_absent_branch_control (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c) :
 geometry (SingleSectorControls.native ψ hψ c) d=0 ∧
 quantumMatrix (SingleSectorControls.native ψ hψ c) d=0 ∧
 (∀P Q w v r o,quantum (SingleSectorControls.native ψ hψ c) d P Q w v r o=0) := by
 refine ⟨SingleSectorControls.native_geometry_absent ψ hψ c d hd,?_,
  SingleSectorControls.native_absent_quantum_zero ψ hψ c d hd⟩
 rw [SingleSectorControls.native_quantum_matrix,if_neg hd]

/-- The positive common regime carries the strict package; declared future
words and leaves return on Physical.State through the separate P87 bridge. -/
theorem original_L3_witness_endpoint :
 Nominal.Join.Funded.candidate.Certificate ∧
 (∀n:PositiveCarrier,Nominal.Join.Funded.candidate.observable n=terminalProbe n ∧
  terminalProbe n=(WitnessModel.readout (positiveRepresent n).val).re) ∧
 (∀n:PositiveCarrier,∀r:ProductFrame.Settings,
  (∀a b f:Qubit,0≤contextMass n r a b f) ∧
  (∑a:Qubit,∑b:Qubit,∑f:Qubit,contextMass n r a b f)=1) ∧
 (∀s:Schedule,Nominal.Join.Funded.candidate.cost s=executedProgram.length ∧
  Nominal.Join.Funded.candidate.paid s=executedProgram.length ∧
  Nominal.Join.Funded.candidate.allowance s=32768) ∧
 (∀n:PositiveCarrier,matrix (dephasePhysical n.val.val)=Nominal.Join.refinement n) ∧
 (¬FactorsOnImage (pair Nominal.Join.refinement Nominal.Join.schedule) terminalProbe) := by
 exact ⟨original_strict_certificate,fun n=>⟨terminal_probe_candidate n,terminal_probe_trace n⟩,
  context_complete_reports,fun s=>⟨actual_cost_return s,paid_inventory_exact s,allowance_returns s⟩,
  named_q_native,measured_q_schedule_nonfactor⟩

end SixBirdsQGGR.Process.OriginalStrictWitness
