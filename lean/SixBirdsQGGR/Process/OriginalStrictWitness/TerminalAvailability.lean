import SixBirdsQGGR.Process.OriginalStrictWitness.NativeTerminalProbe

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalStrictWitness
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal
open Operational.History.Output

theorem context_schedule_actual (n:PositiveCarrier) (r:ProductFrame.Settings) :
 (context n r).schedule=⟨[.tomography r.1],[.tomography r.2.1],FinalTomography.protocol r.2.2⟩ := rfl

theorem tested_context_source_independent (n:PositiveCarrier) (r s:ProductFrame.Settings) :
 (context n r).preparation=(context n s).preparation := rfl

theorem context_resets_source (n:PositiveCarrier) (r:ProductFrame.Settings) :
 state (initialPublic (context n r).preparation)=n.val.val := source_state n.val

theorem context_full_output_return (n:PositiveCarrier) (r:ProductFrame.Settings) (a b f:Qubit) :
 processOutput (LocalFrame.instrument r.1 a) (LocalFrame.instrument r.2.1 b)
  (InstrumentTrees.branch (FinalTomography.protocol r.2.2) (FinalTomography.leaf r.2.2 f)
    (matrix n.val.val)) =
 output (context n r) (a,()) (b,()) (FinalTomography.leaf r.2.2 f) := by
 have he:=output_return (context n r) (a,()) (b,()) (FinalTomography.leaf r.2.2 f)
 have hm : selected (context n r) (FinalTomography.leaf r.2.2 f)=
  InstrumentTrees.branch (FinalTomography.protocol r.2.2) (FinalTomography.leaf r.2.2 f)
   (matrix n.val.val) := by
   change InstrumentTrees.branch _ _ (source n.val).seed=_
   rw [source_matrix]
   rfl
 change processOutput (TrustedLab.wordChoi [.tomography r.1] (a,()))
  (TrustedLab.wordChoi [.tomography r.2.1] (b,()))
  (selected (context n r) (FinalTomography.leaf r.2.2 f))=_ at he
 rw [hm,TrustedLab.singleton_choi,TrustedLab.singleton_choi,TrustedLab.tomography_choi,TrustedLab.tomography_choi] at he
 exact he

theorem all_reports_retained_nonnegative (n:PositiveCarrier) (r:ProductFrame.Settings)
 (a b f:Qubit) :
 (output (context n r) (a,()) (b,()) (FinalTomography.leaf r.2.2 f)).PosSemidef := output_positive _ _ _ _

theorem zero_report_has_zero_output (n:PositiveCarrier) (r:ProductFrame.Settings)
 (a b f:Qubit) (hz:contextMass n r a b f=0) :
 output (context n r) (a,()) (b,()) (FinalTomography.leaf r.2.2 f)=0 := zero_mass_output _ _ _ _ hz

theorem actual_terminal_signed_expectation (n:PositiveCarrier) :
 terminalProbe n=∑r:ProductFrame.Settings,CalibratedWitness.Assay.expectation n.val r := by
 rw [terminal_probe_statistic,CalibratedWitness.Assay.total_expectation]

theorem actual_witness_score_table (r:ProductFrame.Settings) (a b f:Qubit) :
 WitnessMeasurement.outcomeWeight r a b f=CalibratedWitness.Assay.score r (a,b,f) := rfl

theorem context_invocation_semantics (r:ProductFrame.Settings) :
 CalibratedWitness.Assay.contextProgram r=
  [.prepare,.left r.1,.right r.2.1,.final r.2.2,.readout] := rfl

theorem audit_carrier_dimension : Nominal.Join.package.auditEntries=[Fintype.card Wire] := by decide

theorem adopted_invocation_units : Nominal.Join.Funded.candidate.costUnit="declared apparatus invocations" := rfl

theorem complete_actual_probe_available (n:PositiveCarrier) :
 Nominal.Join.Funded.candidate.observable n=
 (∑r:ProductFrame.Settings,∑a:Qubit,∑b:Qubit,∑f:Qubit,
   CalibratedWitness.Assay.score r (a,b,f)*
    Operational.Experiments.mass (context n r) (a,()) (b,()) (FinalTomography.leaf r.2.2 f)) := by
 rw [terminal_probe_candidate]
 simp only [terminalProbe,actual_witness_score_table,contextMass]

end SixBirdsQGGR.Process.OriginalStrictWitness
