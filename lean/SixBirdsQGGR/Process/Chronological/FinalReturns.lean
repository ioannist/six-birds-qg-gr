import SixBirdsQGGR.Process.Chronological.PublicCircuit
import SixBirdsQGGR.Process.Chronological.FixedReturns

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation Operational.History.Output Operational.TrustedLab
variable {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem retained_public_register_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (p q:Final×A×B) :
 publicRegister h g fallback (targetOuter ψ ⊗ₖ ρ.matrix) p q =
 if p.2=q.2 then processOutput (h p.2.1).signature.val (g p.2.2).signature.val
  (switch ψ ρ.matrix) p.1 q.1 else 0 := by
 simp only [publicRegister,qprime_density_return]

theorem zero_report_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (a:A) (b:B) (ha:(h a).signature.val=0) :
 qprime h g fallback (targetOuter ψ ⊗ₖ ρ.matrix) a b=0 := by
 rw [qprime_density_return,ha]
 ext p q
 simp [processOutput,labTest]

theorem all_word_circuits_complete (P Q:List Symbol) :
 (physicalCircuit (wordReports P) (wordReports Q) (wordFallback P)).complete :=
 physical_circuit_complete _ _ _ (word_reports_complete P) (word_reports_complete Q)

theorem all_word_report_total (P Q:List Symbol) (X:CMatrix Final Final) :
 Matrix.trace (∑w:Outcomes P,∑v:Outcomes Q,
  qprime (wordReports P) (wordReports Q) (wordFallback P) X w v)=Matrix.trace X :=
 public_report_normalized _ _ _ (word_reports_complete P) (word_reports_complete Q) X

theorem witness_complete_law (ψ:Qubit→ℂ) (hψ:Normalized ψ) (ρ:Density Qubit) (r:ProductFrame.Settings) :
 (∑a,∑b,∑f,witnessBehavior ψ ρ.matrix r a b f)=1 := by
 simp only [witness_behavior_return]
 exact MeasurementReturn.probability_normalized r ψ hψ ρ

theorem actual_negative_witness :
 witnessFunctional (witnessBehavior WitnessModel.target WitnessModel.control.matrix)=-(1/16:ℂ) := by
 rw [named_fS_factor]
 exact WitnessModel.coherent_value

/-- A fixed primitive chronology does not supply an original unknown-slot comb. -/
theorem not_original_causal_cone :
 ¬∃W:CMatrix Wire Wire,CausalCone W ∧ ∀r:ProductFrame.Settings,∀a b f:Qubit,
  MeasurementReturn.probability r a b f W =
   witnessBehavior WitnessModel.target WitnessModel.control.matrix r a b f := by
 rintro ⟨W,hW,he⟩
 have hm : WitnessMeasurement.measured W =
  witnessFunctional (witnessBehavior WitnessModel.target WitnessModel.control.matrix) := by
   simp only [WitnessMeasurement.measured,witnessFunctional,he]
 have hn := (Complex.nonneg_iff.mp (MeasurementReturn.measured_cone_bound W hW)).1
 rw [← WitnessMeasurement.measured_selected,hm,actual_negative_witness] at hn
 norm_num at hn

end SixBirdsQGGR.Process.Chronological.Fixed
