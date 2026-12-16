import SixBirdsQGGR.Process.OriginalStrictWitness.StrictWitnessEndpoint
import SixBirdsQGGR.Process.Chronological.SubsystemBridge
import SixBirdsQGGR.Process.Chronological.ContinuationFactor
import SixBirdsQGGR.Operational.SamplerProtocolReturn

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalStrictWitness
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal Operational.History.Output

/-- Exact can-fail(v) carrier: the sixteen-dimensional AB process, including
positivity, trace-four, constraints and the actual ordered convex mixture. -/
theorem traced_final_causal_control (ψ:Qubit→ℂ) (hψ:Normalized ψ) (ρ:Density Qubit) :
 ReducedCausalSeparable (discardFinal (switch ψ ρ.matrix)) ∧
 discardFinal (switch ψ ρ.matrix)=
  (ρ.matrix 0 0).re • labAB ψ+(1-(ρ.matrix 0 0).re) • labBA ψ :=
 ⟨discarded_switch_causal_decomposition ψ hψ ρ,discardFinal_real_mixture ψ ρ⟩

/-- Every genuine reduced-carrier causal witness obeys its sign condition.
The original 64-dimensional S is never applied to the 16-dimensional trace. -/
theorem traced_final_no_negative_witness (ψ:Qubit→ℂ) (hψ:Normalized ψ) (ρ:Density Qubit)
 (f:CMatrix Lab Lab→ℝ) (hf:∀L:CMatrix Lab Lab,ReducedCausalSeparable L→0≤f L) :
 0≤f (discardFinal (switch ψ ρ.matrix)) := hf _ (discarded_switch_causal_decomposition ψ hψ ρ)

/-- Can-fail(ii): actual changed-alphabet fixed chronology and named fS map,
not an unchanged unknown-slot comb. Source/control arbitrary as in P91. -/
theorem changed_alphabet_named_witness_control (ψ:Qubit→ℂ) (ρ:Density Qubit) :
 Chronological.witnessFunctional (Chronological.Fixed.witnessBehavior ψ ρ.matrix)=
 WitnessModel.readout (switch ψ ρ.matrix) := Chronological.Fixed.named_fS_factor ψ ρ

theorem changed_subsystem_calibration_control {A:Type} [Fintype A] [DecidableEq A]
 (h:LocalOperation.Reported Qubit Qubit A) (fallback a:A)
 (X:CMatrix (TimeDelocalized.Physical Qubit) (TimeDelocalized.Physical Qubit)) :
 (TimeDelocalized.lift (LocalOperation.ofFamily (Chronological.Fixed.conditional h fallback a))).output X=
 (TimeDelocalized.lift (h a)).output X := Chronological.Fixed.delocalized_calibration_return h fallback a X

/-- Can-fail(vi): one constructed ordered behavior device family over ALL
original word/report alphabets, with its retained full output return. -/
theorem device_independent_all_words (ψ:Qubit→ℂ) (hψ:Normalized ψ) (ρ:Density Qubit)
 (P Q:List TrustedLab.Symbol) (w:TrustedLab.Outcomes P) (v:TrustedLab.Outcomes Q) :
 (CausalCompletion.DependentReports.wordSampler ψ hψ ρ).output P Q w v=
 processOutput (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) (switch ψ ρ.matrix) :=
 CausalCompletion.DependentReports.wordSampler_output ψ hψ ρ P Q w v

theorem device_independent_order_decomposition (ψ:Qubit→ℂ) (hψ:Normalized ψ) (ρ:Density Qubit)
 (P Q:List TrustedLab.Symbol) (w:TrustedLab.Outcomes P) (v:TrustedLab.Outcomes Q) :
 (CausalCompletion.DependentReports.wordSampler ψ hψ ρ).orderedMass true P Q w v +
 (CausalCompletion.DependentReports.wordSampler ψ hψ ρ).orderedMass false P Q w v =
 (CausalCompletion.DependentReports.wordSampler ψ hψ ρ).branchMass P Q w v :=
 rfl

theorem device_independent_complete_native (e:Experiment) (w:LeftReports e) (v:RightReports e)
 (l:FinalReports e) :
 ProtocolTransport.samplerTree ⟨e.preparation,e.schedule.left,e.schedule.right⟩ w v e.schedule.final l=
 output e w v l := ProtocolTransport.sampler_every_native_experiment e w v l

/-- All six frozen controls have their actual declared scope: literal singleton,
changed subsystem alphabet, diagonal, imaginary, traced final and DI relaxation. -/
theorem original_can_fail_control_packet :
 (∀(c:Qubit)(f:State→ℝ),Packages.FactorsOnImage (SingleAlphabet.singleQ c)
   (fun n=>f (SingleAlphabet.nativeState c n))) ∧
 (∀(ψ:Qubit→ℂ)(ρ:Density Qubit),
   Chronological.witnessFunctional (Chronological.Fixed.witnessBehavior ψ ρ.matrix)=
    WitnessModel.readout (switch ψ ρ.matrix)) ∧
 (∀(ψ:Qubit→ℂ)(ρ:Density Qubit),diagonalControl ρ.matrix=ρ.matrix→
   WitnessMeasurement.measured (switch ψ ρ.matrix)-WitnessMeasurement.measured (dephase (switch ψ ρ.matrix))=0) ∧
 (WitnessModel.readout (switch WitnessModel.target WitnessModel.imaginaryControl.matrix)=
   WitnessModel.readout (dephase (switch WitnessModel.target WitnessModel.imaginaryControl.matrix))) ∧
 (∀(ψ:Qubit→ℂ)(hψ:Normalized ψ)(ρ:Density Qubit),ReducedCausalSeparable (discardFinal (switch ψ ρ.matrix))) ∧
 (∀(e:Experiment)(w:LeftReports e)(v:RightReports e)(l:FinalReports e),
  ProtocolTransport.samplerTree ⟨e.preparation,e.schedule.left,e.schedule.right⟩ w v e.schedule.final l=output e w v l) :=
 ⟨fun c f=>SingleAlphabet.every_observable_factors_literal_parent c f,
 changed_alphabet_named_witness_control,
 fun ψ ρ hρ=>SingleSectorControls.diagonal_witness_gap_zero ψ ρ hρ,
 WitnessModel.imaginary_zero_gap,discarded_switch_causal_decomposition,device_independent_complete_native⟩

end SixBirdsQGGR.Process.OriginalStrictWitness
