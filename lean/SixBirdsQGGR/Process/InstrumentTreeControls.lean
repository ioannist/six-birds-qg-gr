import SixBirdsQGGR.Operational.HistoryInstrumentTrees
import SixBirdsQGGR.Process.RecombinationReadout
import SixBirdsQGGR.Process.FinalInstrumentControls

/-! A genuinely report-dependent tree. Measuring the flag and applying H
only after report zero differs from discarding the report and always applying
H. These are operational laboratory probabilities, not global trace weights. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.InstrumentTrees
open FinalOperations Operational.History.Output

def oneReport (C : KrausChannel Final) : Instrument where
  reports := 1
  noise := C.count
  operator _ r := C.operator r
  complete := by simpa using C.complete

def channelProtocol (C : KrausChannel Final) : Protocol := .step (oneReport C) (fun _ => .stop)

theorem channel_protocol_total (C : KrausChannel Final) (W : CMatrix Wire Wire) :
    total (channelProtocol C) W = FinalOperations.apply C.operator W := by
  rw [channelProtocol,total_step]
  simp only [total_stop]
  change (∑ o : Fin 1, FinalOperations.apply (fun r => C.operator r) W) = _
  simp

def selectiveH : Protocol := .step computationalInstrument
  (fun o => if o = (0 : Qubit) then channelProtocol Recombination.channel else .stop)

theorem selective_h_total (W : CMatrix Wire Wire) :
    total selectiveH W = Recombination.update (sectorBlock W 0) + sectorBlock W 1 := by
  rw [selectiveH,total_step]
  change (∑ o : Qubit, total (if o=0 then channelProtocol Recombination.channel else .stop)
    (computationalInstrument.branch o W)) = _
  simp only [Fin.sum_univ_two,ite_true,show (1 : Qubit) ≠ 0 by decide,ite_false,
    total_stop,channel_protocol_total,computational_branch]
  rfl

theorem selective_h_output (M N : Choi) (W : CMatrix Wire Wire) :
    processOutput M N (total selectiveH W) =
      evolve Recombination.channel.operator (evolve (fun _ : Unit => sectorEffect 0)
        (processOutput M N W)) +
      evolve (fun _ : Unit => sectorEffect 1) (processOutput M N W) := by
  have he := selective_h_total W
  have hs : Recombination.update (sectorBlock W 0) + sectorBlock W 1 =
      ∑ o : Qubit, if o=0 then Recombination.update (sectorBlock W 0) else sectorBlock W 1 := by
    simp [Fin.sum_univ_two]
  rw [he,hs,process_output_sum_process]
  simp only [Fin.sum_univ_two,ite_true,show (1 : Qubit) ≠ 0 by decide,ite_false]
  simp_rw [← sector_apply]
  rw [show Recombination.update (FinalOperations.apply (fun _ : Unit => sectorEffect 0) W) =
    FinalOperations.apply Recombination.channel.operator
      (FinalOperations.apply (fun _ : Unit => sectorEffect 0) W) from rfl,
    process_output_update,process_output_update,process_output_update]

theorem selective_h_probability :
    bornFinal identityChoi identityChoi (sectorEffect 0) (total selectiveH WitnessModel.coherent) = 1/4 := by
  rw [process_output_pairing,selective_h_output]
  have hi : processOutput identityChoi identityChoi WitnessModel.coherent =
      targetOuter WitnessModel.target ⊗ₖ WitnessModel.control.matrix := by
    have hm := Operational.History.matrix_from_hermitian WitnessModel.control.matrix
      WitnessModel.control.positive.isHermitian
    simpa only [WitnessModel.coherent,hm] using
      identity_output (Operational.History.fromMatrix WitnessModel.control.matrix) WitnessModel.target
  rw [hi]
  have hh (X : Raw) : evolve Recombination.channel.operator X =
      Recombination.finalH * X * Recombination.finalH.conjTranspose := by
    rw [evolve_return]
    simp [Recombination.channel,KrausChannel.ofIsometry,krausMap]
  rw [hh]
  apply Complex.ext <;>
    norm_num [evolve,Recombination.channel,KrausChannel.ofIsometry,Recombination.finalH,
      Recombination.hadamard,sectorEffect,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Matrix.diagonal_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type,
      Fin.sum_univ_one,Fin.sum_univ_two,targetOuter,WitnessModel.target,WitnessModel.control_entry,
      Complex.mul_re,Complex.mul_im] <;>
      nlinarith [Operational.History.Wiring.quarter_scale_squared]

theorem erase_report_probability :
    bornFinal identityChoi identityChoi (sectorEffect 0)
      (Recombination.update (computationalInstrument.total WitnessModel.coherent)) = 1/2 := by
  rw [computational_total]
  exact Recombination.classical_future_half

theorem adaptation_changes_readout :
    total selectiveH WitnessModel.coherent ≠
      Recombination.update (computationalInstrument.total WitnessModel.coherent) := by
  intro he
  have h := congrArg (bornFinal identityChoi identityChoi (sectorEffect 0)) he
  rw [selective_h_probability,erase_report_probability] at h
  norm_num at h

theorem selective_h_valid : ProjectorValid (total selectiveH WitnessModel.coherent) :=
  total_projector_valid _ _ (Continuation.reachable_projector_valid _ Recombination.coherent_reachable)

theorem selected_leaf_not_normalized :
    ¬ ProjectorValid (branch (.step computationalInstrument (fun _ => .stop))
      ⟨(0 : Qubit),()⟩ WitnessModel.coherent) := by
  rw [branch_step,branch_stop]
  exact selected_not_normalized

end SixBirdsQGGR.Process.InstrumentTrees
