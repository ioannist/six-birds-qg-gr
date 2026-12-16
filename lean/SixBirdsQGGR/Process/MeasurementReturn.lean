import SixBirdsQGGR.Process.ProductFrame
import SixBirdsQGGR.Process.LocalInstrument
import SixBirdsQGGR.Process.WitnessDualReturn

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.MeasurementReturn
open LocalFrame ProductFrame

 def probability (r : Settings) (a b c : Qubit) (W : CMatrix Wire Wire) : ℂ :=
  bornFinal (instrument r.1 a) (instrument r.2.1 b) (finalEffect r.2.2 c) W

 def measured (H W : CMatrix Wire Wire) : ℂ :=
  ∑ r : Settings, ((8*(coefficient H r).re : ℝ) : ℂ) * probability r 0 0 0 W

 theorem test_scaled (M N E : Choi) (a b c : ℂ) :
    test (a • M) (b • N) (c • E) = (a*b*c) • test M N E := by
  ext i j
  simp only [test_apply,Matrix.smul_apply,smul_eq_mul]
  ring

 theorem selected_return (r : Settings) (W : CMatrix Wire Wire) :
    probability r 0 0 0 W = (1/8 : ℂ) * Matrix.trace (primal r * W) := by
  rw [probability,born_return]
  simp only [instrument,LocalFrame.branch,finalEffect,ite_true]
  rw [test_scaled,Matrix.smul_mul,Matrix.trace_smul]
  norm_num [primal]

/-- A real linear statistic of legal selected outcomes, exactly on every W. -/
 theorem measured_return (H : CMatrix Wire Wire) (hH : H.IsHermitian) (W : CMatrix Wire Wire) :
    measured H W = Matrix.trace (H*W) := by
  rw [← statistic_return H W]
  apply Finset.sum_congr rfl
  intro r _
  rw [selected_return,born_return]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,coefficient_real H hH r,primal]
  ring

 theorem witness_hermitian : WitnessModel.witness.IsHermitian := by
  have hP : WitnessModel.projector.PosSemidef :=
    WitnessModel.coherent_positive.smul (by norm_num [Complex.nonneg_iff])
  exact ((Matrix.PosSemidef.one.smul (show 0 ≤ (63/64 : ℂ) by
    norm_num [Complex.nonneg_iff])).isHermitian).sub hP.isHermitian

 theorem witness_return (W : CMatrix Wire Wire) :
    measured WitnessModel.witness W = WitnessModel.readout W :=
  measured_return _ witness_hermitian W

 theorem measured_cone_bound (W : CMatrix Wire Wire) (hW : CausalCone W) :
    0 ≤ measured WitnessModel.witness W := by
  rw [witness_return]
  exact WitnessDualReturn.cone_bound W hW

 theorem measured_coherent : measured WitnessModel.witness WitnessModel.coherent = -(1/16 : ℂ) := by
  rw [witness_return,WitnessModel.coherent_value]

 theorem measured_classical : measured WitnessModel.witness WitnessModel.classical = 31/16 := by
  rw [witness_return,WitnessModel.classical_value]

 theorem test_positive (M N E : Choi) (hM : M.PosSemidef) (hN : N.PosSemidef) (hE : E.PosSemidef) :
    (test M N E).PosSemidef := by
  convert ((hM.kronecker hN).kronecker hE).submatrix
    (fun i : Wire => ((atA i,atB i),finalIndex i)) using 1

 theorem probability_nonnegative (r : Settings) (a b c : Qubit) (W : CMatrix Wire Wire)
    (hW : W.PosSemidef) : 0 ≤ probability r a b c W := by
  rw [probability,born_return]
  exact trace_psd_pairing _ _
    (test_positive _ _ _ (instrument_positive _ _) (instrument_positive _ _) (final_positive _ _)) hW

end SixBirdsQGGR.Process.MeasurementReturn
