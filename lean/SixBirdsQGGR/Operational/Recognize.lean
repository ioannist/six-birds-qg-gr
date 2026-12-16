import SixBirdsQGGR.Operational.Carrier
import SixBirdsQGGR.Process.CalibratedReconstruction

/-! Representation explicitly by finite linear inversion of actual native
calibration probabilities. A fixed outcome column is a tomography interface,
not postselection or a declaration that other reports disappear. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Operational.History.TomographicInversion
open Process ProductFrame Experiments Experiments.Physical

def inversionMap : (Settings → ℝ) →ₗ[ℝ] CMatrix Wire Wire where
  toFun p i j := ∑ r : Settings,(8*coefficient (Matrix.single j i 1) r)*(p r : ℂ)
  map_add' p q := by
    ext i j
    simp only [Pi.add_apply,Complex.ofReal_add,mul_add,Finset.sum_add_distrib,Matrix.add_apply]
  map_smul' a p := by
    ext i j
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro r _
    ring

def invert (s : State) : CMatrix Wire Wire := inversionMap (fun r => CalibratedWitness.calibration s r 0 0 0)

theorem inversion_return (s : State) : invert s = Physical.matrix s := by
  have h := CalibratedObservation.reconstruct_real_return 0 0 (Physical.matrix s) (matrix_positive s)
  ext i j
  have he := congrArg (fun W : CMatrix Wire Wire => W i j) h
  simpa only [invert,inversionMap,LinearMap.coe_mk,AddHom.coe_mk,CalibratedWitness.calibration_return,
    CalibratedObservation.reconstructReal,CalibratedObservation.reconstruct,CalibratedObservation.reconstructZero,
    CalibratedObservation.decode,CalibratedObservation.decodeFirst,CalibratedObservation.decodeSecond,if_pos rfl] using he

theorem calibration_faithful (s t : State) :
    (∀ r : Settings,CalibratedWitness.calibration s r 0 0 0 = CalibratedWitness.calibration t r 0 0 0) ↔ s=t := by
  constructor
  · intro h
    apply Physical.matrix_injective
    rw [← inversion_return,← inversion_return]
    apply congrArg inversionMap
    funext r
    exact h r
  · rintro rfl r
    rfl

theorem nominal_inversion_return (n : Nominal.Carrier) : invert n.val = (Nominal.represent n).val := inversion_return n.val

theorem total_inversion_return (n : ContinuationDomains.TotalCarrier) :
    invert n.val = (ContinuationDomains.representTotal n).val := inversion_return n.val

theorem selected_inversion_return (s : State) : invert s = (recognizedRepresentation s).val := inversion_return s

def labelledInversion (x : PublicState) : Schedule × CMatrix Wire Wire := (x.schedule,invert (state x))

theorem labelled_inversion_return (x : PublicState) : labelledInversion x = (x.schedule,x.raw) := by
  rw [labelledInversion,inversion_return,Physical.matrix_state]

end SixBirdsQGGR.Operational.History.TomographicInversion
