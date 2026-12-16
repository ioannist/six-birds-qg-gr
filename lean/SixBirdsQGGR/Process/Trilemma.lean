import SixBirdsQGGR.Process.DeclaredCalibration
import SixBirdsQGGR.Process.AssignedCalibrationControls

/-! The cone/witness implication on actual declared-slot physical contexts.
The primitive source, channels, subsystem maps and device actions are supplied;
Calibration is required only on declared outcomes; F45 plus calibration of
their realizers is a proved sufficient condition. No cone or process-return
claim is a constructor field. Original-universe coverage remains explicit. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.AssignedTrilemma
open LocalOperation AssignedPorts Comb

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq E] [DecidableEq D]
  (P : Context A₀ A₁ B₀ B₁ F E D)
  (da : History Qubit Qubit → History A₀ A₁) (db : History Qubit Qubit → History B₀ B₁)

def probability (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  Matrix.trace (((LocalFrame.finalEffect r.2.2 f).submatrix P.finalPort P.finalPort)*
    physicalOutput P (da (frameReports r.1 a)) (db (frameReports r.2.1 b)))

def measured : ℂ := ∑ r : ProductFrame.Settings,
  ((8*(ProductFrame.coefficient WitnessModel.witness r).re:ℝ):ℂ)*probability P da db r 0 0 0

theorem probability_return (ha : DeclaredTrusted P.aIn P.aOut da)
    (hb : DeclaredTrusted P.bIn P.bOut db) (r : ProductFrame.Settings) (a b f : Qubit) :
    probability P da db r a b f=
      MeasurementReturn.probability r a b f (ControllerNetwork.matrix (compiled P)) := by
  rw [probability,event_device_born_return P da db (frameReports r.1 a)
    (frameReports r.2.1 b) (ha r.1 a) (hb r.2.1 b)]
  simp only [frame_signature,MeasurementReturn.probability]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]

theorem measured_return (ha : DeclaredTrusted P.aIn P.aOut da)
    (hb : DeclaredTrusted P.bIn P.bOut db) : measured P da db=
      MeasurementReturn.measured WitnessModel.witness (ControllerNetwork.matrix (compiled P)) := by
  simp only [measured,MeasurementReturn.measured,probability_return P da db ha hb]

theorem measured_nonnegative (ha : DeclaredTrusted P.aIn P.aOut da)
    (hb : DeclaredTrusted P.bIn P.bOut db) : 0 ≤ measured P da db := by
  rw [measured_return P da db ha hb]
  exact MeasurementReturn.measured_cone_bound _ (compiled_cone P)

theorem no_reference_witness (ha : DeclaredTrusted P.aIn P.aOut da)
    (hb : DeclaredTrusted P.bIn P.bOut db) : measured P da db≠-(1/16:ℂ) := by
  intro he
  have hp := measured_nonnegative P da db ha hb
  rw [he] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  norm_num [Complex.div_re] at hr

theorem f45_calibrated_no_reference (ha : SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality.LocalToDomain
      (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (da h).output))
    (hb : SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality.LocalToDomain
      (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (db h).output))
    (hca : DeclaredCalibratedRealizers P.aIn P.aOut da) (hcb : DeclaredCalibratedRealizers P.bIn P.bOut db) :
    measured P da db≠-(1/16:ℂ) :=
  no_reference_witness P da db
    ((declared_trusted_iff_calibrated _ _ _ ha).mpr hca)
    ((declared_trusted_iff_calibrated _ _ _ hb).mpr hcb)

end SixBirdsQGGR.Process.AssignedTrilemma
