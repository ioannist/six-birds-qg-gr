import SixBirdsQGGR.Process.Chronological.FixedEnvironment
import SixBirdsQGGR.Process.SubsystemReports

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation
variable {A:Type} [Fintype A] [DecidableEq A]

theorem conditional_signature (h:Reported Qubit Qubit A) (fallback a:A) :
 (ofFamily (conditional h fallback a)).signature=(h a).signature := by
 apply Subtype.ext
 rw [ofFamily_choi]
 exact SixBirdsQGGR.InstrumentEnvironment.conditionalKraus_choi _ _ _ _

/-- The chronology's decoded local operation is calibrated on the actual
Eq14--16 subsystem factors, including every complex complementary block. -/
theorem delocalized_calibration_return (h:Reported Qubit Qubit A) (fallback a:A)
 (X:CMatrix (TimeDelocalized.Physical Qubit) (TimeDelocalized.Physical Qubit)) :
 (TimeDelocalized.lift (ofFamily (conditional h fallback a))).output X=
 (TimeDelocalized.lift (h a)).output X :=
 (signature_eq_iff_output _ _).mp
  (TimeDelocalized.lift_signature_congr _ _ (conditional_signature h fallback a)) X

theorem decoded_local_output_return (h:Reported Qubit Qubit A) (fallback a:A)
 (X:CMatrix Qubit Qubit) :
 (ofFamily (conditional h fallback a)).output X=(h a).output X :=
 (signature_eq_iff_output _ _).mp (conditional_signature h fallback a) X

end SixBirdsQGGR.Process.Chronological.Fixed
