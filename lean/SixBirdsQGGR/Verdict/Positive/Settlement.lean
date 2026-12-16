import SixBirdsQGGR.Verdict.Positive.Rows
import SixBirdsQGGR.Integration.Stage4Gate

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Integration.Stage4Gate
universe uSource uIntervention

/-- Instantiate the two existing protocol families with a complete row
function. These proofs use the frozen observation models and make no
claim that either protocol has been performed in nature. -/
def calibrated_return :=
  Adequacy.actual_argument_delivery_with_assays.{uSource, uIntervention}
    allRowsEvidence_unconditional

def empirical_return :=
  Adequacy.empirical_argument_delivery_with_assays.{uSource, uIntervention}
    allRowsEvidence_unconditional

/-- Includes the three rejection controls and the independent theorem
that no row of this frozen table settles the physical question. -/
def stage4_return :=
  stage4_gate_delivery.{uSource, uIntervention} headlineShadowG

