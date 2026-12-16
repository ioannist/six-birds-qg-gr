import SixBirdsQGGR.Process.WitnessBlockPositive
import SixBirdsQGGR.Process.WitnessIndices
import SixBirdsQGGR.Process.WitnessControls

/-! Concrete full-carrier certificates for the two actual ordered projections.
Rational entries are returned to complex matrices by proved ring/projection
identities. No PSD certificate, external axiom or native decision oracle is an
input to the exported universal witness theorem. -/
noncomputable section
open scoped ComplexOrder
namespace SixBirdsQGGR.Process.WitnessDualReturn
open WitnessBlockData WitnessIndices WitnessBlocks

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem dualAB_entries (i : Wire) : ∀ j : Wire,
    RationalProcess.dualAB i j = assembledAB i j := by
  rcases i with ⟨a,b,c,d,e,f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> decide +kernel

theorem dualBA_entries (i : Wire) : ∀ j : Wire,
    RationalProcess.dualBA i j = assembledBA i j := by
  rcases i with ⟨a,b,c,d,e,f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> decide +kernel

theorem dualAB_assembled : RationalProcess.dualAB = assembledAB :=
  Matrix.ext dualAB_entries

theorem dualBA_assembled : RationalProcess.dualBA = assembledBA :=
  Matrix.ext dualBA_entries

theorem rational_dualAB_positive : (RationalProcess.cast RationalProcess.dualAB).PosSemidef := by
  rw [dualAB_assembled, assembledAB_blocks]
  exact blocksAB_positive.submatrix indexAB

theorem rational_dualBA_positive : (RationalProcess.cast RationalProcess.dualBA).PosSemidef := by
  rw [dualBA_assembled, assembledBA_blocks]
  exact blocksBA_positive.submatrix indexBA

theorem dualAB_positive :
    ((63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionAB WitnessModel.projector).PosSemidef := by
  rw [← RationalProcess.cast_dualAB]
  exact rational_dualAB_positive

theorem dualBA_positive :
    ((63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionBA WitnessModel.projector).PosSemidef := by
  rw [← RationalProcess.cast_dualBA]
  exact rational_dualBA_positive

/-- All unnormalized complex PSD two-order sums on the full six-qubit carrier. -/
theorem cone_bound (X : CMatrix Wire Wire) (hX : CausalCone X) :
    0 ≤ WitnessModel.readout X :=
  WitnessModel.reference_cone_bound dualAB_positive dualBA_positive X hX

theorem coherent_not_in_cone : ¬ CausalCone WitnessModel.coherent :=
  WitnessModel.reference_not_in_cone dualAB_positive dualBA_positive

end SixBirdsQGGR.Process.WitnessDualReturn
