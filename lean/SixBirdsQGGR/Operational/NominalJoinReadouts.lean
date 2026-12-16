import SixBirdsQGGR.Operational.CalibratedWitness

/-! Common-domain nominal join returns and a native measured strict witness.
The full nominal process is the richer join readout; its parent pair and named
dephasing refinement lose distinctions. The schedule is the actual canonical
initial preparation schedule, not a reconstruction of arbitrary histories. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join
open Process Packages

def quantumProjection (W : CMatrix Wire Wire) : QuantumTable := fun c P Q w v r o =>
  (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
    (LocalFrame.finalEffect r o) (conditionalComb W c)).re
def geometryProjection (W : CMatrix Wire Wire) : Qubit → ℝ := fun c => (sectorWeight W c).re

theorem quantum_projection (n : PositiveCarrier) :
    quantumProjection (positiveRepresent n).val=quantumParent n := by
  funext c P Q w v r o
  exact (quantum_return n.val c P Q w v r o).symm

theorem geometry_projection (n : PositiveCarrier) :
    geometryProjection (positiveRepresent n).val=geometryParent n := by
  funext c
  exact (congrArg Complex.re (geometry_parent_square n c)).symm

def refinement (n : PositiveCarrier) : CMatrix Wire Wire := dephase (positiveRepresent n).val

def dephased (n : PositiveCarrier) : PositiveCarrier :=
  ⟨dephaseNominal n.val,by intro c; rw [geometry_dephase]; exact n.property c⟩

theorem dephased_matrix (n : PositiveCarrier) : (positiveRepresent (dephased n)).val=refinement n :=
  dephase_nominal_matrix n.val

theorem quantum_refinement (n : PositiveCarrier) : quantumProjection (refinement n)=quantumParent n := by
  rw [← dephased_matrix,quantum_projection]
  exact quantum_dephase n.val

theorem geometry_refinement (n : PositiveCarrier) : geometryProjection (refinement n)=geometryParent n := by
  rw [← dephased_matrix,geometry_projection]
  exact geometry_dephase n.val

theorem refinement_common : CommonRefinement quantumParent geometryParent refinement :=
  ⟨fun W => (quantumProjection W,geometryProjection W),fun n =>
    Prod.ext (quantum_refinement n) (geometry_refinement n)⟩

theorem join_common : CommonRefinement quantumParent geometryParent positiveRepresent :=
  ⟨fun W => (quantumProjection W.val,geometryProjection W.val),fun n =>
    Prod.ext (quantum_projection n) (geometry_projection n)⟩

def schedule (n : PositiveCarrier) : Schedule := (initial (source n.val)).schedule

theorem canonical_schedule (n : PositiveCarrier) : schedule n=⟨[],[],.stop⟩ := rfl

def witness (n : PositiveCarrier) : ℝ := CalibratedWitness.statistic n.val.val

theorem witness_return (n : PositiveCarrier) :
    witness n=(WitnessModel.readout (positiveRepresent n).val).re := CalibratedWitness.statistic_nominal n

def referenceTarget : Sources.Target := ⟨WitnessModel.target,WitnessModel.target_normalized⟩
def coherentControl : Sources.Control := ⟨WitnessModel.control,by
  intro c
  rw [WitnessModel.control_entry]
  norm_num⟩
def classicalControl : Sources.Control := ⟨diagonalDensity WitnessModel.control,by
  intro c
  simpa only [diagonalDensity,diagonalControl,Matrix.diagonal_apply_eq] using coherentControl.property c⟩
def coherent : PositiveCarrier := Sources.prepare referenceTarget coherentControl ()
def classical : PositiveCarrier := Sources.prepare referenceTarget classicalControl ()

theorem coherent_matrix : (positiveRepresent coherent).val=WitnessModel.coherent :=
  congrArg Subtype.val (positive_realize_return _)

theorem classical_matrix : (positiveRepresent classical).val=WitnessModel.classical := by
  rw [show positiveRepresent classical=(Sources.data referenceTarget classicalControl).point from
    positive_realize_return _]
  exact (dephase_switch WitnessModel.target WitnessModel.control.matrix).symm

theorem same_quantum : quantumParent coherent=quantumParent classical :=
  Sources.quantum_noninterference _ _ _ _ _

theorem same_geometry : geometryParent coherent=geometryParent classical := by
  change geometryParent (Sources.prepare referenceTarget coherentControl ())=
    geometryParent (Sources.prepare referenceTarget classicalControl ())
  rw [Sources.geometry_prepare,Sources.geometry_prepare]
  funext c
  simp only [Sources.geometryReadout,coherentControl,classicalControl,diagonalDensity,diagonalControl,Matrix.diagonal_apply_eq]

theorem same_refinement : refinement coherent=refinement classical := by
  rw [refinement,refinement,coherent_matrix,classical_matrix]
  exact WitnessModel.equal_dephasing

theorem same_schedule : schedule coherent=schedule classical := rfl

theorem coherent_witness : witness coherent=-(1/16 : ℝ) := by
  rw [witness_return,coherent_matrix,WitnessModel.coherent_value]
  norm_num

theorem classical_witness : witness classical=31/16 := by
  rw [witness_return,classical_matrix,WitnessModel.classical_value]
  norm_num

theorem witness_gap : witness classical-witness coherent=2 := by
  rw [coherent_witness,classical_witness]
  norm_num

theorem witness_strict : StrictObservable quantumParent geometryParent witness := by
  apply (strict_iff_pair_split _ _ _).mpr
  refine ⟨coherent,classical,Prod.ext same_quantum same_geometry,?_⟩
  rw [coherent_witness,classical_witness]
  norm_num

theorem witness_not_refinement : ¬ FactorsOnImage refinement witness := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨coherent,classical,same_refinement,?_⟩
  rw [coherent_witness,classical_witness]
  norm_num

theorem witness_not_schedule : ¬ FactorsOnImage schedule witness := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨coherent,classical,same_schedule,?_⟩
  rw [coherent_witness,classical_witness]
  norm_num

theorem witness_not_refinement_schedule : ¬ FactorsOnImage (pair refinement schedule) witness := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨coherent,classical,Prod.ext same_refinement same_schedule,?_⟩
  rw [coherent_witness,classical_witness]
  norm_num

theorem witness_factors_join : FactorsOnImage positiveRepresent witness :=
  ⟨fun W => (WitnessModel.readout W.val.val).re,witness_return⟩

theorem parent_pair_not_injective : ¬ Function.Injective (pair quantumParent geometryParent) := by
  intro h
  have he := h (Prod.ext same_quantum same_geometry)
  have hw := congrArg witness he
  rw [coherent_witness,classical_witness] at hw
  norm_num at hw

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join
