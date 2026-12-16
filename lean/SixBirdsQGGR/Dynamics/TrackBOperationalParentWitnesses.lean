import SixBirdsQGGR.Operational.L0.TotalDomain
import SixBirdsQGGR.Dynamics.TrackBFullMatrixParents

/-!
SOURCE ONLY. Separate full native operational-parent witnesses, on the actual
generated TotalCarrier, under the existing complete H channel. A legal complete
tomography context gives its actual context normalizer and reported event.
No all-context identification with fixed conditional matrices is assumed.
-/

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker

namespace SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses
open Process Process.Recombination Operational.History
open Operational.Experiments Operational.Experiments.Physical
open Operational.TrustedLab TrackBFullMatrixParents

/-- Every existing singleton tomography word is complete, with total Choi
(1/2)I. Its hidden Kraus labels remain summed inside the reported outcomes. -/
theorem tomography_word_total (r : LocalFrame.Setting) :
    (∑ w : Outcomes [.tomography r], wordChoi [.tomography r] w) =
      (1/2 : ℂ) • (1 : Choi) := by
  calc
    _ = ∑ o : Qubit, LocalFrame.instrument r o := by
      change (∑ w : Qubit × Unit, wordChoi [.tomography r] w) = _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro o _
      change (∑ _ : Unit, wordChoi [.tomography r] (o,())) = _
      simp only [Finset.univ_unique, Finset.sum_singleton,
        singleton_choi, tomography_choi]
    _ = _ := LocalFrame.instrument_total r

theorem plain_identity_test :
    ProductFrame.test (1 : Choi) 1 1 = (1 : CMatrix Wire Wire) := by
  ext i j
  simp only [ProductFrame.test_apply, Matrix.one_apply]
  simp only [ProductFrame.wire_eq_iff]
  by_cases ha : ProductFrame.atA i = ProductFrame.atA j <;>
    by_cases hb : ProductFrame.atB i = ProductFrame.atB j <;>
    by_cases hf : finalIndex i = finalIndex j <;> simp [ha,hb,hf]

/-- Here the laboratory Choi matrices are ordinary matrix identities;
they are not the identity-channel Choi matrices. -/
theorem born_plain_identities (W : CMatrix Wire Wire) :
    born (1 : Choi) 1 W = Matrix.trace W := by
  change bornFinal (1 : Choi) 1 1 W = _
  rw [ProductFrame.born_return, plain_identity_test, Matrix.one_mul]

theorem depolarizing_sector_trace (W : CMatrix Wire Wire) (c : Qubit) :
    bornFinal ((1/2 : ℂ) • (1 : Choi)) ((1/2 : ℂ) • (1 : Choi))
      (sectorEffect c) W = sectorWeight W c := by
  have ht : ProductFrame.test ((1/2 : ℂ) • (1 : Choi))
      ((1/2 : ℂ) • (1 : Choi)) (sectorEffect c) =
      (1/4 : ℂ) • ProductFrame.test (1 : Choi) 1 (sectorEffect c) := by
    have h := MeasurementReturn.test_scaled (1 : Choi) 1 (sectorEffect c)
      (1/2 : ℂ) (1/2 : ℂ) 1
    norm_num at h
    exact h
  rw [ProductFrame.born_return, ht, Matrix.smul_mul, Matrix.trace_smul,
    ← ProductFrame.born_return, bornFinal_sector, born_plain_identities,
    sectorWeight]
  simp only [smul_eq_mul]
  ring

/-- Exact native flag denominator for the declared complete calibration
context; arbitrary state, flag and all three calibration settings. -/
theorem tomography_normalizer (s : State) (c : Qubit)
    (rA rB rF : LocalFrame.Setting) :
    ContinuationReadouts.normalizer s c [.tomography rA] [.tomography rB] rF =
      (sectorWeight (Physical.matrix s) c).re := by
  rw [ContinuationReadouts.normalizer_return,
    ContinuationReadouts.process_normalizer_formula,
    tomography_word_total, tomography_word_total, depolarizing_sector_trace]

theorem zero_projector :
    LocalFrame.projector 0 = Matrix.single (0,0) (0,0) (1 : ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [LocalFrame.projector, LocalFrame.weight, LocalFrame.vector,
      LocalFrame.coordinate, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec, Matrix.single_apply]

theorem zero_primal :
    ProductFrame.primal (0,0,0) = Matrix.single zeroIndex zeroIndex (1 : ℂ) := by
  ext i j
  simp only [ProductFrame.primal, ProductFrame.test_apply, zero_projector,
    Matrix.single_apply]
  simp only [ProductFrame.wire_eq_iff zeroIndex i, ProductFrame.wire_eq_iff zeroIndex j]
  change
    (if (0,0) = ProductFrame.atA i ∧ (0,0) = ProductFrame.atA j then
      (1 : ℂ) else 0) *
    (if (0,0) = ProductFrame.atB i ∧ (0,0) = ProductFrame.atB j then
      (1 : ℂ) else 0) *
    (if (0,0) = finalIndex i ∧ (0,0) = finalIndex j then
      (1 : ℂ) else 0) =
    if ((0,0) = ProductFrame.atA i ∧ (0,0) = ProductFrame.atB i ∧
        (0,0) = finalIndex i) ∧
      ((0,0) = ProductFrame.atA j ∧ (0,0) = ProductFrame.atB j ∧
        (0,0) = finalIndex j) then 1 else 0
  have hlogic :
      (((0,0) = finalIndex i ∧ (0,0) = finalIndex j) ∧
        (((0,0) = ProductFrame.atB i ∧ (0,0) = ProductFrame.atB j) ∧
          ((0,0) = ProductFrame.atA i ∧ (0,0) = ProductFrame.atA j))) ↔
      (((0,0) = ProductFrame.atA i ∧ (0,0) = ProductFrame.atB i ∧
          (0,0) = finalIndex i) ∧
        ((0,0) = ProductFrame.atA j ∧ (0,0) = ProductFrame.atB j ∧
          (0,0) = finalIndex j)) := by
    tauto
  simp only [mul_ite, mul_zero, mul_one]
  simp only [← ite_and]
  simp only [hlogic]

/-- A legal reported product-frame event, on every matrix, reads exactly
one eighth of the original all-zero matrix entry. -/
theorem selected_zero_entry (W : CMatrix Wire Wire) :
    MeasurementReturn.probability (0,0,0) 0 0 0 W =
      (1/8 : ℂ) * W zeroIndex zeroIndex := by
  rw [MeasurementReturn.selected_return, zero_primal, Matrix.trace_single_mul]
  simp

theorem sectorBlock_zero_entry (W : CMatrix Wire Wire) :
    sectorBlock W 0 zeroIndex zeroIndex = W zeroIndex zeroIndex := by
  change (if (0 : Qubit) = 0 ∧ (0 : Qubit) = 0 then
    W zeroIndex zeroIndex else 0) = _
  simp

/-- This is an actual native reported event after flag selection, with the
declared singleton local words and existing final tomography instrument. -/
theorem weighted_zero_calibration (s : State) (c : Qubit) :
    ContinuationReadouts.weighted s c [.tomography 0] [.tomography 0]
      (0,()) (0,()) 0 0 =
      ((1/8 : ℂ) * sectorBlock (Physical.matrix s) c zeroIndex zeroIndex).re := by
  rw [ContinuationReadouts.weighted_return]
  change (bornFinal (wordChoi [.tomography 0] (0,()))
    (wordChoi [.tomography 0] (0,())) (LocalFrame.finalEffect 0 0)
    (sectorBlock (Physical.matrix s) c)).re = _
  simp only [singleton_choi, tomography_choi]
  change (MeasurementReturn.probability (0,0,0) 0 0 0
    (sectorBlock (Physical.matrix s) c)).re = _
  rw [selected_zero_entry]

/-- One declared context's conditional event, including the unchanged real
division-by-zero convention. No identification of whole parent tables. -/
theorem quantum_zero_calibration (s : State) (c : Qubit) :
    ContinuationReadouts.quantum s c [.tomography 0] [.tomography 0]
      (0,()) (0,()) 0 0 =
      ((1/8 : ℂ) * sectorBlock (Physical.matrix s) c zeroIndex zeroIndex).re /
        (sectorWeight (Physical.matrix s) c).re := by
  rw [ContinuationReadouts.quantum, weighted_zero_calibration, tomography_normalizer]

theorem empty_word_total :
    (∑ w : Outcomes [], wordChoi [] w) = identityChoi := by
  have he : (∑ w : Outcomes [], wordChoi [] w) =
      Wiring.singleChoi (1 : CMatrix Qubit Qubit) := by
    change (∑ _ : Unit, Wiring.singleChoi (1 : CMatrix Qubit Qubit)) = _
    simp
  rw [he]
  ext ⟨a,x⟩ ⟨b,y⟩
  fin_cases a <;> fin_cases x <;> fin_cases b <;> fin_cases y <;>
    norm_num [Wiring.singleChoi, sourceChoi_entry, identityChoi,
      Matrix.vecMulVec, Matrix.one_apply]

theorem geometry_empty_context (s : State) (c : Qubit) :
    ContinuationReadouts.geometry s c =
      (bornFinal identityChoi identityChoi (sectorEffect c) (Physical.matrix s)).re := by
  rw [ContinuationReadouts.geometry, ContinuationReadouts.normalizer_return,
    ContinuationReadouts.process_normalizer_formula, empty_word_total]

/-- Actual generated preparation, using the native canonical density
preparation theorem behind Preparation.ofDensity; no matrix-input carrier. -/
def preparedPoint (rho : Density Qubit) : ContinuationDomains.TotalCarrier := by
  let p := Operational.Experiments.Preparation.ofDensity rho
    WitnessModel.target WitnessModel.target_normalized
  exact ⟨Physical.state (ContinuationDomains.preparedTotal p []),p,[],rfl⟩

theorem preparedPoint_matrix (rho : Density Qubit) :
    Physical.matrix (preparedPoint rho).val = switch WitnessModel.target rho.matrix := by
  change (ContinuationDomains.preparedTotal
    (Operational.Experiments.Preparation.ofDensity rho WitnessModel.target
      WitnessModel.target_normalized) []).raw = _
  rw [ContinuationDomains.prepared_total_raw, Continuation.run_nil]
  change switch WitnessModel.target
    (Operational.Experiments.Preparation.ofDensity rho WitnessModel.target
      WitnessModel.target_normalized).control.matrix = _
  rw [Operational.Experiments.Preparation.of_density_control]

def coherentPoint : ContinuationDomains.TotalCarrier := preparedPoint WitnessModel.control

def classicalPoint : ContinuationDomains.TotalCarrier :=
  preparedPoint (diagonalDensity WitnessModel.control)

theorem coherentPoint_matrix :
    Physical.matrix coherentPoint.val = WitnessModel.coherent :=
  preparedPoint_matrix WitnessModel.control

theorem classicalPoint_matrix :
    Physical.matrix classicalPoint.val = WitnessModel.classical := by
  change Physical.matrix (preparedPoint (diagonalDensity WitnessModel.control)).val =
    dephase (switch WitnessModel.target WitnessModel.control.matrix)
  rw [preparedPoint_matrix, dephase_switch]
  rfl

theorem points_dephase : classicalPoint.val = Nominal.dephasePhysical coherentPoint.val := by
  apply Physical.matrix_injective
  rw [classicalPoint_matrix, Nominal.dephase_physical_matrix, coherentPoint_matrix]
  rfl

/-- The entire operational query parent agrees initially, at all contexts,
outcomes and settings, not only on the selected witness context. -/
theorem initial_quantum_equal :
    ContinuationReadouts.quantum coherentPoint.val =
      ContinuationReadouts.quantum classicalPoint.val := by
  rw [points_dephase, ContinuationReadouts.quantum_dephase]

theorem initial_geometry_equal :
    ContinuationReadouts.geometry coherentPoint.val =
      ContinuationReadouts.geometry classicalPoint.val := by
  rw [points_dephase, ContinuationReadouts.geometry_dephase]

/-- Native completeUpdate return for the very same original H channel. -/
theorem hadamard_point_matrix (s : ContinuationDomains.TotalCarrier) :
    Physical.matrix (ContinuationDomains.completeUpdate s channel).val =
      update (Physical.matrix s.val) :=
  ContinuationDomains.complete_update_square s channel

theorem coherent_future_quantum_event :
    ContinuationReadouts.quantum
      (ContinuationDomains.completeUpdate coherentPoint channel).val
      0 [.tomography 0] [.tomography 0] (0,()) (0,()) 0 0 = (1/5 : ℝ) := by
  rw [quantum_zero_calibration, hadamard_point_matrix, coherentPoint_matrix,
    coherent_future_sectorWeight, sectorBlock_zero_entry, coherent_future_zero_entry]
  norm_num

theorem classical_future_quantum_event :
    ContinuationReadouts.quantum
      (ContinuationDomains.completeUpdate classicalPoint channel).val
      0 [.tomography 0] [.tomography 0] (0,()) (0,()) 0 0 = (1/8 : ℝ) := by
  rw [quantum_zero_calibration, hadamard_point_matrix, classicalPoint_matrix,
    classical_future_sectorWeight, sectorBlock_zero_entry, classical_future_zero_entry]
  norm_num

theorem coherent_future_geometry :
    ContinuationReadouts.geometry
      (ContinuationDomains.completeUpdate coherentPoint channel).val 0 = 1 := by
  rw [geometry_empty_context, hadamard_point_matrix, coherentPoint_matrix,
    coherent_future_one]
  norm_num

theorem classical_future_geometry :
    ContinuationReadouts.geometry
      (ContinuationDomains.completeUpdate classicalPoint channel).val 0 = (1/2 : ℝ) := by
  rw [geometry_empty_context, hadamard_point_matrix, classicalPoint_matrix,
    classical_future_half]
  norm_num

theorem future_quantum_ne :
    ContinuationReadouts.quantum
      (ContinuationDomains.completeUpdate coherentPoint channel).val ≠
    ContinuationReadouts.quantum
      (ContinuationDomains.completeUpdate classicalPoint channel).val := by
  intro h
  have he := congrArg (fun q : ContinuationReadouts.QueryTable =>
    q 0 [.tomography 0] [.tomography 0] (0,()) (0,()) 0 0) h
  change ContinuationReadouts.quantum
      (ContinuationDomains.completeUpdate coherentPoint channel).val
      0 [.tomography 0] [.tomography 0] (0,()) (0,()) 0 0 =
    ContinuationReadouts.quantum
      (ContinuationDomains.completeUpdate classicalPoint channel).val
      0 [.tomography 0] [.tomography 0] (0,()) (0,()) 0 0 at he
  rw [coherent_future_quantum_event, classical_future_quantum_event] at he
  norm_num at he

theorem future_geometry_ne :
    ContinuationReadouts.geometry
      (ContinuationDomains.completeUpdate coherentPoint channel).val ≠
    ContinuationReadouts.geometry
      (ContinuationDomains.completeUpdate classicalPoint channel).val := by
  intro h
  have he := congrFun h 0
  rw [coherent_future_geometry, classical_future_geometry] at he
  norm_num at he

/-- Separate full operational quantum-parent witness on the actual native
complete-word carrier, with the actual same-channel update. -/
theorem full_operational_quantum_parent_witness :
    ∃ s t : ContinuationDomains.TotalCarrier,
      ContinuationReadouts.quantum s.val = ContinuationReadouts.quantum t.val ∧
      ContinuationReadouts.quantum (ContinuationDomains.completeUpdate s channel).val ≠
        ContinuationReadouts.quantum (ContinuationDomains.completeUpdate t channel).val :=
  ⟨coherentPoint, classicalPoint, initial_quantum_equal, future_quantum_ne⟩

/-- Separate full operational geometry-parent witness, with no demand that
the original criterion use one shared pair for its two parents. -/
theorem full_operational_geometry_parent_witness :
    ∃ s t : ContinuationDomains.TotalCarrier,
      ContinuationReadouts.geometry s.val = ContinuationReadouts.geometry t.val ∧
      ContinuationReadouts.geometry (ContinuationDomains.completeUpdate s channel).val ≠
        ContinuationReadouts.geometry (ContinuationDomains.completeUpdate t channel).val :=
  ⟨coherentPoint, classicalPoint, initial_geometry_equal, future_geometry_ne⟩

end SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses

#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.tomography_word_total
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.plain_identity_test
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.born_plain_identities
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.depolarizing_sector_trace
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.tomography_normalizer
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.zero_projector
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.zero_primal
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.selected_zero_entry
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.sectorBlock_zero_entry
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.weighted_zero_calibration
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.quantum_zero_calibration
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.empty_word_total
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.geometry_empty_context
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.preparedPoint_matrix
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.coherentPoint_matrix
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.classicalPoint_matrix
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.points_dephase
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.initial_quantum_equal
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.initial_geometry_equal
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.hadamard_point_matrix
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.coherent_future_quantum_event
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.classical_future_quantum_event
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.coherent_future_geometry
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.classical_future_geometry
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.future_quantum_ne
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.future_geometry_ne
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.full_operational_quantum_parent_witness
#print axioms SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses.full_operational_geometry_parent_witness
