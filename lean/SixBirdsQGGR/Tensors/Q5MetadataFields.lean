import SixBirdsQGGR.Certificates.Q5MetadataData
import SixBirdsQGGR.Foundation.HermitianRank
import SixBirdsQGGR.Tensors.Q5AllRegionEntropy

/-! Every remaining fixed Q5 metadata field returned to its original physical
matrix or original graph. Rank/nullity and minimizing-assignment laws hold on
the positive-support interval; serialized derivative bounds are at zero. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open SixBirdsQGGR.Certificates
namespace SixBirdsQGGR.Q5

theorem original_serialized_readout_entropy (i : Fin 254) (t : ℝ) :
    vonNeumannEntropy (regionalState (maskRegion (serialMask (properMaskNumber i))) t).marginalRight.matrix=
      vonNeumannEntropy (regionalState (maskRegion (serialMask (q5MetadataReadout i))) t).marginalRight.matrix := by
  rw [q5Metadata_readout_return]
  exact metadataReadoutMask_entropy_return _ t

theorem original_serialized_physical_dimension (i : Fin 254) :
    Fintype.card (MaskCoordinates (serialMask (properMaskNumber i)))=q5MetadataAmbient i := by
  rw [maskCoordinates_card,(q5Metadata_dimensions_return i).1]

theorem original_serialized_support_rank (i : Fin 254) (t : ℝ) (ht : |t|<1) :
    (regionalState (maskRegion (serialMask (properMaskNumber i))) t).marginalRight.matrix.rank=
      q5MetadataSupport i := by
  rw [all_region_original_rank _ t ht,(q5Metadata_dimensions_return i).2.1]

theorem original_serialized_positive_eigenvalues (i : Fin 254) (t : ℝ) (ht : |t|<1) :
    Fintype.card {a // 0<(regionalState (maskRegion (serialMask (properMaskNumber i))) t).marginalRight.positive.isHermitian.eigenvalues a}=
      q5MetadataSupport i := by
  rw [← density_rank_positive_eigenvalues]
  exact original_serialized_support_rank i t ht

theorem original_serialized_physical_nullity (i : Fin 254) (t : ℝ) (ht : |t|<1) :
    matrixNullity (regionalState (maskRegion (serialMask (properMaskNumber i))) t).marginalRight.matrix=
      q5MetadataZeros i := by
  rw [all_region_original_nullity _ t ht,(q5Metadata_dimensions_return i).2.2,
    (q5Metadata_dimensions_return i).1,(q5Metadata_dimensions_return i).2.1]

theorem original_serialized_zero_eigenvalues (i : Fin 254) (t : ℝ) (ht : |t|<1) :
    Fintype.card {a // (regionalState (maskRegion (serialMask (properMaskNumber i))) t).marginalRight.positive.isHermitian.eigenvalues a=0}=
      q5MetadataZeros i := by
  rw [← matrix_nullity_zero_eigenvalues]
  exact original_serialized_physical_nullity i t ht

theorem original_serialized_minimizers_iff (i : Fin 254) (b : Fin 5 → Bool)
    (t : ℝ) (ht : |t|<1) :
    encodedBits b∈q5MetadataMinimizers i ↔
      Graph.actualCost (serialMask (properMaskNumber i)) b
        (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
          CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask (properMaskNumber i))) (quantumCapacity t) := by
  rw [q5Metadata_minimizers_return]
  exact serialMinimizers_actual_iff _ b t ht

theorem original_serialized_minimizers_ordered (i : Fin 254) :
    (q5MetadataMinimizers i).Pairwise (·<·) := by
  rw [q5Metadata_minimizers_return]
  exact serialMinimizers_ordered _

theorem original_serialized_minimizers_nodup (i : Fin 254) :
    (q5MetadataMinimizers i).Nodup := by
  rw [q5Metadata_minimizers_return]
  exact serialMinimizers_nodup _

theorem original_serialized_selected_assignment (i : Fin 254) :
    (q5MetadataMinimizers i).head?=some (encodedBits (tableCutBits (serialMask (properMaskNumber i)))) := by
  rw [q5Metadata_minimizers_return]
  exact serialMinimizers_table_head _

theorem original_serialized_unique_cut_iff (i : Fin 254) (t : ℝ) (ht : |t|<1) :
    q5MetadataUnique i=true ↔
      ∃! b : Fin 5 → Bool,Graph.actualCost (serialMask (properMaskNumber i)) b
        (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
          CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask (properMaskNumber i))) (quantumCapacity t) := by
  rw [q5Metadata_unique_return,q5Metadata_minimizers_return,decide_eq_true_eq]
  exact serial_unique_cut_iff _ t ht

theorem original_serialized_cut_incidence (i : Fin 254) (e : Fin 14) :
    (q5MetadataIncidence i e:ℝ)=CutGraph.incidence Graph.graph Graph.terminals
      (Graph.region (serialMask (properMaskNumber i)))
      (Graph.cutOfBits (serialMask (properMaskNumber i)) (tableCutBits (serialMask (properMaskNumber i)))) e := by
  rw [q5Metadata_incidence_return,naturalIncidence_real_return]

theorem original_serialized_incidence_cost (i : Fin 254) (t : ℝ) (ht : |t|<1) :
    (∑ e,(q5MetadataIncidence i e:ℝ)*quantumCapacity t e)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask (properMaskNumber i))) (quantumCapacity t) := by
  have h : (∑ e,(q5MetadataIncidence i e:ℝ)*quantumCapacity t e)=
      Graph.actualCost (serialMask (properMaskNumber i)) (tableCutBits (serialMask (properMaskNumber i)))
        (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3) := by
    simp_rw [original_serialized_cut_incidence]
    simp only [quantumCapacity,CutGraph.incidence,Graph.actualCost,ite_mul,one_mul,zero_mul]
  rw [h]
  exact table_cut_actual_minimizes _ t ht

theorem original_serialized_cut_derivative_interval (i : Fin 254) :
    (q5MetadataCutSlopeLower i:ℝ) ≤ deriv (fun t =>
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask (properMaskNumber i))) (quantumCapacity t)) 0 ∧
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals
        (Graph.region (serialMask (properMaskNumber i))) (quantumCapacity t)) 0 ≤ (q5MetadataCutSlopeUpper i:ℝ) := by
  have h := q5Metadata_cut_slope_return i
  by_cases hb : properMaskNumber i=15 ∨ properMaskNumber i=240
  · simp only [if_pos hb] at h
    rw [h.1,h.2]
    have hp := properMaskNumber_proper i
    have he := (all_region_original_response_match_iff _ hp.1 hp.2).mpr
      (by simpa only [serialMask_leftBridge_iff,serialMask_rightBridge_iff] using hb)
    rw [← he]
    exact original_serialized_entropy_derivative_interval _
  · simp only [if_neg hb] at h
    have hL : serialMask (properMaskNumber i)≠Graph.leftBridge :=
      fun h => hb (Or.inl ((serialMask_leftBridge_iff _).mp h))
    have hR : serialMask (properMaskNumber i)≠Graph.rightBridge :=
      fun h => hb (Or.inr ((serialMask_rightBridge_iff _).mp h))
    rw [h.1,h.2,nonbridge_quantum_cut_derivative_zero _ hL hR]
    norm_num

theorem original_serialized_region_labels (i : Fin 254) (j : Fin 8) :
    j∈q5MetadataRegion i ↔ j∈serialMask (properMaskNumber i) := by
  rw [q5Metadata_region_return]
  simp

theorem original_serialized_residual_defects_iff (i : Fin 254) :
    q5MetadataResidual i=true ↔
      q5LeftDefectData (properMaskNumber i)=0 ∧ q5RightDefectData (properMaskNumber i)=0 := by
  rw [(q5Metadata_flags_return i).2,decide_eq_true_eq]
  exact (table_both_defects_zero_iff_bridge i).symm

theorem original_serialized_residual_response_iff (i : Fin 254) :
    q5MetadataResidual i=true ↔
      deriv (fun t => vonNeumannEntropy
        (regionalState (maskRegion (serialMask (properMaskNumber i))) t).marginalRight.matrix) 0=
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals
        (Graph.region (serialMask (properMaskNumber i))) (quantumCapacity t)) 0 := by
  rw [(q5Metadata_flags_return i).2,decide_eq_true_eq]
  have hp := properMaskNumber_proper i
  rw [all_region_original_response_match_iff _ hp.1 hp.2,
    serialMask_leftBridge_iff,serialMask_rightBridge_iff]

end SixBirdsQGGR.Q5
