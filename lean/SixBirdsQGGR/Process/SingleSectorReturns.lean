import SixBirdsQGGR.Process.SingleSectorControls

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.SingleSectorControls
open Operational.Experiments.Physical Operational.Experiments.Physical.Nominal
open Operational.History.Output

theorem diagonal_cone (ψ:Qubit→ℂ) (ρ:Density Qubit) (hρ:diagonalControl ρ.matrix=ρ.matrix) :
 CausalCone (switch ψ ρ.matrix) := by
 obtain ⟨h0,h1⟩:=control_weights_nonnegative ρ
 refine ⟨ρ.matrix 0 0 • branchAB ψ,ρ.matrix 1 1 • branchBA ψ,
  (branchAB_positive ψ).smul h0,orderedAB_smul _ _ (branchAB_ordered ψ),
  (branchBA_positive ψ).smul h1,orderedBA_smul _ _ (branchBA_ordered ψ),?_⟩
 rw [←dephase_branch_decomposition,diagonal_fixed ψ ρ hρ]

theorem diagonal_witness_nonnegative (ψ:Qubit→ℂ) (ρ:Density Qubit)
 (hρ:diagonalControl ρ.matrix=ρ.matrix) : 0≤WitnessMeasurement.measured (switch ψ ρ.matrix) := by
 rw [WitnessMeasurement.measured_selected]
 exact MeasurementReturn.measured_cone_bound _ (diagonal_cone ψ ρ hρ)

theorem absent_conditional_not_trace_four (ψ:Qubit→ℂ) (hψ:Normalized ψ)
 (c d:Qubit) (hd:d≠c) :
 Matrix.trace (quantumMatrix (native ψ hψ c) d)≠4 := by
 rw [native_quantum_matrix,if_neg hd,Matrix.trace_zero]
 norm_num

theorem live_conditional_trace_four (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 Matrix.trace (quantumMatrix (native ψ hψ c) c)=4 := by
 rw [native_quantum_matrix,if_pos rfl]
 exact switch_trace ψ hψ _

/-- Zero sector output for every CP/local/final matrix comparison, with the
same declared absent flag label retained. No normalization by mass occurs. -/
theorem absent_output_zero (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c)
 (M N:Choi) :
 processOutput M N (matrix (advance (native ψ hψ c).val flagTree (flagLeaf d)))=0 := by
 rw [native_absent_state_zero ψ hψ c d hd]
 ext p q
 simp [processOutput]

theorem absent_rectangular_zero {J R:Type} [Fintype J] [Fintype R]
 (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c) (M N:Choi) (K:R→CMatrix J Final) :
 krausMap K (processOutput M N (matrix (advance (native ψ hψ c).val flagTree (flagLeaf d))))=0 := by
 rw [absent_output_zero ψ hψ c d hd]
 simp [krausMap]

theorem absent_tree_zero (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c)
 (M N:Choi) (T:InstrumentTrees.Protocol) (l:InstrumentTrees.Leaves T) :
 treeLeaf T l (processOutput M N (matrix (advance (native ψ hψ c).val flagTree (flagLeaf d))))=0 := by
 rw [treeLeaf,evolve_return]
 exact absent_rectangular_zero ψ hψ c d hd M N _

theorem native_geometry_complete (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 (∑d:Qubit,geometry (native ψ hψ c) d)=1 := geometry_total _

theorem native_assay_nonnegative (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 0≤∑r:ProductFrame.Settings,CalibratedWitness.Assay.expectation (native ψ hψ c) r := by
 rw [CalibratedWitness.Assay.total_expectation]
 exact native_statistic_nonnegative ψ hψ c

theorem single_sector_not_negative (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 CalibratedWitness.statistic (native ψ hψ c).val≠-(1/16:ℝ) := by
 have h:=native_statistic_nonnegative ψ hψ c
 intro he
 rw [he] at h
 norm_num at h

theorem native_assay_complete_law (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) (r:ProductFrame.Settings) :
 (∀o:CalibratedWitness.Assay.Outcome,0≤CalibratedWitness.calibration (native ψ hψ c).val r o.1 o.2.1 o.2.2) ∧
 (∑o:CalibratedWitness.Assay.Outcome,CalibratedWitness.calibration (native ψ hψ c).val r o.1 o.2.1 o.2.2)=1 :=
 CalibratedWitness.Assay.outcome_law _ r

theorem native_actual_prepared_event (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit)
 (r:ProductFrame.Settings) (a b f:Qubit) :
 CalibratedWitness.calibration (native ψ hψ c).val r a b f =
 observe (initialPublic (source (native ψ hψ c))) [.tomography r.1] [.tomography r.2.1]
  (a,()) (b,()) r.2.2 f := CalibratedWitness.Assay.actual_prepared_event _ _ _ _ _

/-- This excludes every observable split against weighted dephasing on the
single-sector carrier, not a claim that q_G identifies the independently
variable target or that later recombination preserves single-sector support. -/
theorem no_single_sector_observable_split {α:Type} (f:State→α)
 (ψ χ:Qubit→ℂ) (hψ:Normalized ψ) (hχ:Normalized χ) (c:Qubit)
 (he:currentMatrix (native ψ hψ c).val=currentMatrix (native χ hχ c).val) :
 f (native ψ hψ c).val=f (native χ hχ c).val :=
 congrArg f (no_current_split ψ χ hψ hχ c he)

end SixBirdsQGGR.Process.SingleSectorControls
