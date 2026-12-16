import SixBirdsQGGR.Process.WitnessMeasurement
import SixBirdsQGGR.Process.CausalDecomposition
import SixBirdsQGGR.Operational.NominalControls

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.SingleSectorControls
open Operational.Experiments.Physical Operational.Experiments.Physical.Nominal
open Operational.History.Output

/-- Exact fixed-order endpoint preparations, with arbitrary complex target. -/
theorem sector_zero_branch (ψ:Qubit→ℂ) : switch ψ (sectorDensity 0).matrix=branchAB ψ := rfl

theorem sector_one_branch (ψ:Qubit→ℂ) : switch ψ (sectorDensity 1).matrix=branchBA ψ := rfl

theorem sector_diagonal (c:Qubit) : diagonalControl (sectorDensity c).matrix=(sectorDensity c).matrix := by
 ext i j
 simp [diagonalControl,sectorDensity,Matrix.diagonal_apply]

theorem sector_fixed (ψ:Qubit→ℂ) (c:Qubit) : dephase (switch ψ (sectorDensity c).matrix)=switch ψ (sectorDensity c).matrix := by
 rw [dephase_switch,sector_diagonal]

theorem diagonal_fixed (ψ:Qubit→ℂ) (ρ:Density Qubit) (hρ:diagonalControl ρ.matrix=ρ.matrix) :
 dephase (switch ψ ρ.matrix)=switch ψ ρ.matrix := by rw [dephase_switch,hρ]

theorem sector_cone (ψ:Qubit→ℂ) (c:Qubit) : CausalCone (switch ψ (sectorDensity c).matrix) := by
 fin_cases c
 · exact ⟨branchAB ψ,0,branchAB_positive ψ,branchAB_ordered ψ,Matrix.PosSemidef.zero,
    by simpa using orderedBA_smul 0 (branchBA ψ) (branchBA_ordered ψ),by simp [branchAB]⟩
 · exact ⟨0,branchBA ψ,Matrix.PosSemidef.zero,by simpa using orderedAB_smul 0 (branchAB ψ) (branchAB_ordered ψ),branchBA_positive ψ,
    branchBA_ordered ψ,by simp [branchBA]⟩

theorem sector_witness_nonnegative (ψ:Qubit→ℂ) (c:Qubit) :
 0 ≤ WitnessMeasurement.measured (switch ψ (sectorDensity c).matrix) := by
 rw [WitnessMeasurement.measured_selected]
 exact MeasurementReturn.measured_cone_bound _ (sector_cone ψ c)

theorem sector_witness_gap_zero (ψ:Qubit→ℂ) (c:Qubit) :
 WitnessMeasurement.measured (switch ψ (sectorDensity c).matrix)-
  WitnessMeasurement.measured (dephase (switch ψ (sectorDensity c).matrix))=0 := by
 rw [sector_fixed,sub_self]

theorem diagonal_witness_gap_zero (ψ:Qubit→ℂ) (ρ:Density Qubit) (hρ:diagonalControl ρ.matrix=ρ.matrix) :
 WitnessMeasurement.measured (switch ψ ρ.matrix)-
  WitnessMeasurement.measured (dephase (switch ψ ρ.matrix))=0 := by
 rw [diagonal_fixed ψ ρ hρ,sub_self]

theorem sector_weight (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) :
 sectorWeight (switch ψ (sectorDensity c).matrix) d=if d=c then 1 else 0 := by
 rw [sectorWeight_switch ψ hψ,sectorDensity_entry]
 simp

theorem sector_conditional (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) :
 conditionalComb (switch ψ (sectorDensity c).matrix) d = if d=c then switch ψ (sectorDensity c).matrix else 0 := by
 rw [conditionalComb_switch ψ hψ,sectorDensity_entry]
 by_cases hd:d=c
 · subst d; simp [branch]
 · simp [hd]

theorem absent_block (ψ:Qubit→ℂ) (c d:Qubit) (hd:d≠c) :
 sectorBlock (switch ψ (sectorDensity c).matrix) d=0 := by
 apply zero_weight_sector_absent
 simp [sectorDensity_entry,hd]

/-- Actual native nominal preparation, includes zero-weight sectors. -/
def native (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) : Carrier := realize ψ hψ (sectorDensity c)

theorem native_matrix (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 matrix (native ψ hψ c).val=switch ψ (sectorDensity c).matrix := realize_matrix _ _ _

theorem native_dephase_fixed (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 dephasePhysical (native ψ hψ c).val=(native ψ hψ c).val := by
 apply matrix_injective
 rw [dephase_physical_matrix,native_matrix,sector_fixed]

theorem native_geometry (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) :
 geometry (native ψ hψ c) d=if d=c then 1 else 0 := by
 apply Complex.ofReal_injective
 rw [show native ψ hψ c=realize ψ hψ (sectorDensity c) from rfl,geometry_realize,sectorDensity_entry]
 by_cases hd:d=c <;> simp [hd]

theorem native_geometry_live (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 geometry (native ψ hψ c) c=1 := by rw [native_geometry]; simp

theorem native_geometry_absent (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c) :
 geometry (native ψ hψ c) d=0 := by rw [native_geometry,if_neg hd]

theorem native_nonpositive_regime (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 ¬∀d:Qubit,geometry (native ψ hψ c) d≠0 := by
 intro h
 fin_cases c
 · exact h 1 (native_geometry_absent ψ hψ 0 1 (by decide))
 · exact h 0 (native_geometry_absent ψ hψ 1 0 (by decide))

theorem native_quantum_matrix (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) :
 quantumMatrix (native ψ hψ c) d=if d=c then switch ψ (sectorDensity c).matrix else 0 := by
 rw [quantumMatrix,native_matrix,sector_conditional ψ hψ]

theorem native_absent_quantum_zero (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c) :
 ∀P Q w v r o,quantum (native ψ hψ c) d P Q w v r o=0 :=
 quantum_zero _ _ (native_geometry_absent ψ hψ c d hd)

theorem native_absent_state_zero (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c) :
 matrix (advance (native ψ hψ c).val flagTree (flagLeaf d))=0 :=
 absent_flag_zero_matrix _ _ (native_geometry_absent ψ hψ c d hd)

theorem native_live_state (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 advance (native ψ hψ c).val flagTree (flagLeaf c)=(native ψ hψ c).val := by
 apply matrix_injective
 rw [advance_return,flag_branch,native_matrix,sectorBlock_switch,sectorDensity_entry]
 simp [branch]

theorem native_marginal (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit)
 (P Q:List Operational.TrustedLab.Symbol) :
 (∑w,∑v,protocol (native ψ hψ c) P Q w v .discard 0 .sector d)=if d=c then 1 else 0 := by
 rw [native_sector_marginal,native_geometry]

/-- The labels c=0,1 remain declared even when one branch has zero state. -/
theorem native_flag_pair (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 (advance (native ψ hψ c).val flagTree (flagLeaf c)=(native ψ hψ c).val) ∧
 (∀d:Qubit,d≠c→matrix (advance (native ψ hψ c).val flagTree (flagLeaf d))=0) :=
 ⟨native_live_state ψ hψ c,fun d hd=>native_absent_state_zero ψ hψ c d hd⟩

theorem native_absent_event (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c)
 (P Q:List Operational.TrustedLab.Symbol) (w:Operational.TrustedLab.Outcomes P)
 (v:Operational.TrustedLab.Outcomes Q) (r:LocalFrame.Setting) (o:Qubit) :
 event (advance (native ψ hψ c).val flagTree (flagLeaf d)) P Q w v r o=0 := by
 rw [event_return,native_absent_state_zero ψ hψ c d hd]
 simp [bornFinal]

theorem native_statistic_return (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 CalibratedWitness.statistic (native ψ hψ c).val=(WitnessModel.readout (switch ψ (sectorDensity c).matrix)).re := by
 rw [CalibratedWitness.statistic_return,native_matrix]

theorem native_statistic_nonnegative (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 0 ≤ CalibratedWitness.statistic (native ψ hψ c).val := by
 rw [native_statistic_return]
 have he : WitnessMeasurement.measured (switch ψ (sectorDensity c).matrix)=
  WitnessModel.readout (switch ψ (sectorDensity c).matrix) := WitnessMeasurement.measured_trace _
 rw [←he]
 exact (Complex.nonneg_iff.mp (sector_witness_nonnegative ψ c)).1

theorem native_statistic_gap_zero (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 CalibratedWitness.statistic (native ψ hψ c).val-
  CalibratedWitness.statistic (dephasePhysical (native ψ hψ c).val)=0 := by
 rw [native_dephase_fixed,sub_self]

theorem native_assay_return (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 (∑r:ProductFrame.Settings,CalibratedWitness.Assay.expectation (native ψ hψ c) r)=
  (WitnessModel.readout (switch ψ (sectorDensity c).matrix)).re := by
 rw [CalibratedWitness.Assay.total_process_return,native_matrix]

/-- Against the original weighted-dephasing q, no observable split survives
on a fixed single-sector carrier; the argument uses full native matrix faithfulness. -/
theorem no_current_split (ψ χ:Qubit→ℂ) (hψ:Normalized ψ) (hχ:Normalized χ) (c:Qubit)
 (he:currentMatrix (native ψ hψ c).val=currentMatrix (native χ hχ c).val) :
 (native ψ hψ c).val=(native χ hχ c).val := by
 apply matrix_injective
 simpa only [currentMatrix,native_matrix,sector_fixed] using he

end SixBirdsQGGR.Process.SingleSectorControls
