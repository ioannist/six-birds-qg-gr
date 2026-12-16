import SixBirdsQGGR.Process.CombNetworkSelectors

/-! A genuine infinite-support probability selector, plus unnormalized and
selected-mass controls. The geometric law assigns positive mass to every Nat;
no finite selector support can have mass one. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory ProbabilityTheory
namespace SixBirdsQGGR.Process.Comb.Selector.Controls

def geometricLaw : Measure ℕ := geometricMeasure (p:=1/2) (by norm_num) (by norm_num)
instance : IsProbabilityMeasure geometricLaw :=
  isProbabilityMeasure_geometricMeasure (by norm_num) (by norm_num)

theorem singleton_positive (n : ℕ) : 0<geometricLaw {n} := by
  rw [geometricLaw,geometricMeasure,PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n)]
  exact ENNReal.ofReal_pos.mpr (geometricPMFReal_pos (by norm_num) (by norm_num))

theorem no_finite_full_mass (s : Finset ℕ) : geometricLaw (s:Set ℕ)≠1 := by
  intro hs
  have hsub := (PMF.toMeasure_apply_eq_one_iff
    (geometricPMF (p:=1/2) (by norm_num) (by norm_num)) s.measurableSet).mp hs
  obtain ⟨n,hn⟩ := exists_nat_gt (s.sup id)
  have hm : n∈s := hsub (PMF.apply_pos_iff _ _ |>.mp
    (ENNReal.ofReal_pos.mpr (geometricPMFReal_pos (by norm_num) (by norm_num))))
  exact (not_le.mpr hn) (Finset.le_sup (f:=id) hm)

def alternatingBranch (n : ℕ) : Branch := if n%2=0 then memoryBranch else reverseMemoryBranch

theorem alternating_measurable : Measurable (fun n => (alternatingBranch n).matrix) :=
  measurable_of_countable _

def geometricProcess : CMatrix Wire Wire := barycenter geometricLaw (fun n => (alternatingBranch n).matrix)

theorem geometric_cone : CausalCone geometricProcess := network_cone alternatingBranch alternating_measurable

theorem geometric_trace : Matrix.trace geometricProcess=4 := network_trace alternatingBranch alternating_measurable

theorem geometric_probability_valid : ProbabilityValid geometricProcess :=
  network_probability_valid alternatingBranch alternating_measurable

theorem geometric_witness_nonnegative :
    0≤MeasurementReturn.measured WitnessModel.witness geometricProcess :=
  network_measured_bound alternatingBranch alternating_measurable

theorem geometric_witness_return : MeasurementReturn.measured WitnessModel.witness geometricProcess=
    ∫ n,MeasurementReturn.measured WitnessModel.witness (alternatingBranch n).matrix ∂geometricLaw :=
  network_measured_return alternatingBranch alternating_measurable

theorem zero_measure_process : barycenter (0:Measure ℕ) (fun _ => process memoryCircuit)=0 := by
  simp [barycenter]

theorem zero_measure_trace : Matrix.trace (barycenter (0:Measure ℕ) (fun _ => process memoryCircuit))≠4 := by
  rw [zero_measure_process]
  norm_num

theorem selected_constant_trace : Matrix.trace
    (barycenter geometricLaw (fun _ => Abstract.Controls.selected))=2 := by
  simp only [barycenter,integral_const,measureReal_univ_eq_one,one_smul]
  exact Abstract.Controls.selected_trace

theorem selected_not_normalized : Matrix.trace
    (barycenter geometricLaw (fun _ => Abstract.Controls.selected))≠4 := by
  rw [selected_constant_trace]
  norm_num

end SixBirdsQGGR.Process.Comb.Selector.Controls
