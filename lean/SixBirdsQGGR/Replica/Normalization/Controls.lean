import SixBirdsQGGR.Replica.Normalization.NativeReturn
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.Normalization.Controls
open Real PositiveGluing

/-- Missing the denominator leaves a leading common-factor contribution. -/
theorem missing_denominator_rejected :
    annealed 2 2 4=1 ∧ annealed 2 2 1=-1 := by
  have h : log (2 : ℝ)≠0 := (log_pos (by norm_num : (1 : ℝ)<2)).ne'
  constructor
  · rw [annealed,show (2 : ℝ)/4=2⁻¹ by norm_num,log_inv]
    simp [h]
  · simp [annealed,h]

/-- Different numerator/denominator prefactors fail actual scalar cancellation. -/
theorem unequal_prefactors_rejected :
    ((4*(1/2 : ℝ))/(2*1))≠((1/2 : ℝ)/1) := by norm_num

def isolated : CutGraph.Graph Unit Empty := ⟨Empty.elim,Empty.elim⟩

theorem isolated_partition (q : ℝ) : partitionQ isolated ∅ ∅ (fun e => Empty.elim e) q=2 := by
  simp [partitionQ,boundary,weight,Interior]

/-- Empty HARD min=0, but an unpinned isolated spin has finite free energy -1
at q=2. Treating that free energy as zero loses the denominator error. -/
theorem empty_finite_free_energy_rejected :
    CutGraph.minCut isolated ∅ ∅ (fun e => Empty.elim e)=0 ∧
    graphFreeQ isolated ∅ ∅ (fun e => Empty.elim e) 2=-1 := by
  refine ⟨empty_region_minimum isolated ∅ _ (fun e => Empty.elim e),?_⟩
  rw [graphFreeQ,isolated_partition]
  simp [(log_pos (by norm_num : (1 : ℝ)<2)).ne']

theorem invalid_log_base_rejected : ¬(0<log (1 : ℝ)) ∧ ¬(0<log (1/2 : ℝ)) := by
  constructor
  · simp
  · exact not_lt.mpr (log_nonpos (by norm_num) (by norm_num))

/-- A formal q^c can be nonintegral, even at rational c when q is not on the
commensurate sequence. This is not a no-approximation assertion. -/
theorem noninteger_formal_dimension_rejected (D : ℕ) : (2 : ℝ)^(1/2 : ℝ)≠(D : ℝ) := by
  rw [← sqrt_eq_rpow]
  exact irrational_sqrt_two.ne_rat (D : ℚ)

/-- Freezing Hilbert dimensions while increasing q changes the capacities;
it cannot instantiate the fixed-capacity tropical theorem. -/
theorem fixed_dimension_capacity_vanishes (D : ℕ) :
    Filter.Tendsto (fun q : ℝ => log (D : ℝ)/log q) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_atTop

end SixBirdsQGGR.Replica.Normalization.Controls
