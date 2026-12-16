import SixBirdsQGGR.Replica.Gradient.Geometry
import SixBirdsQGGR.Cuts.Derivative

/-! All coordinate/norm bounds follow from the derivative coefficients proved
in Derivative.lean and the actual Gibbs competing mass. The gap is the attained
minimum over every competing label, with exact predecessor multiplicity. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.SoftMinGradient
open Real FiniteSoftMin
variable {J E : Type*} [Fintype J] [Nonempty J] [Fintype E]
local instance : DecidableEq J := Classical.decEq J

/-- Normalization, rather than an independently postulated weighted vector
identity, yields this exact error decomposition. -/
theorem gradient_error_sum (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (i : J) (e : E) :
    gibbsVector Y c ε e-Y i e =
      ∑ j ∈ (Finset.univ.erase i),weight (IncidenceSoftMin.costs Y c) ε j*(Y j e-Y i e) := by
  have he : gibbsVector Y c ε e-Y i e =
      ∑ j,weight (IncidenceSoftMin.costs Y c) ε j*(Y j e-Y i e) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,weight_sum,one_mul,gibbsVector]
  rw [he]
  have h := Finset.sum_erase_add Finset.univ
    (fun j => weight (IncidenceSoftMin.costs Y c) ε j*(Y j e-Y i e)) (Finset.mem_univ i)
  simpa only [sub_self,mul_zero,add_zero] using h.symm

theorem coordinate_error_le_weighted_distance (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ)
    (i : J) (e : E) : |gibbsVector Y c ε e-Y i e| ≤
      ∑ j ∈ (Finset.univ.erase i),weight (IncidenceSoftMin.costs Y c) ε j*|Y j e-Y i e| := by
  rw [gradient_error_sum]
  calc
    _ ≤ ∑ j ∈ (Finset.univ.erase i),|weight (IncidenceSoftMin.costs Y c) ε j*(Y j e-Y i e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp_rw [abs_mul,abs_of_nonneg (weight_nonnegative _ _ _)]

theorem coordinate_error_le_competing_mass (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i : J) (e : E) :
    |gibbsVector Y c ε e-Y i e| ≤ competingMass (IncidenceSoftMin.costs Y c) ε i := by
  apply (coordinate_error_le_weighted_distance Y c ε i e).trans
  exact Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right
    (weight_nonnegative _ _ _) (binary_difference_le_one Y hY i j e))

theorem infinity_error_le_competing_mass (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i : J) :
    ‖gibbsVector Y c ε-Y i‖ ≤ competingMass (IncidenceSoftMin.costs Y c) ε i := by
  apply (pi_norm_le_iff_of_nonneg (competing_nonnegative _ _ _)).mpr
  intro e
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using coordinate_error_le_competing_mass Y c ε hY i e

/-- The exact geometric factor H=max_j l1(Y_j-Y_i), before using Boolean
incidence or its coarser edge-count estimate. -/
theorem l1_error_le_radius_mass (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (i : J) :
    l1 (gibbsVector Y c ε-Y i) ≤ radius Y i*competingMass (IncidenceSoftMin.costs Y c) ε i := by
  calc
    _ ≤ ∑ e : E,∑ j ∈ (Finset.univ.erase i),
        weight (IncidenceSoftMin.costs Y c) ε j*|Y j e-Y i e| :=
      Finset.sum_le_sum (fun e _ => coordinate_error_le_weighted_distance Y c ε i e)
    _ = ∑ j ∈ (Finset.univ.erase i),weight (IncidenceSoftMin.costs Y c) ε j*l1 (Y j-Y i) := by
      rw [Finset.sum_comm]
      simp only [l1,Pi.sub_apply,Finset.mul_sum]
    _ ≤ ∑ j ∈ (Finset.univ.erase i),weight (IncidenceSoftMin.costs Y c) ε j*radius Y i := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (distance_le_radius Y i j) (weight_nonnegative _ _ _)
    _ = _ := by simp only [competingMass,← Finset.sum_mul];ring

theorem gradient_gap_bounds (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i : J) (hN : 1 < Fintype.card J) :
    ‖gibbsVector Y c ε-Y i‖ ≤
      ((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε) ∧
    l1 (gibbsVector Y c ε-Y i) ≤ radius Y i*
      ((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε) := by
  have hm := actual_gap_mass_bound (IncidenceSoftMin.costs Y c) ε hε i hN
  refine ⟨(infinity_error_le_competing_mass Y c ε hY i).trans hm,?_⟩
  have h := mul_le_mul_of_nonneg_left hm (radius_nonnegative Y i)
  exact (l1_error_le_radius_mass Y c ε i).trans (by simpa only [mul_assoc] using h)

/-- Strictness supplies positivity of the actual attained competitor gap.
The derivative exists throughout the ambient capacity space, even on its
nonnegative-orthant boundary; the hard cut is locally affine under this gap. -/
theorem unique_gap_gradient (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (i : J) (hN : 1 < Fintype.card J)
    (hu : c ∈ FiniteCuts.chamber Y i) :
    HasFDerivAt (fun d => IncidenceSoftMin.freeEnergy Y d ε) (FiniteCuts.cost (gibbsVector Y c ε)) c ∧
    HasFDerivAt (FiniteCuts.value Y) (FiniteCuts.cost (Y i)) c ∧
    0 < gap (IncidenceSoftMin.costs Y c) i hN ∧
    ‖gibbsVector Y c ε-Y i‖ ≤
      ((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε) ∧
    l1 (gibbsVector Y c ε-Y i) ≤ radius Y i*
      ((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε) ∧
    radius Y i ≤ Fintype.card E :=
  ⟨freeEnergy_hasFDerivAt Y c ε hε,FiniteCuts.value_hasFDerivAt Y i c hu,
    gap_positive _ i hN hu,(gradient_gap_bounds Y c ε hε hY i hN).1,
    (gradient_gap_bounds Y c ε hε hY i hN).2,radius_le_edge_count Y hY i⟩

end SixBirdsQGGR.Replica.SoftMinGradient
