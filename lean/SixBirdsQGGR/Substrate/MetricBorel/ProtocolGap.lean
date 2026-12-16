import SixBirdsQGGR.Substrate.Inputs.PlotMetric
import SixBirdsQGGR.Substrate.Inputs.PlotCosts
import Mathlib.Topology.MetricSpace.Basic

/-! Separation uses a strictly positive lower bound on every nonloop edge,
including absent infinite edges. Zero diagonal steps and cycles are allowed. -/
noncomputable section
open scoped ENNReal
namespace SixBirdsQGGR.Substrate.MetricBorel

theorem protocol_gap {V : Type*} (w : V → V → ℝ≥0∞) (δ : ℝ≥0∞)
    (h : ∀ x y,x≠y → δ≤w x y) {a b : V} (p : GeoSBT.Protocol V a b)
    (hab : a≠b) : δ≤p.cost w := by
  induction p with
  | nil => exact False.elim (hab rfl)
  | @cons a m b tail ih =>
    by_cases ham : a=m
    · subst m
      exact le_trans (ih hab) (le_add_left le_rfl)
    · exact le_trans (h a m ham) (le_add_right le_rfl)

theorem weighted_edist_gap {V : Type*} (w : V → V → ℝ≥0∞) (δ : ℝ≥0∞)
    (h : ∀ x y,x≠y → δ≤w x y) {a b : V} (hab : a≠b) :
    δ≤GeoSBT.weightedEdist w a b := by
  exact le_iInf (fun p => protocol_gap w δ h p hab)

theorem weighted_edist_separated {V : Type*} (w : V → V → ℝ≥0∞) (δ : ℝ≥0∞)
    (hδ : 0<δ) (h : ∀ x y,x≠y → δ≤w x y) {a b : V}
    (hz : GeoSBT.weightedEdist w a b=0) : a=b := by
  by_contra hab
  have hg := weighted_edist_gap w δ h hab
  rw [hz] at hg
  exact (not_le_of_gt hδ) hg

theorem weighted_edist_finite_star {V : Type*} (w : V → V → ℝ≥0∞) (c : V)
    (h : ∀ x,w x c≠⊤ ∧ w c x≠⊤) (a b : V) : GeoSBT.weightedEdist w a b≠⊤ := by
  have hp := GeoSBT.weightedEdist_le_cost w
    (GeoSBT.Protocol.cons (b:=c) (GeoSBT.Protocol.cons (GeoSBT.Protocol.nil b)) : GeoSBT.Protocol V a b)
  have hf : w a c+w c b<⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (h a).1,lt_top_iff_ne_top.mpr (h b).2⟩
  exact ne_of_lt (lt_of_le_of_lt (by simpa [GeoSBT.Protocol.cost] using hp) hf)

theorem log_two_positive : 0<Real.log 2 := Real.log_pos (by norm_num)

theorem floored_cost_gap {p : ℝ} (hp : p≤1/2) :
    Real.log 2≤GeoSBT.flooredLikelihoodCost p (1/1048576) := by
  have hm : 0<max p (1/1048576 : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb : max p (1/1048576 : ℝ)≤(1/2 : ℝ) := max_le hp (by norm_num)
  have hl := Real.log_le_log hm hb
  have he : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
  rw [he] at hl
  unfold GeoSBT.flooredLikelihoodCost
  linarith

end SixBirdsQGGR.Substrate.MetricBorel
