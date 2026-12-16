import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! A bounded real Volterra operator and its signed affine reparametrization law. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

namespace Paths

abbrev I := Set.Icc (-1 : ℝ) 1
abbrev P := C(I, ℝ)
abbrev P4 := Fin 4 → P

def zero : I := ⟨0, by constructor <;> norm_num⟩
def one : I := ⟨1, by constructor <;> norm_num⟩
def cut : ℝ → I := Set.projIcc (-1) 1 (by norm_num)

theorem cut_cont : Continuous cut := continuous_projIcc
theorem cut_val {t : ℝ} (ht : t ∈ I) : (cut t : ℝ) = t := by
  unfold cut
  rw [Set.projIcc_of_mem _ ht]

theorem cut_coe (s : I) : cut (s : ℝ) = s :=
  Subtype.ext (cut_val s.property)

theorem abs_le (s : I) : |(s : ℝ)| ≤ 1 := _root_.abs_le.mpr s.property

theorem mul_mem {a : ℝ} (ha : |a| ≤ 1) (s : I) : a * (s : ℝ) ∈ I := by
  apply _root_.abs_le.mp
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) (abs_le s)

def val (f : P) (t : ℝ) : ℝ := f (cut t)

theorem val_cont (f : P) : Continuous (val f) := f.continuous.comp cut_cont

def prim (f : P) (t : ℝ) := ∫ u in (0 : ℝ)..t, val f u

theorem prim_hasDeriv (f : P) (t : ℝ) :
    HasDerivAt (prim f) (val f t) t := by
  have hc := val_cont f
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem prim_zero (f : P) : prim f 0 = 0 := by simp [prim]

def volterraLM : P →ₗ[ℝ] P where
  toFun f := ⟨fun s => prim f s,
    (continuous_iff_continuousAt.mpr fun t =>
      (prim_hasDeriv f t).continuousAt).comp continuous_subtype_val⟩
  map_add' f g := by
    ext s
    exact intervalIntegral.integral_add
      ((val_cont f).intervalIntegrable _ _) ((val_cont g).intervalIntegrable _ _)
  map_smul' c f := by
    ext s
    exact intervalIntegral.integral_const_mul c (val f)

theorem volterra_bound (f : P) : ‖volterraLM f‖ ≤ ‖f‖ := by
  apply ((volterraLM f).norm_le (norm_nonneg _)).mpr
  intro s
  change ‖prim f s‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := val f) (a := 0) (b := s) (C := ‖f‖) (fun u _ => f.norm_coe_le_norm (cut u))).trans ?_
  rw [sub_zero]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_le s)

def integrate : P →L[ℝ] P :=
  volterraLM.mkContinuous 1 fun f => by rw [one_mul]; exact volterra_bound f

theorem integrate_eq (f : P) (s : I) : integrate f s = prim f s := rfl
theorem integrate_le (f : P) (s : I) : ‖integrate f s‖ ≤ ‖f‖ :=
  ((integrate f).norm_coe_le_norm s).trans (volterra_bound f)

theorem val_integrate (f : P) {t : ℝ} (ht : t ∈ I) :
    val (integrate f) t = prim f t := by
  rw [val, integrate_eq, cut_val ht]

def dilate (a : ℝ) (f : P) : P :=
  ⟨fun s => a * val f (a * s),
    continuous_const.mul ((val_cont f).comp (continuous_const.mul continuous_subtype_val))⟩

theorem dilate_le {a : ℝ} (ha : |a| ≤ 1) (f : P) : ‖dilate a f‖ ≤ ‖f‖ := by
  apply ((dilate a f).norm_le (norm_nonneg _)).mpr
  intro s
  change ‖a * f _‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (f.norm_coe_le_norm _)

/-- The change of variable also covers negative and zero parameters. -/
theorem prim_dilate (a : ℝ) (f : P) (s : I) :
    prim (dilate a f) s = prim f (a * s) := by
  unfold prim
  calc
    _ = ∫ u in (0 : ℝ)..(s : ℝ), a * val f (a * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hm : u ∈ I := Set.uIcc_subset_Icc zero.property s.property hu
      change a * val f (a * (cut u : ℝ)) = _
      rw [cut_val hm]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_left, mul_zero]

theorem integrate_dilate {a : ℝ} (ha : |a| ≤ 1) (f : P) (s : I) :
    integrate (dilate a f) s = integrate f (cut (a * s)) := by
  rw [integrate_eq, prim_dilate, integrate_eq, cut_val (mul_mem ha s)]

end Paths


end SixBirdsQGGR.Continuum.Radiation
end
