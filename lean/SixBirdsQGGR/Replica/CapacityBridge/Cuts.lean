import SixBirdsQGGR.Replica.CapacityBridge.Intrinsic
import SixBirdsQGGR.Cuts.Derivative

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Capacity
variable {E J : Type*} [Fintype E] [Fintype J] [Nonempty J]

theorem value_attained (Y : J → E → ℝ) (c : E → ℝ) :
    ∃ j, FiniteCuts.value Y c = FiniteCuts.cost (Y j) c := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => FiniteCuts.cost (Y j) c)
  exact ⟨j,hj⟩

theorem row_lipschitz (y c d : E → ℝ) (hy : ∀ e, |y e| ≤ 1) :
    |FiniteCuts.cost y c - FiniteCuts.cost y d| ≤ ∑ e, |c e-d e| := by
  calc
    _ = |∑ e, y e * (c e-d e)| := by simp [FiniteCuts.cost_apply, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ e, |y e * (c e-d e)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, |c e-d e| := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hy e)

/-- Both independently attained minima are compared; no selected-cut assumption. -/
theorem value_lipschitz (Y : J → E → ℝ) (hY : ∀ j e, |Y j e| ≤ 1) (c d : E → ℝ) :
    |FiniteCuts.value Y c - FiniteCuts.value Y d| ≤ ∑ e, |c e-d e| := by
  obtain ⟨i,hi⟩ := value_attained Y c
  obtain ⟨j,hj⟩ := value_attained Y d
  have hc : FiniteCuts.value Y c ≤ FiniteCuts.cost (Y j) c := Finset.inf'_le _ (Finset.mem_univ j)
  have hd : FiniteCuts.value Y d ≤ FiniteCuts.cost (Y i) d := Finset.inf'_le _ (Finset.mem_univ i)
  have hr := row_lipschitz (Y j) c d (hY j)
  have hs := row_lipschitz (Y i) c d (hY i)
  rw [abs_le] at hr hs ⊢
  constructor <;> linarith [hr.1,hr.2,hs.1,hs.2]

theorem binary_lipschitz (Y : J → E → ℝ) (hY : ∀ j e, Y j e=0 ∨ Y j e=1) (c d : E → ℝ) :
    |FiniteCuts.value Y c-FiniteCuts.value Y d| ≤ ∑ e, |c e-d e| := by
  apply value_lipschitz Y _ c d
  intro j e
  rcases hY j e with h|h <;> simp [h]

/-- Positive homogeneity includes zero; negative scales do not preserve a minimum. -/
theorem value_scale (Y : J → E → ℝ) (c : E → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    FiniteCuts.value Y (fun e => a*c e) = a*FiniteCuts.value Y c := by
  obtain ⟨j,hj⟩ := value_attained Y c
  have hr : ∀ k, FiniteCuts.cost (Y k) (fun e => a*c e) = a*FiniteCuts.cost (Y k) c := by
    intro k
    simp only [FiniteCuts.cost_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [FiniteCuts.value_eq_of_minimum Y _ j (fun k => by
    rw [hr,hr]
    apply mul_le_mul_of_nonneg_left _ ha
    rw [← hj]
    exact Finset.inf'_le _ (Finset.mem_univ k)), hr, hj]

theorem graph_lipschitz {V : Type*} [Fintype V] [DecidableEq V]
    (G : CutGraph.Graph V E) (T A : Finset V) (c d : E → ℝ) :
    |CutGraph.minCut G T A c-CutGraph.minCut G T A d| ≤ ∑ e, |c e-d e| :=
  binary_lipschitz _ (CutGraph.incidence_binary G T A) c d

theorem graph_scale {V : Type*} [Fintype V] [DecidableEq V]
    (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    CutGraph.minCut G T A (fun e => a*c e)=a*CutGraph.minCut G T A c :=
  value_scale _ c a ha

variable {δ : E → Type*} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]

/-- Bond carriers may differ edge by edge; each capacity is intrinsic to its actual density. -/
theorem density_cut_bridge (Y : J → E → ℝ) (hY : ∀ j e, Y j e=0 ∨ Y j e=1)
    (ρ : ∀ e, Density (δ e)) :
    (∀ e, 0 ≤ c1 (ρ e) ∧ 0 ≤ c2 (ρ e)) ∧
    |FiniteCuts.value Y (fun e => c1 (ρ e))-FiniteCuts.value Y (fun e => c2 (ρ e))| ≤
      ∑ e, |c1 (ρ e)-c2 (ρ e)| :=
  ⟨fun e => capacities_nonnegative (ρ e), binary_lipschitz Y hY _ _⟩

theorem density_graph_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : CutGraph.Graph V E) (T A : Finset V) (ρ : ∀ e, Density (δ e)) :
    |CutGraph.minCut G T A (fun e => c1 (ρ e))-
      CutGraph.minCut G T A (fun e => c2 (ρ e))| ≤ ∑ e, |c1 (ρ e)-c2 (ρ e)| :=
  graph_lipschitz G T A _ _
end SixBirdsQGGR.Capacity
