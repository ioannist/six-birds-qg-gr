import Mathlib

/-! The actual minimum of a finite nonempty family of incidence costs.
Capacities are real; positive physical capacities form a separate open domain. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace SixBirdsQGGR.FiniteCuts

variable {E J : Type*} [Fintype E] [Fintype J] [Nonempty J]

def cost (y : E → ℝ) : (E → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => ∑ e, y e*c e
    map_add' := by intro c d; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intro r c; simp [Finset.mul_sum,mul_comm,mul_left_comm] }

@[simp] theorem cost_apply (y c : E → ℝ) : cost y c=∑ e, y e*c e := rfl

def value (Y : J → E → ℝ) (c : E → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => cost (Y j) c)

def chamber (Y : J → E → ℝ) (j : J) : Set (E → ℝ) :=
  {c | ∀ k, k≠j → cost (Y j) c < cost (Y k) c}

theorem chamber_open (Y : J → E → ℝ) (j : J) : IsOpen (chamber Y j) := by
  change IsOpen {c | ∀ k, ∀ (_ : k≠j), cost (Y j) c < cost (Y k) c}
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (cost (Y j)).continuous (cost (Y k)).continuous

theorem value_eq_of_minimum (Y : J → E → ℝ) (c : E → ℝ) (j : J)
    (h : ∀ k, cost (Y j) c ≤ cost (Y k) c) : value Y c=cost (Y j) c := by
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ j)
  · exact Finset.le_inf' _ _ (fun k _ => h k)

theorem value_eq_on_chamber (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ chamber Y j) : value Y c=cost (Y j) c := by
  classical
  apply value_eq_of_minimum
  intro k
  by_cases h : k=j
  · subst k; rfl
  · exact (hc k h).le

theorem value_eventually_eq (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ chamber Y j) : value Y =ᶠ[𝓝 c] cost (Y j) := by
  filter_upwards [(chamber_open Y j).mem_nhds hc] with d hd
  exact value_eq_on_chamber Y j d hd

theorem chamber_of_gap (Y : J → E → ℝ) (j : J) (c : E → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hgap : ∀ k, k≠j → cost (Y j) c+γ ≤ cost (Y k) c) :
    c ∈ chamber Y j := by
  intro k hk
  linarith [hgap k hk]

/-- A unique minimizer in a finite family has a positive uniform gap. The
singleton case is included, with a vacuous competitor condition. -/
theorem exists_positive_gap (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ chamber Y j) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k, k≠j → cost (Y j) c+γ ≤ cost (Y k) c := by
  classical
  let gaps : J → ℝ := fun k => if k=j then 1 else cost (Y k) c-cost (Y j) c
  let γ := Finset.univ.inf' Finset.univ_nonempty gaps
  refine ⟨γ,?_,?_⟩
  · exact (Finset.lt_inf'_iff _).mpr (fun k _ => by
      dsimp [gaps]
      split_ifs with hk
      · norm_num
      · exact sub_pos.mpr (hc k hk))
  · intro k hk
    have h : γ ≤ gaps k := Finset.inf'_le _ (Finset.mem_univ k)
    dsimp [gaps] at h
    rw [if_neg hk] at h
    change γ ≤ cost (Y k) c-cost (Y j) c at h
    linarith

/-- A unique minimum among distinct incidence rows. Several vertex assignments
may represent the same physical edge cut, including at isolated vertices. -/
def rowChamber (Y : J → E → ℝ) (j : J) : Set (E → ℝ) :=
  {c | ∀ k, Y k≠Y j → cost (Y j) c < cost (Y k) c}

theorem rowChamber_open (Y : J → E → ℝ) (j : J) : IsOpen (rowChamber Y j) := by
  change IsOpen {c | ∀ k, ∀ (_ : Y k≠Y j), cost (Y j) c < cost (Y k) c}
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (cost (Y j)).continuous (cost (Y k)).continuous

theorem chamber_subset_rowChamber (Y : J → E → ℝ) (j : J) :
    chamber Y j ⊆ rowChamber Y j := by
  intro c hc k hk
  apply hc k
  intro h
  exact hk (congrArg Y h)

theorem value_eq_on_rowChamber (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ rowChamber Y j) : value Y c=cost (Y j) c := by
  classical
  apply value_eq_of_minimum
  intro k
  by_cases h : Y k=Y j
  · rw [h]
  · exact (hc k h).le

theorem value_eventually_eq_rowChamber (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ rowChamber Y j) : value Y =ᶠ[𝓝 c] cost (Y j) := by
  filter_upwards [(rowChamber_open Y j).mem_nhds hc] with d hd
  exact value_eq_on_rowChamber Y j d hd

theorem rowChamber_of_gap (Y : J → E → ℝ) (j : J) (c : E → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hgap : ∀ k, Y k≠Y j → cost (Y j) c+γ ≤ cost (Y k) c) :
    c ∈ rowChamber Y j := by
  intro k hk
  linarith [hgap k hk]

/-- Uniform gap to every genuinely different edge cut; duplicate rows are
excluded, so an edgeless graph and a constant incidence family are covered. -/
theorem exists_positive_row_gap (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ rowChamber Y j) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k, Y k≠Y j → cost (Y j) c+γ ≤ cost (Y k) c := by
  classical
  let gaps : J → ℝ := fun k => if Y k=Y j then 1 else cost (Y k) c-cost (Y j) c
  let γ := Finset.univ.inf' Finset.univ_nonempty gaps
  refine ⟨γ,?_,?_⟩
  · exact (Finset.lt_inf'_iff _).mpr (fun k _ => by
      dsimp [gaps]
      split_ifs with hk
      · norm_num
      · exact sub_pos.mpr (hc k hk))
  · intro k hk
    have h : γ ≤ gaps k := Finset.inf'_le _ (Finset.mem_univ k)
    dsimp [gaps] at h
    rw [if_neg hk] at h
    change γ ≤ cost (Y k) c-cost (Y j) c at h
    linarith

/-- Repeated labels for a single row do not create a cut tie. -/
theorem rowChamber_of_constant (y : E → ℝ) (j : J) :
    rowChamber (fun _ : J => y) j=Set.univ := by
  ext c
  simp [rowChamber]

theorem positive_capacities_open : IsOpen {c : E → ℝ | ∀ e, 0 < c e} := by
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)

theorem physical_chamber_open (Y : J → E → ℝ) (j : J) :
    IsOpen (chamber Y j ∩ {c : E → ℝ | ∀ e, 0 < c e}) :=
  (chamber_open Y j).inter positive_capacities_open

theorem physical_rowChamber_open (Y : J → E → ℝ) (j : J) :
    IsOpen (rowChamber Y j ∩ {c : E → ℝ | ∀ e, 0 < c e}) :=
  (rowChamber_open Y j).inter positive_capacities_open

end SixBirdsQGGR.FiniteCuts
