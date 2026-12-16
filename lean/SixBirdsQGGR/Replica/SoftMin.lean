import SixBirdsQGGR.Replica.SoftMin.Controls
import SixBirdsQGGR.Replica.SoftMin.TemperatureLimit

/-! Full original T6.SOFT endpoint only. No gradient, capacity-spectrum,
replica moment, entropy or continuum bridge is inferred from these value laws. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.SoftMinLanding
open Real FiniteSoftMin
variable {J E : Type*} [Fintype J] [Nonempty J] [Fintype E]

theorem singleton_cost_exact (C : J → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hN : Fintype.card J=1) (j : J) : freeEnergy C ε=minimum C ∧ minimum C=C j := by
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hN
  refine ⟨singleton_exact_of_card C ε hε hN,minimum_eq_of_le C j ?_⟩
  intro k
  rw [hi k,hi j]

theorem predecessor_count_return : ((Fintype.card J-1 : ℕ) : ℝ)=(Fintype.card J : ℝ)-1 := by
  rw [Nat.cast_sub (show 1 ≤ Fintype.card J by exact Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one]

/-- The exact original arbitrary finite 0/1 cut-incidence/capacity model:
all positive epsilon, full cardinality, singleton and actual unique gap.
Nonnegative capacities are explicit, although the analytic inequality is
stronger and needs only finite real costs. -/
theorem original_T6_SOFT (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (hc : ∀ e,0 ≤ c e) (hε : 0 < ε) :
    (∀ j,0 ≤ IncidenceSoftMin.costs Y c j) ∧
    FiniteCuts.value Y c-ε*log (Fintype.card J) ≤ IncidenceSoftMin.freeEnergy Y c ε ∧
    IncidenceSoftMin.freeEnergy Y c ε ≤ FiniteCuts.value Y c ∧
    (Fintype.card J=1 → ∀ j,
      IncidenceSoftMin.freeEnergy Y c ε=FiniteCuts.value Y c ∧
      FiniteCuts.value Y c=FiniteCuts.cost (Y j) c) ∧
    (∀ (i : J) (hN : 1 < Fintype.card J),c ∈ FiniteCuts.chamber Y i →
      0 < gap (IncidenceSoftMin.costs Y c) i hN ∧
      0 ≤ FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ∧
      FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ≤
        ε*log (1+((Fintype.card J : ℝ)-1)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε)) ∧
      FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ≤
        ε*((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε)) := by
  obtain ⟨hl,hr⟩ := IncidenceSoftMin.global_cut_family_sandwich Y c ε hε
  refine ⟨IncidenceSoftMin.cost_nonnegative Y c hY hc,hl,hr,?_,?_⟩
  · intro hN j
    exact singleton_cost_exact (IncidenceSoftMin.costs Y c) ε hε hN j
  · intro i hN hu
    simpa only [predecessor_count_return] using IncidenceSoftMin.unique_gap_cut_family Y c ε hε i hN hu

/-- Actual full fixed-terminal finite graph specialization, keeping its own
cut count and original edge-capacity cost. -/
theorem actual_graph_T6_SOFT {V : Type*} [Fintype V] [DecidableEq V]
    (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (ε : ℝ)
    (hc : ∀ e,0 ≤ c e) (hε : 0 < ε) :
    0 ≤ CutGraph.minCut G T A c ∧
    CutGraph.minCut G T A c-ε*log (Fintype.card (CutGraph.Cut T A)) ≤ GraphSoftMin.freeEnergy G T A c ε ∧
    GraphSoftMin.freeEnergy G T A c ε ≤ CutGraph.minCut G T A c ∧
    (∀ s : CutGraph.Cut T A,GraphSoftMin.cost G T A c s=
      FiniteCuts.cost (CutGraph.incidence G T A s) c) :=
  ⟨GraphSoftMin.minimum_nonnegative G T A c hc,
    (GraphSoftMin.graph_sandwich G T A c ε hε).1,
    (GraphSoftMin.graph_sandwich G T A c ε hε).2,GraphSoftMin.cost_incidence_return G T A c⟩

end SixBirdsQGGR.Replica.SoftMinLanding
