import SixBirdsQGGR.Replica.PositiveGluing.Glue
import SixBirdsQGGR.Replica.Valuation

noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.PositiveGluing
open Real FiniteSoftMin
variable {X H I K Y E F : Type*}
variable [Fintype X] [Fintype H] [Fintype I] [Fintype K] [Fintype Y]
  [Fintype E] [Fintype F]
variable [DecidableEq X]
variable [DecidableEq H]
variable [DecidableEq I]
variable [DecidableEq K]
variable [DecidableEq Y]


def hardTable (G : CutGraph.Graph (X ⊕ (H ⊕ Y)) E) (c : E→ℝ)
    (x : X→Bool) (y : Y→Bool) : ℝ := minimum (fun h : H→Bool => energy G c (spins x h y))

theorem glue_energy (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (c : E→ℝ) (d : F→ℝ)
    (x : X→Bool) (h : H→Bool) (i : I→Bool) (k : K→Bool) (y : Y→Bool) :
    energy (glue G Q) (Sum.elim c d) (spins x (Sum.elim h (Sum.elim i k)) y)=
      energy G c (spins x h i)+energy Q d (spins i k y) := by
  rw [energy,Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;>
    simp only [glue,Sum.elim_inl,Sum.elim_inr,spins_left,spins_right]

theorem assignment_decomposition (s : H ⊕ (I ⊕ K)→Bool) :
    ∃ h i k,s=Sum.elim h (Sum.elim i k) := by
  refine ⟨fun h => s (Sum.inl h),fun i => s (Sum.inr (Sum.inl i)),
    fun k => s (Sum.inr (Sum.inr k)),?_⟩
  funext v
  rcases v with h|i|k <;> rfl

/-- Exact min-plus coordinate return for the actual glued graph, from actual
assignment energies and attained minima. This is not a defined target field. -/
theorem hard_table_glue (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (c : E→ℝ) (d : F→ℝ)
    (x : X→Bool) (y : Y→Bool) :
    hardTable (glue G Q) (Sum.elim c d) x y=
      minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y) := by
  obtain ⟨i,hi⟩ := minimum_attained (fun i : I→Bool => hardTable G c x i+hardTable Q d i y)
  obtain ⟨h,hh⟩ := minimum_attained (fun h : H→Bool => energy G c (spins x h i))
  obtain ⟨k,hk⟩ := minimum_attained (fun k : K→Bool => energy Q d (spins i k y))
  change energy G c (spins x h i)=hardTable G c x i at hh
  change energy Q d (spins i k y)=hardTable Q d i y at hk
  unfold hardTable
  rw [minimum_eq_of_le _ (Sum.elim h (Sum.elim i k)) (by
    intro s
    obtain ⟨h',i',k',rfl⟩ := assignment_decomposition s
    rw [glue_energy,glue_energy,hh,hk]
    have hm := minimum_le (fun j : I→Bool => hardTable G c x j+hardTable Q d j y) i'
    rw [← hi] at hm
    exact hm.trans (add_le_add
      (minimum_le (fun h : H→Bool => energy G c (spins x h i')) h')
      (minimum_le (fun k : K→Bool => energy Q d (spins i' k y)) k')))]
  rw [glue_energy,hh,hk]
  exact hi

theorem table_q_return (G : CutGraph.Graph (X ⊕ (H ⊕ Y)) E) (c : E→ℝ)
    (q : ℝ) (x : X→Bool) (y : Y→Bool) :
    table G (fun e => exp (-c e*log q)) x y=
      evaluateQ (fun h : H→Bool => energy G c (spins x h y)) q := by
  unfold table evaluateQ
  apply Finset.sum_congr rfl
  intro h _
  simpa [div_eq_mul_inv] using weight_exponential G c (log q)⁻¹ (spins x h y)

theorem table_valuation_limit (G : CutGraph.Graph (X ⊕ (H ⊕ Y)) E) (c : E→ℝ)
    (x : X→Bool) (y : Y→Bool) :
    Tendsto (fun q : ℝ => -log (table G (fun e => exp (-c e*log q)) x y)/log q)
      atTop (𝓝 (hardTable G c x y)) := by
  simp_rw [table_q_return]
  exact valuation_limit _

theorem glued_valuation_limit (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (c : E→ℝ) (d : F→ℝ)
    (x : X→Bool) (y : Y→Bool) :
    Tendsto (fun q : ℝ => -log (∑ i : I→Bool,
      table G (fun e => exp (-c e*log q)) x i*
      table Q (fun f => exp (-d f*log q)) i y)/log q)
      atTop (𝓝 (minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y))) := by
  have h := table_valuation_limit (glue G Q) (Sum.elim c d) x y
  rw [hard_table_glue] at h
  convert h using 1
  funext q
  congr 2
  have he : (fun e : E ⊕ F => exp (-Sum.elim c d e*log q))=
      Sum.elim (fun e => exp (-c e*log q)) (fun f => exp (-d f*log q)) := by
    funext e
    cases e <;> rfl
  rw [he,table_glue]
end SixBirdsQGGR.Replica.PositiveGluing
