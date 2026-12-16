import SixBirdsQGGR.Replica.PositiveGluing.Glue

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.PositiveGluing
variable {X H I K Y E F : Type*}
variable [Fintype X] [Fintype H] [Fintype I] [Fintype K] [Fintype Y]
  [Fintype E] [Fintype F]
variable [DecidableEq X] [DecidableEq H] [DecidableEq I] [DecidableEq K] [DecidableEq Y]

/-- If interface vertices remain externally pinned, only their actual free
complementary spins are summed. This is an unnormalized graph assignment sum. -/
def pinnedTable (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (w : E→ℝ) (v : F→ℝ)
    (x : X→Bool) (y : Y→Bool) (S : Finset I) (b : S→Bool) : ℝ :=
  ∑ h : H→Bool,∑ j : Interior S→Bool,∑ k : K→Bool,
    weight (glue G Q) (Sum.elim w v)
      (spins x (Sum.elim h (Sum.elim (assemble S b j) k)) y)

theorem pinned_table_glue (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (w : E→ℝ) (v : F→ℝ)
    (x : X→Bool) (y : Y→Bool) (S : Finset I) (b : S→Bool) :
    pinnedTable G Q w v x y S b=
      ∑ j : Interior S→Bool,table G w x (assemble S b j)*table Q v (assemble S b j) y := by
  unfold pinnedTable table
  simp_rw [glue_weight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]

/-- The interface sum is over exactly the admissible full assignments, with
no sum over already fixed boundary spins. Every partial mask extends. -/
theorem pinned_fiber_return (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (w : E→ℝ) (v : F→ℝ)
    (x : X→Bool) (y : Y→Bool) (S : Finset I) (b : S→Bool) :
    pinnedTable G Q w v x y S b=
      ∑ i : Fiber S b,table G w x i.val*table Q v i.val y := by
  rw [pinned_table_glue]
  exact (fiberEquiv S b).sum_comp (fun i => table G w x i.val*table Q v i.val y)
end SixBirdsQGGR.Replica.PositiveGluing
