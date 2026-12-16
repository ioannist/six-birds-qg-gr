import SixBirdsQGGR.Tensors.Q5CutReduction

/-! Exact terminal counts and four original cut costs. Left and right counts
remain separate; merging them would erase the two bridge exceptions. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5.Graph
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def leftCount (A : Finset (Fin 8)) : ℕ := (if 0∈A then 1 else 0)+(if 1∈A then 1 else 0)+(if 2∈A then 1 else 0)+(if 3∈A then 1 else 0)
def rightCount (A : Finset (Fin 8)) : ℕ := (if 4∈A then 1 else 0)+(if 5∈A then 1 else 0)+(if 6∈A then 1 else 0)+(if 7∈A then 1 else 0)

def leftBridge : Finset (Fin 8) := {0,1,2,3}
def rightBridge : Finset (Fin 8) := {4,5,6,7}

theorem counts_add (A : Finset (Fin 8)) : leftCount A+rightCount A=A.card := by
  have hc : ∀ A : Finset (Fin 8),leftCount A+rightCount A=A.card := by decide
  exact hc A

theorem counts_le_four (A : Finset (Fin 8)) : leftCount A≤4 ∧ rightCount A≤4 := by
  have hc : ∀ A : Finset (Fin 8),leftCount A≤4 ∧ rightCount A≤4 := by decide
  exact hc A

theorem leftBridge_counts (A : Finset (Fin 8)) :
    A=leftBridge ↔ leftCount A=4 ∧ rightCount A=0 := by
  have hc : ∀ A : Finset (Fin 8),A=leftBridge ↔ leftCount A=4 ∧ rightCount A=0 := by decide
  exact hc A

theorem rightBridge_counts (A : Finset (Fin 8)) :
    A=rightBridge ↔ leftCount A=0 ∧ rightCount A=4 := by
  have hc : ∀ A : Finset (Fin 8),A=rightBridge ↔ leftCount A=0 ∧ rightCount A=4 := by decide
  exact hc A

theorem terminalCost_counts (A : Finset (Fin 8)) (l r : Bool) (flat : ℝ) :
    terminalCost A (canonicalBits l r) flat=
      ((if l then 4-(leftCount A : ℝ) else (leftCount A : ℝ))+
        (if r then 4-(rightCount A : ℝ) else (rightCount A : ℝ)))*flat := by
  have hi (b : Bool) (p : Prop) [Decidable p] :
      (if b≠decide p then flat else 0)=
        (if b then 1-(if p then (1 : ℝ) else 0) else (if p then (1 : ℝ) else 0))*flat := by
    cases b <;> by_cases hp : p <;> simp [hp]
  simp only [terminalCost,canonicalBits,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [hi l (0∈A),hi l (1∈A),hi l (2∈A),hi l (3∈A),
    hi r (4∈A),hi r (5∈A),hi r (6∈A),hi r (7∈A)]
  simp only [leftCount,rightCount,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  cases l <;> cases r <;> norm_num only [Bool.false_eq_true,if_false,if_true] <;> ring

theorem canonical_cost_counts (A : Finset (Fin 8)) (l r : Bool) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits l r) h flat=
      ((if l then 4-(leftCount A : ℝ) else (leftCount A : ℝ))+
        (if r then 4-(rightCount A : ℝ) else (rightCount A : ℝ)))*flat+
          (if l≠r then ∑ e,h e else 0) := by
  rw [canonical_actualCost,terminalCost_counts]

theorem false_false_cost (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits false false) h flat=(A.card : ℝ)*flat := by
  rw [canonical_cost_counts]
  simp only [Bool.false_eq_true,if_false,ne_eq,not_true_eq_false,add_zero]
  rw [← Nat.cast_add,counts_add]

theorem true_true_cost (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits true true) h flat=(8-(A.card : ℝ))*flat := by
  rw [canonical_cost_counts]
  simp only [if_true,ne_eq,not_true_eq_false,if_false,add_zero]
  have hc : (leftCount A : ℝ)+(rightCount A : ℝ)=(A.card : ℝ) := by exact_mod_cast counts_add A
  congr 1
  linarith

theorem false_true_cost (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits false true) h flat=
      ((leftCount A : ℝ)+4-(rightCount A : ℝ))*flat+∑ e,h e := by
  rw [canonical_cost_counts]
  simp only [Bool.false_eq_true,if_false,if_true,Bool.false_eq_true,ne_eq,Bool.false_ne_true,not_false_eq_true]
  ring

theorem true_false_cost (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits true false) h flat=
      (4-(leftCount A : ℝ)+(rightCount A : ℝ))*flat+∑ e,h e := by
  rw [canonical_cost_counts]
  simp

end SixBirdsQGGR.Q5.Graph
