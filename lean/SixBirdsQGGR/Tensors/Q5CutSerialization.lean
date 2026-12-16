import SixBirdsQGGR.Tensors.Q5DefectTable

/-! Exact little-endian serialization of all original interior assignments.
The sorted list retains every minimizing assignment, including both members
of a tie. Full fourteen-edge incidence is a separate readout. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def serialBits (n : Fin 32) (i : Fin 5) : Bool := n.val.testBit i.val
def bitsNumber (b : Fin 5 → Bool) : ℕ := ∑ i,if b i then 2^i.val else 0

theorem bitsNumber_lt (b : Fin 5 → Bool) : bitsNumber b<32 := by
  have h : ∀ b : Fin 5 → Bool,bitsNumber b<32 := by decide
  exact h b

def encodedBits (b : Fin 5 → Bool) : Fin 32 := ⟨bitsNumber b,bitsNumber_lt b⟩

theorem serialBits_encoded (b : Fin 5 → Bool) : serialBits (encodedBits b)=b := by
  have h : ∀ b : Fin 5 → Bool,serialBits (encodedBits b)=b := by decide
  exact h b

theorem encodedBits_serial (n : Fin 32) : encodedBits (serialBits n)=n := by
  have h : ∀ n : Fin 32,encodedBits (serialBits n)=n := by decide
  exact h n

def bitsEquiv : Fin 32 ≃ (Fin 5 → Bool) where
  toFun := serialBits
  invFun := encodedBits
  left_inv := encodedBits_serial
  right_inv := serialBits_encoded

instance decidableExpectedMinimizing (A : Finset (Fin 8)) (b : Fin 5 → Bool) :
    Decidable (expectedMinimizing A b) := by
  unfold expectedMinimizing
  infer_instance

def serialMinimizers (A : Finset (Fin 8)) : List (Fin 32) :=
  (List.finRange 32).filter (fun n => decide (expectedMinimizing A (serialBits n)))

theorem serialMinimizers_mem (A : Finset (Fin 8)) (n : Fin 32) :
    n∈serialMinimizers A ↔ expectedMinimizing A (serialBits n) := by
  simp [serialMinimizers]

theorem serialMinimizers_ordered (A : Finset (Fin 8)) :
    (serialMinimizers A).Pairwise (·<·) := by
  have h : ∀ A : Finset (Fin 8),(serialMinimizers A).Pairwise (·<·) := by decide
  exact h A

theorem serialMinimizers_nodup (A : Finset (Fin 8)) : (serialMinimizers A).Nodup := by
  have h : ∀ A : Finset (Fin 8),(serialMinimizers A).Nodup := by decide
  exact h A

theorem serialMinimizers_nonempty (A : Finset (Fin 8)) : serialMinimizers A≠[] := by
  have h : ∀ A : Finset (Fin 8),serialMinimizers A≠[] := by decide
  exact h A

theorem serialMinimizers_actual_iff (A : Finset (Fin 8)) (b : Fin 5 → Bool)
    (t : ℝ) (ht : |t|<1) :
    encodedBits b∈serialMinimizers A ↔
      Graph.actualCost A b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
        CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t) := by
  rw [serialMinimizers_mem,serialBits_encoded]
  exact (unit_minimizing_iff t ht A b).symm

def naturalIncidence (A : Finset (Fin 8)) (b : Fin 5 → Bool) (e : Graph.Edge) : ℕ :=
  if (Graph.cutOfBits A b).val (Graph.graph.source e)≠
    (Graph.cutOfBits A b).val (Graph.graph.target e) then 1 else 0

theorem naturalIncidence_real_return (A : Finset (Fin 8)) (b : Fin 5 → Bool) (e : Graph.Edge) :
    (naturalIncidence A b e:ℝ)=
      CutGraph.incidence Graph.graph Graph.terminals (Graph.region A) (Graph.cutOfBits A b) e := by
  unfold naturalIncidence CutGraph.incidence
  split_ifs <;> norm_num

theorem serialMinimizers_table_head (A : Finset (Fin 8)) :
    (serialMinimizers A).head?=some (encodedBits (tableCutBits A)) := by
  have h : ∀ A : Finset (Fin 8),
    (serialMinimizers A).head?=some (encodedBits (tableCutBits A)) := by decide
  exact h A

theorem serial_unique_cut_iff (A : Finset (Fin 8)) (t : ℝ) (ht : |t|<1) :
    (serialMinimizers A).length=1 ↔
      ∃! b : Fin 5 → Bool,Graph.actualCost A b
        (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
          CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t) := by
  have h : ∀ A : Finset (Fin 8),(serialMinimizers A).length=1 ↔
      ∃ b : Fin 5 → Bool,expectedMinimizing A b ∧
        ∀ c,expectedMinimizing A c → c=b := by decide
  simpa only [ExistsUnique,unit_minimizing_iff t ht] using h A

end SixBirdsQGGR.Q5
