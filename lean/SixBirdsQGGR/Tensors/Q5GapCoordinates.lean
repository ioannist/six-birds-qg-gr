import SixBirdsQGGR.Tensors.Q5DefectTable
import SixBirdsQGGR.Certificates.Q5CapacityIntervalValues

/-! Exact grouped cost and signed endpoint coordinates for every original
Q5 cut. Grouping preserves the cost family; it does not identify full incidence
vectors or erase tied assignments from the graph cut carrier. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.LogCertificate SixBirdsQGGR.Certificates
namespace SixBirdsQGGR.Q5.Gap

def grouped (S : Finset (Fin 8)) (b : Fin 5 → Bool) : Fin 4 → ℤ :=
  ![if b 0≠b 2 then 1 else 0,if b 0≠b 3 then 1 else 0,if b 0≠b 4 then 1 else 0,
    (∑ i : Fin 8,if b (if i.val<4 then 0 else 1)≠decide (i∈S) then 1 else 0)+
      (if b 2≠b 1 then 1 else 0)+(if b 3≠b 1 then 1 else 0)+(if b 4≠b 1 then 1 else 0)]

def capacityVector (t : ℝ) : Fin 4 → ℝ :=
  ![vonNeumannEntropy (Curve.state t 0).matrix,vonNeumannEntropy (Curve.state t 1).matrix,
    vonNeumannEntropy (Curve.state t 2).matrix,Real.log 3]

theorem actualCost_grouped (S : Finset (Fin 8)) (b : Fin 5 → Bool)
    (h : Fin 3 → ℝ) (flat : ℝ) :
    Graph.actualCost S b h flat=∑ j,(grouped S b j : ℝ)*(![h 0,h 1,h 2,flat] j) := by
  rw [Graph.actualCost_decomposition]
  simp [grouped,Graph.terminalCost,Graph.pathCost,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,ite_mul]
  simp only [add_mul,ite_mul,zero_mul,one_mul]
  ring

def difference (S : Finset (Fin 8)) (b : Fin 5 → Bool) : Fin 4 → ℤ :=
  grouped S b-grouped S (tableCutBits S)

def originalGap (S : Finset (Fin 8)) (b : Fin 5 → Bool) (t : ℝ) : ℝ :=
  Graph.actualCost S b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)-
    Graph.actualCost S (tableCutBits S) (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)

theorem originalGap_coordinates (S : Finset (Fin 8)) (b : Fin 5 → Bool) (t : ℝ) :
    originalGap S b t=∑ j,(difference S b j : ℝ)*capacityVector t j := by
  rw [originalGap,actualCost_grouped,actualCost_grouped,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [difference,capacityVector,sub_mul]

def lowerCapacity : Fin 4 → ℚ :=
  ![Curve.intervalEntropyLower 0,Curve.intervalEntropyLower 1,Curve.intervalEntropyLower 2,
    q5LogFlatWitness.lower]
def upperCapacity : Fin 4 → ℚ :=
  ![Curve.intervalEntropyUpper 0,Curve.intervalEntropyUpper 1,Curve.intervalEntropyUpper 2,
    q5LogFlatWitness.upper]

def boxEndpoints : Fin 8 → ℚ :=
  ![lowerCapacity 0,lowerCapacity 1,lowerCapacity 2,lowerCapacity 3,
    upperCapacity 0,upperCapacity 1,upperCapacity 2,upperCapacity 3]

def lowerCoefficients (d : Fin 4 → ℤ) : Fin 8 → ℤ :=
  ![max (d 0) 0,max (d 1) 0,max (d 2) 0,max (d 3) 0,
    min (d 0) 0,min (d 1) 0,min (d 2) 0,min (d 3) 0]
def upperCoefficients (d : Fin 4 → ℤ) : Fin 8 → ℤ :=
  ![min (d 0) 0,min (d 1) 0,min (d 2) 0,min (d 3) 0,
    max (d 0) 0,max (d 1) 0,max (d 2) 0,max (d 3) 0]

def evaluate (c : Fin 8 → ℤ) : ℚ := ∑ j,(c j : ℚ)*boxEndpoints j

theorem signed_int_lower (d : ℤ) (l u : ℝ) :
    signedLower (d : ℝ) l u=((max d 0 : ℤ) : ℝ)*l+((min d 0 : ℤ) : ℝ)*u := by
  by_cases hd : 0 ≤ d
  · have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd
    simp [signedLower,hdR,max_eq_left hd,min_eq_right hd]
  · have hd' : d ≤ 0 := le_of_lt (lt_of_not_ge hd)
    have hdR : ¬(0 : ℝ) ≤ d := by exact_mod_cast hd
    simp [signedLower,hdR,max_eq_right hd',min_eq_left hd']

theorem signed_int_upper (d : ℤ) (l u : ℝ) :
    signedUpper (d : ℝ) l u=((min d 0 : ℤ) : ℝ)*l+((max d 0 : ℤ) : ℝ)*u := by
  by_cases hd : 0 ≤ d
  · have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd
    simp [signedUpper,hdR,max_eq_left hd,min_eq_right hd]
  · have hd' : d ≤ 0 := le_of_lt (lt_of_not_ge hd)
    have hdR : ¬(0 : ℝ) ≤ d := by exact_mod_cast hd
    simp [signedUpper,hdR,max_eq_right hd',min_eq_left hd']

theorem evaluate_lower (d : Fin 4 → ℤ) :
    (evaluate (lowerCoefficients d) : ℝ)=
      ∑ j,signedLower (d j : ℝ) (lowerCapacity j : ℝ) (upperCapacity j : ℝ) := by
  simp [evaluate,lowerCoefficients,boxEndpoints,Fin.sum_univ_succ,signed_int_lower,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  ring

theorem evaluate_upper (d : Fin 4 → ℤ) :
    (evaluate (upperCoefficients d) : ℝ)=
      ∑ j,signedUpper (d j : ℝ) (lowerCapacity j : ℝ) (upperCapacity j : ℝ) := by
  simp [evaluate,upperCoefficients,boxEndpoints,Fin.sum_univ_succ,signed_int_upper,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  ring

theorem original_capacity_boxes (t : ℝ) (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100)
    (j : Fin 4) : (lowerCapacity j : ℝ) ≤ capacityVector t j ∧
      capacityVector t j ≤ (upperCapacity j : ℝ) := by
  fin_cases j
  · exact Curve.entropy_capacity_bernstein_box 0 t ht
  · exact Curve.entropy_capacity_bernstein_box 1 t ht
  · exact Curve.entropy_capacity_bernstein_box 2 t ht
  · exact Curve.flat_capacity_log_box

theorem original_gap_box (S : Finset (Fin 8)) (b : Fin 5 → Bool) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (evaluate (lowerCoefficients (difference S b)) : ℝ) ≤ originalGap S b t ∧
      originalGap S b t ≤ (evaluate (upperCoefficients (difference S b)) : ℝ) := by
  rw [evaluate_lower,evaluate_upper,originalGap_coordinates]
  exact signed_sum_bounds Finset.univ _ _ _ _ (fun j _ => original_capacity_boxes t ht j)

end SixBirdsQGGR.Q5.Gap
