import SixBirdsQGGR.Tensors.Q5GapCoordinates

/-! Original grouped coefficient bounds and a quantitative four-capacity
Lipschitz estimate. This retains all original assignments and physical masks. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5.Gap

theorem grouped_range (S : Finset (Fin 8)) (b : Fin 5 → Bool) (j : Fin 4) :
    0 ≤ grouped S b j ∧ grouped S b j ≤ 11 := by
  have hi (p : Prop) [Decidable p] : 0 ≤ (if p then 1 else 0 : ℤ) ∧
      (if p then 1 else 0 : ℤ) ≤ 1 := by split_ifs <;> norm_num
  fin_cases j
  · exact ⟨(hi _).1,(hi _).2.trans (by norm_num)⟩
  · exact ⟨(hi _).1,(hi _).2.trans (by norm_num)⟩
  · exact ⟨(hi _).1,(hi _).2.trans (by norm_num)⟩
  · have hsl : 0 ≤ ∑ i : Fin 8,(if b (if i.val<4 then 0 else 1)≠decide (i∈S) then 1 else 0 : ℤ) :=
      Finset.sum_nonneg (fun i _ => (hi _).1)
    have hsu : (∑ i : Fin 8,(if b (if i.val<4 then 0 else 1)≠decide (i∈S) then 1 else 0 : ℤ)) ≤ 8 := by
      calc
        _ ≤ ∑ _i : Fin 8,(1 : ℤ) := Finset.sum_le_sum (fun i _ => (hi _).2)
        _ = 8 := by norm_num
    have h2 := hi (b 2≠b 1)
    have h3 := hi (b 3≠b 1)
    have h4 := hi (b 4≠b 1)
    change 0 ≤ (∑ i : Fin 8,(if b (if i.val<4 then 0 else 1)≠decide (i∈S) then 1 else 0 : ℤ))+
        (if b 2≠b 1 then 1 else 0)+(if b 3≠b 1 then 1 else 0)+(if b 4≠b 1 then 1 else 0) ∧
      (∑ i : Fin 8,(if b (if i.val<4 then 0 else 1)≠decide (i∈S) then 1 else 0 : ℤ))+
        (if b 2≠b 1 then 1 else 0)+(if b 3≠b 1 then 1 else 0)+(if b 4≠b 1 then 1 else 0) ≤ 11
    omega

theorem difference_abs_le (S : Finset (Fin 8)) (b : Fin 5 → Bool) (j : Fin 4) :
    |(difference S b j : ℝ)| ≤ 11 := by
  have h1 := grouped_range S b j
  have h2 := grouped_range S (tableCutBits S) j
  have hh : |difference S b j| ≤ 11 := by
    change |grouped S b j-grouped S (tableCutBits S) j| ≤ 11
    exact abs_le.mpr ⟨by omega,by omega⟩
  exact_mod_cast hh

def groupedCost (S : Finset (Fin 8)) (b : Fin 5 → Bool) (v : Fin 4 → ℝ) : ℝ :=
  ∑ j,(grouped S b j : ℝ)*v j

theorem groupedCost_difference (S : Finset (Fin 8)) (b : Fin 5 → Bool) (v : Fin 4 → ℝ) :
    groupedCost S b v-groupedCost S (tableCutBits S) v=∑ j,(difference S b j : ℝ)*v j := by
  simp [groupedCost,difference,sub_mul,Finset.sum_sub_distrib]

theorem gap_lipschitz (S : Finset (Fin 8)) (b : Fin 5 → Bool)
    (v w : Fin 4 → ℝ) (δ : ℝ) (hδ : ∀ j,|v j-w j| ≤ δ) :
    |(∑ j,(difference S b j : ℝ)*v j)-∑ j,(difference S b j : ℝ)*w j| ≤ 44*δ := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ j,|(difference S b j : ℝ)*(v j-w j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4,(11 : ℝ)*δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (difference_abs_le S b j) (hδ j) (abs_nonneg _) (by norm_num)
    _ = 44*δ := by simp; ring

end SixBirdsQGGR.Q5.Gap
