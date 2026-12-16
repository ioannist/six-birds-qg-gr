import SixBirdsQGGR.Process.MeasurementReturn

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.MeasurementReturn
open LocalFrame ProductFrame

 theorem test_sum_left {A : Type*} [Fintype A] (M : A → Choi) (N E : Choi) :
    test (∑ a, M a) N E = ∑ a, test (M a) N E := by
  ext i j
  simp [test_apply,Matrix.sum_apply,Finset.sum_mul]

 theorem test_sum_right {A : Type*} [Fintype A] (M : Choi) (N : A → Choi) (E : Choi) :
    test M (∑ a, N a) E = ∑ a, test M (N a) E := by
  ext i j
  simp [test_apply,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]

 theorem test_sum_final {A : Type*} [Fintype A] (M N : Choi) (E : A → Choi) :
    test M N (∑ a, E a) = ∑ a, test M N (E a) := by
  ext i j
  simp [test_apply,Matrix.sum_apply,Finset.mul_sum]

 theorem born_sum_left {A : Type*} [Fintype A] (M : A → Choi) (N E : Choi) (W : CMatrix Wire Wire) :
    bornFinal (∑ a, M a) N E W = ∑ a, bornFinal (M a) N E W := by
  simp only [born_return,test_sum_left,Finset.sum_mul,Matrix.trace_sum]

 theorem born_sum_right {A : Type*} [Fintype A] (M : Choi) (N : A → Choi) (E : Choi) (W : CMatrix Wire Wire) :
    bornFinal M (∑ a, N a) E W = ∑ a, bornFinal M (N a) E W := by
  simp only [born_return,test_sum_right,Finset.sum_mul,Matrix.trace_sum]

 theorem born_sum_final {A : Type*} [Fintype A] (M N : Choi) (E : A → Choi) (W : CMatrix Wire Wire) :
    bornFinal M N (∑ a, E a) W = ∑ a, bornFinal M N (E a) W := by
  simp only [born_return,test_sum_final,Finset.sum_mul,Matrix.trace_sum]

 theorem probability_total (r : Settings) (W : CMatrix Wire Wire) :
    (∑ a : Qubit, ∑ b : Qubit, ∑ c : Qubit, probability r a b c W) =
      bornFinal (∑ a : Qubit, instrument r.1 a) (∑ b : Qubit, instrument r.2.1 b)
        (∑ c : Qubit, finalEffect r.2.2 c) W := by
  simp only [probability,born_sum_left,born_sum_right,born_sum_final]
  simp only [Fin.sum_univ_two]
  ring

 theorem probability_normalized (r : Settings) (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    (∑ a : Qubit, ∑ b : Qubit, ∑ c : Qubit, probability r a b c (switch ψ ρ.matrix)) = 1 := by
  rw [probability_total,final_complete]
  change born (∑ a : Qubit, instrument r.1 a) (∑ b : Qubit, instrument r.2.1 b) (switch ψ ρ.matrix) = 1
  exact born_switch_normalized ψ hψ ρ _ _ (instrument_total_tp _) (instrument_total_tp _)

 theorem probability_at_most_one (r : Settings) (a b c : Qubit)
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    probability r a b c (switch ψ ρ.matrix) ≤ 1 := by
  have hn := fun a b c => probability_nonnegative r a b c _ (switch_positive ψ ρ)
  have hs : probability r a b c (switch ψ ρ.matrix) ≤
      ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, probability r x y z (switch ψ ρ.matrix) := by
    calc
      _ ≤ ∑ z : Qubit, probability r a b z (switch ψ ρ.matrix) :=
        Finset.single_le_sum (fun z _ => hn a b z) (Finset.mem_univ c)
      _ ≤ ∑ y : Qubit, ∑ z : Qubit, probability r a y z (switch ψ ρ.matrix) :=
        Finset.single_le_sum (fun y _ => Finset.sum_nonneg (fun z _ => hn a y z)) (Finset.mem_univ b)
      _ ≤ _ := Finset.single_le_sum (fun x _ => Finset.sum_nonneg
        (fun y _ => Finset.sum_nonneg (fun z _ => hn x y z))) (Finset.mem_univ a)
  rwa [probability_normalized r ψ hψ ρ] at hs

 theorem probability_law (r : Settings) (a b c : Qubit)
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    0 ≤ probability r a b c (switch ψ ρ.matrix) ∧ probability r a b c (switch ψ ρ.matrix) ≤ 1 :=
  ⟨probability_nonnegative r a b c _ (switch_positive ψ ρ),probability_at_most_one r a b c ψ hψ ρ⟩

end SixBirdsQGGR.Process.MeasurementReturn
