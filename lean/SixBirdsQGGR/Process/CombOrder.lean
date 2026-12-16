import SixBirdsQGGR.Process.SequentialComb
import SixBirdsQGGR.Process.OrderedPairing

/-! Process order and normalization derived from finite memory-circuit data.
The only external wire dimensions fixed here are the existing qubit slots. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
variable (C : Circuit R E D U V)

theorem discard_replaceBO : replaceBO (discardFinal (process C)) = discardFinal (process C) := by
  ext i j
  simp only [replaceBO,discard_process,Fin.sum_univ_two]
  split_ifs <;> simp_all

theorem discard_replaceB (i j : Lab) :
    replaceB (discardFinal (process C)) i j =
      if i.2.2 = j.2.2 ∧ i.2.1 = j.2.1 then sourceKernel C i.1 j.1 / 2 else 0 := by
  have hs (a b o p : Qubit) :
      (∑ x : Qubit, ∑ _y : Qubit, prefixKernel C (a,o,x) (b,p,x)) =
        2 * (if o = p then sourceKernel C a b else 0) := by
    calc
      _ = 2 * (∑ x : Qubit, prefixKernel C (a,o,x) (b,p,x)) := by
        simp only [Fin.sum_univ_two]
        ring
      _ = _ := by rw [prefix_discard]
  by_cases hb : i.2.2 = j.2.2
  · simp only [replaceB,if_pos hb,discard_process,if_true]
    rw [hs]
    by_cases ha : i.2.1 = j.2.1 <;> simp [hb,ha] <;> ring
  · simp [replaceB,hb]

theorem discard_ordered_second :
    replaceAO (replaceB (discardFinal (process C))) = replaceB (discardFinal (process C)) := by
  ext i j
  simp only [replaceAO,discard_replaceB]
  split_ifs <;> simp_all

theorem process_ordered : OrderedAB (process C) :=
  (orderedAB_iff _).mpr ⟨discard_replaceBO C,discard_ordered_second C⟩

theorem source_trace : (∑ a, sourceKernel C a a) = 1 := by
  unfold sourceKernel
  rw [Finset.sum_comm]
  exact C.source_normalized

theorem process_trace : Matrix.trace (process C) = 4 := by
  rw [← discardFinal_trace]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,discard_process,if_true]
  have hs (a o : Qubit) :
      (∑ i : Qubit, ∑ _b : Qubit, prefixKernel C (a,o,i) (a,o,i)) =
        2 * sourceKernel C a a := by
    calc
      _ = 2 * (∑ i : Qubit, prefixKernel C (a,o,i) (a,o,i)) := by
        simp only [Fin.sum_univ_two]
        ring
      _ = _ := by rw [prefix_discard]; simp
  simp_rw [hs]
  have h := source_trace C
  simp only [Fin.sum_univ_two] at h ⊢
  linear_combination 4 * h

end SixBirdsQGGR.Process.Comb
