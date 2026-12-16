import SixBirdsQGGR.Process.CombAbstractSelectors
import SixBirdsQGGR.Process.CombControls

/-! Controls at the abstract ordered-process realization boundary: genuinely
complex memory, selected mass, indefinite order and mixtures of both orders. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Comb.Abstract.Controls

def memoryData : Data := fromOrdered (process memoryCircuit) memory_positive memory_ordered memory_trace

theorem memory_reconstructed : process memoryData.circuit=process memoryCircuit :=
  memoryData.circuit_return

theorem memory_complex_retained :
    process memoryData.circuit (0,0,0,0,0,0) (1,0,1,0,0,0)=-(12/25:ℂ)*Complex.I := by
  rw [memory_reconstructed,memory_complex_entry]

theorem memory_reverse_reconstructed :
    (reverseBranch (processBA memoryCircuit) (processBA_positive memoryCircuit)
      memory_exchanged_ordered (processBA_trace memoryCircuit)).matrix=processBA memoryCircuit :=
  reverse_branch_return _ _ _ _

def selected : CMatrix Wire Wire := (1/2:ℂ) • process memoryCircuit

theorem selected_positive : selected.PosSemidef :=
  memory_positive.smul (by norm_num [Complex.nonneg_iff])

theorem selected_ordered : OrderedAB selected := orderedAB_smul _ _ memory_ordered

theorem selected_trace : Matrix.trace selected=2 := by
  rw [selected,Matrix.trace_smul,memory_trace]
  norm_num

theorem selected_no_normalized_branch : ¬∃ b : Branch,b.matrix=selected := by
  rintro ⟨b,hb⟩
  have h := branch_trace b
  rw [hb,selected_trace] at h
  norm_num at h

theorem zero_no_normalized_branch : ¬∃ b : Branch,b.matrix=0 := by
  rintro ⟨b,hb⟩
  have h := branch_trace b
  rw [hb] at h
  norm_num at h

theorem coherent_no_ordered_realization : ¬∃ b : Branch,b.matrix=WitnessModel.coherent := by
  rintro ⟨b,hb⟩
  have hp := branch_positive b
  have ht := branch_trace b
  have ho : OrderedAB b.matrix ∨ OrderedBA b.matrix := by
    cases b with
    | ab _ _ _ _ _ c => exact Or.inl (process_ordered c)
    | ba _ _ _ _ _ c => exact Or.inr (processBA_ordered c)
  exact coherent_not_cone (hb ▸ ordered_cone b.matrix hp ho ht)

theorem balanced_no_single_ordered_branch :
    ¬∃ b : Branch,b.matrix=mixture (fun _ : Qubit => 1/2) balancedBranches := by
  rintro ⟨b,hb⟩
  have ho := (branch_image_iff b.matrix).mp ⟨b,rfl⟩
  rw [hb] at ho
  exact ho.2.1.elim balanced_not_orderedAB balanced_not_orderedBA

/-- A rank-zero prefix is handled by empty support, not an inverse of zero. -/
theorem zero_memory : Fintype.card
    (CombStep.Memory (0:CMatrix Qubit Qubit) Matrix.PosSemidef.zero)=0 := by
  rw [PositiveGramFactor.support_card_eq_rank]
  simp

/-- A perfectly valid Gram factor need not have unit row norm. -/
def nonunitFactor : CMatrix (Fin 1) (Fin 1) := fun _ _ => 2

theorem nonunit_gram : nonunitFactor.conjTranspose*nonunitFactor=4 • (1:CMatrix (Fin 1) (Fin 1)) := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [nonunitFactor,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.smul_apply,Fin.sum_univ_one,Matrix.one_apply]

theorem nonunit_norm : (∑ i,star (nonunitFactor 0 i)*nonunitFactor 0 i)≠1 := by
  norm_num [nonunitFactor,Fin.sum_univ_one]

end SixBirdsQGGR.Process.Comb.Abstract.Controls
