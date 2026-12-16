import SixBirdsQGGR.Process.CombMixture
import SixBirdsQGGR.Process.CombSources

/-! A concrete complex entangled source with actual inter-visit qubit memory.
No order, process positivity or cone membership is a constructor field. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

def memoryCircuit : Circuit (Fin 1) Qubit Qubit (Fin 1) (Fin 1) where
  source := fun _ p => if p.1 = 0 ∧ p.2 = 0 then 3/5 else
    if p.1 = 1 ∧ p.2 = 1 then (4/5 : ℂ)*Complex.I else 0
  source_normalized := by
    norm_num [Fin.sum_univ_one,Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,
      Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]
  link := fun _ p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  link_complete := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_one,Matrix.one_apply]
  last := fun _ => 1
  last_complete := by simp

theorem memory_positive : (process memoryCircuit).PosSemidef := process_positive _
theorem memory_ordered : OrderedAB (process memoryCircuit) := process_ordered _
theorem memory_trace : Matrix.trace (process memoryCircuit) = 4 := process_trace _
theorem memory_exchanged_ordered : OrderedBA (processBA memoryCircuit) := processBA_ordered _

theorem memory_complex_entry :
    process memoryCircuit (0,0,0,0,0,0) (1,0,1,0,0,0) = -(12/25 : ℂ)*Complex.I := by
  norm_num [process_entry,amplitude,prefixAmplitude,memoryCircuit,
    Fin.sum_univ_one,Fin.sum_univ_two,Matrix.one_apply,finalIndex,
    Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_re,
    Complex.div_im,Complex.normSq]

def forwardCircuit : Circuit (Fin 1) Qubit Qubit (Fin 1) (Fin 1) :=
  { memoryCircuit with link := fun _ => 1, link_complete := by simp }

def memoryBranch : Branch := .ab 1 2 2 1 1 forwardCircuit
def reverseMemoryBranch : Branch := .ba 1 2 2 1 1 forwardCircuit
def balancedBranches (i : Qubit) : Branch := if i=0 then memoryBranch else reverseMemoryBranch

theorem balanced_cone : CausalCone (mixture (fun _ : Qubit => 1/2) balancedBranches) :=
  mixture_cone _ (by intro _; norm_num) _
theorem balanced_trace : Matrix.trace (mixture (fun _ : Qubit => 1/2) balancedBranches) = 4 :=
  mixture_trace _ (by norm_num [Fin.sum_univ_two]) _
theorem balanced_not_coherent : mixture (fun _ : Qubit => 1/2) balancedBranches ≠ WitnessModel.coherent :=
  mixture_not_coherent _ (by intro _; norm_num) _

theorem balanced_not_orderedAB : ¬ OrderedAB (mixture (fun _ : Qubit => 1/2) balancedBranches) := by
  intro h
  have he := congrArg (fun M : CMatrix Lab Lab => M (0,0,0,0) (1,0,0,1))
    ((orderedAB_iff _).mp h).1
  norm_num [replaceBO,discardFinal,mixture,balancedBranches,memoryBranch,
    reverseMemoryBranch,Branch.matrix,processBA,exchange,exchangeWire,
    Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    process_entry,amplitude,prefixAmplitude,forwardCircuit,memoryCircuit,
    finalIndex,Fin.sum_univ_two,Fin.sum_univ_one,Matrix.one_apply,
    Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_re,
    Complex.div_im,Complex.normSq] at he

theorem balanced_not_orderedBA : ¬ OrderedBA (mixture (fun _ : Qubit => 1/2) balancedBranches) := by
  intro h
  have he := congrArg (fun M : CMatrix Lab Lab => M (0,0,0,0) (0,1,1,0))
    ((orderedBA_iff _).mp h).1
  norm_num [replaceAO,discardFinal,mixture,balancedBranches,memoryBranch,
    reverseMemoryBranch,Branch.matrix,processBA,exchange,exchangeWire,
    Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    process_entry,amplitude,prefixAmplitude,forwardCircuit,memoryCircuit,
    finalIndex,Fin.sum_univ_two,Fin.sum_univ_one,Matrix.one_apply,
    Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_re,
    Complex.div_im,Complex.normSq] at he

/-- Operational probability validity alone does not imply fixed-order mixture.
The coherent switch remains the discriminating counterexample. -/
theorem coherent_not_cone : ¬ CausalCone WitnessModel.coherent := by
  intro h
  have hb := MeasurementReturn.measured_cone_bound _ h
  rw [MeasurementReturn.measured_coherent] at hb
  have hr := (Complex.nonneg_iff.mp hb).1
  norm_num [Complex.div_re] at hr

end SixBirdsQGGR.Process.Comb
