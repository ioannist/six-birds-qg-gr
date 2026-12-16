import SixBirdsQGGR.Substrate.Inputs.KernelInputs
import SixBirdsQGGR.Substrate.Inputs.FlowShard0
import SixBirdsQGGR.Substrate.Inputs.FlowShard1
import SixBirdsQGGR.Substrate.Inputs.FlowShard2
import SixBirdsQGGR.Substrate.Inputs.FlowShard3
import SixBirdsQGGR.Substrate.Inputs.FlowShard4
import SixBirdsQGGR.Substrate.Inputs.FlowShard5
import SixBirdsQGGR.Substrate.Inputs.FlowShard6
import SixBirdsQGGR.Substrate.Inputs.FlowShard7

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.InputCode
def flowExponent (k : Fin 1304) : ℕ := match (finProdFinEquiv.symm k : Fin 8 × Fin 163).1.val with
 | 0 => FlowShard0.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 1 => FlowShard1.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 2 => FlowShard2.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 3 => FlowShard3.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 4 => FlowShard4.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 5 => FlowShard5.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 6 => FlowShard6.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | _ => FlowShard7.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
def flowPotential (k : Fin 1304) : Fin 32 → ℕ := match (finProdFinEquiv.symm k : Fin 8 × Fin 163).1.val with
 | 0 => FlowShard0.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 1 => FlowShard1.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 2 => FlowShard2.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 3 => FlowShard3.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 4 => FlowShard4.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 5 => FlowShard5.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 6 => FlowShard6.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | _ => FlowShard7.potential (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
theorem all_flow_balance (k : Fin 1304) : Flow.balance (flowExponent k) (allCode k) (flowPotential k) := by
  obtain ⟨⟨s,r⟩,rfl⟩ := (finProdFinEquiv : Fin 8 × Fin 163 ≃ Fin 1304).surjective k
  fin_cases s
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard0.checked r
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard1.checked r
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard2.checked r
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard3.checked r
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard4.checked r
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard5.checked r
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard6.checked r
  · simpa only [flowExponent,flowPotential,allCode,Equiv.symm_apply_apply] using FlowShard7.checked r
def caseIndex (c : Fin 2122) : Fin 1304 := caseIndices[c.val]' (by rw [case_indices_size];exact c.isLt)
def stationaryReference (c : Fin 2122) : Fin 32 → ℝ := Flow.stationary (flowExponent (caseIndex c)) (caseCode c) (flowPotential (caseIndex c))
theorem case_flow_balance (c : Fin 2122) : Flow.balance (flowExponent (caseIndex c)) (caseCode c) (flowPotential (caseIndex c)) := all_flow_balance (caseIndex c)
theorem actual_retained_integer_kernel_return (c : Fin 2122) (i j : Fin 32) :
    retainedK c i j=(Flow.matrix (flowExponent (caseIndex c)) (caseCode c) i j : ℝ)/
      (2 : ℝ)^(flowExponent (caseIndex c)) :=
  Flow.kernel_scaled _ _ (case_flow_balance c).1 i j

theorem stationary_reference_distribution (c : Fin 2122) : GeoSBT.IsDistribution (stationaryReference c) := Flow.stationary_distribution _ _ _ (case_flow_balance c).2.1
theorem stationary_reference_return (c : Fin 2122) (j : Fin 32) : (∑ i,stationaryReference c i*Retained.proxy (retainedK c) i j)=stationaryReference c j := Flow.stationary_return _ _ _ (case_flow_balance c) j
end SixBirdsQGGR.Substrate.InputCode
