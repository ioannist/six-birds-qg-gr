import SixBirdsQGGR.Substrate.Inputs.FlowCore
import SixBirdsQGGR.Substrate.Inputs.KernelShard0

namespace SixBirdsQGGR.Substrate.InputCode.FlowProbe
def potential : Fin 32 → ℕ := fun j => ![5426977618253957,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5803702543493057,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] j
theorem actual_first_balance : Flow.balance 57 (Shard0.literal0) potential := by decide +kernel
end SixBirdsQGGR.Substrate.InputCode.FlowProbe
