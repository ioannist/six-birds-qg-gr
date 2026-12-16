import SixBirdsQGGR.Foundation.WeightedOutput
import SixBirdsQGGR.Operational.HistoryOutputLimits

/-! Full retained F' × target × order output behind the native ancillary
 tester. Geometry enters by its scalar route coefficients. Arbitrary finite
 shared inputs and coupled A/B outcomes are retained without product premises. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.History.Ancillary
open Process InstrumentTrees

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def rawOutput (K : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (γ × Final) (γ × Final) :=
  WeightedOutput.output (ancTest M N) (extendedProcess σ K)

def output (s : Data) (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (γ × Final) (γ × Final) :=
  rawOutput (coefficient s ψ) M N σ

def leafOutput (s : Data) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (γ × Final) (γ × Final) :=
  rawOutput (leafKernel s ψ T l) M N σ

def totalOutput (s : Data) (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (γ × Final) (γ × Final) :=
  rawOutput (totalKernel s ψ T) M N σ

theorem raw_pairing (K : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (E * rawOutput K M N σ) = outcomeProbability M N E σ K :=
  WeightedOutput.pairing _ _ E

theorem output_pairing (s : Data) (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (E * output s ψ M N σ) = response s ψ M N E σ := by
  rw [output,raw_pairing,← evaluate_return]
  rfl

theorem leaf_output_pairing (s : Data) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (E * leafOutput s ψ T l M N σ) = leafResponse s ψ T l M N E σ := by
  rw [leafOutput,raw_pairing,← evaluate_return]
  rfl

theorem total_output_pairing (s : Data) (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (E * totalOutput s ψ T M N σ) = totalResponse s ψ T M N E σ := by
  rw [totalOutput,raw_pairing,← evaluate_return]
  rfl

theorem raw_output_positive (K : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hK : K.PosSemidef) (hM : M.PosSemidef) (hN : N.PosSemidef) (hσ : σ.PosSemidef) :
    (rawOutput K M N σ).PosSemidef :=
  WeightedOutput.positive _ _ (ancTest_positive M N hM hN) (extendedProcess_positive σ K hσ hK)

theorem output_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hσ : σ.PosSemidef) :
    (output s ψ M N σ).PosSemidef :=
  raw_output_positive _ _ _ _ (coefficient_positive s hs ψ) hM hN hσ

theorem leaf_output_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (T : Protocol) (l : Leaves T) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hσ : σ.PosSemidef) :
    (leafOutput s ψ T l M N σ).PosSemidef := by
  apply raw_output_positive _ _ _ _ _ hM hN hσ
  rw [leaf_kernel_return,← coefficient_return]
  exact branch_positive T l _ (coefficient_positive s hs ψ)

theorem output_forget (s : Data) (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    (∑ l, leafOutput s ψ T l M N σ) = totalOutput s ψ T M N σ := by
  classical
  ext f g
  have h := response_forget s ψ T M N (Matrix.single g f 1) σ
  simp_rw [← leaf_output_pairing,← total_output_pairing] at h
  simpa only [Matrix.trace_single_mul,one_mul,one_smul,Matrix.sum_apply] using h

theorem output_trace [DecidableEq γ] (s : Data) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (output s ψ M N σ) = response s ψ M N 1 σ := by
  simpa only [Matrix.one_mul] using output_pairing s ψ M N 1 σ

theorem leaf_output_trace [DecidableEq γ] (s : Data) (ψ : Qubit → ℂ)
    (T : Protocol) (l : Leaves T) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (leafOutput s ψ T l M N σ) = leafResponse s ψ T l M N 1 σ := by
  simpa only [Matrix.one_mul] using leaf_output_pairing s ψ T l M N 1 σ

theorem leaf_output_zero_mass (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (T : Protocol) (l : Leaves T) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hσ : σ.PosSemidef)
    (hm : Limits.outputMass (leafOutput s ψ T l M N σ) = 0) :
    leafOutput s ψ T l M N σ = 0 :=
  Limits.zero_mass_output _ (leaf_output_positive s hs ψ T l M N σ hM hN hσ) hm

end SixBirdsQGGR.Operational.History.Ancillary
