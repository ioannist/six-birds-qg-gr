import SixBirdsQGGR.Process.ProgramEscape
import SixBirdsQGGR.Operational.HistoryOutputReturn
import SixBirdsQGGR.Entropy.Scaling

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion
open Operational.History.Output

/-- Full output contraction respects the complex adjoint, before positivity. -/
theorem processOutput_adjoint (M N : Choi) (W : CMatrix Wire Wire) :
    (processOutput M N W).conjTranspose =
      processOutput M.conjTranspose N.conjTranspose W.conjTranspose := by
  ext f g
  simp only [Matrix.conjTranspose_apply,processOutput,star_sum,star_mul,labTest]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rankone_trace (Q : CMatrix Final Final) (v : Final → ℂ) :
    Matrix.trace (Matrix.vecMulVec v (star v) * Q) = dotProduct (star v) (Matrix.mulVec Q v) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
    dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change v j * star (v i) * Q i j = star (v i) * (Q i j * v j)
  ring

/-- Positivity of the entire final state is derived by all rank-one final tests;
no output-state positivity assumption is stored in the completion. -/
theorem processOutput_positive (M N : Choi) (W : CMatrix Wire Wire)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hW : W.PosSemidef) :
    (processOutput M N W).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · show (processOutput M N W).conjTranspose = processOutput M N W
    rw [processOutput_adjoint,hM.isHermitian.eq,hN.isHermitian.eq,hW.isHermitian.eq]
  · intro v
    rw [← rankone_trace,← process_output_pairing,ProductFrame.born_return]
    exact trace_psd_pairing _ _
      (MeasurementReturn.test_positive _ _ _ hM hN (Matrix.posSemidef_vecMulVec_self_star v)) hW

variable {I : Type*} [Fintype I] [DecidableEq I]

def mass (Q : CMatrix I I) : ℝ := (Matrix.trace Q).re

/-- Complete fallback is an actual normalized density, chosen only for histories
of zero mass; at every positive history we prepare the exact full quantum output. -/
def normalizedOutput (Q : CMatrix I I) (hQ : Q.PosSemidef) (fallback : Density I) : Density I := by
  classical
  by_cases hz : mass Q = 0
  · exact fallback
  · exact {
      matrix := (mass Q)⁻¹ • Q
      positive := hQ.smul (inv_nonneg.mpr (psd_real_trace_nonneg Q hQ))
      trace_one := by
        rw [Matrix.trace_smul,hermitian_trace_real Q hQ.isHermitian]
        simp only [Complex.real_smul,← Complex.ofReal_mul]
        change (((mass Q)⁻¹ * mass Q : ℝ) : ℂ) = 1
        rw [inv_mul_cancel₀ hz]
        rfl }

theorem normalizedOutput_return (Q : CMatrix I I) (hQ : Q.PosSemidef) (fallback : Density I) :
    mass Q • (normalizedOutput Q hQ fallback).matrix = Q := by
  classical
  by_cases hz : mass Q = 0
  · have hzero : Q = 0 := (psd_real_trace_zero_iff Q hQ).mp hz
    simp [normalizedOutput,hz,hzero,mass]
  · simp [normalizedOutput,hz,smul_smul,mul_inv_cancel₀ hz]

/-- A matrix return gives every downstream linear continuation simultaneously.
The continuation may retain a full quantum/classical record of its own. -/
theorem normalizedOutput_linear_return {J : Type*} [Fintype J]
    (Q : CMatrix I I) (hQ : Q.PosSemidef) (fallback : Density I)
    (L : CMatrix I I →ₗ[ℝ] CMatrix J J) :
    mass Q • L (normalizedOutput Q hQ fallback).matrix = L Q := by
  rw [← L.map_smul,normalizedOutput_return]

variable {X Y A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
  (M : X → A → Choi) (N : Y → B → Choi)
  (hpM : ∀ x a, (M x a).PosSemidef) (hpN : ∀ y b, (N y b).PosSemidef)
  (htM : ∀ x, ChoiTP (∑ a, M x a)) (htN : ∀ y, ChoiTP (∑ b, N y b))

def finalOutput (x : X) (y : Y) (a : A) (b : B) : CMatrix Final Final :=
  processOutput (M x a) (N y b) (switch ψ ρ.matrix)

def finalDensity (fallback : Density Final) (x : X) (y : Y) (a : A) (b : B) : Density Final :=
  normalizedOutput (finalOutput ψ ρ M N x y a b)
    (processOutput_positive _ _ _ (hpM x a) (hpN y b) (switch_positive ψ ρ)) fallback

/-- The trace of each full final state is the previously derived causal AB law. -/
theorem finalOutput_mass (x y a b) :
    mass (finalOutput ψ ρ M N x y a b) =
      (ρ.matrix 0 0).re * orderAB ψ (M x a) (N y b) +
      (1-(ρ.matrix 0 0).re) * orderBA ψ (M x a) (N y b) := by
  have h := reference_marginal ψ M N ρ (fun (_ : Unit) (_ : Unit) => (1 : Choi))
    (fun _ => by simp) x y () a b
  simpa only [reference,Fintype.sum_unique,process_output_pairing,Matrix.one_mul,mass,finalOutput] using h

/-- The same setting-independent two-order selector and same actual classical
A/B sampler now prepare one F density before any final setting is known. -/
theorem prepared_final_return (fallback : Density Final) (x y a b) :
    ((ρ.matrix 0 0).re * (switchAB ψ hψ M N hpM hpN htM htN).joint x y a b +
      (1-(ρ.matrix 0 0).re) * (switchBA ψ hψ M N hpM hpN htM htN).joint y x b a) •
      (finalDensity ψ ρ M N hpM hpN fallback x y a b).matrix = finalOutput ψ ρ M N x y a b := by
  rw [switchAB_return,switchBA_return,← finalOutput_mass]
  exact normalizedOutput_return _ _ fallback

end SixBirdsQGGR.Process.CausalCompletion
