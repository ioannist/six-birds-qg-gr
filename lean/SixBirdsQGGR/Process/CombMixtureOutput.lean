import SixBirdsQGGR.Process.CombExchangeOutput
import SixBirdsQGGR.Process.CombMixture

/-! Full output return for a finite classical selector over actual AB/BA
circuits, including heterogeneous finite memory dimensions and coupled
shared-ancilla testers. The selector is independent of all tester settings. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Comb
variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]

theorem tester_output_smul (z : ℂ) (W : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    testerOutput (z • W) M N σ = z • testerOutput W M N σ := by
  ext f g
  simp only [testerOutput,WeightedOutput.output,extendedProcess,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def branchOutput (b : Branch) (K : A → CMatrix Qubit (α×Qubit))
    (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) : CMatrix (γ×Final) (γ×Final) :=
  match b with
  | .ab _ _ _ _ _ c => nativeOutput c K L σ
  | .ba _ _ _ _ _ c => nativeOutputBA c K L σ

theorem branch_output_return (b : Branch) (K : A → CMatrix Qubit (α×Qubit))
    (L : B → CMatrix Qubit (β×Qubit)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    branchOutput b K L σ = testerOutput b.matrix (sourceChoi K) (sourceChoi L) σ := by
  cases b with
  | ab _ _ _ _ _ c => exact native_output_return c K L σ
  | ba _ _ _ _ _ c => exact native_output_BA_return c K L σ

variable {J : Type*} [Fintype J]
def mixtureOutput (p : J → ℝ) (bs : J → Branch) (K : A → CMatrix Qubit (α×Qubit))
    (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) : CMatrix (γ×Final) (γ×Final) :=
  ∑ j, (p j : ℂ) • branchOutput (bs j) K L σ

theorem mixture_output_return (p : J → ℝ) (bs : J → Branch)
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    mixtureOutput p bs K L σ = testerOutput (mixture p bs) (sourceChoi K) (sourceChoi L) σ := by
  simp only [mixtureOutput,branch_output_return,mixture,tester_output_sum,tester_output_smul]

theorem mixture_born_return (p : J → ℝ) (bs : J → Branch)
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F * mixtureOutput p bs K L σ) =
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (mixture p bs) := by
  rw [mixture_output_return,tester_output_pairing]

end SixBirdsQGGR.Process.Comb
