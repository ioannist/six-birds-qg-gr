import SixBirdsQGGR.Process.CombNativeOutput
import SixBirdsQGGR.Foundation.WeightedOutput

/-! Exact coupled tester/output factorization, for arbitrary complex input
matrices and arbitrary finite Kraus families. No positivity or TP premise is
needed for the full-output identity. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Comb
variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]

def testerRows (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit)) : CMatrix (A×B) ((α×β)×Lab) :=
  fun r p => K r.1 p.2.2.1 (p.1.1,p.2.1) * L r.2 p.2.2.2.2 (p.1.2,p.2.2.2.1)

theorem tester_gram (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit)) :
    ancTest (sourceChoi K) (sourceChoi L) =
      (testerRows K L).conjTranspose * testerRows K L := by
  ext i j
  simp only [ancTest,sourceChoi_entry,Matrix.mul_apply,Matrix.conjTranspose_apply,
    testerRows,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,star_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def embed (w : Wire → ℂ) : CMatrix (OutcomeCarrier α β γ) ((α × β) × γ) := by
  classical
  exact fun p q => if q=(p.1.1,p.2.1) then w (attach p.1.2 p.2.2) else 0

theorem extended_outer (w : Wire → ℂ)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    extendedProcess σ (Matrix.vecMulVec w (star w)) =
      embed (α:=α) (β:=β) (γ:=γ) w * σ * (embed (α:=α) (β:=β) (γ:=γ) w).conjTranspose := by
  classical
  ext i j
  simp [extendedProcess,embed,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Matrix.vecMulVec,Finset.sum_mul,apply_ite,ite_mul,mul_ite]
  ring

theorem compression_embed (w : Wire → ℂ)
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit)) (r : A×B) :
    WeightedOutput.compression (κ:=γ×Final) (testerRows K L r) * embed w =
      plugOperator w (K r.1) (L r.2) := by
  classical
  ext f q
  by_cases h : q.2=f.1 <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,WeightedOutput.compression,
      testerRows,embed,plugOperator,plug,Prod.ext_iff,h,ite_and,ite_mul,mul_ite]

def testerOutput (W : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (γ×Final) (γ×Final) :=
  WeightedOutput.output (ancTest M N) (extendedProcess σ W)

theorem tester_output_pairing (W : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F * testerOutput W M N σ) = outcomeProbability M N F σ W :=
  WeightedOutput.pairing _ _ F

theorem tester_outer_return (w : Wire → ℂ)
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    testerOutput (Matrix.vecMulVec w (star w)) (sourceChoi K) (sourceChoi L) σ =
      ∑ a, ∑ b, plugOperator (γ:=γ) w (K a) (L b) * σ * (plugOperator (γ:=γ) w (K a) (L b)).conjTranspose := by
  rw [testerOutput,tester_gram,WeightedOutput.gram_return,extended_outer]
  simp only [krausMap,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← compression_embed w K L (a,b)]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem tester_output_sum {J : Type*} [Fintype J]
    (W : J → CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    testerOutput (∑ j, W j) M N σ = ∑ j, testerOutput (W j) M N σ := by
  ext f g
  simp only [testerOutput,WeightedOutput.output,extendedProcess,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, ancTest M N i k *
        (σ (k.1,f.1) (i.1,g.1) * W j (attach k.2 f.2) (attach i.2 g.2)) := rfl
    _ = ∑ i, ∑ j, ∑ k, ancTest M N i k *
        (σ (k.1,f.1) (i.1,g.1) * W j (attach k.2 f.2) (attach i.2 g.2)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

end SixBirdsQGGR.Process.Comb
