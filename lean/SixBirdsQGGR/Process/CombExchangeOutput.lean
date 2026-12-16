import SixBirdsQGGR.Process.CombOutputReturn
import SixBirdsQGGR.Process.CombExchange

/-! Exact BA native-output return with the ancillary lab labels exchanged.
Only the two lab names change; the final context and chronological C circuit
are retained. Equal current traces are not used to identify these outputs. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Comb
variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]

def swapInput (q : (β×α)×γ) : (α×β)×γ := ((q.1.2,q.1.1),q.2)
def swapAncillas (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    CMatrix ((β×α)×γ) ((β×α)×γ) := σ.submatrix swapInput swapInput

theorem sum_two_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (f : I → I → ℂ) :
    (∑ u : J, ∑ v : J, f (e.symm u) (e.symm v)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ v : J, f i (e.symm v) :=
      Equiv.sum_comp e.symm (fun i => ∑ v : J, f i (e.symm v))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e.symm (f i)

theorem tester_exchange_output (W : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    testerOutput (exchange W) M N σ = testerOutput W N M (swapAncillas σ) := by
  let e : ((α×β)×Lab) ≃ ((β×α)×Lab) :=
    ⟨fun p => ((p.1.2,p.1.1),exchangeLab p.2),
     fun p => ((p.1.2,p.1.1),exchangeLab p.2),fun _ => rfl,fun _ => rfl⟩
  ext f g
  simp only [testerOutput,WeightedOutput.output,extendedProcess,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rw [← sum_two_equiv e]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [e,Equiv.coe_fn_symm_mk,Equiv.coe_fn_mk,ancTest,swapAncillas,swapInput,Matrix.submatrix_apply,
    exchange,exchangeWire,exchangeLab,attach]
  ring

variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
variable (C : Circuit R E D U V)

def nativeOutputBA (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) : CMatrix (γ×Final) (γ×Final) :=
  nativeOutput C L K (swapAncillas σ)

theorem native_output_BA_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    nativeOutputBA C K L σ = testerOutput (processBA C) (sourceChoi K) (sourceChoi L) σ := by
  rw [nativeOutputBA,native_output_return,processBA,tester_exchange_output]

theorem native_BA_born_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ))
    (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F * nativeOutputBA C K L σ) =
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (processBA C) := by
  rw [native_output_BA_return,tester_output_pairing]

theorem native_BA_output_positive (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ))
    (hσ : σ.PosSemidef) : (nativeOutputBA C K L σ).PosSemidef :=
  native_output_positive C L K (swapAncillas σ) (hσ.submatrix swapInput)

end SixBirdsQGGR.Process.Comb
