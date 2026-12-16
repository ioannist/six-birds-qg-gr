import SixBirdsQGGR.Process.OpenNetworkLinear

/-! Chronological full outputs for raw selected networks. No channel
completeness, normalized branch or positive input is assumed in the exact
matrix return. PSD input separately gives a positive selected output. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OpenNetwork
open Comb
variable {R E D U V α β γ : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
  [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
variable (C : Data R E D U V)

def afterA (K : CMatrix Qubit (α × Qubit)) (r : R) (a : α) (p : Qubit × E) : ℂ :=
  ∑ i, K p.1 (a,i) * C.source r (i,p.2)
def afterLink (K : CMatrix Qubit (α × Qubit)) (r : R) (u : U) (a : α)
    (p : Qubit × D) : ℂ := ∑ q, C.link u p q * afterA C K r a q
def afterB (K : CMatrix Qubit (α × Qubit)) (L : CMatrix Qubit (β × Qubit))
    (r : R) (u : U) (a : α) (b : β) (p : Qubit × D) : ℂ :=
  ∑ i, L p.1 (b,i) * afterLink C K r u a (i,p.2)
def finalAmplitude (K : CMatrix Qubit (α × Qubit)) (L : CMatrix Qubit (β × Qubit))
    (r : R) (u : U) (v : V) (f : Final) (ab : α × β) : ℂ :=
  ∑ p, C.last v f p * afterB C K L r u ab.1 ab.2 p

/-- The independently evaluated chronological amplitude has the exact open-wire
plugging return, with the actual source-convention conjugations retained later. -/
theorem final_amplitude_return (K : CMatrix Qubit (α × Qubit))
    (L : CMatrix Qubit (β × Qubit)) (r : R) (u : U) (v : V) (f : Final) (ab : α × β) :
    finalAmplitude C K L r u v f ab = Comb.plug (amplitude C r u v) K L f ab := by
  simp only [finalAmplitude,afterB,afterLink,afterA,Comb.plug,amplitude,prefixAmplitude,
    Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,attach,finalIndex]
  rw [Comb.sum_chronology]
  apply Finset.sum_congr rfl
  intro ai _
  apply Finset.sum_congr rfl
  intro ao _
  apply Finset.sum_congr rfl
  intro bi _
  apply Finset.sum_congr rfl
  intro bo _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

def nativeOperator (K : CMatrix Qubit (α × Qubit)) (L : CMatrix Qubit (β × Qubit))
    (r : R) (u : U) (v : V) : CMatrix (γ × Final) ((α × β) × γ) :=
  fun f q => if q.2=f.1 then finalAmplitude C K L r u v f.2 q.1 else 0

theorem native_operator_return (K : CMatrix Qubit (α × Qubit))
    (L : CMatrix Qubit (β × Qubit)) (r : R) (u : U) (v : V) :
    nativeOperator (γ:=γ) C K L r u v = Comb.plugOperator (amplitude C r u v) K L := by
  ext f q
  simp only [nativeOperator,Comb.plugOperator,final_amplitude_return]

def nativeOutput {A B : Type*} [Fintype A] [Fintype B]
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (γ × Final) (γ × Final) :=
  ∑ r, ∑ u, ∑ v, ∑ a, ∑ b,
    nativeOperator (γ:=γ) C (K a) (L b) r u v * σ *
      (nativeOperator (γ:=γ) C (K a) (L b) r u v).conjTranspose

theorem native_output_positive {A B : Type*} [Fintype A] [Fintype B]
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (hσ : σ.PosSemidef) :
    (nativeOutput C K L σ).PosSemidef := by
  unfold nativeOutput
  apply Matrix.posSemidef_sum
  intro r _
  apply Matrix.posSemidef_sum
  intro u _
  apply Matrix.posSemidef_sum
  intro v _
  apply Matrix.posSemidef_sum
  intro a _
  exact Matrix.posSemidef_sum _ (fun b _ => hσ.mul_mul_conjTranspose_same
    (nativeOperator (γ:=γ) C (K a) (L b) r u v))

theorem output_return {A B : Type*} [Fintype A] [Fintype B]
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    nativeOutput C K L σ=Comb.testerOutput (matrix C) (sourceChoi K) (sourceChoi L) σ := by
  unfold matrix
  simp_rw [Comb.tester_output_sum,Comb.tester_outer_return]
  unfold nativeOutput
  simp_rw [native_operator_return]

theorem born_return {A B : Type*} [Fintype A] [Fintype B]
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F*nativeOutput C K L σ)=
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (matrix C) := by
  rw [output_return,Comb.tester_output_pairing]

theorem of_circuit_output {A B : Type*} [Fintype A] [Fintype B]
    (C : Circuit R E D U V) (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    nativeOutput (ofCircuit C) K L σ=Comb.nativeOutput C K L σ := rfl

end SixBirdsQGGR.Process.OpenNetwork
