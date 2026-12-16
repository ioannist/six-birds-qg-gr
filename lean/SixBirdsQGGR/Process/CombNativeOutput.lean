import SixBirdsQGGR.Process.SequentialComb
import SixBirdsQGGR.Process.OutcomeProbability

/-! Chronological amplitudes for a sequential circuit and local coupled-input
operations. The source, A, link, B and final channel are evaluated before the
process matrix is used. The tester ancillas may have an arbitrary shared state.
The final ancillary context is retained, not replaced by its marginal. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {R E D U V α β γ : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
  [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
variable (C : Circuit R E D U V)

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

def plug (w : Wire → ℂ) (K : CMatrix Qubit (α × Qubit))
    (L : CMatrix Qubit (β × Qubit)) (f : Final) (ab : α × β) : ℂ :=
  ∑ i : Lab, K i.2.1 (ab.1,i.1) * L i.2.2.2 (ab.2,i.2.2.1) * w (attach i f)

theorem sum_chronology (f : Qubit → Qubit → Qubit → Qubit → D → E → ℂ) :
    (∑ bo, ∑ d, ∑ bi, ∑ ao, ∑ e, ∑ ai, f ai ao bi bo d e) =
      ∑ ai, ∑ ao, ∑ bi, ∑ bo, ∑ d, ∑ e, f ai ao bi bo d e := by
  let perm : (Qubit × Qubit × Qubit × Qubit × D × E) ≃
      (Qubit × D × Qubit × Qubit × E × Qubit) :=
    ⟨fun p => (p.2.2.2.1,p.2.2.2.2.1,p.2.2.1,p.2.1,p.2.2.2.2.2,p.1),
     fun q => (q.2.2.2.2.2,q.2.2.2.1,q.2.2.1,q.1,q.2.1,q.2.2.2.2.1),
     fun _ => rfl,fun _ => rfl⟩
  have h := Equiv.sum_comp perm (fun q =>
    f q.2.2.2.2.2 q.2.2.2.1 q.2.2.1 q.1 q.2.1 q.2.2.2.2.1)
  simpa only [Fintype.sum_prod_type,perm] using h.symm

/-- The independently evaluated chronological amplitude has the exact open-wire
plugging return, with the actual source-convention conjugations retained later. -/
theorem final_amplitude_return (K : CMatrix Qubit (α × Qubit))
    (L : CMatrix Qubit (β × Qubit)) (r : R) (u : U) (v : V) (f : Final) (ab : α × β) :
    finalAmplitude C K L r u v f ab = plug (amplitude C r u v) K L f ab := by
  simp only [finalAmplitude,afterB,afterLink,afterA,plug,amplitude,prefixAmplitude,
    Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,attach,finalIndex]
  rw [sum_chronology]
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

def plugOperator (w : Wire → ℂ) (K : CMatrix Qubit (α × Qubit))
    (L : CMatrix Qubit (β × Qubit)) : CMatrix (γ × Final) ((α × β) × γ) :=
  fun f q => if q.2=f.1 then plug w K L f.2 q.1 else 0

theorem native_operator_return (K : CMatrix Qubit (α × Qubit))
    (L : CMatrix Qubit (β × Qubit)) (r : R) (u : U) (v : V) :
    nativeOperator (γ:=γ) C K L r u v = plugOperator (amplitude C r u v) K L := by
  ext f q
  simp only [nativeOperator,plugOperator,final_amplitude_return]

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

end SixBirdsQGGR.Process.Comb
