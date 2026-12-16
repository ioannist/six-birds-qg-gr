import SixBirdsQGGR.Process.CombProbability
import SixBirdsQGGR.Process.CombProgramOutput

/-! The actual chronological output preserves every shared input trace when
both local families are complete. Complete local-program outcome laws follow
from the circuit normalization proof, not from sampled normalization. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {R E D U V α β γ A B : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
  [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  [DecidableEq α] [DecidableEq β] [Fintype A] [Fintype B]
variable (C : Circuit R E D U V)

theorem native_trace_preserved (K : A → CMatrix Qubit (α×Qubit))
    (L : B → CMatrix Qubit (β×Qubit))
    (hK : ∑ a, (K a).conjTranspose*K a = 1)
    (hL : ∑ b, (L b).conjTranspose*L b = 1)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    Matrix.trace (nativeOutput C K L σ) = Matrix.trace σ := by
  have hk : AncTP (sourceChoi K) := by
    intro a b
    have h := sourceChoi_tp K hK a b
    by_cases hab : a=b <;> simpa [hab] using h
  have hl : AncTP (sourceChoi L) := by
    intro a b
    have h := sourceChoi_tp L hL a b
    by_cases hab : a=b <;> simpa [hab] using h
  rw [native_mass_return]
  exact outcome_identity_trace C (sourceChoi K) (sourceChoi L) σ hk hl

def nativeEffect (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit)) :
    CMatrix ((α×β)×γ) ((α×β)×γ) :=
  ∑ r, ∑ u, ∑ v, ∑ a, ∑ b,
    (nativeOperator (γ:=γ) C (K a) (L b) r u v).conjTranspose *
      nativeOperator (γ:=γ) C (K a) (L b) r u v

theorem native_effect_pairing (K : A → CMatrix Qubit (α×Qubit))
    (L : B → CMatrix Qubit (β×Qubit)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    Matrix.trace (nativeOutput C K L σ) = Matrix.trace (nativeEffect C K L * σ) := by
  simp only [nativeOutput,nativeEffect,Matrix.trace_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact Matrix.trace_mul_cycle _ _ _

theorem native_complete (K : A → CMatrix Qubit (α×Qubit))
    (L : B → CMatrix Qubit (β×Qubit))
    (hK : ∑ a, (K a).conjTranspose*K a = 1)
    (hL : ∑ b, (L b).conjTranspose*L b = 1) : nativeEffect (γ:=γ) C K L = 1 := by
  ext i j
  have h := native_trace_preserved C K L hK hL (Matrix.single j i 1)
  rw [native_effect_pairing] at h
  have ht : Matrix.trace (Matrix.single j i (1:ℂ)) = (1:CMatrix ((α×β)×γ) ((α×β)×γ)) i j := by
    by_cases hij : i=j
    · subst j; simp
    · rw [Matrix.trace_single_eq_of_ne j i 1 (Ne.symm hij)]
      simp [Matrix.one_apply,hij]
  simpa [Matrix.trace_mul_single,ht] using h

open Operational.LocalMemory
variable {X Y : Alphabet} {i : Fin X.states} {j : Fin Y.states}

theorem program_total_trace (T : Program X i) (S : Program Y j)
    (σ : CMatrix ((X.memory i×Y.memory j)×γ) ((X.memory i×Y.memory j)×γ)) :
    Matrix.trace (programTotal C T S σ) = Matrix.trace σ :=
  native_trace_preserved C _ _ (family_complete T) (family_complete S) σ

theorem program_joint_law {F : Type*} [Fintype F] (T : Program X i) (S : Program Y j)
    (σ : Density ((X.memory i×Y.memory j)×γ)) (E : F → CMatrix (γ×Final) (γ×Final))
    (hpE : ∀ f, (E f).PosSemidef) (hE : ∑ f, E f = 1) :
    (∑ l, ∑ m, ∑ f, Matrix.trace (E f * programOutput C T S l m σ.matrix)) = 1 ∧
      ∀ l m f, 0 ≤ Matrix.trace (E f * programOutput C T S l m σ.matrix) ∧
        Matrix.trace (E f * programOutput C T S l m σ.matrix) ≤ 1 := by
  simp_rw [program_born_return]
  exact circuit_probability_valid C _ _ _ _ _ _ σ (choi T) (choi S) E
    (choi_positive T) (choi_positive S) hpE (total_tp T) (total_tp S) hE

end SixBirdsQGGR.Process.Comb
