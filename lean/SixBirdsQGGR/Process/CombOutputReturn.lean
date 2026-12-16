import SixBirdsQGGR.Process.CombTesterOutput

/-! Full matrix return from independently evaluated sequential amplitudes to
the actual shared-ancilla process tester. The result is universal in finite
memory, ancillary dimensions, rectangular local Kraus maps and input matrices. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {R E D U V α β γ A B : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
  [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype A] [Fintype B]
variable (C : Circuit R E D U V)

theorem native_output_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    nativeOutput C K L σ = testerOutput (process C) (sourceChoi K) (sourceChoi L) σ := by
  unfold process
  simp_rw [tester_output_sum,tester_outer_return]
  unfold nativeOutput
  simp_rw [native_operator_return]

theorem native_born_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F * nativeOutput C K L σ) =
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (process C) := by
  rw [native_output_return,tester_output_pairing]

theorem native_nonnegative (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (F : CMatrix (γ×Final) (γ×Final))
    (hσ : σ.PosSemidef) (hF : F.PosSemidef) :
    0 ≤ Matrix.trace (F * nativeOutput C K L σ) :=
  trace_psd_pairing _ _ hF (native_output_positive C K L σ hσ)

/-- Selected Kraus families remain unnormalized. This theorem returns the
actual success mass, not the process's unrelated global trace divided by four. -/
theorem native_mass_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (nativeOutput C K L σ) =
      outcomeProbability (sourceChoi K) (sourceChoi L) 1 σ (process C) := by
  simpa only [Matrix.one_mul] using native_born_return C K L σ 1

end SixBirdsQGGR.Process.Comb
