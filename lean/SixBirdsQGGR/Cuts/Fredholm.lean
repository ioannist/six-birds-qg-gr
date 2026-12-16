import Mathlib

/-! Source-level port of LeverageLayers.DualCertificate's field-linear core.
The original statement/proof is recorded in the source inventory; importing
its unrelated predecessor overlay is unnecessary. Strict inequalities are not
part of this theorem. -/

namespace SixBirdsQGGR.Linear
open Matrix

theorem dual_eq_dot {k : Type*} [Field k] {m : ℕ}
    (φ : Module.Dual k (Fin m → k)) (v : Fin m → k) :
    φ v = (fun i => φ (Pi.single i 1)) ⬝ᵥ v := by
  have hv : (∑ i : Fin m, v i • (Pi.single i (1 : k) : Fin m → k)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    φ v = φ (∑ i : Fin m, v i • (Pi.single i (1 : k) : Fin m → k)) := congrArg φ hv.symm
    _ = (fun i => φ (Pi.single i 1)) ⬝ᵥ v := by
      simp [map_sum, dotProduct, mul_comm]

theorem dual_vanishes_on_solution {k : Type*} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (b χ : Fin m → k)
    (hχ : A.transpose.mulVec χ = 0) (w : Fin n → k) (hw : A.mulVec w = b) :
    χ ⬝ᵥ b = 0 := by
  rw [← hw, dotProduct_mulVec, ← mulVec_transpose, hχ, zero_dotProduct]

theorem fredholm {k : Type*} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (b : Fin m → k) :
    (∃ w, A.mulVec w = b) ↔ ∀ χ, A.transpose.mulVec χ = 0 → χ ⬝ᵥ b = 0 := by
  constructor
  · rintro ⟨w, hw⟩ χ hχ
    exact dual_vanishes_on_solution A b χ hχ w hw
  · intro h
    change b ∈ LinearMap.range A.mulVecLin
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ b).mp
    intro φ hφ
    let χ : Fin m → k := fun i => φ (Pi.single i 1)
    have hz : ∀ w : Fin n → k, χ ⬝ᵥ A.mulVec w = 0 := by
      intro w
      rw [← dual_eq_dot]
      exact (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨w, rfl⟩
    have hχ : A.transpose.mulVec χ = 0 := by
      ext j
      have hj := hz (Pi.single j 1)
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_single_one] at hj
      exact hj
    rw [dual_eq_dot]
    exact h χ hχ

end SixBirdsQGGR.Linear
