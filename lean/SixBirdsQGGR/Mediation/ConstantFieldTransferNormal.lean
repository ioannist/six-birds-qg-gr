import SixBirdsQGGR.Foundation.Quantum

/-! A complete matter–order transfer with a one-dimensional matter
annihilator has a tensor-unitary relative mediator map. -/

namespace SixBirdsQGGR.Mediation.ConstantFieldTransferNormal

open scoped Matrix Kronecker

variable {A M : Type*} [Fintype A] [Fintype M] [Nonempty A] [Nonempty M]
  [DecidableEq A] [DecidableEq M]

/-- A nonisotropic matter normal cannot be a factor of the relative unitary
between the two complete order transfers. -/
theorem tensor_unitary_left_gram_scalar (H : CMatrix A A) (K : CMatrix M M)
    (hunit : (H ⊗ₖ K)ᴴ * (H ⊗ₖ K) = 1) :
    ∃ t : ℂ, Hᴴ * H = t • 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at hunit
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨m⟩ := ‹Nonempty M›
  have hentry (i j : A) : (Hᴴ * H) i j * (Kᴴ * K) m m = (1 : CMatrix A A) i j := by
    have he := congrFun (congrFun hunit (i, m)) (j, m)
    simpa [Matrix.one_apply, Matrix.kroneckerMap_apply] using he
  have hnonzero : (Kᴴ * K) m m ≠ 0 := by
    intro hk
    simpa [hk] using hentry a a
  refine ⟨((Kᴴ * K) m m)⁻¹, ?_⟩
  ext i j
  simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using
    (eq_mul_inv_iff_mul_eq₀ hnonzero).2 (hentry i j)

end SixBirdsQGGR.Mediation.ConstantFieldTransferNormal

#print axioms SixBirdsQGGR.Mediation.ConstantFieldTransferNormal.tensor_unitary_left_gram_scalar
