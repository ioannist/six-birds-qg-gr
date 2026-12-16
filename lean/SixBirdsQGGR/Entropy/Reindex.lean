import SixBirdsQGGR.Entropy.Rectangular

/-! Intrinsic entropy under a full coordinate equivalence, retaining every
ambient zero. This does not replace a physical carrier by its support. -/
noncomputable section
namespace SixBirdsQGGR
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem vonNeumannEntropy_submatrix_equiv (M : CMatrix A A) (hM : M.IsHermitian) (e : B ≃ A) :
    vonNeumannEntropy (M.submatrix e e)=vonNeumannEntropy M := by
  rw [vonNeumannEntropy_roots _ (hM.submatrix e),vonNeumannEntropy_roots M hM]
  have hc : (M.submatrix e e).charpoly=M.charpoly := by
    exact Matrix.charpoly_reindex e.symm M
  rw [hc]

end SixBirdsQGGR
