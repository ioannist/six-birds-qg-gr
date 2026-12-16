import SixBirdsQGGR.Foundation.BasisEncoding
import SixBirdsQGGR.Foundation.UnitaryTransport

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem basisEncoding_adjoint (e : ι ≃ κ) : (basisEncoding e)ᴴ=basisEncoding e.symm := by
  ext i j
  have h : j=e i ↔ i=e.symm j := by
    constructor
    · intro h; rw [h,Equiv.symm_apply_apply]
    · intro h; rw [h,Equiv.apply_symm_apply]
  simp [basisEncoding,Matrix.conjTranspose_apply,h]

theorem basisEncoding_onto (e : ι ≃ κ) : basisEncoding e*(basisEncoding e)ᴴ=1 := by
  have h := basisEncoding_isometry e.symm e.symm.injective
  simpa only [IsEncoding,← basisEncoding_adjoint e,Matrix.conjTranspose_conjTranspose] using h

theorem basisEncoding_push (e : ι ≃ κ) (N : CMatrix ι ι) :
    unitaryPush (basisEncoding e) N=N.submatrix e.symm e.symm := by
  have h := basisEncoding_compression e.symm N
  simpa only [← basisEncoding_adjoint e,Matrix.conjTranspose_conjTranspose,unitaryPush] using h

end SixBirdsQGGR
