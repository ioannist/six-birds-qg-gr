import SixBirdsQGGR.Foundation.HilbertSchmidt

noncomputable section
namespace SixBirdsQGGR.HS

/-- Hermiticity makes the full complex trace real. -/
theorem trace_im_zero {ι : Type*} [Fintype ι] (v : HermitianSpace ι) :
    (Matrix.trace (toMatrix v)).im = 0 := by
  have h := congrArg Matrix.trace (toMatrix_hermitian v)
  rw [Matrix.trace_conjTranspose] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- The real trace kernel is the actual full-trace-zero Hermitian subspace. -/
theorem realTrace_eq_zero_iff {ι : Type*} [Fintype ι] (v : HermitianSpace ι) :
    realTrace ι v = 0 ↔ Matrix.trace (toMatrix v) = 0 := by
  change (Matrix.trace (toMatrix v)).re = 0 ↔ _
  constructor
  · intro h
    apply Complex.ext
    · exact h
    · exact trace_im_zero v
  · intro h
    rw [h]
    rfl

theorem traceless_trace {ι : Type*} [Fintype ι] (v : TracelessSpace ι) :
    Matrix.trace (toMatrix v.val) = 0 := (realTrace_eq_zero_iff v.val).mp v.property

end SixBirdsQGGR.HS
