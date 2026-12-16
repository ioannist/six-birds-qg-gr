import SixBirdsQGGR.Foundation.HilbertSchmidt

noncomputable section
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.HS

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]

theorem conjTranspose_krausMap (K : α → CMatrix κ ι) (A : CMatrix ι ι) :
    (krausMap K A).conjTranspose = krausMap K A.conjTranspose := by
  simp only [krausMap, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

def krausLinear (K : α → CMatrix κ ι) : CMatrix ι ι →ₗ[ℝ] CMatrix κ κ where
  toFun := krausMap K
  map_add' A B := by
    simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

def krausHermitian (K : α → CMatrix κ ι) : Hermitian ι →ₗ[ℝ] Hermitian κ where
  toFun A := ⟨krausMap K A.val, by
    change (krausMap K A.val).conjTranspose = _
    rw [conjTranspose_krausMap]
    exact congrArg (krausMap K) A.property⟩
  map_add' A B := by
    apply Subtype.ext
    exact (krausLinear K).map_add A.val B.val
  map_smul' c A := by
    apply Subtype.ext
    exact (krausLinear K).map_smul c A.val

/-- A Kraus map represented in the actual real HS carrier. -/
def kraus (K : α → CMatrix κ ι) : HermitianSpace ι →L[ℝ] HermitianSpace κ :=
  ((hermitianEquiv κ).toLinearMap.comp
    ((krausHermitian K).comp (hermitianEquiv ι).symm.toLinearMap)).toContinuousLinearMap

@[simp] theorem toMatrix_kraus (K : α → CMatrix κ ι) (A : HermitianSpace ι) :
    toMatrix (kraus K A) = krausMap K (toMatrix A) := rfl

theorem kraus_trace_preserving [DecidableEq ι] (K : α → CMatrix κ ι)
    (hK : ∑ a, (K a).conjTranspose * K a = 1) (A : HermitianSpace ι) :
    realTrace κ (kraus K A) = realTrace ι A := by
  change (Matrix.trace (krausMap K (toMatrix A))).re = _
  rw [trace_krausMap K hK]
  rfl

/-- The HS adjoint is the Heisenberg Kraus formula, with the operators reversed. -/
theorem kraus_adjoint (K : α → CMatrix κ ι) :
    (kraus K).adjoint = kraus (fun a => (K a).conjTranspose) := by
  have h : kraus K = (kraus (fun a => (K a).conjTranspose)).adjoint := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro A B
    rw [inner_eq_trace, inner_eq_trace, toMatrix_kraus, toMatrix_kraus]
    congr 1
    simp only [krausMap, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.conjTranspose_conjTranspose]
    apply Finset.sum_congr rfl
    intro a _
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (K a) (toMatrix A * (K a).conjTranspose * toMatrix B)
  have hh := congrArg ContinuousLinearMap.adjoint h
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hh

end SixBirdsQGGR.HS
