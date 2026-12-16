import SixBirdsQGGR.Process.Born

/-! Bilinear ordinary-trace adjoints of actual normalized replacements.
No positivity or Hermiticity restriction is imposed on the tested matrices. -/
noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.Process

def TraceSelfAdjoint {ι : Type*} [Fintype ι]
    (R : CMatrix ι ι → CMatrix ι ι) : Prop :=
  ∀ A B, Matrix.trace (R A * B) = Matrix.trace (A * R B)

theorem trace_relabel_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : CMatrix κ κ) :
    Matrix.trace (A.submatrix e e * B.submatrix e e) = Matrix.trace (A * B) := by
  rw [Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp e (fun i => (A * B) i i)

theorem trace_pullback_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : CMatrix κ κ) (B : CMatrix ι ι) :
    Matrix.trace (A.submatrix e e * B) =
      Matrix.trace (A * B.submatrix e.symm e.symm) := by
  have h : (B.submatrix e.symm e.symm).submatrix e e = B := by
    ext i j
    simp
  rw [← trace_relabel_pair e A (B.submatrix e.symm e.symm), h]

def replaceTail {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : CMatrix (ι × κ) (ι × κ)) : CMatrix (ι × κ) (ι × κ) :=
  (1 / (Fintype.card κ : ℂ)) • (partialTraceRight A ⊗ₖ (1 : CMatrix κ κ))

theorem replaceTail_pairing {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A B : CMatrix (ι × κ) (ι × κ)) :
    Matrix.trace (replaceTail A * B) =
      (1 / (Fintype.card κ : ℂ)) * Matrix.trace (partialTraceRight A * partialTraceRight B) := by
  rw [replaceTail, Matrix.smul_mul, Matrix.trace_smul, trace_tensor_identity]
  rfl

theorem replaceTail_selfAdjoint {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    TraceSelfAdjoint (replaceTail (ι:=ι) (κ:=κ)) := by
  intro A B
  rw [replaceTail_pairing, Matrix.trace_mul_comm A (replaceTail B), replaceTail_pairing,
    Matrix.trace_mul_comm (partialTraceRight B) (partialTraceRight A)]

def replaceAlong {ι κ δ : Type*} [Fintype δ] [DecidableEq δ]
    (e : ι ≃ κ × δ) (A : CMatrix ι ι) : CMatrix ι ι :=
  (replaceTail (A.submatrix e.symm e.symm)).submatrix e e

theorem replaceAlong_selfAdjoint {ι κ δ : Type*}
    [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq δ] (e : ι ≃ κ × δ) :
    TraceSelfAdjoint (replaceAlong e) := by
  intro A B
  change Matrix.trace ((replaceTail (A.submatrix e.symm e.symm)).submatrix e e * B) = _
  rw [trace_pullback_pair, replaceTail_selfAdjoint]
  rw [Matrix.trace_mul_comm A (replaceAlong e B)]
  change _ = Matrix.trace ((replaceTail (B.submatrix e.symm e.symm)).submatrix e e * A)
  rw [trace_pullback_pair, Matrix.trace_mul_comm]
  simp only [Equiv.symm_symm]

def labAOEquiv : Lab ≃ (Qubit × Qubit × Qubit) × Qubit where
  toFun i := ((i.1,i.2.2.1,i.2.2.2),i.2.1)
  invFun p := (p.1.1,p.2,p.1.2.1,p.1.2.2)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨⟨a,c,d⟩,b⟩; rfl

def labBOEquiv : Lab ≃ (Qubit × Qubit × Qubit) × Qubit where
  toFun i := ((i.1,i.2.1,i.2.2.1),i.2.2.2)
  invFun p := (p.1.1,p.1.2.1,p.1.2.2,p.2)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨⟨a,b,c⟩,d⟩; rfl

def labAEquiv : Lab ≃ (Qubit × Qubit) × (Qubit × Qubit) where
  toFun i := ((i.2.2.1,i.2.2.2),(i.1,i.2.1))
  invFun p := (p.2.1,p.2.2,p.1.1,p.1.2)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨⟨c,d⟩,⟨a,b⟩⟩; rfl

def labBEquiv : Lab ≃ (Qubit × Qubit) × (Qubit × Qubit) where
  toFun i := ((i.1,i.2.1),(i.2.2.1,i.2.2.2))
  invFun p := (p.1.1,p.1.2,p.2.1,p.2.2)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

theorem replaceAO_along (A : CMatrix Lab Lab) : replaceAO A = replaceAlong labAOEquiv A := by
  ext i j
  simp [replaceAlong, replaceTail, partialTraceRight, labAOEquiv, replaceAO,
    Matrix.one_apply, div_eq_mul_inv, mul_comm]

theorem replaceBO_along (A : CMatrix Lab Lab) : replaceBO A = replaceAlong labBOEquiv A := by
  ext i j
  simp [replaceAlong, replaceTail, partialTraceRight, labBOEquiv, replaceBO,
    Matrix.one_apply, div_eq_mul_inv, mul_comm]

theorem replaceA_along (A : CMatrix Lab Lab) : replaceA A = replaceAlong labAEquiv A := by
  ext i j
  simp [replaceAlong, replaceTail, partialTraceRight, labAEquiv, replaceA,
    Matrix.one_apply, Fintype.sum_prod_type, div_eq_mul_inv, mul_comm]

theorem replaceB_along (A : CMatrix Lab Lab) : replaceB A = replaceAlong labBEquiv A := by
  ext i j
  simp [replaceAlong, replaceTail, partialTraceRight, labBEquiv, replaceB,
    Matrix.one_apply, Fintype.sum_prod_type, div_eq_mul_inv, mul_comm]

theorem replaceAO_selfAdjoint : TraceSelfAdjoint replaceAO := by
  simpa only [TraceSelfAdjoint, ← replaceAO_along] using replaceAlong_selfAdjoint labAOEquiv

theorem replaceBO_selfAdjoint : TraceSelfAdjoint replaceBO := by
  simpa only [TraceSelfAdjoint, ← replaceBO_along] using replaceAlong_selfAdjoint labBOEquiv

theorem replaceA_selfAdjoint : TraceSelfAdjoint replaceA := by
  simpa only [TraceSelfAdjoint, ← replaceA_along] using replaceAlong_selfAdjoint labAEquiv

theorem replaceB_selfAdjoint : TraceSelfAdjoint replaceB := by
  simpa only [TraceSelfAdjoint, ← replaceB_along] using replaceAlong_selfAdjoint labBEquiv

end SixBirdsQGGR.Process
