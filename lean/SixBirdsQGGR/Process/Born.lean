import SixBirdsQGGR.Process.Replacement
import SixBirdsQGGR.Foundation.PartialTrace

/-! Ordinary source-convention Choi/Born pairing. Local Choi indices have input
before output. TP is the unnormalized output partial trace equal to identity. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process

abbrev Choi := CMatrix (Qubit × Qubit) (Qubit × Qubit)

def ChoiTP (M : Choi) : Prop :=
  ∀ a b, ∑ x : Qubit, M (a,x) (b,x) = if a = b then 1 else 0

def labTest (M N : Choi) : CMatrix Lab Lab := fun i j =>
  M (i.1,i.2.1) (j.1,j.2.1) * N (i.2.2.1,i.2.2.2) (j.2.2.1,j.2.2.2)

def bornLab (M N : Choi) (L : CMatrix Lab Lab) : ℂ := Matrix.trace (labTest M N * L)

theorem bornLab_AB_formula (ψ : Qubit → ℂ) (M N : Choi) :
    bornLab M N (labAB ψ) =
      ∑ a : Qubit, ∑ b : Qubit, ∑ x : Qubit, ∑ z : Qubit, ∑ y : Qubit,
        M (a,x) (b,z) * N (x,y) (z,y) * (ψ b * star (ψ a)) := by
  simp [bornLab, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    labTest,labAB,ite_and,mul_ite]
  ring

theorem bornLab_BA_formula (ψ : Qubit → ℂ) (M N : Choi) :
    bornLab M N (labBA ψ) =
      ∑ a : Qubit, ∑ b : Qubit, ∑ x : Qubit, ∑ z : Qubit, ∑ y : Qubit,
        M (x,y) (z,y) * N (a,x) (b,z) * (ψ b * star (ψ a)) := by
  simp [bornLab, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    labTest,labBA,ite_and,mul_ite]
  ring

/-- Direct TP contraction; no positivity assumption or affine-basis sampling. -/
theorem bornLab_AB_normalized (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (M N : Choi) (hM : ChoiTP M) (hN : ChoiTP N) : bornLab M N (labAB ψ) = 1 := by
  rw [bornLab_AB_formula]
  have hy (a b x z : Qubit) :
      (∑ y : Qubit, M (a,x) (b,z) * N (x,y) (z,y) * (ψ b * star (ψ a))) =
        M (a,x) (b,z) * (if x = z then 1 else 0) * (ψ b * star (ψ a)) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hN x z]
  simp_rw [hy]
  have hz (a b x : Qubit) :
      (∑ z : Qubit, M (a,x) (b,z) * (if x = z then 1 else 0) * (ψ b * star (ψ a))) =
        M (a,x) (b,x) * (ψ b * star (ψ a)) := by
    simp [mul_ite,ite_mul]
  simp_rw [hz]
  have hx (a b : Qubit) :
      (∑ x : Qubit, M (a,x) (b,x) * (ψ b * star (ψ a))) =
        if a = b then ψ b * star (ψ a) else 0 := by
    rw [← Finset.sum_mul, hM a b]
    split_ifs <;> simp
  simp_rw [hx]
  simpa [Normalized, Fin.sum_univ_two, mul_comm] using hψ

theorem bornLab_BA_swap (ψ : Qubit → ℂ) (M N : Choi) :
    bornLab M N (labBA ψ) = bornLab N M (labAB ψ) := by
  rw [bornLab_BA_formula,bornLab_AB_formula]
  simp only [Fin.sum_univ_two]
  ring

theorem bornLab_BA_normalized (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (M N : Choi) (hM : ChoiTP M) (hN : ChoiTP N) : bornLab M N (labBA ψ) = 1 := by
  rw [bornLab_BA_swap]
  exact bornLab_AB_normalized ψ hψ N M hN hM

theorem bornLab_linear (a b : ℂ) (M N : Choi) (L K : CMatrix Lab Lab) :
    bornLab M N (a • L + b • K) = a * bornLab M N L + b * bornLab M N K := by
  simp [bornLab,Matrix.mul_add,Matrix.trace_add,Matrix.trace_smul]

theorem bornLab_switch_normalized (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (M N : Choi) (hM : ChoiTP M) (hN : ChoiTP N) :
    bornLab M N (discardFinal (switch ψ ρ.matrix)) = 1 := by
  rw [discardFinal_switch,bornLab_linear,bornLab_AB_normalized ψ hψ M N hM hN,
    bornLab_BA_normalized ψ hψ M N hM hN]
  simpa only [mul_one] using control_weights_sum_one ρ

/-- Trace duality for an actual tensor-identity measurement, without positivity. -/
theorem trace_tensor_identity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (T : CMatrix ι ι) (W : CMatrix (ι × κ) (ι × κ)) :
    Matrix.trace ((T ⊗ₖ (1 : CMatrix κ κ)) * W) =
      Matrix.trace (T * partialTraceRight W) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,partialTraceRight]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Explicit reassociation only; the axes themselves are never permuted. -/
def splitWire : Wire ≃ Lab × (Qubit × Qubit) where
  toFun i := (labIndex i,finalIndex i)
  invFun p := attach p.1 p.2
  left_inv := by rintro ⟨a,b,c,d,t,f⟩; rfl
  right_inv := by rintro ⟨⟨a,b,c,d⟩,⟨t,f⟩⟩; rfl

/-- Full Born pairing with the final identity effect in a reassociated basis. -/
def born (M N : Choi) (W : CMatrix Wire Wire) : ℂ :=
  Matrix.trace ((labTest M N ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) *
    W.submatrix splitWire.symm splitWire.symm)

theorem born_reduction (M N : Choi) (W : CMatrix Wire Wire) :
    born M N W = bornLab M N (discardFinal W) := by
  rw [born,trace_tensor_identity]
  have he : partialTraceRight (W.submatrix splitWire.symm splitWire.symm) = discardFinal W := by
    ext i j
    simp [partialTraceRight,Matrix.submatrix_apply,splitWire,Fintype.sum_prod_type,discardFinal,attach]
  rw [he]
  rfl

theorem born_switch_normalized (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (M N : Choi) (hM : ChoiTP M) (hN : ChoiTP N) : born M N (switch ψ ρ.matrix) = 1 := by
  rw [born_reduction]
  exact bornLab_switch_normalized ψ hψ ρ M N hM hN

theorem bornLab_smul_left (a : ℂ) (M N : Choi) (W : CMatrix Lab Lab) :
    bornLab (a • M) N W = a * bornLab M N W := by
  have he : labTest (a • M) N = a • labTest M N := by
    ext i j
    simp [labTest,mul_assoc]
  simp [bornLab,he,Matrix.smul_mul,Matrix.trace_smul]

theorem born_smul_left (a : ℂ) (M N : Choi) (W : CMatrix Wire Wire) :
    born (a • M) N W = a * born M N W := by
  simp only [born_reduction,bornLab_smul_left]

theorem bornLab_sum_left {α : Type*} [Fintype α]
    (M : α → Choi) (N : Choi) (W : CMatrix Lab Lab) :
    bornLab (∑ a, M a) N W = ∑ a, bornLab (M a) N W := by
  have he : labTest (∑ a, M a) N = ∑ a, labTest (M a) N := by
    ext i j
    simp [labTest,Matrix.sum_apply,Finset.sum_mul]
  rw [bornLab,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

theorem bornLab_sum_right {α : Type*} [Fintype α]
    (M : Choi) (N : α → Choi) (W : CMatrix Lab Lab) :
    bornLab M (∑ a, N a) W = ∑ a, bornLab M (N a) W := by
  have he : labTest M (∑ a, N a) = ∑ a, labTest M (N a) := by
    ext i j
    simp [labTest,Matrix.sum_apply,Finset.mul_sum]
  rw [bornLab,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

theorem born_sum_left {α : Type*} [Fintype α]
    (M : α → Choi) (N : Choi) (W : CMatrix Wire Wire) :
    born (∑ a, M a) N W = ∑ a, born (M a) N W := by
  simp only [born_reduction,bornLab_sum_left]

theorem born_sum_right {α : Type*} [Fintype α]
    (M : Choi) (N : α → Choi) (W : CMatrix Wire Wire) :
    born M (∑ a, N a) W = ∑ a, born M (N a) W := by
  simp only [born_reduction,bornLab_sum_right]

/-- All finite local instrument outcome sums, including arbitrary outcome counts.
Only their actual total Choi TP identities are needed for normalization. -/
theorem instrument_normalization {α β : Type*} [Fintype α] [Fintype β]
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (M : α → Choi) (N : β → Choi) (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) :
    (∑ a, ∑ b, born (M a) (N b) (switch ψ ρ.matrix)) = 1 := by
  simp_rw [← born_sum_right]
  rw [← born_sum_left]
  exact born_switch_normalized ψ hψ ρ _ _ hM hN

end SixBirdsQGGR.Process
