import SixBirdsQGGR.OperatorAlgebra.NormalForm

noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.NormalForm

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem factor_units (a : α) (x x' : A a) (y y' : B a) (c : ℂ) :
    leftHom A B (Pi.single a (Matrix.single x x' c))*
      rightHom A B (Pi.single a (Matrix.single y y' 1))=
      nativeHom A B (Pi.single a (Matrix.single (x,y) (x',y') c)) := by
  rw [leftHom_apply, rightHom_apply, nativeHom_apply, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext g
  by_cases h : g=a
  · subst g
    simp only [Pi.single_eq_same, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.single_kronecker_single, mul_one]
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]

theorem native_single_mem_join (a : α) (M : CMatrix (A a × B a) (A a × B a)) :
    nativeHom A B (Pi.single a M) ∈ leftAlgebra A B ⊔ rightAlgebra A B := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hM hN =>
    simpa only [Pi.single_add, map_add] using Subalgebra.add_mem _ hM hN
  | h_std_basis i j c =>
    rcases i with ⟨x,y⟩
    rcases j with ⟨x',y'⟩
    rw [← factor_units A B a x x' y y' c]
    exact Subalgebra.mul_mem _
      (show leftHom A B (Pi.single a (Matrix.single x x' c)) ∈
        leftAlgebra A B ⊔ rightAlgebra A B from (show leftAlgebra A B ≤ leftAlgebra A B ⊔ rightAlgebra A B from le_sup_left) ⟨_,rfl⟩)
      (show rightHom A B (Pi.single a (Matrix.single y y' 1)) ∈
        leftAlgebra A B ⊔ rightAlgebra A B from (show rightAlgebra A B ≤ leftAlgebra A B ⊔ rightAlgebra A B from le_sup_right) ⟨_,rfl⟩)

/-- Both wedge algebras generate every operator preserving the sector decomposition. -/
theorem left_sup_right : leftAlgebra A B ⊔ rightAlgebra A B=(nativeHom A B).range := by
  apply le_antisymm
  · exact sup_le (left_mem_native A B) (right_mem_native A B)
  · rintro M ⟨N,rfl⟩
    have hN : N=∑ a, Pi.single a (N a) := by
      funext a
      simp
    rw [hN, map_sum]
    exact Subalgebra.sum_mem _ (fun a _ => native_single_mem_join A B a (N a))

theorem left_sup_right_eq_blockAlgebra :
    leftAlgebra A B ⊔ rightAlgebra A B=
      BlockCenter.blockAlgebra (Sigma.fst : Carrier A B → α) := by
  rw [left_sup_right, native_range_eq_blockAlgebra]

end SixBirdsQGGR.NormalForm
