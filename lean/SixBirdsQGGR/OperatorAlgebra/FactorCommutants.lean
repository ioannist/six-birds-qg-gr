import SixBirdsQGGR.Foundation.Quantum

noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.FactorCommutants

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem left_unit_mul (H : CMatrix (A × B) (A × B)) (u v x x' : A) (y y' : B) :
    ((Matrix.single u v (1 : ℂ) ⊗ₖ (1 : CMatrix B B))*H) (x,y) (x',y')=
      if x=u then H (v,y) (x',y') else 0 := by
  by_cases h : x=u <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      ite_and, ite_mul, mul_ite, h, eq_comm] <;> aesop

theorem mul_left_unit (H : CMatrix (A × B) (A × B)) (u v x x' : A) (y y' : B) :
    (H*(Matrix.single u v (1 : ℂ) ⊗ₖ (1 : CMatrix B B))) (x,y) (x',y')=
      if x'=v then H (x,y) (u,y') else 0 := by
  by_cases h : x'=v <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      ite_and, ite_mul, mul_ite, h, eq_comm] <;> aesop

theorem right_unit_mul (H : CMatrix (A × B) (A × B)) (u v y y' : B) (x x' : A) :
    (((1 : CMatrix A A) ⊗ₖ Matrix.single u v (1 : ℂ))*H) (x,y) (x',y')=
      if y=u then H (x,v) (x',y') else 0 := by
  by_cases h : y=u <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      ite_and, ite_mul, mul_ite, h, eq_comm] <;> aesop

theorem mul_right_unit (H : CMatrix (A × B) (A × B)) (u v y y' : B) (x x' : A) :
    (H*((1 : CMatrix A A) ⊗ₖ Matrix.single u v (1 : ℂ))) (x,y) (x',y')=
      if y'=v then H (x,y) (x',u) else 0 := by
  by_cases h : y'=v <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      ite_and, ite_mul, mul_ite, h, eq_comm] <;> aesop

theorem commutant_left_iff [Nonempty A] (H : CMatrix (A × B) (A × B)) :
    (∀ O : CMatrix A A, (O ⊗ₖ (1 : CMatrix B B))*H=H*(O ⊗ₖ 1)) ↔
      ∃ Q : CMatrix B B, H=(1 : CMatrix A A) ⊗ₖ Q := by
  constructor
  · intro hc
    let a : A := Classical.choice inferInstance
    refine ⟨fun y y' => H (a,y) (a,y'), ?_⟩
    ext ⟨x,y⟩ ⟨x',y'⟩
    have he := congrArg (fun M : CMatrix (A × B) (A × B) => M (a,y) (x',y'))
      (hc (Matrix.single a x 1))
    dsimp only at he
    rw [left_unit_mul, mul_left_unit] at he
    by_cases h : x=x'
    · subst x'
      simpa using he
    · simpa [h, Ne.symm h] using he
  · rintro ⟨Q,rfl⟩ O
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem commutant_right_iff [Nonempty B] (H : CMatrix (A × B) (A × B)) :
    (∀ O : CMatrix B B, ((1 : CMatrix A A) ⊗ₖ O)*H=H*(1 ⊗ₖ O)) ↔
      ∃ Q : CMatrix A A, H=Q ⊗ₖ (1 : CMatrix B B) := by
  constructor
  · intro hc
    let b : B := Classical.choice inferInstance
    refine ⟨fun x x' => H (x,b) (x',b), ?_⟩
    ext ⟨x,y⟩ ⟨x',y'⟩
    have he := congrArg (fun M : CMatrix (A × B) (A × B) => M (x,b) (x',y'))
      (hc (Matrix.single b y 1))
    dsimp only at he
    rw [right_unit_mul, mul_right_unit] at he
    by_cases h : y=y'
    · subst y'
      simpa using he
    · simpa [h, Ne.symm h] using he
  · rintro ⟨Q,rfl⟩ O
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end SixBirdsQGGR.FactorCommutants
