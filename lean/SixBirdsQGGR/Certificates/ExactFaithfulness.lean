import SixBirdsQGGR.Certificates.MatrixChecker
import Mathlib.NumberTheory.Real.Irrational

/-! Faithfulness of all four exact coordinates, and completeness of the
finite matrix equation checks for actual complex equality.  The proof uses
irrationality of sqrt(2); it does not assume a desired matrix equation. -/
namespace SixBirdsQGGR.Certificate

theorem rational_sqrt_two_zero (a b : ℚ) (h : (a:ℝ)+(b:ℝ)*Real.sqrt 2=0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · subst b
    simpa using h
  · have hbr : (b:ℝ)≠0 := by exact_mod_cast hb
    have he : Real.sqrt 2=((-a/b:ℚ):ℝ) := by
      push_cast
      apply (eq_div_iff hbr).mpr
      nlinarith
    exact False.elim (irrational_sqrt_two.ne_rat (-a/b) he)

theorem ExactScalar.value_injective : Function.Injective ExactScalar.value := by
  intro x y h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [ExactScalar.value] at hre him
  have hr : x.a-y.a=0 ∧ x.b-y.b=0 := rational_sqrt_two_zero _ _ (by push_cast; linarith [hre])
  have hi : x.c-y.c=0 ∧ x.d-y.d=0 := rational_sqrt_two_zero _ _ (by push_cast; linarith [him])
  cases x
  cases y
  simp only [ExactScalar.mk.injEq]
  exact ⟨sub_eq_zero.mp hr.1,sub_eq_zero.mp hr.2,sub_eq_zero.mp hi.1,sub_eq_zero.mp hi.2⟩

theorem ExactMatrix.equal_complete {m n : ℕ} {A B : ExactMatrix m n} (h : A.value=B.value) :
    ExactMatrix.equal? A B=true := by
  apply decide_eq_true
  intro i j
  exact ExactScalar.value_injective (congrFun (congrFun h i) j)

theorem ExactMatrix.equal_iff {m n : ℕ} (A B : ExactMatrix m n) :
    ExactMatrix.equal? A B=true ↔ A.value=B.value := ⟨ExactMatrix.equal_sound,ExactMatrix.equal_complete⟩

theorem ExactMatrix.isometry_complete {m n : ℕ} {A : ExactMatrix m n} (h : IsEncoding A.value) :
    ExactMatrix.isometry? A=true := by
  apply ExactMatrix.equal_complete
  simpa only [ExactMatrix.value_mul,ExactMatrix.value_adjoint,ExactMatrix.value_identity] using h

theorem ExactMatrix.isometry_iff {m n : ℕ} (A : ExactMatrix m n) :
    ExactMatrix.isometry? A=true ↔ IsEncoding A.value :=
  ⟨ExactMatrix.isometry_sound,ExactMatrix.isometry_complete⟩

theorem ExactMatrix.intertwines_complete {m n : ℕ} {U : ExactMatrix m m} {V : ExactMatrix m n}
    {L : ExactMatrix n n} (h : U.value*V.value=V.value*L.value) : ExactMatrix.intertwines? U V L=true := by
  apply ExactMatrix.equal_complete
  simpa only [ExactMatrix.value_mul] using h

theorem ExactMatrix.intertwines_iff {m n : ℕ} (U : ExactMatrix m m) (V : ExactMatrix m n)
    (L : ExactMatrix n n) :
    ExactMatrix.intertwines? U V L=true ↔ U.value*V.value=V.value*L.value :=
  ⟨ExactMatrix.intertwines_sound,ExactMatrix.intertwines_complete⟩

theorem isometryOn_complete {m n : ℕ} {raw : Lean.Json} {A : ExactMatrix m n}
    (hd : MatrixOnDenotes raw A) (hA : IsEncoding A.value) : isometryOn? m n raw=true := by
  simp only [isometryOn?,matrixOn_complete hd]
  exact ExactMatrix.isometry_complete hA

theorem isometryOn_iff (m n : ℕ) (raw : Lean.Json) :
    isometryOn? m n raw=true ↔ ∃ A : ExactMatrix m n,MatrixOnDenotes raw A ∧ IsEncoding A.value := by
  constructor
  · exact isometryOn_sound
  · rintro ⟨A,hd,hA⟩
    exact isometryOn_complete hd hA

theorem intertwiningOn_complete {m n : ℕ} {upper encoding lower : Lean.Json}
    {U : ExactMatrix m m} {V : ExactMatrix m n} {L : ExactMatrix n n}
    (hu : MatrixOnDenotes upper U) (hv : MatrixOnDenotes encoding V) (hl : MatrixOnDenotes lower L)
    (h : U.value*V.value=V.value*L.value) : intertwiningOn? m n upper encoding lower=true := by
  simp only [intertwiningOn?,matrixOn_complete hu,matrixOn_complete hv,matrixOn_complete hl]
  exact ExactMatrix.intertwines_complete h

theorem intertwiningOn_iff (m n : ℕ) (upper encoding lower : Lean.Json) :
    intertwiningOn? m n upper encoding lower=true ↔
      ∃ (U : ExactMatrix m m) (V : ExactMatrix m n) (L : ExactMatrix n n),
        MatrixOnDenotes upper U ∧ MatrixOnDenotes encoding V ∧ MatrixOnDenotes lower L ∧
        U.value*V.value=V.value*L.value := by
  constructor
  · exact intertwiningOn_sound
  · rintro ⟨U,V,L,hu,hv,hl,h⟩
    exact intertwiningOn_complete hu hv hl h

end SixBirdsQGGR.Certificate
