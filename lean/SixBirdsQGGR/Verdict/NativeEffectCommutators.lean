import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Ring

/-! Finite-matrix steps in the native effect-span proof. Finite opposite
adjoints generate the imaginary commutator as a real-linear combination.
For mediator coefficients with real diagonal and one common off-diagonal
direction, the cross-commutation test forces one local coefficient family
to be abelian. -/

set_option autoImplicit false

namespace SixBirdsQGGR.Verdict.NativeEffectCommutators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real diagonal plus one real coefficient of the retained direction. -/
def diagonalDirection (H : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {A | ∃ (d : ι → ℝ) (a : ℝ),
    A = Matrix.diagonal (fun i => (d i : ℂ)) + (a : ℂ) • H}

/-- The Hermitian commutator with its factor of `i`. -/
def imaginaryCommutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.I • (A * B - B * A)

/-- The two finite adjoints are a real-linear test for the commutator. -/
theorem finite_adjoint_difference (F E : Matrix ι ι ℂ) (a b : ℝ) :
    let U := (a : ℂ) • (1 : Matrix ι ι ℂ) + ((b : ℂ) * Complex.I) • F
    let V := (a : ℂ) • (1 : Matrix ι ι ℂ) - ((b : ℂ) * Complex.I) • F
    U * E * V - V * E * U = (2 * a * b : ℝ) • imaginaryCommutator F E := by
  dsimp
  ext i j
  simp only [imaginaryCommutator, add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    one_mul, mul_one, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

theorem commutator_mem_of_finite_adjoints
    (N : Submodule ℝ (Matrix ι ι ℂ)) (F E : Matrix ι ι ℂ) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hplus : ((a : ℂ) • 1 + ((b : ℂ) * Complex.I) • F) * E *
      ((a : ℂ) • 1 - ((b : ℂ) * Complex.I) • F) ∈ N)
    (hminus : ((a : ℂ) • 1 - ((b : ℂ) * Complex.I) • F) * E *
      ((a : ℂ) • 1 + ((b : ℂ) * Complex.I) • F) ∈ N) :
    imaginaryCommutator F E ∈ N := by
  have h := N.sub_mem hplus hminus
  rw [finite_adjoint_difference F E a b] at h
  have recovered := N.smul_mem (2 * a * b)⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb),
    one_smul] at recovered
  exact recovered

/-- The original adjoint and its inverse carry commutator invariance through
the entire word. `V` is the actual inverse of `U`. -/
theorem adjoint_preserves_commutator_invariance
    (N : Submodule ℝ (Matrix ι ι ℂ)) (U V K : Matrix ι ι ℂ)
    (hUV : U * V = 1)
    (hforward : ∀ E ∈ N, U * E * V ∈ N)
    (hbackward : ∀ E ∈ N, V * E * U ∈ N)
    (hK : ∀ E ∈ N, imaginaryCommutator K E ∈ N) :
    ∀ E ∈ N, imaginaryCommutator (U * K * V) E ∈ N := by
  intro E hE
  have hm := hforward _ (hK _ (hbackward E hE))
  have positive : U * (K * (V * E * U)) * V = U * K * V * E := by
    calc
      _ = U * K * V * E * (U * V) := by simp only [mul_assoc]
      _ = _ := by simp [hUV]
  have negative : U * ((V * E * U) * K) * V = E * (U * K * V) := by
    calc
      _ = (U * V) * E * (U * K * V) := by simp only [mul_assoc]
      _ = _ := by simp [hUV]
  simpa only [imaginaryCommutator, Matrix.mul_smul, Matrix.smul_mul, mul_sub,
    sub_mul, positive, negative] using hm

/-- The finite cycle supplies the sum of the Pauli directions. A finite
sign adjoint that preserves one direction and reverses the others extracts
the selected direction by addition in the reached effect space. -/
theorem commutator_invariance_of_finite_cycle_and_sign
    (N : Submodule ℝ (Matrix ι ι ℂ)) (F K U V : Matrix ι ι ℂ)
    (hcycle : ∀ E ∈ N,
      ((1 / 2 : ℂ) • 1 - (Complex.I / 2) • F) * E *
        ((1 / 2 : ℂ) • 1 + (Complex.I / 2) • F) ∈ N)
    (hcycleInv : ∀ E ∈ N,
      ((1 / 2 : ℂ) • 1 + (Complex.I / 2) • F) * E *
        ((1 / 2 : ℂ) • 1 - (Complex.I / 2) • F) ∈ N)
    (hUV : U * V = 1)
    (hforward : ∀ E ∈ N, U * E * V ∈ N)
    (hbackward : ∀ E ∈ N, V * E * U ∈ N)
    (hsign : U * F * V = (2 : ℝ) • K - F) :
    ∀ E ∈ N, imaginaryCommutator K E ∈ N := by
  have hF : ∀ E ∈ N, imaginaryCommutator F E ∈ N := by
    intro E hE
    have halfCast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    have halfImag : (1 / 2 : ℂ) * Complex.I = Complex.I / 2 := by ring
    apply commutator_mem_of_finite_adjoints N F E (1 / 2) (1 / 2)
    · norm_num
    · norm_num
    · simpa only [halfImag, halfCast] using hcycleInv E hE
    · simpa only [halfImag, halfCast] using hcycle E hE
  intro E hE
  have hm := N.add_mem
    (adjoint_preserves_commutator_invariance N U V F hUV hforward hbackward hF E hE)
    (hF E hE)
  rw [hsign] at hm
  have heq : imaginaryCommutator ((2 : ℝ) • K - F) E + imaginaryCommutator F E =
      (2 : ℝ) • imaginaryCommutator K E := by
    ext i j
    simp only [imaginaryCommutator, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
    ring
  rw [heq] at hm
  have recovered := N.smul_mem (2 : ℝ)⁻¹ hm
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at recovered
  exact recovered

private theorem commutator_apply
    (H : Matrix ι ι ℂ) (d e : ι → ℝ) (a b : ℝ) (i j : ι) :
    let A := Matrix.diagonal (fun k => (d k : ℂ)) + (a : ℂ) • H
    let B := Matrix.diagonal (fun k => (e k : ℂ)) + (b : ℂ) • H
    (A * B - B * A) i j =
      ((b * (d i - d j) - a * (e i - e j) : ℝ) : ℂ) * H i j := by
  dsimp
  simp only [add_mul, mul_add, Matrix.add_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Complex.ofReal_sub, Complex.ofReal_mul]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]
    ring

/-- Closure of the retained coefficient space under this cross-bracket
forces the two actual coefficients to commute. -/
theorem commute_of_commutator_mem (H A B : Matrix ι ι ℂ)
    (hA : A ∈ diagonalDirection H) (hB : B ∈ diagonalDirection H)
    (hbracket : imaginaryCommutator A B ∈ diagonalDirection H) : Commute A B := by
  obtain ⟨d, a, rfl⟩ := hA
  obtain ⟨e, b, rfl⟩ := hB
  obtain ⟨f, c, hc⟩ := hbracket
  apply sub_eq_zero.mp
  ext i j
  rw [commutator_apply]
  by_cases hzero : H i j = 0
  · simp [hzero]
  by_cases hij : i = j
  · subst j
    simp
  have hentry := congrArg (fun C : Matrix ι ι ℂ => C i j) hc
  simp only [imaginaryCommutator, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.diagonal_apply_ne _ hij, zero_add, commutator_apply] at hentry
  rw [← mul_assoc] at hentry
  have hscalar := mul_right_cancel₀ hzero hentry
  have hreal : b * (d i - d j) - a * (e i - e j) = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im hscalar
  simp [hreal]

/-- Literal population seeds detect the off-diagonal part of an observable
mediator coefficient. -/
theorem eq_diagonal_of_population_brackets (H U : Matrix ι ι ℂ)
    (hU : U ∈ diagonalDirection H)
    (hpopulation : ∀ j, imaginaryCommutator U
      (Matrix.diagonal (fun k => if k = j then (1 : ℂ) else 0)) ∈ diagonalDirection H) :
    U = Matrix.diagonal (fun i => U i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · have hmem : Matrix.diagonal (fun k => if k = j then (1 : ℂ) else 0) ∈
        diagonalDirection H := by
      refine ⟨fun k => if k = j then (1 : ℝ) else 0, 0, ?_⟩
      ext k l
      by_cases hkl : k = l
      · subst l
        by_cases hkj : k = j <;> simp [hkj]
      · simp [Matrix.diagonal_apply_ne _ hkl]
    have h := (commute_of_commutator_mem H U _ hU hmem (hpopulation j)).eq
    have hij' := congrArg (fun C : Matrix ι ι ℂ => C i j) h
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, hij] using hij'

/-- Cross-commuting local coefficient families in the retained space have
an abelian side. This is the finite-matrix condition used for the terminal
conditional product decomposition. -/
theorem one_family_commutes_of_cross (H : Matrix ι ι ℂ)
    (left right : Set (Matrix ι ι ℂ))
    (hleft : left ⊆ diagonalDirection H) (hright : right ⊆ diagonalDirection H)
    (hcross : ∀ A ∈ left, ∀ B ∈ right, Commute A B) :
    (∀ A ∈ left, ∀ B ∈ left, Commute A B) ∨
      (∀ A ∈ right, ∀ B ∈ right, Commute A B) := by
  by_cases hex : ∃ (e : ι → ℝ) (b : ℝ), b ≠ 0 ∧
      Matrix.diagonal (fun i => (e i : ℂ)) + (b : ℂ) • H ∈ right
  · obtain ⟨e, b, hb, hB⟩ := hex
    left
    intro A hA A' hA'
    have hAB := hcross A hA _ hB
    have hA'B := hcross A' hA' _ hB
    obtain ⟨d, a, rfl⟩ := hleft hA
    obtain ⟨d', a', rfl⟩ := hleft hA'
    apply sub_eq_zero.mp
    ext i j
    rw [commutator_apply]
    by_cases hzero : H i j = 0
    · simp [hzero]
    have hc := congrArg (fun C : Matrix ι ι ℂ => C i j) (sub_eq_zero.mpr hAB.eq)
    have hc' := congrArg (fun C : Matrix ι ι ℂ => C i j) (sub_eq_zero.mpr hA'B.eq)
    simp only [commutator_apply, Matrix.zero_apply] at hc hc'
    have hs : b * (d i - d j) = a * (e i - e j) := by
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hzero))
    have hs' : b * (d' i - d' j) = a' * (e i - e j) := by
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hc').resolve_right hzero))
    have hzero' : a' * (d i - d j) - a * (d' i - d' j) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hb
      calc
        b * (a' * (d i - d j) - a * (d' i - d' j)) =
            a' * (b * (d i - d j)) - a * (b * (d' i - d' j)) := by ring
        _ = 0 := by rw [hs, hs']; ring
    simp [hzero']
  · right
    intro A hA B hB
    obtain ⟨d, a, rfl⟩ := hright hA
    obtain ⟨e, b, rfl⟩ := hright hB
    have ha : a = 0 := by
      by_contra hne
      exact hex ⟨d, a, hne, hA⟩
    have hb : b = 0 := by
      by_contra hne
      exact hex ⟨e, b, hne, hB⟩
    apply sub_eq_zero.mp
    ext i j
    rw [commutator_apply]
    simp [ha, hb]

/-- The candidate matrix coefficients in a retained cross bracket already
imply an abelian side, without a separate commutation premise. -/
theorem one_family_commutes_of_cross_brackets (H : Matrix ι ι ℂ)
    (left right : Set (Matrix ι ι ℂ))
    (hleft : left ⊆ diagonalDirection H) (hright : right ⊆ diagonalDirection H)
    (hcross : ∀ A ∈ left, ∀ B ∈ right, imaginaryCommutator A B ∈ diagonalDirection H) :
    (∀ A ∈ left, ∀ B ∈ left, Commute A B) ∨
      (∀ A ∈ right, ∀ B ∈ right, Commute A B) :=
  one_family_commutes_of_cross H left right hleft hright
    (fun A ha B hb => commute_of_commutator_mem H A B (hleft ha) (hright hb) (hcross A ha B hb))

/-- The odd part under an involution is extracted by its double bracket.
In the temporal proof the bracket itself comes from actual adjoints. -/
theorem odd_part_mem_of_double_bracket (N : Submodule ℝ (Matrix ι ι ℂ))
    (K E : Matrix ι ι ℂ) (hK : K * K = 1)
    (hbracket : K * (K * E - E * K) - (K * E - E * K) * K ∈ N) :
    (1 / 2 : ℝ) • (E - K * E * K) ∈ N := by
  have left : K * (K * E) = E := by rw [← mul_assoc, hK, one_mul]
  have right : (E * K) * K = E := by rw [mul_assoc, hK, mul_one]
  have eq : K * (K * E - E * K) - (K * E - E * K) * K =
      (2 : ℝ) • (E - K * E * K) := by
    rw [mul_sub, sub_mul, left, right, ← mul_assoc K E K, two_smul]
    abel
  rw [eq] at hbracket
  simpa only [smul_smul, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] using
    N.smul_mem (1 / 4 : ℝ) hbracket

end SixBirdsQGGR.Verdict.NativeEffectCommutators

#print axioms SixBirdsQGGR.Verdict.NativeEffectCommutators.commutator_mem_of_finite_adjoints
#print axioms SixBirdsQGGR.Verdict.NativeEffectCommutators.adjoint_preserves_commutator_invariance
#print axioms SixBirdsQGGR.Verdict.NativeEffectCommutators.commutator_invariance_of_finite_cycle_and_sign
#print axioms SixBirdsQGGR.Verdict.NativeEffectCommutators.commute_of_commutator_mem
#print axioms SixBirdsQGGR.Verdict.NativeEffectCommutators.eq_diagonal_of_population_brackets
#print axioms SixBirdsQGGR.Verdict.NativeEffectCommutators.one_family_commutes_of_cross_brackets
#print axioms SixBirdsQGGR.Verdict.NativeEffectCommutators.odd_part_mem_of_double_bracket
