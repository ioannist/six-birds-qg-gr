import SixBirdsQGGR.Mediation.Classification

/-! The two branches of a native temporal operation have identical spectra.
In their respective eigenbases every left/right step obeys the same cubic.
Three tests then determine vanishing on all temporal repetitions. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix

namespace SixBirdsQGGR.Mediation.TemporalSpan

def ratioSum (eigenvalue : Fin 2 → ℂ) : ℂ := 1 + eigenvalue 0 / eigenvalue 1 + eigenvalue 1 / eigenvalue 0

/-- The ratios from the full two-by-two left/right action obey the same
cubic, including coincidences of the three roots. -/
theorem paired_ratio_cubic (eigenvalue : Fin 2 → ℂ) (hn : ∀ i, eigenvalue i ≠ 0) (i j : Fin 2) :
    let x := eigenvalue i / eigenvalue j
    x^3 - ratioSum eigenvalue * x^2 + ratioSum eigenvalue * x - 1 = 0 := by
  intro x
  let r := eigenvalue 0 / eigenvalue 1
  let s := eigenvalue 1 / eigenvalue 0
  have prod : r * s = 1 := by
    dsimp [r, s]
    field_simp [hn 0, hn 1]
  have casesX : x = 1 ∨ x = r ∨ x = s := by
    fin_cases i <;> fin_cases j
    · exact Or.inl (div_self (hn 0))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (div_self (hn 1))
  have root : (x-1) * (x-r) * (x-s) = 0 := by
    rcases casesX with eq | eq | eq <;> simp [eq]
  change x^3 - (1+r+s)*x^2 + (1+r+s)*x - 1 = 0
  calc
    _ = (x-1)*(x-r)*(x-s) + (1-r*s)*(x-1) := by ring
    _ = 0 := by simp [root, prod]

/-- The literal action in the two branch eigenbases, with either branch
using the same ordering of the eigenvalues. -/
def spectralStep (eigenvalue : Fin 2 → ℂ) : CMatrix (Fin 2) (Fin 2) →ₗ[ℂ] CMatrix (Fin 2) (Fin 2) where
  toFun R i j := (eigenvalue i / eigenvalue j) * R i j
  map_add' X Y := by
    ext i j
    simp [mul_add]
  map_smul' c X := by
    ext i j
    simp [smul_eq_mul, mul_comm, mul_left_comm]

theorem spectral_step_cubic (eigenvalue : Fin 2 → ℂ) (hn : ∀ i, eigenvalue i ≠ 0)
    (X : CMatrix (Fin 2) (Fin 2)) :
    let L := spectralStep eigenvalue
    L (L (L X)) = ratioSum eigenvalue • L (L X) - ratioSum eigenvalue • L X + X := by
  intro L
  ext i j
  change (eigenvalue i / eigenvalue j) * ((eigenvalue i / eigenvalue j) * ((eigenvalue i / eigenvalue j) * X i j)) =
    ratioSum eigenvalue * ((eigenvalue i / eigenvalue j) * ((eigenvalue i / eigenvalue j) * X i j)) -
      ratioSum eigenvalue * ((eigenvalue i / eigenvalue j) * X i j) + X i j
  linear_combination X i j * paired_ratio_cubic eigenvalue hn i j

/-- If a linear readout misses the first three values of a cubic orbit,
it misses every power of the same physical word. -/
theorem orbit_zero_of_three {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (L : Module.End ℂ V) (f : V →ₗ[ℂ] W)
    (a : ℂ) (recurrence : ∀ v, L (L (L v)) = a • L (L v) - a • L v + v)
    (x : V) (h0 : f x = 0) (h1 : f (L x) = 0) (h2 : f (L (L x)) = 0) (k : ℕ) :
    f ((L^k) x) = 0 := by
  have invariant (n : ℕ) :
      f ((L^n) x) = 0 ∧ f (L ((L^n) x)) = 0 ∧ f (L (L ((L^n) x))) = 0 := by
    induction n with
    | zero => simpa using And.intro h0 (And.intro h1 h2)
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [recurrence, map_add, map_sub, map_smul, map_smul, ih.1, ih.2.1, ih.2.2]
      simp
  exact (invariant k).1

end SixBirdsQGGR.Mediation.TemporalSpan

#print axioms SixBirdsQGGR.Mediation.TemporalSpan.paired_ratio_cubic
#print axioms SixBirdsQGGR.Mediation.TemporalSpan.spectral_step_cubic
#print axioms SixBirdsQGGR.Mediation.TemporalSpan.orbit_zero_of_three
