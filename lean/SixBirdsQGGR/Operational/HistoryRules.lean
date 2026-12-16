import Mathlib

/-! Candidate operational two-history interference rules. The primitive data
are real path masses and one complex interference coefficient, with no cone,
norm inequality, matrix, density or represented-image constraint. Trusted lab
amplitudes act by the scalar path rule below. This rule package is an explicit
construction choice, not a derivation from unspecified switch axioms or a
claim that every positive behaviour has an available preparation procedure. -/
noncomputable section
namespace SixBirdsQGGR.Operational.History

abbrev Data := (Fin 2 → ℝ) × ℂ
abbrev Amplitudes := Fin 2 → ℂ

def mass (s : Data) : ℝ := s.1 0 + s.1 1

def diagonalMass (s : Data) (a : Amplitudes) : ℝ :=
  Complex.normSq (a 0) * s.1 0 + Complex.normSq (a 1) * s.1 1

def response (s : Data) (a : Amplitudes) : ℝ :=
  diagonalMass s a / 2 + (s.2 * a 0 * star (a 1)).re

def signFlip (a : Amplitudes) : Amplitudes :=
  fun i => if i = 0 then a i else -a i

def update (a : Amplitudes) (s : Data) : Data :=
  (fun i => Complex.normSq (a i) * s.1 i,
    a 0 * star (a 1) * s.2)

theorem mass_smul (r : ℝ) (s : Data) : mass (r • s) = r * mass s := by
  simp [mass,mul_add]

theorem response_add (s t : Data) (a : Amplitudes) :
    response (s + t) a = response s a + response t a := by
  simp [response, diagonalMass, add_mul, Complex.add_re]
  ring

theorem response_smul (r : ℝ) (s : Data) (a : Amplitudes) :
    response (r • s) a = r * response s a := by
  simp [response, diagonalMass, Complex.real_smul, mul_assoc]
  ring

theorem final_complete (s : Data) (a : Amplitudes) :
    response s a + response s (signFlip a) = diagonalMass s a := by
  simp [response, diagonalMass, signFlip]
  ring

theorem update_mass (a : Amplitudes) (s : Data) :
    mass (update a s) = diagonalMass s a := rfl

theorem update_identity (s : Data) : update (fun _ => 1) s = s := by
  rcases s with ⟨d,c⟩
  simp [update]

theorem update_comp (a b : Amplitudes) (s : Data) :
    update b (update a s) = update (fun i => b i * a i) s := by
  apply Prod.ext
  · funext i
    simp [update, Complex.normSq_mul]
    ring
  · simp [update, star_mul]
    ring

theorem response_update (a b : Amplitudes) (s : Data) :
    response (update a s) b = response s (fun i => b i * a i) := by
  have hc : a 0 * star (a 1) * s.2 * b 0 * star (b 1) =
      s.2 * (b 0 * a 0) * (star (b 1) * star (a 1)) := by ring
  simp only [response, diagonalMass, update, Complex.normSq_mul, star_mul]
  rw [hc]
  ring

theorem zero_response (a : Amplitudes) : response 0 a = 0 := by
  simp [response,diagonalMass]

end SixBirdsQGGR.Operational.History
