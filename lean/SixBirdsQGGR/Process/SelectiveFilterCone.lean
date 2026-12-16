import SixBirdsQGGR.Process.SelectiveFilterCompression

/-! A universal represented cone test through actual complete trusted lab
instruments, not positivity of a finite table. This does not supply independent
operational event equations, preparation achievability or L0 representation. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Process.SelectiveFilter

/-- A strictly positive common scale for every complex quadratic direction. -/
def scaleFor (v : Amplitudes) : ℝ := 1 + ‖v 0‖ + ‖v 1‖

def bounded (v : Amplitudes) : Amplitudes := fun i => star (v i) / (scaleFor v : ℂ)

theorem scaleFor_pos (v : Amplitudes) : 0 < scaleFor v := by
  dsimp [scaleFor]
  positivity

theorem direction_bound (v : Amplitudes) (i : Qubit) : ‖v i‖ ≤ scaleFor v := by
  have h0 := norm_nonneg (v 0)
  have h1 := norm_nonneg (v 1)
  fin_cases i <;> dsimp [scaleFor] <;> linarith

theorem bounded_admissible (v : Amplitudes) : Admissible (bounded v) := by
  intro i
  have hn : ‖bounded v i‖ ≤ 1 := by
    simp only [bounded,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (scaleFor_pos v)]
    exact (div_le_one (scaleFor_pos v)).mpr (direction_bound v i)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (bounded v i)]

theorem star_bounded (v : Amplitudes) :
    star (bounded v) = fun i => (scaleFor v : ℂ)⁻¹ * v i := by
  have hs : star (scaleFor v : ℂ) = (scaleFor v : ℂ) := by
    simp
  funext i
  simp only [bounded,Pi.star_apply,star_div₀,star_star,hs]
  ring

theorem quadratic_smul (R : CMatrix Qubit Qubit) (c : ℂ) (v : Amplitudes) :
    quadratic R (fun i => c * v i) = star c * c * quadratic R v := by
  simp only [quadratic,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply,star_mul]
  ring

theorem event_scaled_return (R : CMatrix Qubit Qubit) (v : Amplitudes) :
    event (bounded v) R = (1 / (2 * (scaleFor v : ℂ)^2)) * quadratic R v := by
  have hd : (scaleFor v : ℂ) ≠ 0 := by exact_mod_cast (scaleFor_pos v).ne'
  rw [event_return,star_bounded,quadratic_smul]
  simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal]
  field_simp [hd]

/-- Every complex Hermitian candidate is PSD exactly when all these legal
filter events are nonnegative. No trace normalization or target-PSD field. -/
theorem positive_iff_filter_events (R : CMatrix Qubit Qubit) (hR : R.IsHermitian) :
    R.PosSemidef ↔ ∀ a : Amplitudes, Admissible a → 0 ≤ event a R := by
  constructor
  · intro hp a _
    exact event_nonnegative a R hp
  · intro h
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hR,?_⟩
    intro v
    have hd : (scaleFor v : ℂ) ≠ 0 := by exact_mod_cast (scaleFor_pos v).ne'
    have hd0 : 0 ≤ (scaleFor v : ℂ) := by
      exact Complex.nonneg_iff.mpr ⟨(scaleFor_pos v).le,by simp⟩
    have hc : 0 ≤ (2 : ℂ) * (scaleFor v : ℂ)^2 :=
      mul_nonneg (by norm_num [Complex.nonneg_iff]) (pow_nonneg hd0 2)
    have he : (2 : ℂ) * (scaleFor v : ℂ)^2 * event (bounded v) R = quadratic R v := by
      rw [event_scaled_return]
      field_simp [hd]
    change 0 ≤ quadratic R v
    rw [← he]
    exact mul_nonneg hc (h (bounded v) (bounded_admissible v))

end SixBirdsQGGR.Process.SelectiveFilter
