import SixBirdsQGGR.Operational.TrustedFilterRatioDensity

/-! All finite selected words of six fixed trusted filters determine the full
complex Hermitian PSD cone at the represented interface. Geometry availability,
preparations and the independent operational return are separate L0 targets. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.TrustedFilter
open Process Process.SelectiveFilter

def direction (z : ℂ) : Amplitudes := fun i => if i=0 then z else 1

theorem quadratic_continuous (R : CMatrix Qubit Qubit) : Continuous (quadratic R) := by
  change Continuous (fun v : Amplitudes => star v ⬝ᵥ (R *ᵥ v))
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply]
  fun_prop

theorem direction_continuous : Continuous direction := by
  apply continuous_pi
  intro i
  by_cases hi : i=0
  · simpa [direction,hi] using (continuous_id : Continuous (fun z : ℂ => z))
  · simpa [direction,hi] using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))

theorem nonnegative_on_dense {α : Type*} [TopologicalSpace α] (s : Set α) (hs : Dense s)
    (f : α → ℂ) (hf : Continuous f) (h : ∀ x ∈ s, 0 ≤ f x) : ∀ x, 0 ≤ f x := by
  have hc : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf
  have he : closure s ⊆ {x | 0 ≤ f x} := closure_minimal h hc
  intro x
  exact he (hs x)

theorem positive_real_scale_iff (r : ℝ) (hr : 0 < r) (z : ℂ) :
    0 ≤ (r : ℂ) * z ↔ 0 ≤ z := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : 0 ≤ (r : ℂ) := Complex.nonneg_iff.mpr ⟨hr.le,by simp⟩
  have hi : 0 ≤ (r : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hr.le,by simp⟩
  constructor
  · intro h
    simpa only [← mul_assoc,inv_mul_cancel₀ hc,one_mul] using mul_nonneg hi h
  · exact mul_nonneg hn

theorem star_self_nonnegative (z : ℂ) : 0 ≤ star z * z := by
  have he : star z * z = (Complex.normSq z : ℂ) := by
    simpa only [Complex.star_def,mul_comm] using Complex.mul_conj z
  rw [he]
  exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg z,by simp⟩

theorem quadratic_direction_scale (R : CMatrix Qubit Qubit) (v : Amplitudes) (hv : v 1 ≠ 0) :
    quadratic R v = star (v 1) * v 1 * quadratic R (direction (v 0 / v 1)) := by
  have he : v = fun i => v 1 * direction (v 0 / v 1) i := by
    funext i
    fin_cases i
    · norm_num [direction]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hv]
    · norm_num [direction]
  calc
    _ = quadratic R (fun i => v 1 * direction (v 0 / v 1) i) := congrArg (quadratic R) he
    _ = _ := quadratic_smul R _ _

theorem positive_iff_selected_words (R : CMatrix Qubit Qubit) (hR : R.IsHermitian) :
    R.PosSemidef ↔ ∀ P : List Symbol,
      0 ≤ wordProbability P (selected P) 0 (switch WitnessModel.target R) := by
  constructor
  · intro hp P
    exact word_probability_nonnegative P (selected P) 0 _
      (hp.mul_mul_conjTranspose_same (gamma WitnessModel.target))
  · intro h
    have hw (P : List Symbol) : 0 ≤ quadratic R (direction (star (ratio P))) := by
      have he := h P
      rw [selected_event_ratio] at he
      exact (positive_real_scale_iff _ (word_scale_pos P) _).mp he
    have hd : ∀ z : ℂ, 0 ≤ quadratic R (direction z) := by
      apply nonnegative_on_dense _ conjugate_ratios_dense _
        ((quadratic_continuous R).comp direction_continuous)
      rintro z ⟨p,rfl⟩
      exact hw (integerWord p.1.1 p.1.2 p.2)
    have hall (a : ℂ) : ∀ b : ℂ, 0 ≤ quadratic R (fun i => if i=0 then a else b) := by
      refine nonnegative_on_dense ({(0 : ℂ)}ᶜ) (dense_compl_singleton 0) _ ?_ ?_
      · apply (quadratic_continuous R).comp
        apply continuous_pi
        intro i
        by_cases hi : i=0
        · simpa [hi] using (continuous_const : Continuous (fun _ : ℂ => a))
        · simpa [hi] using (continuous_id : Continuous (fun b : ℂ => b))
      · intro b hb
        have hb0 : b ≠ 0 := by simpa using hb
        have hb1 : (fun i : Qubit => if i=0 then a else b) 1 ≠ 0 := by simpa using hb0
        rw [quadratic_direction_scale R _ hb1]
        exact mul_nonneg (star_self_nonnegative _) (hd _)
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hR,?_⟩
    intro v
    change 0 ≤ quadratic R v
    have he : (fun i : Qubit => if i=0 then v 0 else v 1) = v := by
      funext i
      fin_cases i <;> norm_num
    simpa only [he] using hall (v 0) (v 1)

end SixBirdsQGGR.Operational.TrustedFilter
