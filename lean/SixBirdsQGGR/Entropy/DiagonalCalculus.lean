import SixBirdsQGGR.Entropy.SupportedLog

noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Direct evaluation of the actual CFC on any real diagonal. Construct the
continuous star-algebra map on its genuine spectrum, then use CFC uniqueness. -/
theorem cfc_real_diagonal (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ)))=
      Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  let D : CMatrix ι ι := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : D.IsHermitian := by simp [D,Matrix.IsHermitian]
  have hi (i : ι) : d i ∈ spectrum ℝ D := by
    apply spectrum.of_algebraMap_mem ℂ
    change (d i : ℂ) ∈ spectrum ℂ D
    change (d i : ℂ) ∈ spectrum ℂ (Matrix.diagonal (fun i => (d i : ℂ)))
    rw [spectrum_diagonal]
    exact ⟨i,rfl⟩
  let φ : C(spectrum ℝ D,ℝ) →⋆ₐ[ℝ] CMatrix ι ι := {
    toFun := fun g => Matrix.diagonal (fun i => (g ⟨d i,hi i⟩ : ℂ))
    map_zero' := by ext; simp
    map_one' := by ext; simp
    map_mul' := by intro a b; simp [← Matrix.diagonal_mul_diagonal]
    map_add' := by intro a b; simp [← Matrix.diagonal_add]
    commutes' := by intro r; rfl
    map_star' := by intro g; simp [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose] }
  have hφ : Continuous φ := by
    change Continuous (fun g : C(spectrum ℝ D,ℝ) => Matrix.diagonal (fun i => (g ⟨d i,hi i⟩ : ℂ)))
    fun_prop
  have hid : φ (.restrict (spectrum ℝ D) (.id ℝ))=D := rfl
  have he := cfcHom_eq_of_continuous_of_map_id (show IsSelfAdjoint D from hD) φ hφ hid
  have hf : ContinuousOn f (spectrum ℝ D) := by
    rw [hD.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn f
  change cfc f D=_
  rw [cfc_apply f D (show IsSelfAdjoint D from hD) hf,he]
  rfl

end SixBirdsQGGR
