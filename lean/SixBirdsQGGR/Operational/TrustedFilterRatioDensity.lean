import SixBirdsQGGR.Operational.TrustedFilterRatios
import SixBirdsQGGR.Operational.TrustedFilterDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Density of the actual finite selected-word ratios, including zero as a
limit. No projective-space topology or extra continuum primitive is assumed. -/
noncomputable section
namespace SixBirdsQGGR.Operational.TrustedFilter

def integerModulus (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) + p.2 * Real.sqrt 2

theorem integer_modulus_dense : DenseRange integerModulus := by
  have he : Set.range integerModulus =
      (AddSubgroup.closure ({(1 : ℝ),Real.sqrt 2} : Set ℝ) : Set ℝ) := by
    ext x
    change (∃ p, integerModulus p = x) ↔ x ∈ AddSubgroup.closure ({(1 : ℝ),Real.sqrt 2} : Set ℝ)
    rw [AddSubgroup.mem_closure_pair]
    constructor
    · rintro ⟨⟨m,n⟩,rfl⟩
      exact ⟨m,n,by simp [integerModulus,zsmul_eq_mul]⟩
    · rintro ⟨m,n,h⟩
      exact ⟨(m,n),by simpa [integerModulus,zsmul_eq_mul] using h⟩
  change Dense (Set.range integerModulus)
  rw [he]
  exact modulus_generators_dense

def phasePoint (k : ℤ) : Circle :=
  AddCircle.homeomorphCircle' (k • angle : AddCircle (2 * Real.pi))

theorem phase_point_dense : DenseRange phasePoint :=
  AddCircle.homeomorphCircle'.surjective.denseRange.comp phase_generators_dense
    AddCircle.homeomorphCircle'.continuous

theorem phase_point_coe (k : ℤ) :
    (phasePoint k : ℂ) = Complex.exp ((k : ℂ) * (angle : ℂ) * Complex.I) := by
  unfold phasePoint
  rw [← AddCircle.coe_zsmul,AddCircle.homeomorphCircle'_apply_mk,Circle.coe_exp]
  simp only [zsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast]

def polar (p : ℝ × Circle) : ℂ := (Real.exp p.1 : ℂ) * (p.2 : ℂ)

theorem polar_continuous : Continuous polar := by unfold polar; fun_prop

theorem polar_dense : DenseRange polar := by
  change Dense (Set.range polar)
  apply (dense_compl_singleton (0 : ℂ)).mono
  intro z hz
  have hz0 : z ≠ 0 := by simpa using hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let u : Circle := ⟨z / (‖z‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne'])⟩
  refine ⟨(Real.log ‖z‖,u),?_⟩
  change (Real.exp (Real.log ‖z‖) : ℂ) * (z / (‖z‖ : ℂ)) = z
  rw [Real.exp_log hn]
  have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hc]

theorem integer_ratios_dense :
    DenseRange (fun p : (ℤ × ℤ) × ℤ => ratio (integerWord p.1.1 p.1.2 p.2)) := by
  have h := polar_dense.comp (integer_modulus_dense.prodMap phase_point_dense) polar_continuous
  simpa only [Function.comp_def,Prod.map,polar,integerModulus,phase_point_coe,
    integer_word_ratio,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.exp_add] using h

theorem conjugate_ratios_dense :
    DenseRange (fun p : (ℤ × ℤ) × ℤ => star (ratio (integerWord p.1.1 p.1.2 p.2))) := by
  have hs : DenseRange (star : ℂ → ℂ) := star_involutive.surjective.denseRange
  exact hs.comp integer_ratios_dense (by fun_prop)

end SixBirdsQGGR.Operational.TrustedFilter
