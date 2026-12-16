import SixBirdsQGGR.Routes.JensenProbe

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Jensen
variable {A I K : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
 [Fintype K] [DecidableEq K]

theorem defect_zero_iff_centerPure (p : Law A) (s : A → ℝ) (c₀ c₁ κ : ℝ)
 (hκ : κ≠0) (hinj : Function.Injective s) :
 defect p s (quadratic c₀ c₁ κ)=0 ↔ CenterPure p := by
 rw [defect_zero_iff_variance p s c₀ c₁ κ hκ,variance_zero_iff_centerPure p s hinj]

theorem resolved_source_defect (p : Law A) (s : A → ℝ) (c : ℝ)
 (h : ∀ a, 0<p.mass a → s a=c) (c₀ c₁ κ : ℝ) :
 defect p s (quadratic c₀ c₁ κ)=0 := by
 have hv := (variance_zero_iff_constant p s).mpr ⟨c,h⟩
 rw [quadratic_defect,hv,mul_zero]

theorem quantum_gap_zero_iff (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) (c₀ c₁ κ : ℝ) (hκ : κ≠0)
 (hsector : ∀ a, response τ U O (s a)=quadratic c₀ c₁ κ (s a))
 (hmean : response τ U O (mean (sectorLaw labels ρ) s)=
  quadratic c₀ c₁ κ (mean (sectorLaw labels ρ) s)) :
 (actualReadout ρ τ (fun i=>U (s (labels i))) O-
   response τ U O (mean (sectorLaw labels ρ) s)=0) ↔
 ∀ a, 0<(sectorLaw labels ρ).mass a → s a=mean (sectorLaw labels ρ) s := by
 rw [quantum_quadratic_defect labels ρ τ s U O c₀ c₁ κ hsector hmean,mul_eq_zero]
 rw [or_iff_right (div_ne_zero hκ (by norm_num)),variance_zero_iff_support]

theorem quantum_gap_centerPure_iff (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) (c₀ c₁ κ : ℝ)
 (hκ : κ≠0) (hinj : Function.Injective s)
 (hsector : ∀ a, response τ U O (s a)=quadratic c₀ c₁ κ (s a))
 (hmean : response τ U O (mean (sectorLaw labels ρ) s)=
  quadratic c₀ c₁ κ (mean (sectorLaw labels ρ) s)) :
 (actualReadout ρ τ (fun i=>U (s (labels i))) O-
   response τ U O (mean (sectorLaw labels ρ) s)=0) ↔ CenterPure (sectorLaw labels ρ) := by
 rw [quantum_quadratic_defect labels ρ τ s U O c₀ c₁ κ hsector hmean,mul_eq_zero]
 rw [or_iff_right (div_ne_zero hκ (by norm_num)),variance_zero_iff_centerPure _ _ hinj]

/-- Physical endpoint: both actual routes are normalized density preparations.
Quadratic calibration is an input on tested source values and their mean;
sector mixture and the quantum trace comparison are derived. -/
theorem physical_quantum_defect (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) (_hO : O.IsHermitian)
 (hU : ∀ a, IsEncoding (U (s a)))
 (hUm : IsEncoding (U (mean (sectorLaw labels ρ) s))) (c₀ c₁ κ : ℝ)
 (hsector : ∀ a, response τ U O (s a)=quadratic c₀ c₁ κ (s a))
 (hmean : response τ U O (mean (sectorLaw labels ρ) s)=
  quadratic c₀ c₁ κ (mean (sectorLaw labels ρ) s)) :
 (Matrix.trace (((1:CMatrix I I)⊗ₖ O)*
   (probeOutput ρ τ (fun i=>U (s (labels i))) (fun i=>hU (labels i))).matrix)).re-
 (Matrix.trace (O*(τ.encode (U (mean (sectorLaw labels ρ) s)) hUm).matrix)).re =
 (κ/2)*variance (sectorLaw labels ρ) s := by
 change actualReadout ρ τ (fun i=>U (s (labels i))) O -
   (Matrix.trace (O*(U (mean (sectorLaw labels ρ) s)*τ.matrix*
     (U (mean (sectorLaw labels ρ) s))ᴴ))).re = _
 rw [← response_actual]
 exact quantum_quadratic_defect labels ρ τ s U O c₀ c₁ κ hsector hmean

theorem pure_probe_response (χ : K → ℂ) (hχ : ∑ x, χ x*star (χ x)=1)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) (z : ℝ) :
 response (Density.pure χ hχ) U O z =
 (star χ ⬝ᵥ (((U z)ᴴ*O*U z)*ᵥ χ)).re := by
 unfold response Density.pure
 apply congrArg Complex.re
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
   Matrix.mulVec,dotProduct,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 simp only [Matrix.of_apply,Pi.star_apply]
 ring

end SixBirdsQGGR.Routes.Jensen
