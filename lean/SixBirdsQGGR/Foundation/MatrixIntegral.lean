import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! Finite complex matrix Bochner integrals, with positivity and the explicit
trace bound supplying automatic probability-selector integrability. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory
namespace SixBirdsQGGR.MatrixIntegral
/-- The ordinary finite-dimensional Borel sigma algebra, scoped to this API. -/
scoped instance matrixMeasurable (I J : Type*) : MeasurableSpace (CMatrix I J) :=
  borel (CMatrix I J)
scoped instance matrixBorel (I J : Type*) : BorelSpace (CMatrix I J) := ⟨rfl⟩

variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
  {μ : Measure X} {W : X → CMatrix I J}

theorem entry_integrable (h : Integrable W μ) (i : I) (j : J) :
    Integrable (fun x => W x i j) μ := (h.eval i).eval j

theorem entry_return (h : Integrable W μ) (i : I) (j : J) :
    (∫ x,W x ∂μ) i j=∫ x,W x i j ∂μ := by
  exact (congrFun (eval_integral (fun a => h.eval a) i) j).trans
    (eval_integral (fun b => (h.eval i).eval b) j)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem linear_return (L : CMatrix I J →ₗ[ℂ] E) (h : Integrable W μ) :
    L (∫ x,W x ∂μ)=∫ x,L (W x) ∂μ :=
  (L.toContinuousLinearMap.integral_comp_comm h).symm

theorem linear_integrable (L : CMatrix I J →ₗ[ℂ] E) (h : Integrable W μ) :
    Integrable (fun x => L (W x)) μ := L.toContinuousLinearMap.integrable_comp h

def traceLinear : CMatrix I I →ₗ[ℂ] ℂ where
  toFun := Matrix.trace
  map_add' := Matrix.trace_add
  map_smul' := Matrix.trace_smul

theorem trace_return {V : X → CMatrix I I} (h : Integrable V μ) :
    Matrix.trace (∫ x,V x ∂μ)=∫ x,Matrix.trace (V x) ∂μ := linear_return traceLinear h

def quadratic (v : I → ℂ) : CMatrix I I →ₗ[ℂ] ℂ where
  toFun M := star v ⬝ᵥ (M *ᵥ v)
  map_add' M N := by simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' c M := by
    simp [dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul,mul_assoc,mul_left_comm]

theorem positive_integral {V : X → CMatrix I I} (h : Integrable V μ)
    (hp : ∀ᵐ x ∂μ,(V x).PosSemidef) : (∫ x,V x ∂μ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    rw [Matrix.conjTranspose_apply,entry_return h j i,entry_return h i j]
    change (starRingEnd ℂ) (∫ x,V x j i ∂μ)=_
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    exact congrFun (congrFun hx.isHermitian i) j
  · intro v
    change quadratic v (∫ x,V x ∂μ)≥0
    rw [linear_return (quadratic v) h]
    apply integral_nonneg_of_ae
    filter_upwards [hp] with x hx
    exact hx.dotProduct_mulVec_nonneg v

variable [DecidableEq I]

theorem factor_column_energy (H : CMatrix I I) (hp : H.PosSemidef) (i : I) :
    (∑ e,‖PositiveGramFactor.factor H hp e i‖^2)=(H i i).re := by
  have h := congrArg (fun A : CMatrix I I => (A i i).re)
    (PositiveGramFactor.factor_gram H hp)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,Complex.mul_re,
    Complex.star_def,Complex.sq_norm,Complex.normSq_apply] using h

theorem norm_entry_le_trace (H : CMatrix I I) (hp : H.PosSemidef) (i j : I) :
    ‖H i j‖≤(Matrix.trace H).re := by
  let B := PositiveGramFactor.factor H hp
  have hg := congrArg (fun A : CMatrix I I => A i j) (PositiveGramFactor.factor_gram H hp)
  have hd (a : I) : 0≤(H a a).re := (Complex.nonneg_iff.mp hp.diag_nonneg).1
  have hb (a : I) : (H a a).re≤(Matrix.trace H).re := by
    simpa [Matrix.trace,Matrix.diag_apply,map_sum] using
      Finset.single_le_sum (fun b (_ : b∈Finset.univ) => hd b) (Finset.mem_univ a)
  have hn : ‖H i j‖≤((H i i).re+(H j j).re)/2 := by
    calc
      ‖H i j‖=‖∑ e,star (B e i)*B e j‖ := by
        simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using congrArg norm hg.symm
      _ ≤∑ e,‖star (B e i)*B e j‖ := norm_sum_le _ _
      _ ≤∑ e,(‖B e i‖^2+‖B e j‖^2)/2 := by
        apply Finset.sum_le_sum
        intro e _
        rw [norm_mul,norm_star]
        nlinarith [sq_nonneg (‖B e i‖-‖B e j‖)]
      _ = ((H i i).re+(H j j).re)/2 := by
        simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,B,factor_column_energy]
  linarith [hb i,hb j]

theorem bounded_positive_integrable [IsFiniteMeasure μ] {V : X → CMatrix I I}
    (hm : AEStronglyMeasurable V μ) (hp : ∀ᵐ x ∂μ,(V x).PosSemidef)
    (ht : ∀ᵐ x ∂μ,(Matrix.trace (V x)).re≤4) : Integrable V μ := by
  apply Integrable.of_eval
  intro i
  apply Integrable.of_eval
  intro j
  apply (integrable_const (4:ℝ)).mono' ((continuous_apply j).comp_aestronglyMeasurable
    ((continuous_apply i).comp_aestronglyMeasurable hm))
  filter_upwards [hp,ht] with x hx htx
  exact (norm_entry_le_trace (V x) hx i j).trans htx

end SixBirdsQGGR.MatrixIntegral
