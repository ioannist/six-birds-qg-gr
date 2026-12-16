import SixBirdsQGGR.Routes.RecordReturns

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Conditioning
open Jensen
variable {I A B K : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B]
 [Fintype K] [DecidableEq K]

theorem raw_report_probability (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I) :
 Matrix.trace (rawBranch labels R b ρ.matrix)=(reportMass (sectorLaw labels ρ) R b:ℂ) := by
 rw [hermitian_trace_real _ (rawBranch_positive labels R b _ ρ.positive).isHermitian,raw_report_mass]

theorem raw_sector_trace_matrix (labels : I → A) (R : RecordChannel A B) (b : B)
 (X : CMatrix I I) (a : A) :
 Matrix.trace (sectorProjector labels a*rawBranch labels R b X)=
 (R.likelihood b a:ℂ)*Matrix.trace (sectorProjector labels a*X) := by
 simp only [sectorProjector,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,rawBranch_diag]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 by_cases h : labels i=a
 · simp [h]
 · simp [h]

theorem raw_sector_probability (labels : I → A) (R : RecordChannel A B) (b : B)
 (ρ : Density I) (a : A) :
 Matrix.trace (sectorProjector labels a*rawBranch labels R b ρ.matrix)=
 (joint (sectorLaw labels ρ) R b a:ℂ) := by
 rw [raw_sector_trace_matrix,← sector_probability_trace]
 simp [joint,sectorLaw,Complex.ofReal_mul,mul_comm]

def posteriorError (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ)
 (b : B) (hb : 0<reportMass p R b) : ℝ :=
 ∑ a,if s a=d b then 0 else (posterior p R b hb).mass a

theorem posterior_error_return (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ)
 (b : B) (hb : 0<reportMass p R b) :
 posteriorError p R s d b hb=badMass p R s d b/reportMass p R b := by
 simp only [posteriorError,posterior,badMass,Finset.sum_div]
 apply Finset.sum_congr rfl
 intro a _
 split_ifs <;> simp

theorem posterior_variance_conditional_error (p : Law A) (R : RecordChannel A B) (s : A → ℝ)
 (d : B → ℝ) (lo hi : ℝ) (hs : ∀ a,lo≤s a ∧ s a≤hi) (hd : ∀ b,lo≤d b ∧ d b≤hi)
 (b : B) (hb : 0<reportMass p R b) :
 variance (posterior p R b hb) s≤(hi-lo)^2*posteriorError p R s d b hb := by
 rw [posterior_error_return]
 exact (posterior_variance_bound p R s d lo hi hs hd b hb).trans_eq (by ring)

theorem global_error_probability (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ) :
 0≤globalError p R s d ∧ globalError p R s d≤1 := by
 constructor
 · exact Finset.sum_nonneg (fun b _=>badMass_nonneg p R s d b)
 · calc
    _≤∑ b,reportMass p R b := Finset.sum_le_sum (fun b _=>badMass_le_reportMass p R s d b)
    _=1 := reportMass_total p R

theorem branchGap_defect (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (τ : Density K) (s : A → ℝ)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) :
 branchGap labels R b ρ hb τ s U O=
 defect (posterior (sectorLaw labels ρ) R b hb) s (response τ U O) := by
 unfold branchGap
 rw [actual_sector_mixture,conditioned_posterior_return]
 rfl

/-- Actual positive-report readout with normalized source and probe outputs.
The source range supplies every isometry and its conditioned mean isometry. -/
theorem physical_bounded_branch (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (s : A → ℝ) (hs : ∀ a,-1≤s a ∧ s a≤1) :
 (Matrix.trace (((1:CMatrix I I)⊗ₖ oneEffect)*
  (probeOutput (conditionedDensity labels R b ρ hb) zeroProbe
   (fun i=>rotationProbe (s (labels i))) (fun i=>rotation_isometry _ (hs (labels i)).1 (hs (labels i)).2)).matrix)).re-
 (Matrix.trace (oneEffect*(zeroProbe.encode (rotationProbe (mean (posterior (sectorLaw labels ρ) R b hb) s))
  (rotation_isometry _ (mean_interval _ _ hs).1 (mean_interval _ _ hs).2)).matrix)).re=
 variance (posterior (sectorLaw labels ρ) R b hb) s := by
 rw [physical_branch_return labels R b ρ hb zeroProbe s rotationProbe oneEffect oneEffect_hermitian
  (fun a=>rotation_isometry _ (hs a).1 (hs a).2)
  (rotation_isometry _ (mean_interval _ _ hs).1 (mean_interval _ _ hs).2)]
 exact bounded_branch_gap labels R b ρ hb s hs

/-- Physical normalized readout plus an error bound derived from the actual
record likelihoods and decoder, rather than an assumed variance field. -/
theorem physical_bounded_branch_error (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (s : A → ℝ) (hs : ∀ a,-1≤s a ∧ s a≤1)
 (d : B → ℝ) (hd : ∀ b,-1≤d b ∧ d b≤1) :
 |branchGap labels R b ρ hb zeroProbe s rotationProbe oneEffect|≤
 4*badMass (sectorLaw labels ρ) R s d b/reportMass (sectorLaw labels ρ) R b := by
 rw [bounded_branch_gap labels R b ρ hb s hs,abs_of_nonneg (variance_nonneg _ _)]
 convert posterior_variance_bound (sectorLaw labels ρ) R s d (-1) 1 hs hd b hb using 1 <;> norm_num

def weightedBranchGap (labels : I → A) (R : RecordChannel A B) (ρ : Density I)
 (τ : Density K) (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) (b : B) : ℝ :=
 if h : 0<reportMass (sectorLaw labels ρ) R b then
  reportMass (sectorLaw labels ρ) R b*|branchGap labels R b ρ h τ s U O| else 0

/-- Average physical error remains controlled by global misrecord probability. -/
theorem average_bounded_branch_error (labels : I → A) (R : RecordChannel A B) (ρ : Density I)
 (s : A → ℝ) (hs : ∀ a,-1≤s a ∧ s a≤1) (d : B → ℝ) (hd : ∀ b,-1≤d b ∧ d b≤1) :
 (∑ b,weightedBranchGap labels R ρ zeroProbe s rotationProbe oneEffect b)≤
 4*globalError (sectorLaw labels ρ) R s d := by
 have he (b : B) : weightedBranchGap labels R ρ zeroProbe s rotationProbe oneEffect b=
  weightedVariance (sectorLaw labels ρ) R s b := by
  unfold weightedBranchGap weightedVariance
  split_ifs with h
  · rw [bounded_branch_gap labels R b ρ h s hs,abs_of_nonneg (variance_nonneg _ _)]
  · rfl
 simp_rw [he]
 convert weighted_variance_bound (sectorLaw labels ρ) R s d (-1) 1 hs hd using 1 <;> norm_num

end SixBirdsQGGR.Routes.Conditioning
