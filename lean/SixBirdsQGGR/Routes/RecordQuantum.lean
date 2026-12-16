import SixBirdsQGGR.Routes.RecordLaw
import SixBirdsQGGR.Entropy.Scaling

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Conditioning
open Jensen
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B]

/-- A single actual diagonal Kraus operator for each retained report. -/
def recordKraus (labels : I → A) (R : RecordChannel A B) (b : B) : CMatrix I I :=
 Matrix.diagonal (fun i=>(Real.sqrt (R.likelihood b (labels i)):ℂ))

theorem recordKraus_hermitian (labels : I → A) (R : RecordChannel A B) (b : B) :
 (recordKraus labels R b)ᴴ=recordKraus labels R b := by
 simp [recordKraus,Matrix.diagonal_conjTranspose]

theorem recordKraus_square (labels : I → A) (R : RecordChannel A B) (b : B) :
 (recordKraus labels R b)ᴴ*recordKraus labels R b=
 Matrix.diagonal (fun i=>(R.likelihood b (labels i):ℂ)) := by
 rw [recordKraus_hermitian,recordKraus,Matrix.diagonal_mul_diagonal]
 congr 1
 funext i
 exact_mod_cast Real.mul_self_sqrt (R.nonneg b (labels i))

theorem recordKraus_complete (labels : I → A) (R : RecordChannel A B) :
 ∑ b,(recordKraus labels R b)ᴴ*recordKraus labels R b=1 := by
 simp_rw [recordKraus_square]
 ext i j
 by_cases h : i=j
 · subst j
   simp [Matrix.sum_apply,← Complex.ofReal_sum,R.complete]
 · simp [Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,h]

def rawBranch (labels : I → A) (R : RecordChannel A B) (b : B) (X : CMatrix I I) : CMatrix I I :=
 recordKraus labels R b*X*(recordKraus labels R b)ᴴ

theorem rawBranch_positive (labels : I → A) (R : RecordChannel A B) (b : B)
 (X : CMatrix I I) (hX : X.PosSemidef) : (rawBranch labels R b X).PosSemidef :=
 hX.mul_mul_conjTranspose_same _

/-- Positivity holds after every finite ancilla amplification, not only on states. -/
theorem rawBranch_completely_positive {K : Type*} [Fintype K] [DecidableEq K]
 (labels : I → A) (R : RecordChannel A B) (b : B)
 (X : CMatrix (I×K) (I×K)) (hX : X.PosSemidef) :
 (((recordKraus labels R b)⊗ₖ(1:CMatrix K K))*X*
  ((recordKraus labels R b)⊗ₖ(1:CMatrix K K))ᴴ).PosSemidef :=
 hX.mul_mul_conjTranspose_same _

theorem record_channel_trace (labels : I → A) (R : RecordChannel A B) (X : CMatrix I I) :
 Matrix.trace (∑ b,rawBranch labels R b X)=Matrix.trace X :=
 trace_krausMap _ (recordKraus_complete labels R) X

theorem rawBranch_apply (labels : I → A) (R : RecordChannel A B) (b : B)
 (X : CMatrix I I) (i j : I) :
 rawBranch labels R b X i j=
 (Real.sqrt (R.likelihood b (labels i)):ℂ)*X i j*(Real.sqrt (R.likelihood b (labels j)):ℂ) := by
 simp [rawBranch,recordKraus,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_conjTranspose]

theorem rawBranch_diag (labels : I → A) (R : RecordChannel A B) (b : B)
 (X : CMatrix I I) (i : I) :
 rawBranch labels R b X i i=(R.likelihood b (labels i):ℂ)*X i i := by
 rw [rawBranch_apply]
 have h : (Real.sqrt (R.likelihood b (labels i)):ℂ)*(Real.sqrt (R.likelihood b (labels i)):ℂ)=
  (R.likelihood b (labels i):ℂ) := by exact_mod_cast Real.mul_self_sqrt (R.nonneg b (labels i))
 calc
  _=((Real.sqrt (R.likelihood b (labels i)):ℂ)*(Real.sqrt (R.likelihood b (labels i)):ℂ))*X i i := by ring
  _=_ := by rw [h]

theorem raw_sector_mass (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I) (a : A) :
 (Matrix.trace (sectorProjector labels a*rawBranch labels R b ρ.matrix)).re=
 joint (sectorLaw labels ρ) R b a := by
 simp only [sectorProjector,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,rawBranch_diag,Complex.re_sum]
 have ht (i : I) : ((if labels i=a then (1:ℂ) else 0)*
  ((R.likelihood b (labels i):ℂ)*ρ.matrix i i)).re=
  R.likelihood b a*(if labels i=a then (ρ.matrix i i).re else 0) := by
  split_ifs with h
  · simp [h,Complex.mul_re]
  · simp
 simp_rw [ht]
 rw [← Finset.mul_sum]
 unfold joint sectorLaw sectorMass
 ring

theorem raw_report_mass (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I) :
 (Matrix.trace (rawBranch labels R b ρ.matrix)).re=reportMass (sectorLaw labels ρ) R b := by
 rw [reportMass]
 simp_rw [← raw_sector_mass labels R b ρ]
 rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,sectorProjector_resolution,Matrix.one_mul]

theorem zero_report_raw_zero (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hz : reportMass (sectorLaw labels ρ) R b=0) : rawBranch labels R b ρ.matrix=0 := by
 apply (psd_real_trace_zero_iff _ (rawBranch_positive labels R b _ ρ.positive)).mp
 rw [raw_report_mass,hz]

/-- Normalization is only defined with the actual positive Born probability. -/
def conditionedDensity (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) : Density I :=
 Density.normalize (rawBranch labels R b ρ.matrix) (rawBranch_positive labels R b _ ρ.positive)
  (by rw [raw_report_mass]; exact hb)

theorem conditioned_density_matrix (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) :
 (conditionedDensity labels R b ρ hb).matrix=
 (reportMass (sectorLaw labels ρ) R b)⁻¹ • rawBranch labels R b ρ.matrix := by
 simp [conditionedDensity,Density.normalize,raw_report_mass]

theorem conditioned_posterior_return (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) :
 sectorLaw labels (conditionedDensity labels R b ρ hb)=posterior (sectorLaw labels ρ) R b hb := by
 apply law_ext
 funext a
 change sectorMass labels _ a=_
 rw [sectorMass_trace,conditioned_density_matrix,Matrix.mul_smul,Matrix.trace_smul]
 simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rw [raw_sector_mass]
 simp [posterior,div_eq_mul_inv,mul_comm]

theorem dephasing_prior (labels : I → A) (ρ : Density I) :
 sectorLaw labels (ρ.pinch labels)=sectorLaw labels ρ := sectorLaw_dephasing labels ρ

theorem dephasing_variance (labels : I → A) (ρ : Density I) (s : A → ℝ) :
 variance (sectorLaw labels (ρ.pinch labels)) s=variance (sectorLaw labels ρ) s := by rw [dephasing_prior]

theorem dephasing_defect (labels : I → A) (ρ : Density I) (s : A → ℝ) (f : ℝ → ℝ) :
 defect (sectorLaw labels (ρ.pinch labels)) s f=defect (sectorLaw labels ρ) s f := by rw [dephasing_prior]

theorem rawBranch_pinching (labels : I → A) (R : RecordChannel A B) (b : B) (X : CMatrix I I) :
 rawBranch labels R b (pinching labels X)=pinching labels (rawBranch labels R b X) := by
 ext i j
 simp only [rawBranch_apply,pinching,Sbtq.recordPinch]
 split_ifs <;> simp

end SixBirdsQGGR.Routes.Conditioning
