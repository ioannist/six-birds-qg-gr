import SixBirdsQGGR.Routes.RecordQuantum
import SixBirdsQGGR.Routes.JensenRotation

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Conditioning
open Jensen
variable {A B I K : Type*} [Fintype A] [Fintype B] [DecidableEq A]
 [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def deterministicRecord [DecidableEq B] (g : A → B) : RecordChannel A B where
 likelihood b a := if g a=b then 1 else 0
 nonneg b a := by split_ifs <;> norm_num
 complete a := by simp

theorem deterministic_source_resolution [DecidableEq B] (p : Law A) (g : A → B)
 (s : A → ℝ) (d : B → ℝ) (hs : ∀ a,s a=d (g a)) (b : B) (a : A)
 (h : 0<joint p (deterministicRecord g) b a) : s a=d b := by
 by_cases hg : g a=b
 · rw [hs,hg]
 · simp [joint,deterministicRecord,hg] at h

theorem resolved_posterior_centerPure (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ)
 (hr : ∀ b a,0<joint p R b a → s a=d b) (hinj : Function.Injective s)
 (b : B) (hb : 0<reportMass p R b) : CenterPure (posterior p R b hb) :=
 (variance_zero_iff_centerPure _ _ hinj).mp (exact_source_posterior p R s d hr b hb).2

/-- The comparison uses the mean of the same selected report. -/
def branchGap (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (τ : Density K) (s : A → ℝ)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) : ℝ :=
 actualReadout (conditionedDensity labels R b ρ hb) τ (fun i=>U (s (labels i))) O-
 response τ U O (mean (posterior (sectorLaw labels ρ) R b hb) s)

theorem branch_quadratic_return (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (τ : Density K) (s : A → ℝ)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) (c₀ c₁ κ : ℝ)
 (hsector : ∀ a,response τ U O (s a)=quadratic c₀ c₁ κ (s a))
 (hmean : response τ U O (mean (posterior (sectorLaw labels ρ) R b hb) s)=
  quadratic c₀ c₁ κ (mean (posterior (sectorLaw labels ρ) R b hb) s)) :
 branchGap labels R b ρ hb τ s U O=(κ/2)*variance (posterior (sectorLaw labels ρ) R b hb) s := by
 have h := quantum_quadratic_defect labels (conditionedDensity labels R b ρ hb) τ s U O c₀ c₁ κ hsector
 rw [conditioned_posterior_return] at h
 exact h hmean

/-- Both routes below are actual normalized densities, for every positive report. -/
theorem physical_branch_return (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (τ : Density K) (s : A → ℝ)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) (hO : O.IsHermitian)
 (hU : ∀ a,IsEncoding (U (s a)))
 (hUm : IsEncoding (U (mean (posterior (sectorLaw labels ρ) R b hb) s))) :
 (Matrix.trace (((1:CMatrix I I)⊗ₖ O)*
  (probeOutput (conditionedDensity labels R b ρ hb) τ (fun i=>U (s (labels i)))
   (fun i=>hU (labels i))).matrix)).re-
 (Matrix.trace (O*(τ.encode (U (mean (posterior (sectorLaw labels ρ) R b hb) s)) hUm).matrix)).re=
 branchGap labels R b ρ hb τ s U O := by
 unfold branchGap
 change actualReadout _ _ _ _-_=actualReadout _ _ _ _-_
 congr 1
 exact (response_actual _ _ _ _).symm

theorem resolved_branch_exact (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (τ : Density K) (s : A → ℝ)
 (d : B → ℝ) (hr : ∀ b a,0<joint (sectorLaw labels ρ) R b a → s a=d b)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) :
 branchGap labels R b ρ hb τ s U O=0 := by
 unfold branchGap
 rw [actual_sector_mixture]
 rw [conditioned_posterior_return]
 have hm := exact_source_posterior (sectorLaw labels ρ) R s d hr b hb
 have hc : ∀ a,0<(posterior (sectorLaw labels ρ) R b hb).mass a →
  response τ U O (s a)=response τ U O (d b) := by
  intro a ha
  have hv := (variance_zero_iff_support _ _).mp hm.2 a ha
  rw [hv,hm.1]
 rw [hm.1]
 change mean _ (fun a=>response τ U O (s a))-_ = 0
 rw [mean_of_constant_support _ (fun a=>response τ U O (s a)) _ hc]
 exact sub_self _

theorem branch_gap_bound (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (τ : Density K) (s : A → ℝ)
 (d : B → ℝ) (lo hi : ℝ) (hs : ∀ a,lo≤s a ∧ s a≤hi) (hd : ∀ b,lo≤d b ∧ d b≤hi)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) (c₀ c₁ κ : ℝ)
 (hsector : ∀ a,response τ U O (s a)=quadratic c₀ c₁ κ (s a))
 (hmean : response τ U O (mean (posterior (sectorLaw labels ρ) R b hb) s)=
  quadratic c₀ c₁ κ (mean (posterior (sectorLaw labels ρ) R b hb) s)) :
 |branchGap labels R b ρ hb τ s U O|≤
 (|κ|/2)*(hi-lo)^2*badMass (sectorLaw labels ρ) R s d b/reportMass (sectorLaw labels ρ) R b := by
 rw [branch_quadratic_return labels R b ρ hb τ s U O c₀ c₁ κ hsector hmean,abs_mul,
  abs_of_nonneg (variance_nonneg _ _),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
 have h := mul_le_mul_of_nonneg_left
  (posterior_variance_bound (sectorLaw labels ρ) R s d lo hi hs hd b hb)
  (div_nonneg (abs_nonneg κ) (by norm_num : (0:ℝ)≤2))
 exact h.trans_eq (by ring)

/-- Uniform physical model, beyond an assumed response calibration. -/
theorem bounded_branch_gap (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b) (s : A → ℝ)
 (hs : ∀ a,-1≤s a ∧ s a≤1) :
 branchGap labels R b ρ hb zeroProbe s rotationProbe oneEffect=
 variance (posterior (sectorLaw labels ρ) R b hb) s := by
 have hc (z : ℝ) : response zeroProbe rotationProbe oneEffect z=quadratic 0 0 2 z := by
  rw [rotation_response]
  unfold quadratic
  ring
 have h := branch_quadratic_return labels R b ρ hb zeroProbe s rotationProbe oneEffect
  0 0 2 (fun a=>hc _) (hc _)
 norm_num at h
 exact h

end SixBirdsQGGR.Routes.Conditioning
