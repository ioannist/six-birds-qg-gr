import SixBirdsQGGR.Routes.RecordControls

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Conditioning
open Jensen
variable {I A B K : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B]
 [Fintype K] [DecidableEq K]

theorem recordKraus_resolution (labels : I → A) (R : RecordChannel A B) (b : B) :
 recordKraus labels R b=∑ a,(Real.sqrt (R.likelihood b a):ℂ) • sectorProjector labels a := by
 ext i j
 by_cases h : i=j
 · subst j
   simp [recordKraus,sectorProjector,Matrix.sum_apply,Matrix.smul_apply,mul_ite]
 · simp [recordKraus,sectorProjector,Matrix.sum_apply,Matrix.smul_apply,h]

theorem recordKraus_central (labels : I → A) (R : RecordChannel A B) (b : B) :
 (⟨recordKraus labels R b,BlockCenter.scalarMatrix_mem labels
   (fun a=>(Real.sqrt (R.likelihood b a.val):ℂ))⟩ : BlockCenter.blockAlgebra labels) ∈ BlockCenter.Center labels :=
 BlockCenter.scalarMatrix_central labels (fun a=>(Real.sqrt (R.likelihood b a.val):ℂ))

/-- Nonselective channel is an actual density, for every input density. -/
def recordOutput (labels : I → A) (R : RecordChannel A B) (ρ : Density I) : Density I where
 matrix := ∑ b,rawBranch labels R b ρ.matrix
 positive := Matrix.posSemidef_sum _ (fun b _=>rawBranch_positive labels R b _ ρ.positive)
 trace_one := (record_channel_trace labels R ρ.matrix).trans ρ.trace_one

theorem recordOutput_prior (labels : I → A) (R : RecordChannel A B) (ρ : Density I) :
 sectorLaw labels (recordOutput labels R ρ)=sectorLaw labels ρ := by
 apply law_ext
 funext a
 change sectorMass labels _ a=sectorMass labels _ a
 rw [sectorMass_trace]
 change (Matrix.trace (sectorProjector labels a*(∑ b,rawBranch labels R b ρ.matrix))).re=_
 rw [Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
 simp_rw [raw_sector_mass,joint]
 rw [← Finset.mul_sum,R.complete,mul_one]
 rfl

theorem nonselective_defect_invariance (labels : I → A) (R : RecordChannel A B) (ρ : Density I)
 (s : A → ℝ) (f : ℝ → ℝ) :
 defect (sectorLaw labels (recordOutput labels R ρ)) s f=defect (sectorLaw labels ρ) s f := by
 rw [recordOutput_prior]

theorem deterministic_kraus [DecidableEq B] (labels : I → A) (g : A → B) (b : B) :
 recordKraus labels (deterministicRecord g) b=Sbtq.recordProjector (g∘labels) b := by
 ext i j
 by_cases h : i=j
 · subst j
   by_cases hg : g (labels i)=b <;>
    simp [recordKraus,deterministicRecord,Sbtq.recordProjector,Function.comp_def,hg]
 · simp [recordKraus,Sbtq.recordProjector,Matrix.diagonal_apply,h]

/-- Actual exact record is the source paper's complete block pinching. -/
theorem deterministic_output_pinching [DecidableEq B] (labels : I → A) (g : A → B) (ρ : Density I) :
 (recordOutput labels (deterministicRecord g) ρ).matrix=pinching (g∘labels) ρ.matrix := by
 change (∑ b,recordKraus labels (deterministicRecord g) b*ρ.matrix*
  (recordKraus labels (deterministicRecord g) b)ᴴ)=_
 simp_rw [deterministic_kraus]
 exact (Sbtq.recordPinch_eq_sum (g∘labels) ρ.matrix).symm

theorem posterior_dephasing_return (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b)
 (hbd : 0<reportMass (sectorLaw labels (ρ.pinch labels)) R b) :
 sectorLaw labels (conditionedDensity labels R b (ρ.pinch labels) hbd)=
 sectorLaw labels (conditionedDensity labels R b ρ hb) := by
 rw [conditioned_posterior_return,conditioned_posterior_return]
 simp only [sectorLaw_dephasing]

theorem branch_gap_dephasing (labels : I → A) (R : RecordChannel A B) (b : B) (ρ : Density I)
 (hb : 0<reportMass (sectorLaw labels ρ) R b)
 (hbd : 0<reportMass (sectorLaw labels (ρ.pinch labels)) R b)
 (τ : Density K) (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) :
 branchGap labels R b (ρ.pinch labels) hbd τ s U O=branchGap labels R b ρ hb τ s U O := by
 unfold branchGap
 rw [actual_sector_mixture,actual_sector_mixture,posterior_dephasing_return labels R b ρ hb hbd]
 simp only [sectorLaw_dephasing]

/-- A report mass floor converts global error to a covered-branch bound. -/
theorem posterior_mass_floor_bound (p : Law A) (R : RecordChannel A B) (s : A → ℝ)
 (d : B → ℝ) (lo hi floor : ℝ) (hpositive : 0 < floor)
 (hs : ∀ a,lo≤s a ∧ s a≤hi) (hd : ∀ b,lo≤d b ∧ d b≤hi)
 (b : B) (hb : 0<reportMass p R b) (hfloor : floor ≤ reportMass p R b) :
 variance (posterior p R b hb) s ≤ (hi-lo)^2*globalError p R s d/floor := by
 apply (le_div_iff₀ hpositive).mpr
 have h := (le_div_iff₀ hb).mp (posterior_global_bound p R s d lo hi hs hd b hb)
 have hm := mul_le_mul_of_nonneg_left hfloor (variance_nonneg (posterior p R b hb) s)
 exact hm.trans h

/-- Weighted absolute quadratic defect, with no artificial posterior at zero mass. -/
def weightedDefect (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (f : ℝ → ℝ) (b : B) : ℝ :=
 if h : 0<reportMass p R b then reportMass p R b*|defect (posterior p R b h) s f| else 0

theorem weighted_quadratic_bound (p : Law A) (R : RecordChannel A B) (s : A → ℝ)
 (d : B → ℝ) (lo hi : ℝ) (hs : ∀ a,lo≤s a ∧ s a≤hi) (hd : ∀ b,lo≤d b ∧ d b≤hi)
 (c₀ c₁ κ : ℝ) :
 (∑ b,weightedDefect p R s (quadratic c₀ c₁ κ) b)≤(|κ|/2)*(hi-lo)^2*globalError p R s d := by
 have he (b : B) : weightedDefect p R s (quadratic c₀ c₁ κ) b=(|κ|/2)*weightedVariance p R s b := by
  unfold weightedDefect weightedVariance
  split_ifs with h
  · rw [quadratic_defect,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
     abs_of_nonneg (variance_nonneg _ _)]
    ring
  · ring
 simp_rw [he]
 rw [← Finset.mul_sum]
 have h := mul_le_mul_of_nonneg_left (weighted_variance_bound p R s d lo hi hs hd)
  (div_nonneg (abs_nonneg κ) (by norm_num : (0:ℝ)≤2))
 exact h.trans_eq (by ring)

end SixBirdsQGGR.Routes.Conditioning
