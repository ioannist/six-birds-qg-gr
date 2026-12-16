import SixBirdsQGGR.Routes.Jensen

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.Conditioning
open Jensen
variable {A B : Type*} [Fintype A] [Fintype B]

/-- A classical record primitive; no posterior or target conclusion is a field. -/
structure RecordChannel (A B : Type*) [Fintype B] where
 likelihood : B → A → ℝ
 nonneg : ∀ b a, 0≤likelihood b a
 complete : ∀ a, ∑ b, likelihood b a=1

def joint (p : Law A) (R : RecordChannel A B) (b : B) (a : A) : ℝ :=
 p.mass a*R.likelihood b a
def reportMass (p : Law A) (R : RecordChannel A B) (b : B) : ℝ := ∑ a, joint p R b a

theorem joint_nonneg (p : Law A) (R : RecordChannel A B) (b : B) (a : A) : 0≤joint p R b a :=
 mul_nonneg (p.nonneg a) (R.nonneg b a)
theorem reportMass_nonneg (p : Law A) (R : RecordChannel A B) (b : B) : 0≤reportMass p R b :=
 Finset.sum_nonneg (fun a _=>joint_nonneg p R b a)
theorem reportMass_total (p : Law A) (R : RecordChannel A B) : ∑ b, reportMass p R b=1 := by
 unfold reportMass joint
 rw [Finset.sum_comm]
 simp_rw [← Finset.mul_sum,R.complete,mul_one]
 exact p.total

def reportLaw (p : Law A) (R : RecordChannel A B) : Law B :=
 ⟨reportMass p R,reportMass_nonneg p R,reportMass_total p R⟩

theorem joint_zero_of_report_zero (p : Law A) (R : RecordChannel A B) (b : B)
 (hz : reportMass p R b=0) (a : A) : joint p R b a=0 := by
 exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _=>joint_nonneg p R b a)).mp hz a (Finset.mem_univ a)

/-- Only a positive report is normalized. Zero reports remain in the alphabet. -/
def posterior (p : Law A) (R : RecordChannel A B) (b : B) (hb : 0<reportMass p R b) : Law A where
 mass a := joint p R b a/reportMass p R b
 nonneg a := div_nonneg (joint_nonneg p R b a) (le_of_lt hb)
 total := by
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt hb)

theorem posterior_bayes (p : Law A) (R : RecordChannel A B) (b : B)
 (hb : 0<reportMass p R b) (a : A) :
 reportMass p R b*(posterior p R b hb).mass a=joint p R b a := by
 dsimp [posterior]
 field_simp

def badMass (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (decode : B → ℝ) (b : B) : ℝ :=
 ∑ a, if s a=decode b then 0 else joint p R b a
def globalError (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (decode : B → ℝ) : ℝ :=
 ∑ b, badMass p R s decode b

theorem badMass_nonneg (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ) (b : B) :
 0≤badMass p R s d b := by
 apply Finset.sum_nonneg
 intro a _
 split_ifs
 · exact le_rfl
 · exact joint_nonneg p R b a

theorem badMass_le_reportMass (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ) (b : B) :
 badMass p R s d b≤reportMass p R b := by
 apply Finset.sum_le_sum
 intro a _
 split_ifs
 · exact joint_nonneg p R b a
 · exact le_rfl

theorem badMass_le_global (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ) (b : B) :
 badMass p R s d b≤globalError p R s d :=
 Finset.single_le_sum (fun b _=>badMass_nonneg p R s d b) (Finset.mem_univ b)

/-- Variance is no larger than squared prediction error about any decoder. -/
theorem variance_le_prediction (p : Law A) (s : A → ℝ) (c : ℝ) :
 variance p s≤∑ a, p.mass a*(s a-c)^2 := by
 have he : (∑ a,p.mass a*(s a-c)^2)=variance p s+(mean p s-c)^2 := by
  rw [variance_second_moment]
  have ht (a : A) : p.mass a*(s a-c)^2=p.mass a*(s a)^2-2*c*(p.mass a*s a)+c^2*p.mass a := by ring
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total]
  change _-2*c*mean p s+c^2*1=_
  ring
 rw [he]
 exact le_add_of_nonneg_right (sq_nonneg _)

theorem interval_square_distance (x c lo hi : ℝ) (hx : lo≤x ∧ x≤hi) (hc : lo≤c ∧ c≤hi) :
 (x-c)^2≤(hi-lo)^2 := by
 have hw : 0≤hi-lo := le_trans hx.1 hx.2 |> sub_nonneg.mpr
 have h1 : -(hi-lo)≤x-c := by linarith
 have h2 : x-c≤hi-lo := by linarith
 nlinarith

/-- Source-value error counts repeated source labels as correct recovery. -/
theorem variance_le_source_error (p : Law A) (s : A → ℝ) (c lo hi : ℝ)
 (hs : ∀ a, lo≤s a ∧ s a≤hi) (hc : lo≤c ∧ c≤hi) :
 variance p s≤(hi-lo)^2*(∑ a, if s a=c then 0 else p.mass a) := by
 calc
  _≤∑ a,p.mass a*(s a-c)^2 := variance_le_prediction p s c
  _≤∑ a,(hi-lo)^2*(if s a=c then 0 else p.mass a) := by
   apply Finset.sum_le_sum
   intro a _
   by_cases h : s a=c
   · simp [h]
   · simp only [if_neg h]
     nlinarith [mul_le_mul_of_nonneg_left (interval_square_distance (s a) c lo hi (hs a) hc) (p.nonneg a)]
  _=_ := by rw [Finset.mul_sum]

/-- Derived posterior estimate; the denominator is the actual report probability. -/
theorem posterior_variance_bound (p : Law A) (R : RecordChannel A B) (s : A → ℝ)
 (d : B → ℝ) (lo hi : ℝ) (hs : ∀ a, lo≤s a ∧ s a≤hi)
 (hd : ∀ b, lo≤d b ∧ d b≤hi) (b : B) (hb : 0<reportMass p R b) :
 variance (posterior p R b hb) s≤(hi-lo)^2*badMass p R s d b/reportMass p R b := by
 have h := variance_le_source_error (posterior p R b hb) s (d b) lo hi hs (hd b)
 have he : (∑ a,if s a=d b then 0 else (posterior p R b hb).mass a)=
  badMass p R s d b/reportMass p R b := by
  simp only [posterior,badMass,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp
 rw [he] at h
 exact h.trans_eq (by ring)

theorem posterior_global_bound (p : Law A) (R : RecordChannel A B) (s : A → ℝ)
 (d : B → ℝ) (lo hi : ℝ) (hs : ∀ a, lo≤s a ∧ s a≤hi)
 (hd : ∀ b, lo≤d b ∧ d b≤hi) (b : B) (hb : 0<reportMass p R b) :
 variance (posterior p R b hb) s≤(hi-lo)^2*globalError p R s d/reportMass p R b := by
 exact (posterior_variance_bound p R s d lo hi hs hd b hb).trans
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (badMass_le_global p R s d b) (sq_nonneg _)) (le_of_lt hb))

/-- No normalization at absent reports; this statistic charges only positive reports. -/
def weightedVariance (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (b : B) : ℝ :=
 if h : 0<reportMass p R b then reportMass p R b*variance (posterior p R b h) s else 0

theorem weighted_variance_bound (p : Law A) (R : RecordChannel A B) (s : A → ℝ)
 (d : B → ℝ) (lo hi : ℝ) (hs : ∀ a, lo≤s a ∧ s a≤hi)
 (hd : ∀ b, lo≤d b ∧ d b≤hi) :
 (∑ b, weightedVariance p R s b)≤(hi-lo)^2*globalError p R s d := by
 rw [globalError,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro b _
 unfold weightedVariance
 split_ifs with hb
 · have h := mul_le_mul_of_nonneg_left (posterior_variance_bound p R s d lo hi hs hd b hb) (le_of_lt hb)
   convert h using 1 <;> field_simp
 · exact mul_nonneg (sq_nonneg _) (badMass_nonneg p R s d b)

theorem exact_source_posterior (p : Law A) (R : RecordChannel A B) (s : A → ℝ) (d : B → ℝ)
 (hr : ∀ b a, 0<joint p R b a → s a=d b) (b : B) (hb : 0<reportMass p R b) :
 mean (posterior p R b hb) s=d b ∧ variance (posterior p R b hb) s=0 := by
 have hs : ∀ a,0<(posterior p R b hb).mass a → s a=d b := by
  intro a ha
  exact hr b a (((div_pos_iff.mp ha).resolve_right (by intro h; linarith [h.2])).1)
 exact ⟨mean_of_constant_support _ _ _ hs,(variance_zero_iff_constant _ _).mpr ⟨d b,hs⟩⟩

end SixBirdsQGGR.Routes.Conditioning
