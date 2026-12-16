import SixBirdsQGGR.Certificates.Q5IntervalData

/-! Sharp rational probability/log capacity enclosures for the actual original
Q5 curve on the closed experiment interval. The bounds use the exact 24-term
series, without decimal inflation. The final gap/minimum table is separate. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.Certificates SixBirdsQGGR.IntervalCertificate
  SixBirdsQGGR.LogCertificate
namespace SixBirdsQGGR.Q5.Curve

theorem probability_bernstein_box (e i : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (q5ProbabilityLo e i : ℝ) ≤ probability e t i ∧
      probability e t i ≤ (q5ProbabilityHi e i : ℝ) := by
  let u := (100*t+1)/2
  have hu : 0 ≤ u ∧ u ≤ 1 := by dsimp [u]; constructor <;> linarith
  have ht' : (2*u-1)/100=t := by dsimp [u]; ring
  rcases q5Bernstein_ranges e i with ⟨hn,hd,hnp,hdp⟩
  have hdb := evaluate_bounds (q5DenominatorBernstein e i) _ _ hd u hu
  have hdpR : (0 : ℝ) < q5DenominatorLo e i := by exact_mod_cast hdp
  have hden : evaluate (q5DenominatorBernstein e i) u≠0 := ne_of_gt (hdpR.trans_le hdb.1)
  have he := q5Bernstein_original_identity e i u
  rw [ht'] at he
  have hr := (eq_div_iff hden).mpr he
  rw [hr]
  exact quotient_bounds _ _ _ _ _ _ hn hd hnp hdp u hu

theorem probability_endpoint_log_bounds (e i : Fin 3) :
    ((q5LogLoWitness e i).lower : ℝ) ≤ Real.log (q5ProbabilityLo e i : ℝ) ∧
    Real.log (q5ProbabilityLo e i : ℝ) ≤ ((q5LogLoWitness e i).upper : ℝ) ∧
    ((q5LogHiWitness e i).lower : ℝ) ≤ Real.log (q5ProbabilityHi e i : ℝ) ∧
    Real.log (q5ProbabilityHi e i : ℝ) ≤ ((q5LogHiWitness e i).upper : ℝ) := by
  rcases q5LogWitnesses_valid e i with ⟨hl,hh,el,eh⟩
  have hbl := (q5LogLoWitness e i).log_bounds hl
  have hbh := (q5LogHiWitness e i).log_bounds hh
  rw [el] at hbl
  rw [eh] at hbh
  exact ⟨hbl.1,hbl.2,hbh⟩

def intervalEntropyLower (e : Fin 3) : ℚ :=
  ∑ i,q5ProbabilityLo e i*(-(q5LogHiWitness e i).upper)

def intervalEntropyUpper (e : Fin 3) : ℚ :=
  ∑ i,q5ProbabilityHi e i*(-(q5LogLoWitness e i).lower)

theorem negMulLog_box (a b p l u : ℝ) (ha : 0 < a) (hb : b < 1)
    (hp : a ≤ p ∧ p ≤ b) (hl : l ≤ Real.log a) (hu : Real.log b ≤ u) :
    a*(-u) ≤ Real.negMulLog p ∧ Real.negMulLog p ≤ b*(-l) := by
  have hpp : 0 < p := ha.trans_le hp.1
  have hbp : 0 < b := hpp.trans_le hp.2
  have hla : l ≤ Real.log p := hl.trans ((Real.log_le_log_iff ha hpp).mpr hp.1)
  have hub : Real.log p ≤ u := ((Real.log_le_log_iff hpp hbp).mpr hp.2).trans hu
  have hnl : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hpp.le (hp.2.trans hb.le))
  have he : Real.negMulLog p=p*(-Real.log p) := by simp [Real.negMulLog]
  rw [he]
  exact ⟨(mul_le_mul_of_nonneg_left (neg_le_neg hub) ha.le).trans
      (mul_le_mul_of_nonneg_right hp.1 hnl),
    (mul_le_mul_of_nonneg_right hp.2 hnl).trans
      (mul_le_mul_of_nonneg_left (neg_le_neg hla) hbp.le)⟩

theorem entropy_capacity_bernstein_box (e : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (intervalEntropyLower e : ℝ) ≤ vonNeumannEntropy (state t e).matrix ∧
      vonNeumannEntropy (state t e).matrix ≤ (intervalEntropyUpper e : ℝ) := by
  have he : vonNeumannEntropy (state t e).matrix=∑ i,Real.negMulLog (probability e t i) := by
    rw [state,vonNeumannEntropy_diagonal]
    simp [Real.negMulLog,Finset.sum_neg_distrib]
  rw [he]
  have hs (i : Fin 3) := negMulLog_box _ _ _ _ _
    (by exact_mod_cast (q5Probability_endpoints e i).1)
    (by exact_mod_cast (q5Probability_endpoints e i).2.2)
    (probability_bernstein_box e i t ht) (probability_endpoint_log_bounds e i).1
    (probability_endpoint_log_bounds e i).2.2.2
  constructor
  · simpa [intervalEntropyLower] using Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 3))) => (hs i).1)
  · simpa [intervalEntropyUpper] using Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 3))) => (hs i).2)

theorem flat_capacity_log_box :
    (q5LogFlatWitness.lower : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (q5LogFlatWitness.upper : ℝ) := by
  simpa [q5LogFlatWitness] using q5LogFlatWitness.log_bounds q5LogFlatWitness_valid

end SixBirdsQGGR.Q5.Curve
