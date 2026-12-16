import SixBirdsQGGR.Mediation.Classification

namespace SixBirdsQGGR.Mediation.PairedGeometry

/-- Two orthogonal purifications with the same matter marginal on a
two-dimensional environment carry equal weights on antipodal eigenvalues. -/
theorem orthogonal_two_phase_balance (a b : ℂ) (w : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (h : w • a + (1 - w) • b = 0) :
    w = 1 / 2 ∧ b = -a := by
  have eq : w • a = -((1 - w) • b) := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm eq
  rw [norm_smul, norm_neg, norm_smul, ha, hb, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr hw')] at hn
  have hhalf : w = 1 / 2 := by linarith
  refine ⟨hhalf, ?_⟩
  rw [hhalf, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add] at h
  have hz : a + b = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact eq_neg_of_add_eq_zero_right hz

/-- Equal two-outcome affine readouts with attained endpoint parameters
give the same pair of contrasts up to exchanging outcomes. -/
theorem contrast_eq_or_eq_neg {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (r s : X → ℝ) (before after : V)
    (hr : ∀ x, |r x| ≤ 1) (hs : ∀ x, |s x| ≤ 1)
    (hrone : ∃ x, r x = 1) (hsone : ∃ x, s x = 1)
    (h : ∀ x, r x • before = s x • after) :
    after = before ∨ after = -before := by
  obtain ⟨x, hx⟩ := hrone
  obtain ⟨y, hy⟩ := hsone
  have hbx : before = s x • after := by simpa [hx] using h x
  have hay : after = r y • before := by simpa [hy] using (h y).symm
  by_cases hz : before = 0
  · exact Or.inl (by simpa [hz] using hay)
  have hprod : s x * r y = 1 := by
    have hc : (s x * r y - 1) • before = 0 := by
      rw [sub_smul, mul_smul, one_smul, ← hay, ← hbx, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hz)
  have ha : |s x| * |r y| = 1 := by rw [← abs_mul, hprod, abs_one]
  have hunit : |r y| = 1 := by
    have hab : |s x| * |r y| ≤ |r y| := by
      simpa using mul_le_mul_of_nonneg_right (hs x) (abs_nonneg (r y))
    exact le_antisymm (hr y) (by linarith)
  rcases le_total 0 (r y) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hunit
    exact Or.inl (by simpa [hunit] using hay)
  · rw [abs_of_nonpos hneg] at hunit
    have hn : r y = -1 := by linarith
    exact Or.inr (by simpa [hn] using hay)

end SixBirdsQGGR.Mediation.PairedGeometry

#print axioms SixBirdsQGGR.Mediation.PairedGeometry.orthogonal_two_phase_balance
#print axioms SixBirdsQGGR.Mediation.PairedGeometry.contrast_eq_or_eq_neg
