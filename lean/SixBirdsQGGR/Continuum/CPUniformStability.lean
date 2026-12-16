import SixBirdsQGGR.Process.TraceProbability

/-! Finite actual Kraus-branch conditional stability. Every order premise is a
PSD difference (Loewner order), never entrywise matrix order. Ordinary trace,
all complex Kraus matrices and all PSD effects below identity are retained.
There is no trace-preservation or branch-mass lower bound premise on K.
No physical norm conversion, protocol-admission or global C1 claim is made. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Continuum.CPUniformStability

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
  [DecidableEq ι] [DecidableEq κ]

def mass (K : α → CMatrix κ ι) (X : CMatrix ι ι) : ℝ :=
  (Matrix.trace (krausMap K X)).re

def score (K : α → CMatrix κ ι) (F : CMatrix κ κ) (X : CMatrix ι ι) : ℝ :=
  (Matrix.trace (F * krausMap K X)).re

/-- Unweighted normalization, with zero inverse giving the zero matrix at an
absent branch. This is the same ordinary-trace zero convention used by native
posteriors; no positive-mass subfamily is selected in this definition. -/
def posterior (K : α → CMatrix κ ι) (X : CMatrix ι ι) : CMatrix κ κ :=
  (mass K X)⁻¹ • krausMap K X

def probability (K : α → CMatrix κ ι) (F : CMatrix κ κ) (X : CMatrix ι ι) : ℝ :=
  (Matrix.trace (F * posterior K X)).re

theorem map_add (K : α → CMatrix κ ι) (X Y : CMatrix ι ι) :
    krausMap K (X + Y) = krausMap K X + krausMap K Y := by
  delta krausMap
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem map_sub (K : α → CMatrix κ ι) (X Y : CMatrix ι ι) :
    krausMap K (X - Y) = krausMap K X - krausMap K Y := by
  delta krausMap
  simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem map_smul (K : α → CMatrix κ ι) (r : ℝ) (X : CMatrix ι ι) :
    krausMap K (r • X) = r • krausMap K X := by
  delta krausMap
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem score_add (K : α → CMatrix κ ι) (F : CMatrix κ κ) (X Y : CMatrix ι ι) :
    score K F (X + Y) = score K F X + score K F Y := by
  simp only [score, map_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem score_sub (K : α → CMatrix κ ι) (F : CMatrix κ κ) (X Y : CMatrix ι ι) :
    score K F (X - Y) = score K F X - score K F Y := by
  simp only [score, map_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

theorem score_smul (K : α → CMatrix κ ι) (F : CMatrix κ κ)
    (r : ℝ) (X : CMatrix ι ι) : score K F (r • X) = r * score K F X := by
  simp only [score, map_smul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]

theorem score_one (K : α → CMatrix κ ι) (X : CMatrix ι ι) :
    score K 1 X = mass K X := by
  simp only [score, Matrix.one_mul, mass]

theorem mass_nonneg (K : α → CMatrix κ ι) (X : CMatrix ι ι)
    (hX : X.PosSemidef) : 0 ≤ mass K X :=
  (Complex.nonneg_iff.mp (krausMap_positive K X hX).trace_nonneg).1

theorem score_nonneg (K : α → CMatrix κ ι) (F : CMatrix κ κ) (X : CMatrix ι ι)
    (hF : F.PosSemidef) (hX : X.PosSemidef) : 0 ≤ score K F X :=
  (Complex.nonneg_iff.mp
    (Process.trace_psd_pairing F (krausMap K X) hF (krausMap_positive K X hX))).1

theorem score_le_mass (K : α → CMatrix κ ι) (F : CMatrix κ κ) (X : CMatrix ι ι)
    (hF : (1 - F).PosSemidef) (hX : X.PosSemidef) : score K F X ≤ mass K X := by
  have h := Process.trace_psd_pairing (1 - F) (krausMap K X)
    hF (krausMap_positive K X hX)
  have hr := (Complex.nonneg_iff.mp h).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hr
  change 0 ≤ mass K X - score K F X at hr
  linarith

theorem posterior_zero_of_mass_zero (K : α → CMatrix κ ι) (X : CMatrix ι ι)
    (h : mass K X = 0) : posterior K X = 0 := by
  rw [posterior, h, inv_zero, zero_smul]

theorem probability_eq_ratio (K : α → CMatrix κ ι) (F : CMatrix κ κ)
    (X : CMatrix ι ι) : probability K F X = score K F X / mass K X := by
  simp only [probability, posterior, Matrix.mul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul, score, div_eq_mul_inv] <;> ring

theorem probability_zero_of_mass_zero (K : α → CMatrix κ ι) (F : CMatrix κ κ)
    (X : CMatrix ι ι) (h : mass K X = 0) : probability K F X = 0 := by
  rw [probability_eq_ratio, h, div_zero]

theorem posterior_positive (K : α → CMatrix κ ι) (X : CMatrix ι ι)
    (hX : X.PosSemidef) : (posterior K X).PosSemidef :=
  (krausMap_positive K X hX).smul (inv_nonneg.mpr (mass_nonneg K X hX))

theorem posterior_trace_one (K : α → CMatrix κ ι) (X : CMatrix ι ι)
    (hX : X.PosSemidef) (hm : 0 < mass K X) : Matrix.trace (posterior K X) = 1 := by
  have hr : Matrix.trace (krausMap K X) = (mass K X : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (krausMap_positive K X hX).trace_nonneg).2.symm
  rw [posterior, Matrix.trace_smul, hr]
  simp only [Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hm.ne', Complex.ofReal_one]

/-- The real probability is the complete actual complex Born trace, whose
imaginary part vanishes by positivity; no imaginary coordinate is discarded. -/
theorem probability_complex_return (K : α → CMatrix κ ι) (F : CMatrix κ κ)
    (X : CMatrix ι ι) (hF : F.PosSemidef) (hX : X.PosSemidef) :
    Matrix.trace (F * posterior K X) = (probability K F X : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (Process.trace_psd_pairing F (posterior K X)
      hF (posterior_positive K X hX))).2.symm

theorem probability_mem_Icc (K : α → CMatrix κ ι) (F : CMatrix κ κ)
    (X : CMatrix ι ι) (hF : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (hX : X.PosSemidef) : probability K F X ∈ Set.Icc (0 : ℝ) 1 := by
  rw [probability_eq_ratio]
  by_cases hz : mass K X = 0
  · simp only [hz, div_zero, Set.mem_Icc]
    exact ⟨le_rfl, zero_le_one⟩
  · have hp : 0 < mass K X := lt_of_le_of_ne (mass_nonneg K X hX) (Ne.symm hz)
    exact ⟨div_nonneg (score_nonneg K F X hF hX) hp.le,
      (div_le_one hp).mpr (score_le_mass K F X hF1 hX)⟩

/-- Faithful zero branch: the trace on identity is a sum of nonnegative
Hilbert--Schmidt squares. Zero trace forces each actual Kraus matrix to vanish,
including empty Kraus/input/output carriers. -/
theorem kraus_zero_of_identity_mass_zero (K : α → CMatrix κ ι)
    (hz : mass K 1 = 0) : ∀ r, K r = 0 := by
  classical
  have hs : (∑ r, (Matrix.trace (K r * (K r)ᴴ)).re) = 0 := by
    change (Matrix.trace (krausMap K 1)).re = 0 at hz
    delta krausMap at hz
    simpa only [Matrix.mul_one, Matrix.trace_sum, Complex.re_sum] using hz
  have hn : ∀ r ∈ (Finset.univ : Finset α),
      0 ≤ (Matrix.trace (K r * (K r)ᴴ)).re := by
    intro r _
    exact (Complex.nonneg_iff.mp
      (Matrix.posSemidef_self_mul_conjTranspose (K r)).trace_nonneg).1
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs
  intro r
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  apply Complex.ext
  · exact he r (Finset.mem_univ r)
  · exact (Complex.nonneg_iff.mp
      (Matrix.posSemidef_self_mul_conjTranspose (K r)).trace_nonneg).2.symm

theorem map_zero_of_identity_mass_zero (K : α → CMatrix κ ι)
    (hz : mass K 1 = 0) (X : CMatrix ι ι) : krausMap K X = 0 := by
  have hk := kraus_zero_of_identity_mass_zero K hz
  delta krausMap
  simp only [hk, Matrix.zero_mul, Matrix.conjTranspose_zero, Finset.sum_const_zero]

theorem all_readouts_zero_of_identity_mass_zero (K : α → CMatrix κ ι)
    (hz : mass K 1 = 0) (F : CMatrix κ κ) (X : CMatrix ι ι) :
    krausMap K X = 0 ∧ posterior K X = 0 ∧ probability K F X = 0 := by
  have hm : mass K X = 0 := by
    rw [mass, map_zero_of_identity_mass_zero K hz, Matrix.trace_zero, Complex.zero_re]
  exact ⟨map_zero_of_identity_mass_zero K hz X,
    posterior_zero_of_mass_zero K X hm, probability_zero_of_mass_zero K F X hm⟩

/-- Input Loewner domination, rather than a lower bound on a chosen branch's
probability, supplies its mass margin relative to the branch's own scale. -/
theorem mass_floor (K : α → CMatrix κ ι) (X : CMatrix ι ι) (c : ℝ)
    (hX : (X - c • (1 : CMatrix ι ι)).PosSemidef) :
    c * mass K 1 ≤ mass K X := by
  have h := score_nonneg K 1 (X - c • (1 : CMatrix ι ι)) Matrix.PosSemidef.one hX
  rw [score_sub, score_smul, score_one, score_one] at h
  linarith

/-- The hypotheses are exactly -δI ≤ X-Y ≤ δI in Loewner order. -/
theorem score_difference_bound (K : α → CMatrix κ ι) (F : CMatrix κ κ)
    (X Y : CMatrix ι ι) (δ : ℝ) (hδ : 0 ≤ δ)
    (hF : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (hlo : (δ • (1 : CMatrix ι ι) + (X - Y)).PosSemidef)
    (hhi : (δ • (1 : CMatrix ι ι) - (X - Y)).PosSemidef) :
    |score K F X - score K F Y| ≤ δ * mass K 1 := by
  have hl := score_nonneg K F _ hF hlo
  have hu := score_nonneg K F _ hF hhi
  rw [score_add, score_smul, score_sub] at hl
  rw [score_sub, score_smul, score_sub] at hu
  have hab : |score K F X - score K F Y| ≤ δ * score K F 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact hab.trans (mul_le_mul_of_nonneg_left
    (score_le_mass K F 1 hF1 Matrix.PosSemidef.one) hδ)

theorem mass_difference_bound (K : α → CMatrix κ ι)
    (X Y : CMatrix ι ι) (δ : ℝ) (hδ : 0 ≤ δ)
    (hlo : (δ • (1 : CMatrix ι ι) + (X - Y)).PosSemidef)
    (hhi : (δ • (1 : CMatrix ι ι) - (X - Y)).PosSemidef) :
    |mass K X - mass K Y| ≤ δ * mass K 1 := by
  have h := score_difference_bound K 1 X Y δ hδ Matrix.PosSemidef.one
    (by simpa only [sub_self] using (Matrix.PosSemidef.zero :
      (0 : CMatrix κ κ).PosSemidef)) hlo hhi
  simpa only [score_one] using h

/-- The branch scale τ cancels. This scalar step is consumed below only after
all its inputs have been proved from actual matrices and Kraus/effect laws. -/
theorem ratio_bound (a b u v τ c δ : ℝ) (hτ : 0 < τ) (hc : 0 < c) (hδ : 0 ≤ δ)
    (ha : c * τ ≤ a) (hb : c * τ ≤ b) (hv : 0 ≤ v) (hvb : v ≤ b)
    (huv : |u - v| ≤ δ * τ) (hab : |a - b| ≤ δ * τ) :
    |u / a - v / b| ≤ 2 * δ / c := by
  have hap : 0 < a := lt_of_lt_of_le (mul_pos hc hτ) ha
  have hbp : 0 < b := lt_of_lt_of_le (mul_pos hc hτ) hb
  have hq (x : ℝ) (hx : |x| ≤ δ * τ) : |x / a| ≤ δ / c := by
    calc
      |x / a| = |x| / a := by rw [abs_div, abs_of_pos hap]
      _ ≤ (δ * τ) / a := div_le_div_of_nonneg_right hx hap.le
      _ ≤ (δ * τ) / (c * τ) :=
        div_le_div_of_nonneg_left (mul_nonneg hδ hτ.le) (mul_pos hc hτ) ha
      _ = δ / c := by field_simp [ne_of_gt hc, ne_of_gt hτ] <;> ring
  have hrat0 : 0 ≤ v / b := div_nonneg hv hbp.le
  have hrat1 : v / b ≤ 1 := (div_le_one hbp).mpr hvb
  have hid : u / a - v / b = (u - v) / a + (v / b) * ((b - a) / a) := by
    field_simp [ne_of_gt hap, ne_of_gt hbp]
    <;> ring
  calc
    |u / a - v / b| = |(u - v) / a + (v / b) * ((b - a) / a)| := congrArg abs hid
    _ ≤ |(u - v) / a| + |(v / b) * ((b - a) / a)| := abs_add_le _ _
    _ ≤ δ / c + δ / c := by
      apply add_le_add (hq (u - v) huv)
      rw [abs_mul, abs_of_nonneg hrat0]
      calc
        (v / b) * |(b - a) / a| ≤ 1 * |(b - a) / a| :=
          mul_le_mul_of_nonneg_right hrat1 (abs_nonneg _)
        _ = |(b - a) / a| := one_mul _
        _ ≤ δ / c := hq (b - a) (by rwa [abs_sub_comm])
    _ = 2 * δ / c := by ring

/-- Full matrix/Kraus applicability, uniform over every actual finite CP branch
and every legal binary effect, including branches absent on all inputs.
The two density inputs and all off-diagonal complex entries are retained.
No Kraus completeness or trace-nonincreasing premise is needed. -/
theorem conditional_stability (ρ σ : Density ι) (c δ : ℝ) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hρ : (ρ.matrix - c • (1 : CMatrix ι ι)).PosSemidef)
    (hσ : (σ.matrix - c • (1 : CMatrix ι ι)).PosSemidef)
    (hlo : (δ • (1 : CMatrix ι ι) + (ρ.matrix - σ.matrix)).PosSemidef)
    (hhi : (δ • (1 : CMatrix ι ι) - (ρ.matrix - σ.matrix)).PosSemidef)
    (K : α → CMatrix κ ι) (F : CMatrix κ κ)
    (hF : F.PosSemidef) (hF1 : (1 - F).PosSemidef) :
    |probability K F ρ.matrix - probability K F σ.matrix| ≤ 2 * δ / c := by
  by_cases hz : mass K 1 = 0
  · rw [(all_readouts_zero_of_identity_mass_zero K hz F ρ.matrix).2.2,
      (all_readouts_zero_of_identity_mass_zero K hz F σ.matrix).2.2,
      sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hδ) hc.le
  · have hτ : 0 < mass K 1 := lt_of_le_of_ne
      (mass_nonneg K 1 Matrix.PosSemidef.one) (Ne.symm hz)
    rw [probability_eq_ratio, probability_eq_ratio]
    exact ratio_bound _ _ _ _ _ c δ hτ hc hδ
      (mass_floor K ρ.matrix c hρ) (mass_floor K σ.matrix c hσ)
      (score_nonneg K F σ.matrix hF σ.positive)
      (score_le_mass K F σ.matrix hF1 σ.positive)
      (score_difference_bound K F ρ.matrix σ.matrix δ hδ hF hF1 hlo hhi)
      (mass_difference_bound K ρ.matrix σ.matrix δ hδ hlo hhi)

end SixBirdsQGGR.Continuum.CPUniformStability

#print axioms SixBirdsQGGR.Continuum.CPUniformStability.kraus_zero_of_identity_mass_zero
#print axioms SixBirdsQGGR.Continuum.CPUniformStability.all_readouts_zero_of_identity_mass_zero
#print axioms SixBirdsQGGR.Continuum.CPUniformStability.mass_floor
#print axioms SixBirdsQGGR.Continuum.CPUniformStability.score_difference_bound
#print axioms SixBirdsQGGR.Continuum.CPUniformStability.mass_difference_bound
#print axioms SixBirdsQGGR.Continuum.CPUniformStability.ratio_bound
#print axioms SixBirdsQGGR.Continuum.CPUniformStability.conditional_stability
