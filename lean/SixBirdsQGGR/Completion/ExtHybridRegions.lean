import SixBirdsQGGR.Verdict.HybridSpectralTest
import SixBirdsQGGR.Verdict.Records
import SixBirdsQGGR.Verdict.OriginalNoiseAlternative

/-! Route R5 (`ROUTE-EXT-CALIBRATED-EXCLUSION-REGIONS`), Module 3:
Exact environmental CQ geodesic-deviation strain family from
`Verdict/HybridSpectralTest.lean`:
1. Exact decomposition `S_h(ω) = A(ω, μ) d₀ + B(ω, μ, m_p) / d₀` for `ω ≥ 2μ`;
2. Uniform AM-GM lower bound `S_h(ω) ≥ 2√(AB)` attained uniquely at `d₀ = √(B/A)`;
3. Uniform family exclusion over ALL `d₀ > 0` when `U < 2√(AB)`;
4. Exact compatible interval `[d_-, d_+]` when `U ≥ 2√(AB)` and unique positive
   solution at equality `U = 2√(AB)`;
5. Exact `ω = 100, μ = 30` witness (`√(ω² - 4μ²) = 80`, `A, B > 0`) and
   zero-support boundary control at `ω = 100, μ = 50` (`S_h = 0`);
6. Two-frequency individually feasible / jointly empty `d₀` intersection witness
   (`ω₁ = 100, ω₂ = 300`, `μ = 30`, `U_k = (13/12) · 2√(A_k B_k)`) for ALL `m_p > 0`;
7. Exact boundary distinction between strict `HybridSpectralTest.belowSensitivity`
   and `Records.scalar` equality-at-negative-threshold (`99 / 10^48`);
8. Environmental-noise alternative (`OriginalNoiseAlternative.model`, `.otherNoise`)
   preventing universal CQ inference. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics

/-- Source threshold factor `(ω² - 4μ²)^{3/2}` extracted from `HybridSpectralTest`. -/
def envThresholdPower (omega mu : ℝ) : ℝ :=
  (omega ^ 2 - 4 * mu ^ 2) * Real.sqrt (omega ^ 2 - 4 * mu ^ 2)

/-- Exact decoherence coefficient `A(ω, μ)` from `HybridSpectralTest.decoherencePSD`. -/
def envCoeffA (omega mu : ℝ) : ℝ :=
  64 * (3 * omega ^ 4 + 4 * mu ^ 2 * omega ^ 2 + 6 * mu ^ 4) * envThresholdPower omega mu /
    (315 * Real.pi ^ 2 * omega ^ 4)

/-- Exact classical-noise coefficient `B(ω, μ, m_p)` from `HybridSpectralTest.noisePSD`. -/
def envCoeffB (omega mu mp : ℝ) : ℝ :=
  512 * (omega ^ 2 + mu ^ 2) * envThresholdPower omega mu /
    (45 * mp ^ 4 * mu ^ 2 * omega ^ 4)

/-- Lower and upper roots `d_-, d_+` of `A d₀² - U d₀ + B ≤ 0`. -/
def envDMinus (A B U : ℝ) : ℝ := (U - Real.sqrt (U ^ 2 - 4 * A * B)) / (2 * A)
def envDPlus (A B U : ℝ) : ℝ := (U + Real.sqrt (U ^ 2 - 4 * A * B)) / (2 * A)

theorem strainPSD_eq_linear_inv (p : HybridSpectralTest.EnvironmentalParameters)
    (omega : ℝ) (hsup : 2 * p.mu ≤ omega) :
    HybridSpectralTest.strainPSD p omega =
      envCoeffA omega p.mu * p.d0 + envCoeffB omega p.mu p.mp / p.d0 := by
  simp only [HybridSpectralTest.strainPSD, HybridSpectralTest.decoherencePSD,
    HybridSpectralTest.noisePSD, HybridSpectralTest.thresholdPower, hsup, ↓reduceIte,
    envCoeffA, envCoeffB, envThresholdPower]
  have hd0 : p.d0 ≠ 0 := p.d0_positive.ne'
  ring

theorem envCoeffs_pos {omega mu mp : ℝ} (hmu : 0 < mu) (hmp : 0 < mp)
    (hsup : 2 * mu < omega) :
    0 < envThresholdPower omega mu ∧
    0 < envCoeffA omega mu ∧
    0 < envCoeffB omega mu mp := by
  have homega : 0 < omega := by linarith
  have hdiff : 0 < omega ^ 2 - 4 * mu ^ 2 := by nlinarith
  have htp : 0 < envThresholdPower omega mu :=
    mul_pos hdiff (Real.sqrt_pos.mpr hdiff)
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨htp, ?_, ?_⟩
  · unfold envCoeffA; positivity
  · unfold envCoeffB; positivity

/-- Core algebraic AM-GM identity for `A d₀ + B / d₀`. -/
theorem amgm_spectral_identity {A B d0 : ℝ} (hA : 0 < A) (hB : 0 < B) (hd0 : 0 < d0) :
    A * d0 + B / d0 - 2 * Real.sqrt (A * B) =
      (Real.sqrt (A * d0) - Real.sqrt (B / d0)) ^ 2 := by
  have h1 : (Real.sqrt (A * d0)) ^ 2 = A * d0 := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (B / d0)) ^ 2 = B / d0 := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (A * d0) * Real.sqrt (B / d0) = Real.sqrt (A * B) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hd0.ne']
  nlinarith

/-- Uniform lower bound `A d₀ + B / d₀ ≥ 2√(AB)` over ALL `d₀ > 0`, attained at `d₀ = √(B/A)`. -/
theorem amgm_spectral_floor {A B d0 : ℝ} (hA : 0 < A) (hB : 0 < B) (hd0 : 0 < d0) :
    2 * Real.sqrt (A * B) ≤ A * d0 + B / d0 := by
  have hid := amgm_spectral_identity hA hB hd0
  nlinarith [sq_nonneg (Real.sqrt (A * d0) - Real.sqrt (B / d0))]

/-- Exact attainment at `d₀ = √(B/A)`. -/
theorem amgm_spectral_attained {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A * Real.sqrt (B / A) + B / Real.sqrt (B / A) = 2 * Real.sqrt (A * B) := by
  have hpos : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB hA)
  have hid := amgm_spectral_identity hA hB hpos
  have heq : Real.sqrt (A * Real.sqrt (B / A)) = Real.sqrt (B / Real.sqrt (B / A)) := by
    congr 1
    rw [eq_div_iff hpos.ne']
    have hsq : Real.sqrt (B / A) * Real.sqrt (B / A) = B / A :=
      Real.mul_self_sqrt (by positivity)
    calc A * Real.sqrt (B / A) * Real.sqrt (B / A) = A * (B / A) := by rw [mul_assoc, hsq]
      _ = B := mul_div_cancel₀ B hA.ne'
  rw [heq, sub_self, zero_pow (by decide : 2 ≠ 0)] at hid
  linarith

/-- Control 12: At exact floor `U = 2√(AB)`, `d₀ = √(B/A)` is the UNIQUE positive compatible parameter. -/
theorem amgm_spectral_unique_at_floor {A B d0 : ℝ} (hA : 0 < A) (hB : 0 < B) (hd0 : 0 < d0) :
    A * d0 + B / d0 ≤ 2 * Real.sqrt (A * B) ↔ d0 = Real.sqrt (B / A) := by
  constructor
  · intro hle
    have hid := amgm_spectral_identity hA hB hd0
    have hsq0 : (Real.sqrt (A * d0) - Real.sqrt (B / d0)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sqrt (A * d0) - Real.sqrt (B / d0))]
    have hsub : Real.sqrt (A * d0) = Real.sqrt (B / d0) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have harg : A * d0 = B / d0 := by
      have := congrArg (fun x => x ^ 2) hsub
      simpa [Real.sq_sqrt (show 0 ≤ A * d0 by positivity),
        Real.sq_sqrt (show 0 ≤ B / d0 by positivity)] using this
    have hd0sq : d0 ^ 2 = B / A := by
      have h1 : A * d0 ^ 2 = B := by
        have := congrArg (· * d0) harg
        field_simp [hd0.ne'] at this
        nlinarith
      field_simp [hA.ne']
      linarith
    rw [← Real.sqrt_sq hd0.le, hd0sq]
  · intro heq
    rw [heq, amgm_spectral_attained hA hB]

/-- Control 13: Uniform exclusion of the entire environmental family over ALL `d₀ > 0`
whenever `U < 2√(AB)`. -/
theorem environmental_uniform_exclusion {omega mu mp U : ℝ}
    (hmu : 0 < mu) (hmp : 0 < mp) (hsup : 2 * mu < omega)
    (hU : U < 2 * Real.sqrt (envCoeffA omega mu * envCoeffB omega mu mp)) :
    ∀ p : HybridSpectralTest.EnvironmentalParameters,
      p.mu = mu → p.mp = mp → ¬ HybridSpectralTest.strainPSD p omega ≤ U := by
  intro p hpmu hpmp hle
  obtain ⟨_, hA, hB⟩ := envCoeffs_pos hmu hmp hsup
  rw [strainPSD_eq_linear_inv p omega (by linarith [hpmu]), hpmu, hpmp] at hle
  have hfl := amgm_spectral_floor hA hB p.d0_positive
  linarith

/-- Quadratic compatible interval characterization `[d_-, d_+]` for `U ≥ 2√(AB)`. -/
theorem quadratic_compatible_interval_iff {A B U d0 : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hd0 : 0 < d0) (hU : 2 * Real.sqrt (A * B) ≤ U) :
    (0 < envDMinus A B U ∧ envDMinus A B U ≤ envDPlus A B U) ∧
    (A * d0 + B / d0 ≤ U ↔ envDMinus A B U ≤ d0 ∧ d0 ≤ envDPlus A B U) := by
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hdisc_nonneg : 0 ≤ U ^ 2 - 4 * A * B := by
    have hsq : (2 * Real.sqrt (A * B)) ^ 2 = 4 * A * B := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hnn : 0 ≤ 2 * Real.sqrt (A * B) := by positivity
    nlinarith [sq_nonneg (U - 2 * Real.sqrt (A * B))]
  set R : ℝ := Real.sqrt (U ^ 2 - 4 * A * B)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = U ^ 2 - 4 * A * B := Real.sq_sqrt hdisc_nonneg
  have hR_lt_U : R < U := by
    have h1 : R ^ 2 < U ^ 2 := by nlinarith
    nlinarith
  have hd_pos : 0 < envDMinus A B U := div_pos (by linarith) (by positivity)
  have hd_le : envDMinus A B U ≤ envDPlus A B U := by
    unfold envDMinus envDPlus
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨⟨hd_pos, hd_le⟩, ?_⟩
  have hquad_iff : A * d0 + B / d0 ≤ U ↔ A * d0 ^ 2 - U * d0 + B ≤ 0 := by
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_right h hd0.le
      field_simp [hd0.ne'] at this
      linarith
    · intro h
      have h1 : A * d0 ^ 2 + B ≤ U * d0 := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hd0.le
      field_simp [hd0.ne'] at h2 ⊢
      linarith
  have hfac : A * (d0 - envDMinus A B U) * (d0 - envDPlus A B U) = A * d0 ^ 2 - U * d0 + B := by
    change A * (d0 - (U - R) / (2 * A)) * (d0 - (U + R) / (2 * A)) = A * d0 ^ 2 - U * d0 + B
    have h2A : (2 * A) ≠ 0 := by positivity
    field_simp [h2A]
    nlinarith [hR_sq]
  rw [hquad_iff, ← hfac]
  constructor
  · intro hprod
    have hmul : (d0 - envDMinus A B U) * (d0 - envDPlus A B U) ≤ 0 := by
      have : A * ((d0 - envDMinus A B U) * (d0 - envDPlus A B U)) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right this hA
    rcases le_or_gt d0 (envDMinus A B U) with h1 | h1
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact ⟨le_rfl, hd_le⟩
      · have hneg1 : d0 - envDMinus A B U < 0 := by linarith
        have hneg2 : d0 - envDPlus A B U < 0 := by linarith
        have hpos : 0 < (d0 - envDMinus A B U) * (d0 - envDPlus A B U) :=
          mul_pos_of_neg_of_neg hneg1 hneg2
        linarith
    · refine ⟨h1.le, ?_⟩
      by_contra hgt
      push_neg at hgt
      have hpos : 0 < (d0 - envDMinus A B U) * (d0 - envDPlus A B U) :=
        mul_pos (by linarith) (by linarith)
      linarith
  · intro ⟨hlo, hhi⟩
    have h1 : 0 ≤ d0 - envDMinus A B U := by linarith
    have h2 : d0 - envDPlus A B U ≤ 0 := by linarith
    have hmul : (d0 - envDMinus A B U) * (d0 - envDPlus A B U) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 h2
    have := mul_nonpos_of_nonneg_of_nonpos hA.le hmul
    linarith

/-- Controls 9, 10, 11: Exact `ω = 100, μ = 30` witness (`√(ω² - 4μ²) = 80`, positive `A, B`,
attained floor at `d₀ = √(B/A)`) and zero-support boundary control at `ω = 100, μ = 50`. -/
theorem environmental_support_and_boundary_controls (mp : ℝ) (hmp : 0 < mp) :
    Real.sqrt ((100 : ℝ) ^ 2 - 4 * 30 ^ 2) = 80 ∧
    envThresholdPower 100 30 = 512000 ∧
    0 < envCoeffA 100 30 ∧
    0 < envCoeffB 100 30 mp ∧
    (∃ p : HybridSpectralTest.EnvironmentalParameters,
      p.mu = 30 ∧ p.mp = mp ∧
      p.d0 = Real.sqrt (envCoeffB 100 30 mp / envCoeffA 100 30) ∧
      HybridSpectralTest.strainPSD p 100 =
        2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 mp)) ∧
    (∀ p : HybridSpectralTest.EnvironmentalParameters,
      p.mu = 50 → HybridSpectralTest.strainPSD p 100 = 0) ∧
    (∀ p : HybridSpectralTest.EnvironmentalParameters,
      100 < 2 * p.mu → HybridSpectralTest.strainPSD p 100 = 0) := by
  have hrad : Real.sqrt ((100 : ℝ) ^ 2 - 4 * 30 ^ 2) = 80 := by
    rw [show (100 : ℝ) ^ 2 - 4 * 30 ^ 2 = 80 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have htp : envThresholdPower 100 30 = 512000 := by
    unfold envThresholdPower; rw [hrad]; norm_num
  obtain ⟨_, hA, hB⟩ := envCoeffs_pos (omega := 100) (mu := 30) (mp := mp)
    (by norm_num) hmp (by norm_num)
  refine ⟨hrad, htp, hA, hB, ?_, ?_, ?_⟩
  · let pStar : HybridSpectralTest.EnvironmentalParameters :=
      ⟨Real.sqrt (envCoeffB 100 30 mp / envCoeffA 100 30), mp, 30,
        Real.sqrt_pos.mpr (div_pos hB hA), hmp, by norm_num⟩
    refine ⟨pStar, rfl, rfl, rfl, ?_⟩
    rw [strainPSD_eq_linear_inv pStar 100 (by norm_num [pStar])]
    exact amgm_spectral_attained hA hB
  · intro p hmu
    simp [HybridSpectralTest.strainPSD, HybridSpectralTest.decoherencePSD,
      HybridSpectralTest.noisePSD, HybridSpectralTest.thresholdPower, hmu]
    norm_num
  · intro p hlt
    exact HybridSpectralTest.below_source_support p 100 hlt

/-- Exact Pythagorean-factor (`13/12`, `5/12`) interval roots:
for `U = (13/12) * 2√(AB)`, `[d_-, d_+] = [(2/3)√(B/A), (3/2)√(B/A)]`. -/
theorem pythagorean_interval_roots {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    let U := (13 / 12 : ℝ) * (2 * Real.sqrt (A * B))
    envDMinus A B U = (2 / 3 : ℝ) * Real.sqrt (B / A) ∧
    envDPlus A B U = (3 / 2 : ℝ) * Real.sqrt (B / A) := by
  dsimp only
  have hdisc : ((13 / 12 : ℝ) * (2 * Real.sqrt (A * B))) ^ 2 - 4 * A * B =
      ((5 / 12 : ℝ) * (2 * Real.sqrt (A * B))) ^ 2 := by
    have hsq : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (by positivity)
    nlinarith
  have hsqrt : Real.sqrt (((13 / 12 : ℝ) * (2 * Real.sqrt (A * B))) ^ 2 - 4 * A * B) =
      (5 / 12 : ℝ) * (2 * Real.sqrt (A * B)) := by
    rw [hdisc, Real.sqrt_sq (by positivity)]
  have hratio : Real.sqrt (A * B) / A = Real.sqrt (B / A) := by
    rw [Real.sqrt_div hB.le, Real.sqrt_mul hA.le]
    have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    field_simp [hsA, hA.ne']
    nlinarith [hsqA]
  constructor
  · unfold envDMinus
    rw [hsqrt]
    calc ((13 / 12 : ℝ) * (2 * Real.sqrt (A * B)) - (5 / 12 : ℝ) * (2 * Real.sqrt (A * B))) / (2 * A)
      = (2 / 3 : ℝ) * (Real.sqrt (A * B) / A) := by ring
      _ = (2 / 3 : ℝ) * Real.sqrt (B / A) := by rw [hratio]
  · unfold envDPlus
    rw [hsqrt]
    calc ((13 / 12 : ℝ) * (2 * Real.sqrt (A * B)) + (5 / 12 : ℝ) * (2 * Real.sqrt (A * B))) / (2 * A)
      = (3 / 2 : ℝ) * (Real.sqrt (A * B) / A) := by ring
      _ = (3 / 2 : ℝ) * Real.sqrt (B / A) := by rw [hratio]

/-- Exact formula for `B(ω, μ, m_p) / A(ω, μ)` showing `envThresholdPower` and `ω⁴` cancel. -/
theorem env_ratio_BA {omega mu mp : ℝ} (hmu : 0 < mu) (hmp : 0 < mp) (hsup : 2 * mu < omega) :
    envCoeffB omega mu mp / envCoeffA omega mu =
      (56 * Real.pi ^ 2 / (mp ^ 4 * mu ^ 2)) *
        ((omega ^ 2 + mu ^ 2) / (3 * omega ^ 4 + 4 * mu ^ 2 * omega ^ 2 + 6 * mu ^ 4)) := by
  obtain ⟨htp, _, _⟩ := envCoeffs_pos hmu hmp hsup
  have homega : 0 < omega := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpoly : 0 < 3 * omega ^ 4 + 4 * mu ^ 2 * omega ^ 2 + 6 * mu ^ 4 := by positivity
  unfold envCoeffA envCoeffB
  field_simp [htp.ne', homega.ne', hpi.ne', hmp.ne', hmu.ne', hpoly.ne']
  ring

/-- Control 14: Two frequencies (`ω₁ = 100`, `ω₂ = 300`, `μ = 30`, ANY `m_p > 0`) that are
EACH individually feasible (`U_k = (13/12) * 2√(A_k B_k)`) yet have strictly disjoint `d₀`
intervals (`d_+(300) < d_-(100)`), forcing joint rejection over ALL `d₀ > 0`. -/
theorem two_frequency_joint_rejection (mp : ℝ) (hmp : 0 < mp) :
    let A1 := envCoeffA 100 30
    let B1 := envCoeffB 100 30 mp
    let A2 := envCoeffA 300 30
    let B2 := envCoeffB 300 30 mp
    let U1 := (13 / 12 : ℝ) * (2 * Real.sqrt (A1 * B1))
    let U2 := (13 / 12 : ℝ) * (2 * Real.sqrt (A2 * B2))
    (∃ p1 : HybridSpectralTest.EnvironmentalParameters,
      p1.mu = 30 ∧ p1.mp = mp ∧ HybridSpectralTest.strainPSD p1 100 ≤ U1) ∧
    (∃ p2 : HybridSpectralTest.EnvironmentalParameters,
      p2.mu = 30 ∧ p2.mp = mp ∧ HybridSpectralTest.strainPSD p2 300 ≤ U2) ∧
    envDPlus A2 B2 U2 < envDMinus A1 B1 U1 ∧
    (∀ p : HybridSpectralTest.EnvironmentalParameters,
      p.mu = 30 → p.mp = mp →
      ¬ (HybridSpectralTest.strainPSD p 100 ≤ U1 ∧
         HybridSpectralTest.strainPSD p 300 ≤ U2)) := by
  dsimp only
  obtain ⟨_, hA1, hB1⟩ := envCoeffs_pos (omega := 100) (mu := 30) (mp := mp)
    (by norm_num) hmp (by norm_num)
  obtain ⟨_, hA2, hB2⟩ := envCoeffs_pos (omega := 300) (mu := 30) (mp := mp)
    (by norm_num) hmp (by norm_num)
  set A1 := envCoeffA 100 30
  set B1 := envCoeffB 100 30 mp
  set A2 := envCoeffA 300 30
  set B2 := envCoeffB 300 30 mp
  set U1 := (13 / 12 : ℝ) * (2 * Real.sqrt (A1 * B1))
  set U2 := (13 / 12 : ℝ) * (2 * Real.sqrt (A2 * B2))
  have hroots1 := pythagorean_interval_roots hA1 hB1
  have hroots2 := pythagorean_interval_roots hA2 hB2
  have hdisj : envDPlus A2 B2 U2 < envDMinus A1 B1 U1 := by
    rw [hroots2.2, hroots1.1]
    have hsq_lt : (9 / 4 : ℝ) * (B2 / A2) < (4 / 9 : ℝ) * (B1 / A1) := by
      rw [env_ratio_BA (by norm_num) hmp (by norm_num),
          env_ratio_BA (by norm_num) hmp (by norm_num)]
      have hfac : 0 < 56 * Real.pi ^ 2 / (mp ^ 4 * (30 : ℝ) ^ 2) := by positivity
      have hnum : (9 / 4 : ℝ) * (((300 : ℝ) ^ 2 + 30 ^ 2) /
          (3 * 300 ^ 4 + 4 * 30 ^ 2 * 300 ^ 2 + 6 * 30 ^ 4)) <
        (4 / 9 : ℝ) * (((100 : ℝ) ^ 2 + 30 ^ 2) /
          (3 * 100 ^ 4 + 4 * 30 ^ 2 * 100 ^ 2 + 6 * 30 ^ 4)) := by norm_num
      have hmul := mul_lt_mul_of_pos_left hnum hfac
      linarith
    have hpos1 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (B2 / A2) := by positivity
    have hpos2 : 0 ≤ (2 / 3 : ℝ) * Real.sqrt (B1 / A1) := by positivity
    have hsq1 : ((3 / 2 : ℝ) * Real.sqrt (B2 / A2)) ^ 2 = (9 / 4 : ℝ) * (B2 / A2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq2 : ((2 / 3 : ℝ) * Real.sqrt (B1 / A1)) ^ 2 = (4 / 9 : ℝ) * (B1 / A1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  refine ⟨?_, ?_, hdisj, ?_⟩
  · let p1 : HybridSpectralTest.EnvironmentalParameters :=
      ⟨Real.sqrt (B1 / A1), mp, 30, Real.sqrt_pos.mpr (div_pos hB1 hA1), hmp, by norm_num⟩
    refine ⟨p1, rfl, rfl, ?_⟩
    rw [strainPSD_eq_linear_inv p1 100 (by norm_num [p1])]
    change A1 * Real.sqrt (B1 / A1) + B1 / Real.sqrt (B1 / A1) ≤ U1
    rw [amgm_spectral_attained hA1 hB1]
    have : 0 ≤ Real.sqrt (A1 * B1) := Real.sqrt_nonneg _
    dsimp only [U1]; linarith
  · let p2 : HybridSpectralTest.EnvironmentalParameters :=
      ⟨Real.sqrt (B2 / A2), mp, 30, Real.sqrt_pos.mpr (div_pos hB2 hA2), hmp, by norm_num⟩
    refine ⟨p2, rfl, rfl, ?_⟩
    rw [strainPSD_eq_linear_inv p2 300 (by norm_num [p2])]
    change A2 * Real.sqrt (B2 / A2) + B2 / Real.sqrt (B2 / A2) ≤ U2
    rw [amgm_spectral_attained hA2 hB2]
    have : 0 ≤ Real.sqrt (A2 * B2) := Real.sqrt_nonneg _
    dsimp only [U2]; linarith
  · intro p hpmu hpmp ⟨h1, h2⟩
    rw [strainPSD_eq_linear_inv p 100 (by linarith [hpmu]), hpmu, hpmp] at h1
    rw [strainPSD_eq_linear_inv p 300 (by linarith [hpmu]), hpmu, hpmp] at h2
    have hU1 : 2 * Real.sqrt (A1 * B1) ≤ U1 := by
      have : 0 ≤ Real.sqrt (A1 * B1) := Real.sqrt_nonneg _
      dsimp only [U1]; linarith
    have hU2 : 2 * Real.sqrt (A2 * B2) ≤ U2 := by
      have : 0 ≤ Real.sqrt (A2 * B2) := Real.sqrt_nonneg _
      dsimp only [U2]; linarith
    have hi1 := (quadratic_compatible_interval_iff hA1 hB1 p.d0_positive hU1).2.mp h1
    have hi2 := (quadratic_compatible_interval_iff hA2 hB2 p.d0_positive hU2).2.mp h2
    linarith

/-- Explicit boundary distinction between strict `HybridSpectralTest.belowSensitivity`
and `Records.scalar` equality-at-negative-threshold (`99 / 10^48`). -/
theorem spectral_negative_boundary_distinction :
    let bd : ℚ := 99 / (10 : ℚ) ^ 48
    Records.scalar (some ⟨bd, bd⟩) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg ∧
    thresholdCompatible .neg (bd : ℝ)
      HybridSpectralTest.psdThreshold
      (HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold) ∧
    (∀ p : HybridSpectralTest.EnvironmentalParameters,
      HybridSpectralTest.strainPSD p HybridSpectralTest.testedFrequency = (bd : ℝ) →
      ¬ HybridSpectralTest.belowSensitivity p) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Records.scalar]
  · change ((99 / (10 : ℚ) ^ 48 : ℚ) : ℝ) +
      (1 / 100 : ℝ) * (1 / (10 : ℝ) ^ 23) ^ 2 ≤ (1 / (10 : ℝ) ^ 23) ^ 2
    norm_num
  · intro p hp hbelow
    unfold HybridSpectralTest.belowSensitivity at hbelow
    rw [hp] at hbelow
    unfold HybridSpectralTest.relativeMargin HybridSpectralTest.psdThreshold
      HybridSpectralTest.strainSensitivity at hbelow
    norm_num at hbelow

/-- Control 15: Environmental-noise alternative (`OriginalNoiseAlternative.model`)
satisfies `SpectralLaw`, carries `.otherNoise`, and passes `CQ+`, preventing
universal CQ inference from either positive spectral detection or environmental-family
exclusion. -/
theorem environmental_noise_alternative_control (kappa : Comparator) :
    OriginalNoiseAlternative.model ∈ B (OriginalNoiseAlternative.row kappa) ∧
    OriginalNoiseAlternative.model.spectral.source = .otherNoise ∧
    SpectralLaw OriginalNoiseAlternative.model.spectral ∧
    predictedPSD OriginalNoiseAlternative.model.spectral
      HybridSpectralTest.testedFrequency = 3 / 100000000 ∧
    thresholdCompatible .pos
      (predictedPSD OriginalNoiseAlternative.model.spectral HybridSpectralTest.testedFrequency)
      HybridSpectralTest.psdThreshold
      (HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold) ∧
    refinementFamily.Within OriginalNoiseAlternative.model ∧
    classicality .gpt OriginalNoiseAlternative.model := by
  have h := OriginalNoiseAlternative.original_noise_alternative kappa
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, OriginalNoiseAlternative.Noise.actual_CQ_positive,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

end SixBirdsQGGR.Completion.Ext
