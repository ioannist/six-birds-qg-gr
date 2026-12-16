import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualAngularStress
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000


/-!
P6669. Uncompiled proof-script proposal for the frozen P6668 actual diagnostic.
ROOT owns all compiler and axiom qualification. The raw Pi coordinate norm,
ordinary product volume, all 16 ordered components and actual physical phase
are retained. Fourier products use raw-group convolution/Fubini, not an
invented Pi/L2 isometry. No Einstein/matter Q2 nonvanishing is asserted.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff Convolution FourierTransform RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.P6669
abbrev Coord := P6614.Coord
abbrev Index := P6614.Index
abbrev Component := Index × Index

def amplitude (s : P6614.SpinTwoSource) (GN : ℝ) (j : Component) (P : Coord) : ℝ :=
  P6614.metricAmplitude s GN P j.1 j.2

def completedAmplitude (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (j : Component) (P : Coord) : ℝ :=
  Real.sqrt 2 * hbar * (amplitude s GN j P + amplitude s GN j (-P))

def realConvolution (f g : Coord → ℝ) (p : Coord) : ℝ :=
  ∫ k, f k * g (p-k)

def density (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : Coord) : ℝ :=
  ∑ j : Component, realConvolution (completedAmplitude s hbar GN j)
    (completedAmplitude s hbar GN j) p

def diagnostic (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : Coord) : ℝ :=
  ∑ j : Component, P6614.metric s hbar GN x j.1 j.2 ^ 2

def energy (s : P6614.SpinTwoSource) (GN : ℝ) : ℝ :=
  ∑ j : Component, ∫ P, amplitude s GN j P ^ 2

def synthesis (f : Coord → ℂ) (x : Coord) : ℂ :=
  ∫ P, P6614.physicalPhase P x * f P

private theorem sign_none : P6614.sign none = -1 := rfl
private theorem sign_some (i : Fin 3) : P6614.sign (some i) = 1 := rfl

private theorem phase_add (P Q x : Coord) :
    P6614.physicalPhase (P+Q) x =
      P6614.physicalPhase P x * P6614.physicalPhase Q x := by
  have h : (∑ a, P6614.sign a * (P+Q) a * x a) =
      (∑ a, P6614.sign a * P a * x a) + ∑ a, P6614.sign a * Q a * x a := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  simp only [P6614.physicalPhase, h, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_star (P x : Coord) :
    (starRingEnd ℂ) (P6614.physicalPhase P x) = P6614.physicalPhase (-P) x := by
  unfold P6614.physicalPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply,
    mul_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg]

private theorem phase_continuous (x : Coord) : Continuous (fun P => P6614.physicalPhase P x) := by
  unfold P6614.physicalPhase
  fun_prop

private theorem phase_norm (P x : Coord) : ‖P6614.physicalPhase P x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_weight_integrable (f : Coord → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) (x : Coord) :
    Integrable (fun P => P6614.physicalPhase P x * f P) := by
  exact ((phase_continuous x).mul hf).integrable_of_hasCompactSupport hc.mul_left

/-- Universal raw-Pi Fourier-product law. No inner product on Coord is installed. -/
theorem synthesis_convolution (f g : Coord → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : Coord) :
    synthesis (fun p => ∫ k, f k * g (p-k)) x = synthesis f x * synthesis g x := by
  let F : Coord → ℂ := fun P => P6614.physicalPhase P x * f P
  let G : Coord → ℂ := fun P => P6614.physicalPhase P x * g P
  have hF : Integrable F := phase_weight_integrable f hf hfc x
  have hG : Integrable G := phase_weight_integrable g hg hgc x
  have hp (p : Coord) :
      P6614.physicalPhase p x * (∫ k, f k * g (p-k)) =
        ∫ k, F k * G (p-k) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      have he : P6614.physicalPhase p x =
          P6614.physicalPhase k x * P6614.physicalPhase (p-k) x := by
        have hk : k+(p-k)=p := by abel
        simpa only [hk] using phase_add k (p-k) x
      dsimp only [F,G]
      rw [he]
      ring
  calc
    synthesis (fun p => ∫ k, f k * g (p-k)) x = ∫ p, ∫ k, F k * G (p-k) := by
      exact integral_congr_ae (ae_of_all _ hp)
    _ = (∫ p, F p) * ∫ p, G p := by
      exact integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hF hG
    _ = synthesis f x * synthesis g x := rfl

private theorem complex_convolution (f g : Coord → ℝ) (p : Coord) :
    (realConvolution f g p : ℂ) = ∫ k, (f k : ℂ) * (g (p-k) : ℂ) := by
  unfold realConvolution
  rw [← integral_complex_ofReal]
  congr 1
  funext k
  push_cast
  rfl

private theorem amplitude_zero (s : P6614.SpinTwoSource) (GN : ℝ)
    (j : Component) {P : Coord} (hP : P ∉ tsupport s.chi) : amplitude s GN j P = 0 := by
  simp [amplitude, P6614.metricAmplitude, P6614.stressAmplitude,
    image_eq_zero_of_notMem_tsupport hP]

private theorem amplitude_compact (s : P6614.SpinTwoSource) (GN : ℝ) (j : Component) :
    HasCompactSupport (amplitude s GN j) := by
  apply s.compact.mono
  intro P hP
  change amplitude s GN j P ≠ 0 at hP
  change s.chi P ≠ 0
  intro hc
  apply hP
  simp [amplitude, P6614.metricAmplitude, P6614.stressAmplitude, hc]

private theorem q_smooth : ContDiff ℝ ∞ P6614.waveDenominator := by
  unfold P6614.waveDenominator
  fun_prop

/-- Local denominator control is earned from the original future-timelike admission. -/
private theorem amplitude_smooth (s : P6614.SpinTwoSource) (GN : ℝ) (j : Component) :
    ContDiff ℝ ∞ (amplitude s GN j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro P
  by_cases hP : P ∈ tsupport s.chi
  · have hq := (s.timelike P hP).2
    have ht := (s.timelike P hP).1
    have hm : ContDiffAt ℝ ∞ P6614.mass P := q_smooth.contDiffAt.sqrt hq.ne'
    have hmp : 0 < P6614.mass P := Real.sqrt_pos.mpr hq
    have hden : P6614.mass P * (P none + P6614.mass P) ≠ 0 :=
      (mul_pos hmp (add_pos ht hmp)).ne'
    have hb (a : Fin 3) (mu : Index) :
        ContDiffAt ℝ ∞ (fun Q => P6614.boostColumn Q a mu) P := by
      cases mu with
      | none =>
        exact (contDiffAt_apply ℝ ℝ (some a) P).neg.div hm hmp.ne'
      | some i =>
        exact contDiffAt_const.add
          (((contDiffAt_apply ℝ ℝ (some i) P).mul (contDiffAt_apply ℝ ℝ (some a) P)).div
            (hm.mul ((contDiffAt_apply ℝ ℝ none P).add hm)) hden)
    have hQ : ContDiffAt ℝ ∞ (fun Q => P6614.boostedQuadrupole Q j.1 j.2) P := by
      unfold P6614.boostedQuadrupole
      exact ContDiffAt.sum (fun a _ => (contDiffAt_const.mul (hb a j.1)).mul (hb a j.2))
    unfold amplitude P6614.metricAmplitude P6614.stressAmplitude
    exact (contDiffAt_const.mul
      (((((contDiffAt_const.mul s.smooth.contDiffAt).mul contDiffAt_const).mul
        (q_smooth.contDiffAt.div_const 4)).mul contDiffAt_const).mul hQ)).div
      q_smooth.contDiffAt hq.ne'
  · have he : amplitude s GN j =ᶠ[𝓝 P] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport s.chi).isOpen_compl.mem_nhds hP] with Q hQ
      exact amplitude_zero s GN j hQ
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem amplitude_continuous (s : P6614.SpinTwoSource) (GN : ℝ) (j : Component) :
    Continuous (amplitude s GN j) := (amplitude_smooth s GN j).continuous

private theorem amplitude_square_integrable (s : P6614.SpinTwoSource) (GN : ℝ)
    (j : Component) : Integrable (fun P => amplitude s GN j P ^ 2) :=
  ((amplitude_continuous s GN j).pow 2).integrable_of_hasCompactSupport
    (by
      have hc : HasCompactSupport (amplitude s GN j * amplitude s GN j) :=
        (amplitude_compact s GN j).mul_right
      simpa only [pow_two, Pi.mul_apply] using hc)

private theorem completed_even (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (j : Component) (P : Coord) :
    completedAmplitude s hbar GN j (-P) = completedAmplitude s hbar GN j P := by
  simp only [completedAmplitude, neg_neg]
  ring

private theorem completed_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) (j : Component) :
    ContDiff ℝ ∞ (completedAmplitude s hbar GN j) :=
  contDiff_const.mul ((amplitude_smooth s GN j).add
    ((amplitude_smooth s GN j).comp contDiff_neg))

private theorem completed_compact (s : P6614.SpinTwoSource) (hbar GN : ℝ) (j : Component) :
    HasCompactSupport (completedAmplitude s hbar GN j) := by
  exact ((amplitude_compact s GN j).add
    ((amplitude_compact s GN j).comp_homeomorph (Homeomorph.neg Coord))).mul_left

private theorem completed_integrable (s : P6614.SpinTwoSource) (hbar GN : ℝ) (j : Component) :
    Integrable (completedAmplitude s hbar GN j) :=
  (completed_smooth s hbar GN j).continuous.integrable_of_hasCompactSupport
    (completed_compact s hbar GN j)

private theorem completed_square_integrable (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (j : Component) : Integrable (fun P => completedAmplitude s hbar GN j P ^ 2) :=
  ((completed_smooth s hbar GN j).continuous.pow 2).integrable_of_hasCompactSupport
    (by
      have hc : HasCompactSupport
          (completedAmplitude s hbar GN j * completedAmplitude s hbar GN j) :=
        (completed_compact s hbar GN j).mul_right
      simpa only [pow_two, Pi.mul_apply] using hc)

/-- Exact compact smooth density on the original raw Pi domain. -/
theorem density_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (density s hbar GN) := by
  unfold density
  apply ContDiff.sum
  intro j _
  exact (completed_compact s hbar GN j).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (completed_integrable s hbar GN j).locallyIntegrable
    (completed_smooth s hbar GN j)

theorem density_compact (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    HasCompactSupport (density s hbar GN) := by
  classical
  have hj (j : Component) : HasCompactSupport
      (realConvolution (completedAmplitude s hbar GN j) (completedAmplitude s hbar GN j)) :=
    (completed_compact s hbar GN j).convolution (ContinuousLinearMap.mul ℝ ℝ)
      (completed_compact s hbar GN j)
  have hsum (t : Finset Component) : HasCompactSupport
      (fun p => ∑ j ∈ t, realConvolution (completedAmplitude s hbar GN j)
        (completedAmplitude s hbar GN j) p) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.intro isCompact_empty (by intro _ _; rfl)
    | @insert j t hnt ih =>
      simpa only [Finset.sum_insert hnt] using (hj j).add ih
  exact hsum Finset.univ

private theorem density_integrable (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    Integrable (density s hbar GN) :=
  (density_smooth s hbar GN).continuous.integrable_of_hasCompactSupport (density_compact s hbar GN)

/-- The density is the actual finite-component autocorrelation, not just a sumset witness. -/
theorem density_autocorrelation (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : Coord) :
    density s hbar GN p = ∑ j : Component,
      ∫ k, completedAmplitude s hbar GN j k * completedAmplitude s hbar GN j (k-p) := by
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    have he := completed_even s hbar GN j (k-p)
    simp only [neg_sub] at he
    exact congrArg (fun z => completedAmplitude s hbar GN j k * z) he

private theorem amplitude_disjoint (s : P6614.SpinTwoSource) (GN : ℝ)
    (j : Component) (P : Coord) : amplitude s GN j P * amplitude s GN j (-P) = 0 := by
  by_cases hP : P ∈ tsupport s.chi
  · have ht := (s.timelike P hP).1
    have hn : -P ∉ tsupport s.chi := by
      intro hn
      have := (s.timelike (-P) hn).1
      simp only [Pi.neg_apply] at this
      linarith
    rw [amplitude_zero s GN j hn, mul_zero]
  · rw [amplitude_zero s GN j hP, zero_mul]

private theorem completed_square (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (j : Component) (P : Coord) :
    completedAmplitude s hbar GN j P ^ 2 =
      2*hbar^2*(amplitude s GN j P ^ 2 + amplitude s GN j (-P)^2) := by
  have hr : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd := amplitude_disjoint s GN j P
  unfold completedAmplitude
  calc
    _ = Real.sqrt 2 ^ 2 * hbar^2 * (amplitude s GN j P ^ 2 +
        amplitude s GN j (-P)^2 + 2*(amplitude s GN j P * amplitude s GN j (-P))) := by ring
    _ = _ := by rw [hr,hd]; ring

theorem density_zero (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    density s hbar GN 0 = 4*hbar^2*energy s GN := by
  rw [density_autocorrelation]
  simp only [sub_zero, ← pow_two]
  simp_rw [completed_square]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn : Integrable (fun P : Coord => amplitude s GN j (-P)^2) := by
    simpa only [Function.comp_def] using
      (Measure.measurePreserving_neg (volume : Measure Coord)).integrable_comp_of_integrable
        (amplitude_square_integrable s GN j)
  rw [integral_const_mul,integral_add (amplitude_square_integrable s GN j) hn,
    integral_neg_eq_self (fun P : Coord => amplitude s GN j P^2) volume]
  ring

private theorem boost_gram (s : P6614.SpinTwoSource) {P : Coord} (hP : P ∈ tsupport s.chi)
    (a b : Fin 3) :
    (∑ mu, P6614.sign mu * P6614.boostColumn P a mu * P6614.boostColumn P b mu) =
      if a=b then 1 else 0 := by
  have hq := (s.timelike P hP).2
  have ht := (s.timelike P hP).1
  have hm : 0 < P6614.mass P := Real.sqrt_pos.mpr hq
  have hms : P6614.mass P ^ 2 = P6614.waveDenominator P := Real.sq_sqrt hq.le
  have hden : P none + P6614.mass P ≠ 0 := (add_pos ht hm).ne'
  have hscalar : -(1/P6614.mass P^2) + 2/(P6614.mass P*(P none+P6614.mass P)) +
      (∑ j, P (some j)^2)/(P6614.mass P^2*(P none+P6614.mass P)^2) = 0 := by
    unfold P6614.waveDenominator at hms
    field_simp [hm.ne', hden]
    nlinarith [hms]
  calc
    _ = (if a=b then 1 else 0) + P (some a)*P (some b)*
      (-(1/P6614.mass P^2)+2/(P6614.mass P*(P none+P6614.mass P))+
      (∑ j, P (some j)^2)/(P6614.mass P^2*(P none+P6614.mass P)^2)) := by
        fin_cases a <;> fin_cases b <;>
          simp [Fintype.sum_option, sign_none, sign_some, P6614.boostColumn, Fin.sum_univ_succ, pow_two] <;>
          field_simp [hm.ne', hden] <;> ring
    _ = _ := by rw [hscalar]; ring

/-- Universal finite Gram contraction; only sums and ring arithmetic occur. -/
private theorem quadrupole_square (s : P6614.SpinTwoSource) {P : Coord}
    (hP : P ∈ tsupport s.chi) :
    (∑ mu, ∑ nu, P6614.sign mu*P6614.sign nu * P6614.boostedQuadrupole P mu nu^2) = 6 := by
  let b := P6614.boostColumn P
  let w := P6614.quadrupoleWeight
  have hx (mu nu : Index) :
      P6614.sign mu*P6614.sign nu * P6614.boostedQuadrupole P mu nu^2 =
        ∑ a, ∑ c, (w a*w c)*(P6614.sign mu*b a mu*b c mu)*
          (P6614.sign nu*b a nu*b c nu) := by
    simp only [P6614.boostedQuadrupole, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    dsimp [w,b]
    ring
  simp_rw [hx]
  calc
    _ = ∑ mu, ∑ a, ∑ nu, ∑ c,
        (w a*w c)*(P6614.sign mu*b a mu*b c mu)*(P6614.sign nu*b a nu*b c nu) := by
      apply Finset.sum_congr rfl
      intro mu _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ mu, ∑ nu, ∑ c,
        (w a*w c)*(P6614.sign mu*b a mu*b c mu)*(P6614.sign nu*b a nu*b c nu) := by
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ c, (w a*w c)*
        (∑ mu, P6614.sign mu*b a mu*b c mu)*(∑ nu, P6614.sign nu*b a nu*b c nu) := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∑ mu, ∑ c, ∑ nu,
            (w a*w c)*(P6614.sign mu*b a mu*b c mu)*(P6614.sign nu*b a nu*b c nu) := by
          apply Finset.sum_congr rfl
          intro mu _
          rw [Finset.sum_comm]
        _ = ∑ c, ∑ mu, ∑ nu,
            (w a*w c)*(P6614.sign mu*b a mu*b c mu)*(P6614.sign nu*b a nu*b c nu) := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro c _
          simp only [Finset.sum_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro mu _
          apply Finset.sum_congr rfl
          intro nu _
          ring
    _ = 6 := by
      dsimp [b]
      simp_rw [boost_gram s hP]
      norm_num [w, P6614.quadrupoleWeight, Fin.sum_univ_succ]

private def coefficient (s : P6614.SpinTwoSource) (GN : ℝ) : ℝ :=
  -32*Real.pi^2*GN*P6614.sourceNormalization s*P6614.phaseSpaceConstant /
    (15*P6614.harmonicNormalization)

private theorem amplitude_factor (s : P6614.SpinTwoSource) (GN : ℝ)
    (j : Component) (P : Coord) : amplitude s GN j P =
      coefficient s GN * s.chi P * P6614.boostedQuadrupole P j.1 j.2 := by
  by_cases hc : s.chi P = 0
  · simp [amplitude, P6614.metricAmplitude, P6614.stressAmplitude, hc]
  · have hP : P ∈ tsupport s.chi := subset_tsupport s.chi hc
    have hq := (s.timelike P hP).2.ne'
    have hH : P6614.harmonicNormalization ≠ 0 := by
      unfold P6614.harmonicNormalization
      positivity
    unfold amplitude P6614.metricAmplitude P6614.stressAmplitude coefficient
    field_simp [hq,hH]
    ring

private theorem normalization_sq (s : P6614.SpinTwoSource) :
    P6614.sourceNormalization s ^ 2 *
      (P6614.phaseSpaceConstant * ∫ P, s.chi P ^ 2) = 1 := by
  have h := P6628.source_normalization_denominator_pos s
  unfold P6614.sourceNormalization
  rw [one_div_pow, Real.sq_sqrt h.le]
  simpa only [one_div] using inv_mul_cancel₀ h.ne'

private theorem coefficient_identity (s : P6614.SpinTwoSource) (GN : ℝ) :
    6 * coefficient s GN ^ 2 * (∫ P, s.chi P ^ 2) = GN^2/(60*Real.pi^3) := by
  have hn := normalization_sq s
  have hH : P6614.harmonicNormalization ^ 2 = 16*Real.pi/5 := by
    unfold P6614.harmonicNormalization
    rw [Real.sq_sqrt (by positivity)]
  have hHn : P6614.harmonicNormalization ≠ 0 := by
    unfold P6614.harmonicNormalization
    positivity
  calc
    _ = (6144*Real.pi^4*GN^2*P6614.phaseSpaceConstant /
        (225*P6614.harmonicNormalization^2)) *
        (P6614.sourceNormalization s^2*(P6614.phaseSpaceConstant*∫ P, s.chi P^2)) := by
      unfold coefficient
      field_simp [hHn]
      ring
    _ = 6144*Real.pi^4*GN^2*P6614.phaseSpaceConstant /
        (225*P6614.harmonicNormalization^2) := by rw [hn]; ring
    _ = _ := by
      rw [hH]
      unfold P6614.phaseSpaceConstant
      field_simp [Real.pi_ne_zero]
      ring

private theorem signed_density (s : P6614.SpinTwoSource) (GN : ℝ) (P : Coord) :
    (∑ j : Component, P6614.sign j.1*P6614.sign j.2*amplitude s GN j P^2) =
      6*coefficient s GN^2*s.chi P^2 := by
  by_cases hP : P ∈ tsupport s.chi
  · simp_rw [amplitude_factor]
    calc
      _ = coefficient s GN^2*s.chi P^2 *
          (∑ mu, ∑ nu, P6614.sign mu*P6614.sign nu*P6614.boostedQuadrupole P mu nu^2) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro mu _
        apply Finset.sum_congr rfl
        intro nu _
        ring
      _ = _ := by rw [quadrupole_square s hP]; ring
  · have hc := image_eq_zero_of_notMem_tsupport hP
    simp [amplitude_zero s GN _ hP, hc]

/-- Actual all-source nonzero energy is derived, never supplied. -/
theorem actual_energy_lower_bound (s : P6614.SpinTwoSource) (GN : ℝ) :
    GN^2/(60*Real.pi^3) ≤ energy s GN := by
  have hi (j : Component) : Integrable (fun P => amplitude s GN j P^2) :=
    amplitude_square_integrable s GN j
  have hs (j : Component) : Integrable
      (fun P => P6614.sign j.1*P6614.sign j.2*amplitude s GN j P^2) :=
    (hi j).const_mul _
  have hpoint (P : Coord) :
      (∑ j : Component, P6614.sign j.1*P6614.sign j.2*amplitude s GN j P^2) ≤
        ∑ j : Component, amplitude s GN j P^2 := by
    apply Finset.sum_le_sum
    intro j _
    rcases j with ⟨mu,nu⟩
    have hw : P6614.sign mu * P6614.sign nu ≤ 1 := by
      cases mu <;> cases nu <;> norm_num [sign_none,sign_some]
    have hp := mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (amplitude s GN (mu,nu) P))
    nlinarith
  have hmono := integral_mono (integrable_finset_sum _ fun j _ => hs j)
    (integrable_finset_sum _ fun j _ => hi j) hpoint
  simp_rw [signed_density] at hmono
  rw [integral_const_mul, coefficient_identity] at hmono
  rw [integral_finset_sum _ (fun j _ => hi j)] at hmono
  exact hmono

/-- Exact zero-frequency lower bound with the original physical constants. -/
theorem actual_density_zero_lower_bound (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    GN^2*hbar^2/(15*Real.pi^3) ≤ density s hbar GN 0 := by
  rw [density_zero]
  have h := actual_energy_lower_bound s GN
  have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*hbar^2)
  convert hm using 1 <;> field_simp [Real.pi_ne_zero] <;> ring

private theorem amplitude_coe_continuous (s : P6614.SpinTwoSource) (GN : ℝ) (j : Component) :
    Continuous (fun P => (amplitude s GN j P : ℂ)) :=
  Complex.continuous_ofReal.comp (amplitude_continuous s GN j)

private theorem amplitude_coe_compact (s : P6614.SpinTwoSource) (GN : ℝ) (j : Component) :
    HasCompactSupport (fun P => (amplitude s GN j P : ℂ)) :=
  (amplitude_compact s GN j).comp_left (g := fun z : ℝ => (z : ℂ)) (by rfl)

private theorem completed_coe_continuous (s : P6614.SpinTwoSource) (hbar GN : ℝ) (j : Component) :
    Continuous (fun P => (completedAmplitude s hbar GN j P : ℂ)) :=
  Complex.continuous_ofReal.comp (completed_smooth s hbar GN j).continuous

private theorem completed_coe_compact (s : P6614.SpinTwoSource) (hbar GN : ℝ) (j : Component) :
    HasCompactSupport (fun P => (completedAmplitude s hbar GN j P : ℂ)) :=
  (completed_compact s hbar GN j).comp_left (g := fun z : ℝ => (z : ℂ)) (by rfl)

private theorem reflection_synthesis (f : Coord → ℝ) (x : Coord) :
    synthesis (fun P => (f (-P) : ℂ)) x = (starRingEnd ℂ) (synthesis (fun P => (f P : ℂ)) x) := by
  calc
    _ = ∫ P, P6614.physicalPhase (-P) x * (f P : ℂ) := by
      convert (integral_neg_eq_self
        (fun P : Coord => P6614.physicalPhase P x * (f (-P) : ℂ)) volume).symm using 1
      simp only [neg_neg]
    _ = _ := by
      rw [synthesis, ← integral_conj]
      apply integral_congr_ae
      exact ae_of_all _ fun P => by
        dsimp only
        rw [map_mul, phase_star]
        simp only [Complex.conj_ofReal]

/-- SAME real P6614 metric, including its exact real completion and prefactors. -/
theorem actual_metric_completed_synthesis (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (j : Component) (x : Coord) :
    synthesis (fun P => (completedAmplitude s hbar GN j P : ℂ)) x =
      (P6614.metric s hbar GN x j.1 j.2 : ℂ) := by
  have hB := phase_weight_integrable (fun P => (amplitude s GN j P : ℂ))
    (amplitude_coe_continuous s GN j) (amplitude_coe_compact s GN j) x
  have hnC : Continuous (fun P => (amplitude s GN j (-P) : ℂ)) :=
    (amplitude_coe_continuous s GN j).comp continuous_neg
  have hnK : HasCompactSupport (fun P => (amplitude s GN j (-P) : ℂ)) :=
    (amplitude_coe_compact s GN j).comp_homeomorph (Homeomorph.neg Coord)
  have hn := phase_weight_integrable _ hnC hnK x
  have hmetric : P6614.metric s hbar GN x j.1 j.2 =
      2*Real.sqrt 2*hbar*(synthesis (fun P => (amplitude s GN j P : ℂ)) x).re := by
    simpa only [synthesis, amplitude, P6614.metricAmplitude] using
      P6614.actual_metric_unrestricted s hbar GN x j.1 j.2
  have hcomplete : synthesis (fun P => (completedAmplitude s hbar GN j P : ℂ)) x =
      (Real.sqrt 2*hbar : ℝ) *
      (synthesis (fun P => (amplitude s GN j P : ℂ)) x +
       synthesis (fun P => (amplitude s GN j (-P) : ℂ)) x) := by
    unfold synthesis completedAmplitude
    push_cast
    rw [← integral_add hB hn, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun P => by ring
  rw [hcomplete, reflection_synthesis, hmetric]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- Pointwise Fourier-product return for all sixteen actual metric components. -/
theorem actual_quadratic_fourier_return (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : Coord) :
    (diagnostic s hbar GN x : ℂ) =
      synthesis (fun p => (density s hbar GN p : ℂ)) x := by
  have hj (j : Component) :
      synthesis (fun p => (realConvolution (completedAmplitude s hbar GN j)
        (completedAmplitude s hbar GN j) p : ℂ)) x =
        (P6614.metric s hbar GN x j.1 j.2 : ℂ)^2 := by
    simp_rw [complex_convolution]
    rw [synthesis_convolution _ _ (completed_coe_continuous s hbar GN j)
      (completed_coe_continuous s hbar GN j) (completed_coe_compact s hbar GN j)
      (completed_coe_compact s hbar GN j) x,
      actual_metric_completed_synthesis, ← pow_two]
  have hi (j : Component) : Integrable
      (fun p => P6614.physicalPhase p x * (realConvolution (completedAmplitude s hbar GN j)
        (completedAmplitude s hbar GN j) p : ℂ)) := by
    apply phase_weight_integrable
    · exact Complex.continuous_ofReal.comp
        ((completed_compact s hbar GN j).continuous_convolution_right
          (ContinuousLinearMap.mul ℝ ℝ) (completed_integrable s hbar GN j).locallyIntegrable
          (completed_smooth s hbar GN j).continuous)
    · exact ((completed_compact s hbar GN j).convolution (ContinuousLinearMap.mul ℝ ℝ)
        (completed_compact s hbar GN j)).comp_left (g := fun z : ℝ => (z : ℂ)) (by rfl)
  rw [diagnostic]
  push_cast
  symm
  unfold synthesis density
  push_cast
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _ => hi j)]
  exact Finset.sum_congr rfl (fun j _ => hj j)

/-- Raw norm only in this helper; no inner product or isometry is asserted. -/
private theorem density_positive_raw_neighborhood (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (hh : 0<hbar) (hG : 0<GN) :
    ∃ r : ℝ, 0<r ∧ ∀ p : Coord, ‖p‖<r →
      GN^2*hbar^2/(30*Real.pi^3)<density s hbar GN p := by
  have hz := actual_density_zero_lower_bound s hbar GN
  have hc : 0<GN^2*hbar^2/(15*Real.pi^3) := by positivity
  have ho : IsOpen {p : Coord | GN^2*hbar^2/(30*Real.pi^3)<density s hbar GN p} :=
    isOpen_lt continuous_const (density_smooth s hbar GN).continuous
  have hm : (0 : Coord) ∈ {p : Coord | GN^2*hbar^2/(30*Real.pi^3)<density s hbar GN p} := by
    dsimp
    have he : GN^2*hbar^2/(30*Real.pi^3) = (GN^2*hbar^2/(15*Real.pi^3))/2 := by ring
    rw [he]
    linarith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hm)
  refine ⟨r,hr,fun p hp => hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hp

def euclideanSize (p : Coord) : ℝ := ‖WithLp.toLp 2 p‖

private theorem raw_norm_le_euclideanSize (p : Coord) : ‖p‖ ≤ euclideanSize p := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 p))).mpr
  intro a
  exact PiLp.norm_apply_le (WithLp.toLp 2 p) a

/-- The frozen Euclidean-neighborhood conclusion; no uniform radius across sources is assumed. -/
theorem actual_density_positive_neighborhood (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (hh : 0<hbar) (hG : 0<GN) :
    ∃ r : ℝ, 0<r ∧ ∀ p : Coord, euclideanSize p<r →
      GN^2*hbar^2/(30*Real.pi^3)<density s hbar GN p := by
  obtain ⟨r,hr,hp⟩ := density_positive_raw_neighborhood s hbar GN hh hG
  exact ⟨r,hr,fun p he => hp p ((raw_norm_le_euclideanSize p).trans_lt he)⟩

private def nullPoint (t : ℝ) : Coord
  | none => t
  | some i => if i=0 then t else 0

/-- Actual nonzero characteristic density, not merely an allowed difference sumset. -/
theorem actual_nonzero_characteristic_density (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (hh : 0<hbar) (hG : 0<GN) :
    ∃ p : Coord, p≠0 ∧ P6614.waveDenominator p=0 ∧
      GN^2*hbar^2/(30*Real.pi^3)<density s hbar GN p := by
  obtain ⟨r,hr,hp⟩ := density_positive_raw_neighborhood s hbar GN hh hG
  refine ⟨nullPoint (r/4), ?_, ?_, hp _ ?_⟩
  · intro hz
    have he := congrFun hz none
    change r/4=0 at he
    linarith
  · norm_num [P6614.waveDenominator, nullPoint, Fin.sum_univ_succ]
  · have hle : ‖nullPoint (r/4)‖ ≤ r/4 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤r/4)).mpr
      intro a
      cases a with
      | none => simp [nullPoint, Real.norm_eq_abs, abs_of_pos hr]
      | some i =>
        by_cases hi : i=0
        · simp [nullPoint,hi,Real.norm_eq_abs,abs_of_pos hr]
        · simp only [nullPoint,if_neg hi,norm_zero]; positivity
    linarith


theorem density_even (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : Coord) :
    density s hbar GN (-p)=density s hbar GN p := by
  apply Finset.sum_congr rfl
  intro j _
  exact convolution_neg_of_neg_eq (L:=ContinuousLinearMap.mul ℝ ℝ)
    (ae_of_all _ (completed_even s hbar GN j)) (ae_of_all _ (completed_even s hbar GN j))

private theorem source_time_lower (s : P6614.SpinTwoSource) :
    ∃ t : ℝ, 0<t ∧ ∀ P ∈ tsupport s.chi, t≤P none := by
  obtain ⟨P,hP⟩ := s.nonzero
  have hne : (tsupport s.chi).Nonempty := ⟨P,subset_tsupport s.chi hP⟩
  obtain ⟨Q,hQ,hmin⟩ := s.compact.exists_isMinOn hne (continuous_apply none).continuousOn
  exact ⟨Q none,(s.timelike Q hQ).1,fun R hR => hmin hR⟩

private theorem same_sign_zero (s : P6614.SpinTwoSource) (GN t : ℝ)
    (ht : ∀ P ∈ tsupport s.chi, t≤P none)
    (j : Component) (p k : Coord) (hp : p none<2*t) :
    amplitude s GN j k * amplitude s GN j (p-k)=0 := by
  by_cases hk : k∈tsupport s.chi
  · by_cases hl : p-k∈tsupport s.chi
    · have h1:=ht k hk
      have h2:=ht (p-k) hl
      simp only [Pi.sub_apply] at h2
      linarith
    · rw [amplitude_zero s GN j hl,mul_zero]
  · rw [amplitude_zero s GN j hk,zero_mul]

def differenceDensity (s : P6614.SpinTwoSource) (GN : ℝ) (p : Coord) : ℝ :=
  ∑ j : Component, ∫ k, amplitude s GN j k * amplitude s GN j (k-p)

/-- Exact slab identity identifying the nonzero difference-frequency contribution. -/
theorem actual_low_frequency_slab (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ∃ t : ℝ, 0<t ∧ ∀ p : Coord, |p none|<2*t →
      density s hbar GN p=4*hbar^2*differenceDensity s GN p := by
  obtain ⟨t,ht,htK⟩ := source_time_lower s
  refine ⟨t,ht,?_⟩
  intro p hp
  have hp1 : p none<2*t := (abs_lt.mp hp).2
  have hp2 : (-p) none<2*t := by simpa only [Pi.neg_apply] using (neg_lt.mp (abs_lt.mp hp).1)
  unfold density differenceDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hpoint (k : Coord) : completedAmplitude s hbar GN j k *
      completedAmplitude s hbar GN j (p-k) =
        2*hbar^2*(amplitude s GN j k*amplitude s GN j (k-p)+
          amplitude s GN j (-k)*amplitude s GN j (p-k)) := by
    have h1:=same_sign_zero s GN t htK j p k hp1
    have h2:=same_sign_zero s GN t htK j (-p) (-k) hp2
    simp only [neg_sub_neg] at h2
    have hr : Real.sqrt 2^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
    unfold completedAmplitude
    simp only [neg_sub]
    calc
      _ = Real.sqrt 2^2*hbar^2*
          (amplitude s GN j k*amplitude s GN j (p-k)+
           amplitude s GN j k*amplitude s GN j (k-p)+
           amplitude s GN j (-k)*amplitude s GN j (p-k)+
           amplitude s GN j (-k)*amplitude s GN j (k-p)) := by ring
      _ = _ := by rw [hr,h1,h2]; ring
  have hI1 : Integrable (fun k => amplitude s GN j k*amplitude s GN j (k-p)) :=
    ((amplitude_continuous s GN j).mul
      ((amplitude_continuous s GN j).comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        (amplitude_compact s GN j).mul_right
  have hI2 : Integrable (fun k => amplitude s GN j (-k)*amplitude s GN j (p-k)) :=
    (((amplitude_continuous s GN j).comp continuous_neg).mul
      ((amplitude_continuous s GN j).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((amplitude_compact s GN j).comp_homeomorph (Homeomorph.neg Coord)).mul_right
  have hswap : (∫ k, amplitude s GN j (-k)*amplitude s GN j (p-k)) =
      ∫ k, amplitude s GN j k*amplitude s GN j (k-p) := by
    calc
      _ = ∫ k, amplitude s GN j (-(p-k))*amplitude s GN j k :=
        convolution_mul_swap (𝕜:=ℝ)
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun k => by dsimp only; rw [neg_sub]; ring
  unfold realConvolution
  simp_rw [hpoint]
  rw [integral_const_mul,integral_add hI1 hI2,hswap]
  ring

/-- One fixed actual-source endpoint, without a supplied positivity or Fourier-return field. -/
theorem actual_quadratic_support (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (hh : 0<hbar) (hG : 0<GN) :
    ContDiff ℝ ∞ (density s hbar GN) ∧ HasCompactSupport (density s hbar GN) ∧
    (∀ x : Coord, (diagnostic s hbar GN x : ℂ)=
      ∫ p, P6614.physicalPhase p x*(density s hbar GN p : ℂ)) ∧
    (GN^2*hbar^2/(15*Real.pi^3)≤density s hbar GN 0) ∧
    (∃ r : ℝ, 0<r ∧ ∀ p : Coord, euclideanSize p<r →
      GN^2*hbar^2/(30*Real.pi^3)<density s hbar GN p) ∧
    (∃ p : Coord, p≠0 ∧ P6614.waveDenominator p=0 ∧
      GN^2*hbar^2/(30*Real.pi^3)<density s hbar GN p) := by
  exact ⟨density_smooth s hbar GN,density_compact s hbar GN,
    actual_quadratic_fourier_return s hbar GN,actual_density_zero_lower_bound s hbar GN,
    actual_density_positive_neighborhood s hbar GN hh hG,
    actual_nonzero_characteristic_density s hbar GN hh hG⟩


/- The optional ordinary-forward-transform export uses an earned volume adapter.
   No Pi/L2 isometry is asserted: the map below is a continuous linear equivalence
   with the separate standard volume-preservation theorem. -/
abbrev Euclid := EuclideanSpace ℝ Index
private def coordinate : Euclid ≃L[ℝ] Coord :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index => ℝ)

private theorem coordinate_volume : MeasurePreserving coordinate :=
  PiLp.volume_preserving_ofLp Index

private def reflection : Coord ≃L[ℝ] Coord :=
  ({ toFun := fun x a => P6614.sign a*x a
     invFun := fun x a => P6614.sign a*x a
     map_add' := by intro x y; funext a; simp only [Pi.add_apply]; ring
     map_smul' := by intro r x; funext a; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
     left_inv := by intro x; funext a; cases a <;> simp [sign_none,sign_some]
     right_inv := by intro x; funext a; cases a <;> simp [sign_none,sign_some]
   } : Coord ≃ₗ[ℝ] Coord).toContinuousLinearEquiv

private theorem reflection_volume : MeasurePreserving reflection := by
  apply volume_preserving_pi
  intro a
  change MeasurePreserving (fun z : ℝ => P6614.sign a*z) volume volume
  cases a with
  | none => simpa only [sign_none,neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
  | some i => simpa only [sign_some,one_mul] using (MeasurePreserving.id (volume : Measure ℝ))

private theorem reflection_involutive (x : Coord) : reflection (reflection x)=x := by
  funext a
  change P6614.sign a * (P6614.sign a*x a) = x a
  cases a <;> simp [sign_none,sign_some]

private def normalizedArgument (x : Coord) : Euclid :=
  WithLp.toLp 2 ((-1/(2*Real.pi)) • reflection x)

private theorem phase_toLp (P x : Coord) :
    (Real.fourierChar (-inner ℝ (WithLp.toLp 2 P) (normalizedArgument x)) : ℂ) =
      P6614.physicalPhase P x := by
  have hi : inner ℝ (WithLp.toLp 2 P) (normalizedArgument x) =
      (-1/(2*Real.pi))*(∑ a, P6614.sign a*P a*x a) := by
    unfold normalizedArgument
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct,Pi.star_apply,star_trivial,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (-1/(2*Real.pi))*(P6614.sign a*x a)*P a = _
    ring
  rw [hi]
  simp only [Real.fourierChar_apply,P6614.physicalPhase]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero] <;> ring

private def liftedDensity (s : P6614.SpinTwoSource) (hbar GN : ℝ) (y : Euclid) : ℂ :=
  (density s hbar GN (coordinate y) : ℂ)

private theorem lifted_compact (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    HasCompactSupport (liftedDensity s hbar GN) :=
  ((density_compact s hbar GN).comp_homeomorph coordinate.toHomeomorph).comp_left (by simp)

private theorem lifted_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (liftedDensity s hbar GN) := by
  exact Complex.ofRealCLM.contDiff.comp ((density_smooth s hbar GN).comp coordinate.contDiff)

private theorem density_synthesis_fourier (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (x : Coord) :
    synthesis (fun p => (density s hbar GN p : ℂ)) x =
      𝓕 (liftedDensity s hbar GN) (normalizedArgument x) := by
  rw [Real.fourier_eq]
  rw [← (PiLp.volume_preserving_toLp Index).integral_comp
    (MeasurableEquiv.toLp 2 Coord).measurableEmbedding]
  unfold synthesis
  apply integral_congr_ae
  exact ae_of_all _ fun P => by
    dsimp only
    rw [Circle.smul_def,phase_toLp]
    rfl

private theorem normalized_scaled_reflection (y : Coord) :
    normalizedArgument ((-2*Real.pi) • reflection y)=WithLp.toLp 2 y := by
  unfold normalizedArgument
  rw [map_smul,reflection_involutive,smul_smul]
  have hc : (-1/(2*Real.pi))*(-2*Real.pi)=1 := by field_simp [Real.pi_ne_zero] <;> ring
  rw [hc,one_smul]

private theorem forward_phase_scaled (p y : Coord) :
    P6614.physicalPhase (-p) ((-2*Real.pi) • reflection y) =
      (Real.fourierChar (inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 p)) : ℂ) := by
  have hrefl (a : Index) : reflection y a = P6614.sign a*y a := rfl
  simp only [P6614.physicalPhase,Real.fourierChar_apply,EuclideanSpace.inner_toLp_toLp,
    dotProduct,Pi.star_apply,star_trivial,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  push_cast
  norm_num [hrefl,Fintype.sum_option,Fin.sum_univ_succ,sign_none,sign_some] <;> ring

/-- Ordinary forward Fourier normalization, earned through actual volume-preserving coordinates. -/
theorem actual_quadratic_forward_return (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (p : Coord) :
    (∫ x, P6614.physicalPhase (-p) x*(diagnostic s hbar GN x : ℂ)) =
      ((2*Real.pi)^4 : ℝ)*(density s hbar GN p : ℂ) := by
  let f : Coord → ℂ := fun x => P6614.physicalPhase (-p) x*(diagnostic s hbar GN x : ℂ)
  let G := liftedDensity s hbar GN
  let g : SchwartzMap Euclid ℂ := (lifted_compact s hbar GN).toSchwartzMap (lifted_smooth s hbar GN)
  have hg : Integrable G := g.integrable
  have hFg : Integrable (𝓕 G) := by
    simpa only [G,g,SchwartzMap.fourier_coe] using (𝓕 g).integrable
  have hinv : 𝓕⁻ (𝓕 G) (WithLp.toLp 2 p) = G (WithLp.toLp 2 p) :=
    hg.fourierInv_fourier_eq hFg (lifted_smooth s hbar GN).continuous.continuousAt
  have hpoint (y : Coord) : f ((-2*Real.pi) • reflection y) =
      (Real.fourierChar (inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 p)) : ℂ)*
        𝓕 G (WithLp.toLp 2 y) := by
    dsimp only [f]
    rw [actual_quadratic_fourier_return,density_synthesis_fourier,
      normalized_scaled_reflection,forward_phase_scaled]
  have hscaled : (∫ y, f ((-2*Real.pi) • reflection y)) =
      (((2*Real.pi)^4)⁻¹ : ℝ)*(∫ x, f x) := by
    rw [reflection_volume.integral_comp reflection.toHomeomorph.measurableEmbedding
      (fun z : Coord => f ((-2*Real.pi) • z))]
    rw [Measure.integral_comp_smul]
    have hd : Module.finrank ℝ Coord=4 := by simp [Coord,P6614.Coord,Index,P6614.Index]
    rw [hd]
    have hc : |((-2*Real.pi)^4)⁻¹|=((2*Real.pi)^4)⁻¹ := by
      rw [show (-2*Real.pi)^4=(2*Real.pi)^4 by ring,abs_of_pos (by positivity)]
    rw [hc]
    rfl
  have hFourier : (∫ y, f ((-2*Real.pi) • reflection y)) = (density s hbar GN p : ℂ) := by
    simp_rw [hpoint]
    rw [(PiLp.volume_preserving_toLp Index).integral_comp
      (MeasurableEquiv.toLp 2 Coord).measurableEmbedding
      (fun z : Euclid => (Real.fourierChar (inner ℝ z (WithLp.toLp 2 p)) : ℂ)*𝓕 G z)]
    rw [Real.fourierInv_eq] at hinv
    simpa only [Circle.smul_def,smul_eq_mul,G,liftedDensity,coordinate,
      PiLp.continuousLinearEquiv_apply] using hinv
  change (∫ x,f x)=_
  rw [hFourier] at hscaled
  have hn : (((2*Real.pi)^4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have he := congrArg (fun z : ℂ => (((2*Real.pi)^4 : ℝ) : ℂ)*z) hscaled
  simpa only [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul] using he.symm


/-- Scoped carrier failure only: the positive diagnostic has no positive wave-symbol gap. -/
theorem actual_diagnostic_no_positive_gap (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (hh : 0<hbar) (hG : 0<GN) (delta : ℝ) (hd : 0<delta) :
    ¬ (∀ p : Coord, density s hbar GN p≠0 → delta≤P6614.waveDenominator p) := by
  obtain ⟨p,hp,hq,hD⟩ := actual_nonzero_characteristic_density s hbar GN hh hG
  intro hgap
  have hc : 0<GN^2*hbar^2/(30*Real.pi^3) := by positivity
  have hn : density s hbar GN p≠0 := (lt_trans hc hD).ne'
  have h := hgap p hn
  rw [hq] at h
  linarith

end SixBirdsQGGR.Continuum.P6669
end

