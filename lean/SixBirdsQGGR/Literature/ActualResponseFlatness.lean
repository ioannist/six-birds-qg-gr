import SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter
open scoped Topology

namespace SixBirdsQGGR.Literature.ActualResponseFlatness
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

/-- Positivity is earned from the SAME real nonpositive potential, not supplied
as a response-flatness hypothesis. The totalized diagonal denominator is legal. -/
theorem actual_kernel_nonnegative {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (p : Source.Space × Source.Space) :
    0 ≤ Coulomb.coulombKernel G M R centers p := by
  have hV := Source.ballVolume_positive hR
  unfold Coulomb.coulombKernel
  apply div_nonneg
  · exact mul_nonneg_of_nonpos_of_nonpos
      (Source.potential_nonpositive centers hG hM hR p.1)
      (Source.potential_nonpositive centers hG hM hR p.2)
  · positivity

/-- Independent screening law on the actual normalized positive pair kernel.
The SAME Coulomb J bounds the response; no constant-potential surrogate occurs. -/
theorem actual_screening_bound {G M R s : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hs : 0 < s) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    ‖sphereCoordinate G M R centers i j (s : ℂ)‖ ≤
      Real.exp (-s*(dist (centers i) (centers j)-2*R)) *
        Coulomb.J G M R centers i j := by
  let μ := Coulomb.pairMeasure R centers i j
  let k := Coulomb.coulombKernel G M R centers
  let r := fun p : Source.Space × Source.Space => dist p.1 p.2
  let b := Real.exp (-s*(dist (centers i) (centers j)-2*R))
  have hk : Integrable k μ := Coulomb.coulombKernel_integrable centers hG hM hR i j hsep
  have hi : Integrable (fun p => (k p : ℂ) * Complex.exp (-(s:ℂ)*(r p:ℂ))) μ :=
    coordinate_integrable r (fun p => (k p : ℂ))
      (continuous_fst.dist continuous_snd).measurable
      (Eventually.of_forall fun _ => dist_nonneg) hk.ofReal hs.le
  have hbound : (∫ p, ‖(k p : ℂ) * Complex.exp (-(s:ℂ)*(r p:ℂ))‖ ∂μ) ≤
      ∫ p, b*k p ∂μ := by
    apply integral_mono_ae hi.norm (hk.const_mul b)
    filter_upwards [Coulomb.pairMeasure_ae_ball R centers i j] with p hp
    have hk0 : 0 ≤ k p := actual_kernel_nonnegative centers hG hM hR p
    have hd := (Coulomb.ball_pair_distance centers i j hp.1 hp.2).1
    have he : ‖Complex.exp (-(s:ℂ)*(r p:ℂ))‖ ≤ b := by
      have hre : (-(s:ℂ)*(r p:ℂ)).re = -s*r p := by simp
      rw [Complex.norm_exp, hre]
      apply Real.exp_le_exp.mpr
      dsimp only [b, r]
      nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0]
    exact (mul_le_mul_of_nonneg_left he hk0).trans_eq (mul_comm _ _)
  calc
    _ ≤ ∫ p, ‖(k p : ℂ) * Complex.exp (-(s:ℂ)*(r p:ℂ))‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p, b*k p ∂μ := hbound
    _ = _ := by rw [integral_const_mul]; rfl

/-- The literal upper-prescription branch has positive real boundary mass. -/
theorem upperRoot_positive_boundary {s : ℝ} (hs : 0 < s) :
    upperRoot (s^2) 0 = (s : ℂ) := by
  have ha : Real.sqrt ((s^2)^2+(0:ℝ)^2) = s^2 := by
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg s)]
  simp only [upperRoot, ha, show (s^2+s^2)/2=s^2 by ring,
    show (s^2-s^2)/2=(0:ℝ) by ring, Real.sqrt_sq_eq_abs, abs_of_pos hs,
    Real.sqrt_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- Actual boundary response at each subthreshold frequency with positive
screening mass. Both the root branch and continuity are derived. -/
theorem actual_subthreshold_boundary {G M R gamma q s : ℝ}
    (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hs : 0 < s) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j))
    (hmass : gamma^2-q^2=s^2) :
    Tendsto (fun eps => Uniform.response gamma eps
      (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) q)
      (𝓝[>] (0:ℝ)) (𝓝 (sphereCoordinate G M R centers i j (s:ℂ))) := by
  have hroot : Tendsto (upperRoot (gamma^2-q^2)) (𝓝[>] (0:ℝ)) (𝓝 (s:ℂ)) := by
    rw [hmass]
    have hzero : Tendsto (upperRoot (s^2)) (𝓝[>] (0:ℝ))
        (𝓝 (upperRoot (s^2) 0)) :=
      ((upperRoot_continuous (s^2)).continuousAt (x := (0:ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [upperRoot_positive_boundary hs] at hzero
    exact hzero
  have hc : ContinuousAt (sphereCoordinate G M R centers i j) (s:ℂ) :=
    (sphereCoordinate_analytic centers hG hM hR i j hsep (s:ℂ) (by
      change 0 < s
      exact hs)).continuousAt
  apply (hc.tendsto.comp hroot).congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (actual_helmholtz centers hG hM hR i j hsep gamma q heps).symm

/-- Pure scale applicability. Choosing a mass 1/(2R) supplies a legal frequency
inside the SAME declared 1/L window whenever L <= 2 gamma R². -/
theorem actual_window_point {R gamma L : ℝ} (hR : 0 < R) (hgamma : 0 < gamma)
    (hL : 0 < L) (hgammaR : 1 ≤ gamma*R) (htime : L ≤ 2*gamma*R^2) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ gamma ∧ |q-gamma| ≤ 1/L ∧
      gamma^2-q^2=(1/(2*R))^2 := by
  let s : ℝ := 1/(2*R)
  let q : ℝ := Real.sqrt (gamma^2-s^2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsgamma : s ≤ gamma := by
    dsimp [s]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<2*R)).mpr (by nlinarith)
  have hrad : 0 ≤ gamma^2-s^2 :=
    sub_nonneg.mpr ((sq_le_sq₀ hs.le hgamma.le).mpr hsgamma)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2=gamma^2-s^2 := Real.sq_sqrt hrad
  have hqgamma : q ≤ gamma :=
    (sq_le_sq₀ hq0 hgamma.le).mp (by nlinarith [sq_nonneg s])
  have hsqtime : s^2*L ≤ gamma := by
    calc
      s^2*L = L/(4*R^2) := by dsimp [s]; field_simp [ne_of_gt hR] <;> ring
      _ ≤ gamma := (div_le_iff₀ (by positivity : (0:ℝ)<4*R^2)).mpr (by
        nlinarith [mul_nonneg hgamma.le (sq_nonneg R)])
  have hdefect : (gamma-q)*gamma ≤ s^2 := by
    have hm := mul_le_mul_of_nonneg_right hqgamma hq0
    nlinarith [hq2]
  have hmul : gamma*(L*(gamma-q)) ≤ gamma*1 := by
    have hm := mul_le_mul_of_nonneg_left hdefect hL.le
    nlinarith [hsqtime]
  have hwindow : gamma-q ≤ 1/L := by
    apply (le_div_iff₀ hL).mpr
    nlinarith [(mul_le_mul_iff_right₀ hgamma).mp hmul]
  refine ⟨q,hq0,hqgamma,?_,?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hqgamma)]
    linarith
  · dsimp only [s] at hq2
    linarith

theorem exp_neg_one_lt_half : Real.exp (-1) < (1/2:ℝ) := by
  have he : (2:ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
  linarith

/-- Exact bounded return to the source flatness applicability claim. For every
SAME positive physical parameter tuple in the declared stationary-time regime
and d>=4R, an actual response boundary value inside the 1/L window differs from
the actual threshold J by MORE than one half of J. This does not alter a generic
conditional approximation theorem whose flatness premise is supplied. -/
theorem actual_window_nonflat {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hgamma : 0 < gamma)
    (hL : 0 < L) (hgammaR : 1 ≤ gamma*R) (htime : L ≤ 2*gamma*R^2)
    (i j : Fin 4) (hd : 4*R ≤ dist (centers i) (centers j)) :
    ∃ q : ℝ, ∃ Fq : ℂ,
      0 ≤ q ∧ q ≤ gamma ∧ |q-gamma| ≤ 1/L ∧
      Tendsto (fun eps => Uniform.response gamma eps
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) q)
        (𝓝[>] (0:ℝ)) (𝓝 Fq) ∧
      Tendsto (fun eps => Uniform.response gamma eps
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) gamma)
        (𝓝[>] (0:ℝ)) (𝓝 (Coulomb.J G M R centers i j : ℂ)) ∧
      0 < Coulomb.J G M R centers i j ∧
      (1/2:ℝ) < ‖Fq-(Coulomb.J G M R centers i j : ℂ)‖ /
        Coulomb.J G M R centers i j := by
  let s : ℝ := 1/(2*R)
  let J : ℝ := Coulomb.J G M R centers i j
  let Fq : ℂ := sphereCoordinate G M R centers i j (s:ℂ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsep : 2*R < dist (centers i) (centers j) := by linarith
  have hJ : 0 < J := Coulomb.J_positive centers hG hM hR i j hsep
  obtain ⟨q,hq0,hqgamma,hwindow,hmass⟩ :=
    actual_window_point hR hgamma hL hgammaR htime
  have hscale : s*(2*R)=1 := by dsimp [s]; field_simp [ne_of_gt hR]
  have hdecay : 1 ≤ s*(dist (centers i) (centers j)-2*R) := by
    calc
      1 = s*(2*R) := hscale.symm
      _ ≤ s*(dist (centers i) (centers j)-2*R) :=
        mul_le_mul_of_nonneg_left (by linarith) hs.le
  have hFbound : ‖Fq‖ ≤ Real.exp (-1)*J := by
    apply (actual_screening_bound centers hG hM hR hs i j hsep).trans
    apply mul_le_mul_of_nonneg_right _ hJ.le
    exact Real.exp_le_exp.mpr (by linarith)
  have hFsmall : ‖Fq‖ < J/2 := by
    have hm := mul_lt_mul_of_pos_right exp_neg_one_lt_half hJ
    linarith
  have htri : J ≤ ‖Fq-(J:ℂ)‖+‖Fq‖ := by
    have ht := norm_add_le ((J:ℂ)-Fq) Fq
    rw [sub_add_cancel, norm_sub_rev] at ht
    simpa only [Complex.norm_real, Real.norm_of_nonneg hJ.le] using ht
  refine ⟨q,Fq,hq0,hqgamma,hwindow,?_,?_,hJ,?_⟩
  · exact actual_subthreshold_boundary centers hG hM hR hs i j hsep hmass
  · exact actual_threshold_coulomb centers hG hM hR i j hsep gamma
  · apply (lt_div_iff₀ hJ).mpr
    linarith

end SixBirdsQGGR.Literature.ActualResponseFlatness
end
