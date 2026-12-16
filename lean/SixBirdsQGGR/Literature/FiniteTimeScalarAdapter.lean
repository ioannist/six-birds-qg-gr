import Lean.Util.CollectAxioms
import Mathlib

/-! First owning-source assembly of previously uncompiled continuum scalar-adapter components. No accepted namespace or object is renamed, rebuilt or copied. This source is unqualified until ROOT checks it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace


/-! Actual uniform-sphere source and normalized sharp-ball vertex functions
for the finite-time AH scalar coefficient. The potential is fixed from four
literal Newton sphere profiles before any coefficient comparison. Its bounds
and the L² source objects are constructed, rather than supplied as target data. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Source

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Hilbert := Lp ℂ 2 (volume : Measure Space)

def sphereProfile (R r : ℝ) : ℝ :=
  if r ≤ R then (3*R^2-r^2)/(2*R^3) else 1/r

def potential (G M R : ℝ) (centers : Fin 4 → Space) (x : Space) : ℝ :=
  -(G*M/2) * ∑ j : Fin 4,sphereProfile R (dist x (centers j))

theorem sphereProfile_positive {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    0 < sphereProfile R r := by
  unfold sphereProfile
  split_ifs with h
  · have hsq : r^2 ≤ R^2 := sq_le_sq₀ hr hR.le |>.mpr h
    exact div_pos (by nlinarith [sq_pos_of_pos hR]) (by positivity)
  · exact one_div_pos.mpr (lt_trans hR (lt_of_not_ge h))

theorem sphereProfile_upper {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    sphereProfile R r ≤ 3/(2*R) := by
  unfold sphereProfile
  split_ifs with h
  · apply (div_le_div_iff₀ (by positivity : 0 < 2*R^3) (by positivity : 0 < 2*R)).mpr
    nlinarith [mul_nonneg hR.le (sq_nonneg r)]
  · apply (div_le_div_iff₀ (lt_trans hR (lt_of_not_ge h)) (by positivity : 0 < 2*R)).mpr
    nlinarith

theorem sphereProfile_inside_lower {R r : ℝ} (hR : 0 < R)
    (hr : 0 ≤ r) (h : r ≤ R) : 1/R ≤ sphereProfile R r := by
  rw [sphereProfile,if_pos h]
  apply (div_le_div_iff₀ hR (by positivity : 0 < 2*R^3)).mpr
  have hsq : r^2 ≤ R^2 := sq_le_sq₀ hr hR.le |>.mpr h
  nlinarith [mul_le_mul_of_nonneg_right hsq hR.le]

theorem potential_nonpositive {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (x : Space) :
    potential G M R centers x ≤ 0 := by
  unfold potential
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (Finset.sum_nonneg (fun j _ => (sphereProfile_positive hR (dist_nonneg : 0 ≤ dist x (centers j))).le))

theorem potential_abs_formula {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (x : Space) :
    |potential G M R centers x|=(G*M/2)*∑ j : Fin 4,sphereProfile R (dist x (centers j)) := by
  rw [abs_of_nonpos (potential_nonpositive centers hG hM hR x)]
  unfold potential
  ring

theorem potential_abs_upper {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (x : Space) :
    |potential G M R centers x| ≤ 3*G*M/R := by
  rw [potential_abs_formula centers hG hM hR]
  calc
    _ ≤ (G*M/2)*∑ _j : Fin 4,(3/(2*R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun j _ => sphereProfile_upper hR dist_nonneg)
    _ = 3*G*M/R := by norm_num; ring

theorem potential_abs_lower_on_ball {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4)
    (x : Space) (hx : x ∈ Metric.ball (centers j) R) :
    G*M/(2*R) ≤ |potential G M R centers x| := by
  have hterm : sphereProfile R (dist x (centers j)) ≤
      ∑ i : Fin 4,sphereProfile R (dist x (centers i)) :=
    Finset.single_le_sum
      (fun i _ => (sphereProfile_positive hR (dist_nonneg : 0 ≤ dist x (centers i))).le)
      (Finset.mem_univ j)
  have hsum : 1/R ≤ ∑ i : Fin 4,sphereProfile R (dist x (centers i)) :=
    (sphereProfile_inside_lower hR dist_nonneg (Metric.mem_ball.mp hx).le).trans hterm
  rw [potential_abs_formula centers hG hM hR]
  calc
    G*M/(2*R) = (G*M/2)*(1/R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem sphereProfile_measurable (R : ℝ) (center : Space) :
    Measurable (fun x : Space => sphereProfile R (dist x center)) := by
  have hd : Measurable (fun x : Space => dist x center) :=
    (continuous_id.dist continuous_const).measurable
  exact Measurable.ite (measurableSet_le hd measurable_const)
    ((measurable_const.sub (hd.pow_const 2)).div measurable_const)
    (measurable_const.div hd)

theorem potential_measurable (G M R : ℝ) (centers : Fin 4 → Space) :
    Measurable (potential G M R centers) := by
  unfold potential
  exact measurable_const.mul (Finset.measurable_sum _ (fun j _ => sphereProfile_measurable R (centers j)))

def ballVolume (R : ℝ) : ℝ := 4*Real.pi*R^3/3

theorem ballVolume_positive {R : ℝ} (hR : 0 < R) : 0 < ballVolume R := by
  unfold ballVolume
  positivity

theorem actual_ball_volume {R : ℝ} (hR : 0 < R) (center : Space) :
    volume.real (Metric.ball center R)=ballVolume R := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hR.le,ENNReal.toReal_ofReal (by positivity)]
  unfold ballVolume
  ring

def packetRaw (R : ℝ) (center : Space) (x : Space) : ℂ :=
  (Metric.ball center R).indicator (fun _ => (1/(Real.sqrt (ballVolume R) : ℂ))) x

def packet (R : ℝ) (center : Space) : Hilbert :=
  indicatorConstLp (s := Metric.ball center R) 2 measurableSet_ball measure_ball_ne_top
    (1/(Real.sqrt (ballVolume R) : ℂ))

theorem packet_coe (R : ℝ) (center : Space) :
    (packet R center : Space → ℂ)=ᵐ[volume] packetRaw R center :=
  indicatorConstLp_coeFn

theorem packet_norm {R : ℝ} (hR : 0 < R) (center : Space) : ‖packet R center‖=1 := by
  change ‖indicatorConstLp (s := Metric.ball center R) 2 measurableSet_ball measure_ball_ne_top
    (1/(Real.sqrt (ballVolume R) : ℂ))‖=1
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),actual_ball_volume hR]
  norm_num only [ENNReal.toReal_ofNat]
  rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),←Real.sqrt_eq_rpow]
  exact div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 (ballVolume_positive hR)))

theorem packetRaw_memLp (R : ℝ) (center : Space) : MemLp (packetRaw R center) 2 volume :=
  memLp_indicator_const (s := Metric.ball center R) 2 measurableSet_ball _ (Or.inr measure_ball_ne_top)

def vertexRaw (G M R : ℝ) (centers : Fin 4 → Space) (j : Fin 4) (x : Space) : ℂ :=
  (potential G M R centers x : ℂ)*packetRaw R (centers j) x

theorem vertexRaw_measurable (G M R : ℝ) (centers : Fin 4 → Space) (j : Fin 4) :
    Measurable (vertexRaw G M R centers j) :=
  (Complex.continuous_ofReal.measurable.comp (potential_measurable G M R centers)).mul
    (measurable_const.indicator measurableSet_ball)

theorem vertexRaw_norm_bound {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) (x : Space) :
    ‖vertexRaw G M R centers j x‖ ≤ (3*G*M/R)*‖packetRaw R (centers j) x‖ := by
  rw [vertexRaw,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (potential_abs_upper centers hG hM hR x) (norm_nonneg _)

theorem vertex_memLp {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) :
    MemLp (vertexRaw G M R centers j) 2 volume :=
  (packetRaw_memLp R (centers j)).of_le_mul
    (vertexRaw_measurable G M R centers j).aestronglyMeasurable
    (Filter.Eventually.of_forall (vertexRaw_norm_bound centers hG hM hR j))

def vertex {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) : Hilbert :=
  (vertex_memLp centers hG hM hR j).toLp (vertexRaw G M R centers j)

theorem vertex_coe {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) :
    (vertex centers hG hM hR j : Space → ℂ)=ᵐ[volume] vertexRaw G M R centers j :=
  MemLp.coeFn_toLp (vertex_memLp centers hG hM hR j)

theorem vertex_norm_bound {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) :
    ‖vertex centers hG hM hR j‖ ≤ 3*G*M/R := by
  have h : ‖vertex centers hG hM hR j‖ ≤ (3*G*M/R)*‖packet R (centers j)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [vertex_coe centers hG hM hR j,packet_coe R (centers j)] with x hx hp
    rw [hx,hp]
    exact vertexRaw_norm_bound centers hG hM hR j x
  rwa [packet_norm hR,mul_one] at h

end SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Source


/-!
SOURCE ONLY, P6218. No compiler or axiom check has been run.
The actual continuum finite-time multiplier, not a record postulating its bound.
The q⁰ Feynman-resolvent → time-kernel identification is a separate unpaid bridge.
-/


open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Kernel

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev H := MeasureTheory.Lp (α := E) ℂ 2 volume

/-- Mathlib uses exp(-2π i ⟪x,ξ⟫); physical momentum is q=2πξ. -/
def massiveFrequency (gamma : ℝ) (xi : E) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ 2 * ‖xi‖ ^ 2 + gamma ^ 2)

theorem continuous_massiveFrequency (gamma : ℝ) : Continuous (massiveFrequency gamma) := by
  unfold massiveFrequency
  fun_prop

theorem gamma_le_massiveFrequency {gamma : ℝ} (hg : 0 < gamma) (xi : E) :
    gamma ≤ massiveFrequency gamma xi := by
  unfold massiveFrequency
  calc
    gamma = Real.sqrt (gamma ^ 2) := (Real.sqrt_sq hg.le).symm
    _ ≤ Real.sqrt ((2 * Real.pi) ^ 2 * ‖xi‖ ^ 2 + gamma ^ 2) :=
      Real.sqrt_le_sqrt (by
        nlinarith [mul_nonneg (sq_nonneg (2 * Real.pi)) (sq_nonneg ‖xi‖)])

/-- The literal source +prescription phases on the finite square. The q⁰ denominator
is |q|²+gamma²-q⁰²+iε with exp(+i q⁰ τ); its time kernel is the +E branch,
not the conjugate -prescription. The independent q⁰ bridge is not asserted here. -/
def timePhase (gamma e s t : ℝ) : ℂ :=
  Complex.exp (((gamma * (s - t) : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((e * |s - t| : ℝ) : ℂ) * Complex.I)

theorem norm_timePhase (gamma e s t : ℝ) : ‖timePhase gamma e s t‖ = 1 := by
  simp only [timePhase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Literal nested complex Bochner integral over the square [0,L]². -/
def timeSquare (gamma L : ℝ) (xi : E) : ℂ :=
  ∫ t in Icc (0 : ℝ) L, ∫ s in Icc (0 : ℝ) L,
    timePhase gamma (massiveFrequency gamma xi) s t

theorem timeSquare_integrable (gamma L : ℝ) (xi : E) :
    (∀ t : ℝ, IntegrableOn (fun s =>
      timePhase gamma (massiveFrequency gamma xi) s t) (Icc 0 L) volume) ∧
    IntegrableOn (fun t => ∫ s in Icc (0 : ℝ) L,
      timePhase gamma (massiveFrequency gamma xi) s t) (Icc 0 L) volume := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      timePhase gamma (massiveFrequency gamma xi) p.2 p.1) := by
    unfold timePhase
    fun_prop
  constructor
  · intro t
    exact (hc.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  · exact (continuous_parametric_integral_of_continuous hc isCompact_Icc).integrableOn_Icc

theorem continuous_timeSquare (gamma L : ℝ) : Continuous (timeSquare gamma L) := by
  have hc : Continuous (fun z : (E × ℝ) × ℝ =>
      timePhase gamma (massiveFrequency gamma z.1.1) z.2 z.1.2) := by
    unfold timePhase massiveFrequency
    fun_prop
  have hi : Continuous (fun p : E × ℝ => ∫ s in Icc (0 : ℝ) L,
      timePhase gamma (massiveFrequency gamma p.1) s p.2) :=
    continuous_parametric_integral_of_continuous hc isCompact_Icc
  exact continuous_parametric_integral_of_continuous hi isCompact_Icc

theorem norm_timeSquare_le {gamma L : ℝ} (hL : 0 ≤ L) (xi : E) :
    ‖timeSquare gamma L xi‖ ≤ L ^ 2 := by
  have hi (t : ℝ) : ‖∫ s in Icc (0 : ℝ) L,
      timePhase gamma (massiveFrequency gamma xi) s t‖ ≤ L := by
    have h := norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) L)
      isCompact_Icc.measure_lt_top
      (fun s _ => (norm_timePhase gamma (massiveFrequency gamma xi) s t).le)
    simpa only [Real.volume_real_Icc_of_le hL, sub_zero, one_mul] using h
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Icc (0 : ℝ) L)
    isCompact_Icc.measure_lt_top (fun t _ => hi t)
  simpa only [timeSquare, Real.volume_real_Icc_of_le hL, sub_zero, pow_two] using h

/-- Literal +prescription symbol: -i/(2E) times the square of time integrals. -/
def massiveSymbol (gamma L : ℝ) (xi : E) : ℂ :=
  (-Complex.I / ((2 * massiveFrequency gamma xi : ℝ) : ℂ)) * timeSquare gamma L xi

theorem continuous_massiveSymbol {gamma : ℝ} (hg : 0 < gamma) (L : ℝ) :
    Continuous (massiveSymbol gamma L) := by
  have hd : Continuous (fun xi : E => ((2 * massiveFrequency gamma xi : ℝ) : ℂ)) := by
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_massiveFrequency gamma)))
  have hn (xi : E) : ((2 * massiveFrequency gamma xi : ℝ) : ℂ) ≠ 0 := by
    have hp : 0 < 2 * massiveFrequency gamma xi :=
      mul_pos (by norm_num) (lt_of_lt_of_le hg (gamma_le_massiveFrequency hg xi))
    exact_mod_cast hp.ne'
  exact (continuous_const.div hd hn).mul (continuous_timeSquare gamma L)

/-- The bound is proved from the actual square integral, not supplied as an input. -/
theorem norm_massiveSymbol_le {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) (xi : E) :
    ‖massiveSymbol gamma L xi‖ ≤ L ^ 2 / (2 * gamma) := by
  have he : 0 < massiveFrequency gamma xi :=
    lt_of_lt_of_le hg (gamma_le_massiveFrequency hg xi)
  calc
    ‖massiveSymbol gamma L xi‖ =
        (1 / (2 * massiveFrequency gamma xi)) * ‖timeSquare gamma L xi‖ := by
      rw [massiveSymbol, norm_mul, norm_div, norm_neg, Complex.norm_I]
      rw [show ‖((2 * massiveFrequency gamma xi : ℝ) : ℂ)‖ =
          2 * massiveFrequency gamma xi from by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
    _ ≤ (1 / (2 * massiveFrequency gamma xi)) * L ^ 2 :=
      mul_le_mul_of_nonneg_left (norm_timeSquare_le hL xi) (by positivity)
    _ ≤ (1 / (2 * gamma)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (gamma_le_massiveFrequency hg xi) (by norm_num)))
        (sq_nonneg L)
    _ = L ^ 2 / (2 * gamma) := by ring

/- The following private definitions construct pointwise multiplication on the actual
   L² quotient. Their hypotheses are discharged for massiveSymbol above and for its
   cutoffs below. They are not assumptions of the scientific norm bound. -/

private theorem memLp_boundedProduct (m : E → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hb : ∀ xi, ‖m xi‖ ≤ C) (u : H) :
    MemLp (fun xi => m xi * u xi) 2 volume := by
  refine (Lp.memLp u).of_le_mul (c := C) (hm.mul (Lp.aestronglyMeasurable u)) ?_
  exact ae_of_all _ fun xi => by
    change ‖m xi * u xi‖ ≤ C * ‖u xi‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb xi) (norm_nonneg _)

private def boundedProduct (m : E → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hb : ∀ xi, ‖m xi‖ ≤ C) (u : H) : H :=
  (memLp_boundedProduct m hm C hb u).toLp (fun xi => m xi * u xi)

private theorem boundedProduct_ae (m : E → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hb : ∀ xi, ‖m xi‖ ≤ C) (u : H) :
    boundedProduct m hm C hb u =ᵐ[volume] fun xi => m xi * u xi :=
  (memLp_boundedProduct m hm C hb u).coeFn_toLp

private theorem norm_boundedProduct_le (m : E → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hb : ∀ xi, ‖m xi‖ ≤ C) (u : H) :
    ‖boundedProduct m hm C hb u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedProduct_ae m hm C hb u] with xi hxi
  rw [hxi, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb xi) (norm_nonneg _)

/-- The genuine continuum Plancherel equivalence, with Mathlib's 2π convention. -/
abbrev fourier : H ≃ₗᵢ[ℂ] H := Lp.fourierTransformₗᵢ E ℂ

private def multiplierOperator (m : E → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hb : ∀ xi, ‖m xi‖ ≤ C) (u : H) : H :=
  fourier.symm (boundedProduct m hm C hb (fourier u))

private theorem norm_multiplierOperator_le (m : E → ℂ)
    (hm : AEStronglyMeasurable m volume) (C : ℝ) (hb : ∀ xi, ‖m xi‖ ≤ C) (u : H) :
    ‖multiplierOperator m hm C hb u‖ ≤ C * ‖u‖ := by
  change ‖fourier.symm (boundedProduct m hm C hb (fourier u))‖ ≤ _
  rw [fourier.symm.norm_map]
  simpa only [fourier.norm_map] using norm_boundedProduct_le m hm C hb (fourier u)

private theorem multiplier_pairing_integral (m : E → ℂ)
    (hm : AEStronglyMeasurable m volume) (C : ℝ) (hb : ∀ xi, ‖m xi‖ ≤ C) (u v : H) :
    ⟪v, multiplierOperator m hm C hb u⟫_ℂ =
      ∫ xi, m xi * ⟪fourier v xi, fourier u xi⟫_ℂ := by
  rw [← fourier.inner_map_map v (multiplierOperator m hm C hb u)]
  change ⟪fourier v, fourier (fourier.symm (boundedProduct m hm C hb (fourier u)))⟫_ℂ = _
  rw [fourier.apply_symm_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedProduct_ae m hm C hb (fourier u)] with xi hxi
  rw [hxi]
  simp only [RCLike.inner_apply]
  ring

/-- Actual continuum L² action, conjugated by the Fourier isometry. -/
def massiveOperator (gamma L : ℝ) (hg : 0 < gamma) (hL : 0 ≤ L) (u : H) : H :=
  multiplierOperator (massiveSymbol gamma L)
    (continuous_massiveSymbol hg L).aestronglyMeasurable
    (L ^ 2 / (2 * gamma)) (norm_massiveSymbol_le hg hL) u

/-- Matrix element with the bra v and ket u, on the actual continuum Hilbert space. -/
def massiveLine (gamma L : ℝ) (hg : 0 < gamma) (hL : 0 ≤ L) (u v : H) : ℂ :=
  ⟪v, massiveOperator gamma L hg hL u⟫_ℂ

theorem fourier_massiveOperator_ae {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) (u : H) :
    fourier (massiveOperator gamma L hg hL u) =ᵐ[volume]
      fun xi => massiveSymbol gamma L xi * fourier u xi := by
  unfold massiveOperator multiplierOperator
  rw [fourier.apply_symm_apply]
  exact boundedProduct_ae _ _ _ _ _

theorem norm_massiveOperator_le {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) (u : H) :
    ‖massiveOperator gamma L hg hL u‖ ≤ (L ^ 2 / (2 * gamma)) * ‖u‖ :=
  norm_multiplierOperator_le _ _ _ _ u

/-- The requested bound for genuine continuum u,v, with no energy/smoothness hypothesis. -/
theorem norm_massiveLine_le {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) (u v : H) :
    ‖massiveLine gamma L hg hL u v‖ ≤ (L ^ 2 / (2 * gamma)) * ‖u‖ * ‖v‖ := by
  calc
    ‖massiveLine gamma L hg hL u v‖ ≤ ‖v‖ * ‖massiveOperator gamma L hg hL u‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖v‖ * ((L ^ 2 / (2 * gamma)) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_massiveOperator_le hg hL u) (norm_nonneg _)
    _ = (L ^ 2 / (2 * gamma)) * ‖u‖ * ‖v‖ := by ring

theorem massiveLine_eq_integral {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) (u v : H) :
    massiveLine gamma L hg hL u v =
      ∫ xi, massiveSymbol gamma L xi * ⟪fourier v xi, fourier u xi⟫_ℂ :=
  multiplier_pairing_integral _ _ _ _ u v

private theorem norm_cutoffSymbol_le {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (chi : E → ℂ) (hb : ∀ xi, ‖chi xi‖ ≤ 1) (xi : E) :
    ‖chi xi * massiveSymbol gamma L xi‖ ≤ L ^ 2 / (2 * gamma) := by
  rw [norm_mul]
  calc
    ‖chi xi‖ * ‖massiveSymbol gamma L xi‖ ≤ 1 * (L ^ 2 / (2 * gamma)) :=
      mul_le_mul (hb xi) (norm_massiveSymbol_le hg hL xi) (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

/-- A literal measurable unit-bounded cutoff multiplying the same continuum symbol. -/
def cutoffOperator (gamma L : ℝ) (hg : 0 < gamma) (hL : 0 ≤ L)
    (chi : E → ℂ) (hm : Measurable chi) (hb : ∀ xi, ‖chi xi‖ ≤ 1) (u : H) : H :=
  multiplierOperator (fun xi => chi xi * massiveSymbol gamma L xi)
    (hm.aestronglyMeasurable.mul (continuous_massiveSymbol hg L).aestronglyMeasurable)
    (L ^ 2 / (2 * gamma)) (norm_cutoffSymbol_le hg hL chi hb) u

def cutoffLine (gamma L : ℝ) (hg : 0 < gamma) (hL : 0 ≤ L)
    (chi : E → ℂ) (hm : Measurable chi) (hb : ∀ xi, ‖chi xi‖ ≤ 1) (u v : H) : ℂ :=
  ⟪v, cutoffOperator gamma L hg hL chi hm hb u⟫_ℂ

theorem cutoffLine_eq_integral {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (chi : E → ℂ) (hm : Measurable chi) (hb : ∀ xi, ‖chi xi‖ ≤ 1) (u v : H) :
    cutoffLine gamma L hg hL chi hm hb u v =
      ∫ xi, (chi xi * massiveSymbol gamma L xi) * ⟪fourier v xi, fourier u xi⟫_ℂ :=
  multiplier_pairing_integral _ _ _ _ u v

/-- Actual paired cutoff removal for arbitrary continuum L² inputs, using dominated
convergence against their integrable pointwise Fourier inner product. -/
theorem cutoffLine_tendsto {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (chi : ℕ → E → ℂ) (hm : ∀ n, Measurable (chi n))
    (hb : ∀ n xi, ‖chi n xi‖ ≤ 1)
    (hlim : ∀ᵐ xi ∂volume, Tendsto (fun n => chi n xi) atTop (𝓝 1)) (u v : H) :
    Tendsto (fun n => cutoffLine gamma L hg hL (chi n) (hm n) (hb n) u v)
      atTop (𝓝 (massiveLine gamma L hg hL u v)) := by
  let C : ℝ := L ^ 2 / (2 * gamma)
  let g : E → ℂ := fun xi => ⟪fourier v xi, fourier u xi⟫_ℂ
  have hgint : Integrable g volume := L2.integrable_inner (fourier v) (fourier u)
  have hbound (n : ℕ) : ∀ᵐ xi ∂volume,
      ‖(chi n xi * massiveSymbol gamma L xi) * g xi‖ ≤ C * ‖g xi‖ := by
    exact ae_of_all _ fun xi => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_cutoffSymbol_le hg hL (chi n) (hb n) xi)
        (norm_nonneg _)
  have hpoint : ∀ᵐ xi ∂volume, Tendsto
      (fun n => (chi n xi * massiveSymbol gamma L xi) * g xi) atTop
      (𝓝 (massiveSymbol gamma L xi * g xi)) := by
    filter_upwards [hlim] with xi hxi
    simpa only [one_mul] using (hxi.mul_const (massiveSymbol gamma L xi)).mul_const (g xi)
  have hd := tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure E)) (fun xi => C * ‖g xi‖)
    (F := fun n xi => (chi n xi * massiveSymbol gamma L xi) * g xi)
    (f := fun xi => massiveSymbol gamma L xi * g xi)
    (fun n => ((hm n).aestronglyMeasurable.mul
      (continuous_massiveSymbol hg L).aestronglyMeasurable).mul hgint.aestronglyMeasurable)
    (hgint.norm.const_mul C) hbound hpoint
  simpa only [cutoffLine_eq_integral hg hL, massiveLine_eq_integral hg hL, g] using hd

end SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Kernel


/-! Actual positive Coulomb coefficient for the sharp normalized sphere packets.
No coefficient or coefficient bound is a structure field or supplied premise.
This file is a source construction packet; ROOT owns compiler qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Coulomb
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Source

def ballMeasure (R : ℝ) (center : Space) : Measure Space :=
  volume.restrict (Metric.ball center R)

instance ballMeasure_finite (R : ℝ) (center : Space) :
    IsFiniteMeasure (ballMeasure R center) :=
  isFiniteMeasure_restrict.mpr measure_ball_ne_top

def pairMeasure (R : ℝ) (centers : Fin 4 → Space) (i j : Fin 4) :
    Measure (Space × Space) :=
  (ballMeasure R (centers i)).prod (ballMeasure R (centers j))

instance pairMeasure_finite (R : ℝ) (centers : Fin 4 → Space) (i j : Fin 4) :
    IsFiniteMeasure (pairMeasure R centers i j) := by
  unfold pairMeasure
  infer_instance

def coulombKernel (G M R : ℝ) (centers : Fin 4 → Space) (z : Space × Space) : ℝ :=
  potential G M R centers z.1 * potential G M R centers z.2 /
    (4 * Real.pi * ballVolume R * dist z.1 z.2)

def J (G M R : ℝ) (centers : Fin 4 → Space) (i j : Fin 4) : ℝ :=
  ∫ z, coulombKernel G M R centers z ∂pairMeasure R centers i j

theorem pairMeasure_ae_ball (R : ℝ) (centers : Fin 4 → Space) (i j : Fin 4) :
    ∀ᵐ z ∂pairMeasure R centers i j,
      z.1 ∈ Metric.ball (centers i) R ∧ z.2 ∈ Metric.ball (centers j) R := by
  unfold pairMeasure ballMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)

theorem pairMeasure_mass {R : ℝ} (hR : 0 < R) (centers : Fin 4 → Space)
    (i j : Fin 4) :
    (pairMeasure R centers i j).real univ = ballVolume R ^ 2 := by
  have hu : (univ : Set (Space × Space)) = univ ×ˢ univ := by ext z; simp
  rw [pairMeasure,hu,measureReal_prod_prod]
  simp only [ballMeasure,measureReal_restrict_apply_univ,actual_ball_volume hR]
  ring

theorem ball_pair_distance {R : ℝ} (centers : Fin 4 → Space) (i j : Fin 4)
    {x y : Space} (hx : x ∈ Metric.ball (centers i) R)
    (hy : y ∈ Metric.ball (centers j) R) :
    dist (centers i) (centers j) - 2*R ≤ dist x y ∧
      dist x y ≤ dist (centers i) (centers j) + 2*R := by
  have hx' := Metric.mem_ball.mp hx
  have hy' := Metric.mem_ball.mp hy
  constructor
  · have ht := dist_triangle4 (centers i) x y (centers j)
    rw [dist_comm (centers i) x] at ht
    linarith
  · have ht := dist_triangle4 x (centers i) (centers j) y
    rw [dist_comm (centers j) y] at ht
    linarith

theorem coulombKernel_measurable (G M R : ℝ) (centers : Fin 4 → Space) :
    Measurable (coulombKernel G M R centers) := by
  unfold coulombKernel
  exact (((potential_measurable G M R centers).comp measurable_fst).mul
    ((potential_measurable G M R centers).comp measurable_snd)).div
    (measurable_const.mul (measurable_fst.dist measurable_snd))

/- The two real potentials are nonpositive, so their product is exactly the
product of their absolute values. This is the positivity input for J. -/
theorem potential_product_bounds {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    {x y : Space} (hx : x ∈ Metric.ball (centers i) R)
    (hy : y ∈ Metric.ball (centers j) R) :
    (G*M/(2*R))^2 ≤ potential G M R centers x * potential G M R centers y ∧
      potential G M R centers x * potential G M R centers y ≤ (3*G*M/R)^2 := by
  have hp : potential G M R centers x * potential G M R centers y =
      |potential G M R centers x| * |potential G M R centers y| := by
    rw [abs_of_nonpos (potential_nonpositive centers hG hM hR x),
      abs_of_nonpos (potential_nonpositive centers hG hM hR y)]
    ring
  rw [hp,pow_two,pow_two]
  constructor
  · exact mul_le_mul
      (potential_abs_lower_on_ball centers hG hM hR i x hx)
      (potential_abs_lower_on_ball centers hG hM hR j y hy)
      (by positivity) (abs_nonneg _)
  · exact mul_le_mul (potential_abs_upper centers hG hM hR x)
      (potential_abs_upper centers hG hM hR y) (abs_nonneg _) (by positivity)

def pointLower (G M R d : ℝ) : ℝ :=
  (G*M/(2*R))^2 / (4*Real.pi*ballVolume R*(d+2*R))

def pointUpper (G M R d : ℝ) : ℝ :=
  (3*G*M/R)^2 / (4*Real.pi*ballVolume R*(d-2*R))

theorem coulombKernel_bounds {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j))
    {x y : Space} (hx : x ∈ Metric.ball (centers i) R)
    (hy : y ∈ Metric.ball (centers j) R) :
    pointLower G M R (dist (centers i) (centers j)) ≤
        coulombKernel G M R centers (x,y) ∧
      coulombKernel G M R centers (x,y) ≤
        pointUpper G M R (dist (centers i) (centers j)) := by
  have hV := ballVolume_positive hR
  have hd := ball_pair_distance centers i j hx hy
  have hminus : 0 < dist (centers i) (centers j)-2*R := sub_pos.mpr hsep
  have hxy : 0 < dist x y := lt_of_lt_of_le (sub_pos.mpr hsep) hd.1
  have hn := potential_product_bounds centers hG hM hR i j hx hy
  have hp : 0 ≤ potential G M R centers x * potential G M R centers y :=
    (sq_nonneg _).trans hn.1
  have hbase : 0 ≤ 4*Real.pi*ballVolume R := by positivity
  constructor
  · exact div_le_div₀ hp hn.1 (by positivity)
      (mul_le_mul_of_nonneg_left hd.2 hbase)
  · exact div_le_div₀ (sq_nonneg _) hn.2 (by positivity)
      (mul_le_mul_of_nonneg_left hd.1 hbase)

theorem coulombKernel_integrable {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    Integrable (coulombKernel G M R centers) (pairMeasure R centers i j) := by
  apply (integrable_const (pointUpper G M R (dist (centers i) (centers j)))).mono'
    (coulombKernel_measurable G M R centers).aestronglyMeasurable
  filter_upwards [pairMeasure_ae_ball R centers i j] with z hz
  have hb := coulombKernel_bounds centers hG hM hR i j hsep hz.1 hz.2
  have hV := ballVolume_positive hR
  have hl : 0 ≤ pointLower G M R (dist (centers i) (centers j)) := by
    unfold pointLower
    positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (hl.trans hb.1)]
  exact hb.2

/- These are literally the nested integrals over the two open Euclidean balls.
Fubini is used only after the actual integrability theorem above. -/
theorem J_eq_iterated {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    J G M R centers i j =
      ∫ x in Metric.ball (centers i) R,
        ∫ y in Metric.ball (centers j) R,
          potential G M R centers x * potential G M R centers y /
            (4*Real.pi*ballVolume R*dist x y) := by
  exact integral_prod _ (coulombKernel_integrable centers hG hM hR i j hsep)

theorem J_bounds {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    ballVolume R*(G*M)^2 /
        (16*Real.pi*R^2*(dist (centers i) (centers j)+2*R)) ≤ J G M R centers i j ∧
      J G M R centers i j ≤ 9*ballVolume R*(G*M)^2 /
        (4*Real.pi*R^2*(dist (centers i) (centers j)-2*R)) := by
  have hV := ballVolume_positive hR
  have hplus : 0 < dist (centers i) (centers j)+2*R := by positivity
  have hminus : 0 < dist (centers i) (centers j)-2*R := sub_pos.mpr hsep
  have hlow := integral_mono_ae
    (integrable_const (pointLower G M R (dist (centers i) (centers j))))
    (coulombKernel_integrable centers hG hM hR i j hsep)
    ((pairMeasure_ae_ball R centers i j).mono fun z hz =>
      (coulombKernel_bounds centers hG hM hR i j hsep hz.1 hz.2).1)
  have hupp := integral_mono_ae
    (coulombKernel_integrable centers hG hM hR i j hsep)
    (integrable_const (pointUpper G M R (dist (centers i) (centers j))))
    ((pairMeasure_ae_ball R centers i j).mono fun z hz =>
      (coulombKernel_bounds centers hG hM hR i j hsep hz.1 hz.2).2)
  rw [integral_const,smul_eq_mul,pairMeasure_mass hR] at hlow hupp
  constructor
  · calc
      _ = ballVolume R^2 * pointLower G M R (dist (centers i) (centers j)) := by
        unfold pointLower
        field_simp [ne_of_gt hR,ne_of_gt hV,ne_of_gt Real.pi_pos,ne_of_gt hplus]
        <;> ring
      _ ≤ _ := hlow
  · calc
      _ ≤ ballVolume R^2 * pointUpper G M R (dist (centers i) (centers j)) := hupp
      _ = _ := by
        unfold pointUpper
        field_simp [ne_of_gt hR,ne_of_gt hV,ne_of_gt Real.pi_pos,ne_of_gt hminus]
        <;> ring

theorem J_positive {G M R : ℝ} (centers : Fin 4 → Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) : 0 < J G M R centers i j := by
  have hV := ballVolume_positive hR
  apply lt_of_lt_of_le _ (J_bounds centers hG hM hR i j hsep).1
  positivity

/- Exact normalized sharp-packet product on its actual integration region.
This supplies the square of 1/sqrt(V), rather than changing Phi to a constant. -/
theorem vertexRaw_product_on_balls {G M R : ℝ} (centers : Fin 4 → Space)
    (hR : 0 < R) (i j : Fin 4) {x y : Space}
    (hx : x ∈ Metric.ball (centers i) R) (hy : y ∈ Metric.ball (centers j) R) :
    vertexRaw G M R centers i x * vertexRaw G M R centers j y =
      ((potential G M R centers x * potential G M R centers y / ballVolume R : ℝ) : ℂ) := by
  have hV := ballVolume_positive hR
  have hs : (Real.sqrt (ballVolume R))^2 = ballVolume R := Real.sq_sqrt hV.le
  have hsc : (Real.sqrt (ballVolume R) : ℂ)^2 = (ballVolume R : ℂ) := by
    exact_mod_cast hs
  simp only [vertexRaw,packetRaw,Set.indicator_of_mem hx,Set.indicator_of_mem hy,
    Complex.ofReal_div,Complex.ofReal_mul]
  calc
    _ = ((potential G M R centers x : ℂ)*(potential G M R centers y : ℂ)) /
        ((Real.sqrt (ballVolume R) : ℂ)*(Real.sqrt (ballVolume R) : ℂ)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [←pow_two,hsc]

theorem coulombKernel_eq_vertexRaw_on_balls {G M R : ℝ}
    (centers : Fin 4 → Space) (hR : 0 < R) (i j : Fin 4) {x y : Space}
    (hx : x ∈ Metric.ball (centers i) R) (hy : y ∈ Metric.ball (centers j) R) :
    (coulombKernel G M R centers (x,y) : ℂ) =
      vertexRaw G M R centers i x * vertexRaw G M R centers j y /
        ((4*Real.pi*dist x y : ℝ) : ℂ) := by
  rw [vertexRaw_product_on_balls centers hR i j hx hy]
  simp only [coulombKernel,Complex.ofReal_div,Complex.ofReal_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Coulomb


/-!
SOURCE ONLY, P6221. No compiler has been run by this construction lane.

Physical convention: F(g)(q) = integral exp(-i*q*t) g(t) dt.
For Re(lambda)>0, Im(lambda)>0 the kernel is
  g(t) = -i exp(i*lambda*|t|)/(2*lambda).
Its transform is 1/(lambda^2-q^2). The actual regulator constructed below
has lambda^2=E^2+i*epsilon. Thus its inverse has the plus source phase.
No full-line L1 boundary limit is claimed as epsilon tends to zero.
-/


open Complex Set Filter MeasureTheory Fourier
open scoped Topology FourierTransform

namespace SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Regulated

def green (lam : ℂ) (t : ℝ) : ℂ :=
  (-Complex.I / (2 * lam)) * Complex.exp (Complex.I * lam * (|t| : ℝ))

def physicalPhase (q t : ℝ) : ℂ := Complex.exp (-Complex.I * (q : ℂ) * t)

def physicalFourier (f : ℝ → ℂ) (q : ℝ) : ℂ :=
  ∫ t : ℝ, physicalPhase q t * f t

def resolvent (E eps q : ℝ) : ℂ :=
  1 / ((E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps)

def rootReal (E eps : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (E^4 + eps^2) + E^2) / 2)

def rootImag (E eps : ℝ) : ℝ := eps / (2 * rootReal E eps)

def regulatorRoot (E eps : ℝ) : ℂ :=
  (rootReal E eps : ℂ) + Complex.I * (rootImag E eps : ℂ)

lemma rootReal_ge {E : ℝ} (hE : 0 < E) (eps : ℝ) : E ≤ rootReal E eps := by
  have hD : E^2 ≤ Real.sqrt (E^4 + eps^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg eps]
  apply Real.le_sqrt_of_sq_le
  dsimp [rootReal]
  linarith

lemma rootReal_pos {E : ℝ} (hE : 0 < E) (eps : ℝ) : 0 < rootReal E eps :=
  lt_of_lt_of_le hE (rootReal_ge hE eps)

lemma rootReal_sq (E eps : ℝ) :
    (rootReal E eps)^2 = (Real.sqrt (E^4 + eps^2) + E^2) / 2 := by
  apply Real.sq_sqrt
  positivity

lemma root_components {E : ℝ} (hE : 0 < E) (eps : ℝ) :
    (rootReal E eps)^2 - (rootImag E eps)^2 = E^2 ∧
      2 * rootReal E eps * rootImag E eps = eps := by
  have ha := rootReal_pos hE eps
  have hD := Real.sq_sqrt (show 0 ≤ E^4 + eps^2 by positivity)
  have hA := rootReal_sq E eps
  have hpoly : (2 * rootReal E eps)^2 * ((rootReal E eps)^2 - E^2) = eps^2 := by
    calc
      _ = (2 * (rootReal E eps)^2 - E^2)^2 - E^4 := by ring
      _ = (Real.sqrt (E^4 + eps^2))^2 - E^4 := by
        rw [show 2 * (rootReal E eps)^2 - E^2 = Real.sqrt (E^4 + eps^2) by linarith]
      _ = eps^2 := by linarith
  have hb : (rootImag E eps)^2 = (rootReal E eps)^2 - E^2 := by
    rw [rootImag, div_pow]
    apply (div_eq_iff (pow_ne_zero 2 (ne_of_gt (by positivity : 0 < 2 * rootReal E eps)))).2
    nlinarith [hpoly]
  constructor
  · linarith
  · dsimp [rootImag]
    field_simp [ne_of_gt ha]

@[simp] lemma regulatorRoot_re (E eps : ℝ) : (regulatorRoot E eps).re = rootReal E eps := by
  simp [regulatorRoot]

@[simp] lemma regulatorRoot_im (E eps : ℝ) : (regulatorRoot E eps).im = rootImag E eps := by
  simp [regulatorRoot]

lemma regulatorRoot_sq {E : ℝ} (hE : 0 < E) (eps : ℝ) :
    (regulatorRoot E eps)^2 = (E : ℂ)^2 + Complex.I * eps := by
  obtain ⟨hr, hi⟩ := root_components hE eps
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, regulatorRoot_re, regulatorRoot_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, mul_zero, sub_zero, add_zero]
    nlinarith [hr]
  · simp only [pow_two, Complex.mul_im, regulatorRoot_re, regulatorRoot_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, mul_zero, zero_add, add_zero]
    nlinarith [hi]

lemma regulatorRoot_re_pos {E : ℝ} (hE : 0 < E) (eps : ℝ) :
    0 < (regulatorRoot E eps).re := by simpa using rootReal_pos hE eps

lemma regulatorRoot_im_pos {E eps : ℝ} (hE : 0 < E) (heps : 0 < eps) :
    0 < (regulatorRoot E eps).im := by
  simp only [regulatorRoot_im, rootImag]
  exact div_pos heps (mul_pos (by norm_num) (rootReal_pos hE eps))

lemma regulatorRoot_im_nonneg {E eps : ℝ} (hE : 0 < E) (heps : 0 ≤ eps) :
    0 ≤ (regulatorRoot E eps).im := by
  simp only [regulatorRoot_im, rootImag]
  exact div_nonneg heps (by positivity [rootReal_pos hE eps])

lemma regulatorRoot_ne_zero {E : ℝ} (hE : 0 < E) (eps : ℝ) :
    regulatorRoot E eps ≠ 0 := by
  intro h
  have := regulatorRoot_re_pos hE eps
  simpa [h] using this

lemma regulatorRoot_norm_ge {E : ℝ} (hE : 0 < E) (eps : ℝ) :
    E ≤ ‖regulatorRoot E eps‖ := by
  calc
    E ≤ rootReal E eps := rootReal_ge hE eps
    _ = |(regulatorRoot E eps).re| := by
      simp [abs_of_pos (rootReal_pos hE eps)]
    _ ≤ ‖regulatorRoot E eps‖ := Complex.abs_re_le_norm _

@[simp] lemma regulatorRoot_zero {E : ℝ} (hE : 0 < E) : regulatorRoot E 0 = E := by
  have hD : Real.sqrt (E^4) = E^2 := by
    rw [show E^4 = (E^2)^2 by ring, Real.sqrt_sq (sq_nonneg E)]
  have hA : rootReal E 0 = E := by
    change Real.sqrt ((Real.sqrt (E^4 + (0 : ℝ)^2) + E^2) / 2) = E
    rw [show (0 : ℝ)^2 = 0 by norm_num, add_zero, hD,
      show (E^2 + E^2) / 2 = E^2 by ring, Real.sqrt_sq hE.le]
  simp [regulatorRoot, rootImag, hA]

lemma continuous_rootReal (E : ℝ) : Continuous (rootReal E) := by
  unfold rootReal
  fun_prop

lemma regulatorRoot_tendsto_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (regulatorRoot E) (𝓝 0) (𝓝 (E : ℂ)) := by
  have ha : ContinuousAt (rootReal E) 0 := (continuous_rootReal E).continuousAt
  have hb : ContinuousAt (rootImag E) 0 := by
    exact continuousAt_id.div (continuousAt_const.mul ha)
      (ne_of_gt (mul_pos (by norm_num) (rootReal_pos hE 0)))
  have hl : ContinuousAt (regulatorRoot E) 0 := by
    exact (Complex.continuous_ofReal.continuousAt.comp ha).add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hb))
  simpa only [regulatorRoot_zero hE] using hl.tendsto

lemma continuous_green (lam : ℂ) : Continuous (green lam) := by
  unfold green
  fun_prop

lemma physicalPhase_norm (q t : ℝ) : ‖physicalPhase q t‖ = 1 := by
  simp [physicalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma left_formula (lam : ℂ) (q t : ℝ) (ht : t ≤ 0) :
    physicalPhase q t * green lam t =
      (-Complex.I / (2 * lam)) * Complex.exp ((-Complex.I * (lam + q)) * t) := by
  rw [physicalPhase, green, abs_of_nonpos ht]
  rw [mul_comm _ ((-Complex.I / (2 * lam)) * _), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma right_formula (lam : ℂ) (q t : ℝ) (ht : 0 ≤ t) :
    physicalPhase q t * green lam t =
      (-Complex.I / (2 * lam)) * Complex.exp ((Complex.I * (lam - q)) * t) := by
  rw [physicalPhase, green, abs_of_nonneg ht]
  rw [mul_comm _ ((-Complex.I / (2 * lam)) * _), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma phase_green_integrable_left {lam : ℂ} (hl : 0 < lam.im) (q : ℝ) :
    IntegrableOn (fun t => physicalPhase q t * green lam t) (Iic 0) := by
  have ha : 0 < (-Complex.I * (lam + q)).re := by simpa using hl
  exact IntegrableOn.congr_fun
    ((integrableOn_exp_mul_complex_Iic ha 0).const_mul (-Complex.I / (2 * lam)))
    (fun t ht => (left_formula lam q t ht).symm) measurableSet_Iic

lemma phase_green_integrable_right {lam : ℂ} (hl : 0 < lam.im) (q : ℝ) :
    IntegrableOn (fun t => physicalPhase q t * green lam t) (Ioi 0) := by
  have ha : (Complex.I * (lam - q)).re < 0 := by simpa using neg_neg_of_pos hl
  exact IntegrableOn.congr_fun
    ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul (-Complex.I / (2 * lam)))
    (fun t ht => (right_formula lam q t ht.le).symm) measurableSet_Ioi

theorem phase_green_integrable {lam : ℂ} (hl : 0 < lam.im) (q : ℝ) :
    Integrable (fun t => physicalPhase q t * green lam t) := by
  have h := (phase_green_integrable_left hl q).union (phase_green_integrable_right hl q)
  simpa only [Iic_union_Ioi, integrableOn_univ] using h

theorem green_integrable {lam : ℂ} (hl : 0 < lam.im) : Integrable (green lam) := by
  simpa [physicalPhase] using phase_green_integrable hl 0

lemma lambda_add_real_ne_zero {lam : ℂ} (hl : 0 < lam.im) (q : ℝ) : lam + q ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.zero_im, add_zero] at hi
  linarith

lemma lambda_sub_real_ne_zero {lam : ℂ} (hl : 0 < lam.im) (q : ℝ) : lam - q ≠ 0 := by
  simpa using lambda_add_real_ne_zero hl (-q)

theorem physicalFourier_green {lam : ℂ} (hr : 0 < lam.re) (hi : 0 < lam.im) (q : ℝ) :
    physicalFourier (green lam) q = 1 / (lam^2 - (q : ℂ)^2) := by
  have hlam : lam ≠ 0 := by
    intro h
    simpa [h] using hr
  have hm := lambda_sub_real_ne_zero hi q
  have hp := lambda_add_real_ne_zero hi q
  have hd : lam^2 - (q : ℂ)^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hp hm
  have hleft : (∫ t : ℝ in Iic 0, physicalPhase q t * green lam t) =
      (-Complex.I / (2 * lam)) / (-Complex.I * (lam + q)) := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun t ht => left_formula lam q t ht),
      integral_const_mul, integral_exp_mul_complex_Iic (by simpa using hi)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div,
      div_eq_mul_inv, one_mul]
  have hright : (∫ t : ℝ in Ioi 0, physicalPhase q t * green lam t) =
      -(-Complex.I / (2 * lam)) / (Complex.I * (lam - q)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => right_formula lam q t ht.le),
      integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hi)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div,
      div_eq_mul_inv, one_mul]
    ring
  unfold physicalFourier
  rw [← intervalIntegral.integral_Iic_add_Ioi (phase_green_integrable_left hi q)
    (phase_green_integrable_right hi q), hleft, hright]
  field_simp [hlam, hm, hp, hd, Complex.I_ne_zero]
  ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem fourier_green {lam : ℂ} (hr : 0 < lam.re) (hi : 0 < lam.im) (xi : ℝ) :
    𝓕 (green lam) xi = 1 / (lam^2 - ((2 * Real.pi * xi : ℝ) : ℂ)^2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  convert physicalFourier_green hr hi (2 * Real.pi * xi) using 1
  unfold physicalFourier physicalPhase
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

theorem physicalFourier_regulated {E eps : ℝ} (hE : 0 < E) (heps : 0 < eps) (q : ℝ) :
    physicalFourier (green (regulatorRoot E eps)) q = resolvent E eps q := by
  rw [physicalFourier_green (regulatorRoot_re_pos hE eps) (regulatorRoot_im_pos hE heps),
    regulatorRoot_sq hE]
  unfold resolvent
  congr 1
  ring

lemma resolvent_denominator_ne_zero {E eps : ℝ} (heps : 0 < eps) (q : ℝ) :
    (E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_im, Complex.mul_re] at hi
  linarith

lemma resolvent_norm_bound {E eps : ℝ} (heps : 0 < eps) (q : ℝ) :
    ‖resolvent E eps q‖ ≤ (1 + (1 + E^2) / eps) * (1 + q^2)⁻¹ := by
  let d : ℂ := (E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (resolvent_denominator_ne_zero heps q)
  have hei : eps ≤ ‖d‖ := by
    simpa [d, pow_two, Complex.mul_re, Complex.mul_im, abs_of_pos heps]
      using Complex.abs_im_le_norm d
  have hre : q^2 - E^2 ≤ ‖d‖ := by
    have hr : d.re = E^2-q^2 := by
      simp [d, pow_two, Complex.mul_re, Complex.mul_im]
    have hh := (neg_le_abs d.re).trans (Complex.abs_re_le_norm d)
    rw [hr] at hh
    linarith
  have hb : 1 + q^2 ≤ (1 + (1 + E^2) / eps) * ‖d‖ := by
    have hconst : 1 + E^2 ≤ ((1 + E^2) / eps) * ‖d‖ := by
      calc
        1 + E^2 = ((1 + E^2) / eps) * eps := by field_simp [heps.ne']
        _ ≤ ((1 + E^2) / eps) * ‖d‖ :=
          mul_le_mul_of_nonneg_left hei (by positivity)
    linarith
  have hq : 0 < 1 + q^2 := by positivity
  have : 1 / ‖d‖ ≤ (1 + (1 + E^2) / eps) / (1 + q^2) := by
    apply (div_le_div_iff₀ hd hq).2
    simpa using hb
  simpa [resolvent, d, norm_div, div_eq_mul_inv] using this

theorem resolvent_integrable {E eps : ℝ} (heps : 0 < eps) : Integrable (resolvent E eps) := by
  have hc : Continuous (resolvent E eps) := by
    unfold resolvent
    have hd : Continuous (fun q : ℝ => (E : ℂ)^2-(q : ℂ)^2+Complex.I*eps) := by
      fun_prop
    exact continuous_const.div hd (resolvent_denominator_ne_zero heps)
  exact (integrable_inv_one_add_sq.const_mul (1 + (1 + E^2) / eps)).mono'
    hc.aestronglyMeasurable (ae_of_all _ (resolvent_norm_bound heps))

theorem source_q_integrable {E eps : ℝ} (heps : 0 < eps) (t : ℝ) :
    Integrable (fun q : ℝ => Complex.exp (Complex.I * (q : ℂ) * t) * resolvent E eps q) := by
  have hc : Continuous (resolvent E eps) := by
    unfold resolvent
    have hd : Continuous (fun q : ℝ => (E : ℂ)^2-(q : ℂ)^2+Complex.I*eps) := by
      fun_prop
    exact continuous_const.div hd (resolvent_denominator_ne_zero heps)
  refine (resolvent_integrable (E := E) heps).norm.mono' ?_ ?_
  · exact (show Continuous (fun q : ℝ =>
      Complex.exp (Complex.I * (q : ℂ) * t) * resolvent E eps q) by fun_prop).aestronglyMeasurable
  · apply ae_of_all
    intro q
    simp [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem regulated_fourier_integrable {E eps : ℝ} (hE : 0 < E) (heps : 0 < eps) :
    Integrable (𝓕 (green (regulatorRoot E eps))) := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h := (resolvent_integrable (E := E) heps).comp_mul_left' hp
  convert h using 1
  ext xi
  rw [fourier_green (regulatorRoot_re_pos hE eps) (regulatorRoot_im_pos hE heps),
    regulatorRoot_sq hE]
  unfold resolvent
  congr 1
  ring

/-- Actual L1 Fourier inversion, with every required integrability proved above. -/
theorem inverse_regulated_normalized {E eps : ℝ} (hE : 0 < E) (heps : 0 < eps) (t : ℝ) :
    (∫ xi : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * xi : ℝ) : ℂ) * t) *
      resolvent E eps (2 * Real.pi * xi)) = green (regulatorRoot E eps) t := by
  have hinv : 𝓕⁻ (𝓕 (green (regulatorRoot E eps))) t = green (regulatorRoot E eps) t :=
    (green_integrable (regulatorRoot_im_pos hE heps)).fourierInv_fourier_eq
      (regulated_fourier_integrable hE heps) (continuous_green _).continuousAt
  rw [Real.fourierInv_eq'] at hinv
  convert hinv using 1
  apply integral_congr_ae
  apply ae_of_all
  intro xi
  dsimp only
  rw [fourier_green (regulatorRoot_re_pos hE eps) (regulatorRoot_im_pos hE heps),
    regulatorRoot_sq hE]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  unfold resolvent
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    ring

/-- Exactly the source normalization dq/(2*pi), with exp(+i*q*t). -/
theorem inverse_regulated {E eps : ℝ} (hE : 0 < E) (heps : 0 < eps) (t : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * t) * resolvent E eps q) =
        green (regulatorRoot E eps) t := by
  have h := inverse_regulated_normalized hE heps t
  rw [Measure.integral_comp_mul_left
    (fun q : ℝ => Complex.exp (Complex.I * (q : ℂ) * t) * resolvent E eps q)
    (2 * Real.pi)] at h
  simpa only [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)),
    Complex.real_smul, Complex.ofReal_inv] using h

lemma green_norm_le {lam : ℂ} {E : ℝ} (hE : 0 < E)
    (hl : E ≤ ‖lam‖) (hi : 0 ≤ lam.im) (t : ℝ) :
    ‖green lam t‖ ≤ 1 / (2 * E) := by
  have hn : 0 < ‖lam‖ := lt_of_lt_of_le hE hl
  have hexp : Real.exp (-lam.im * |t|) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [abs_nonneg t]
  calc
    ‖green lam t‖ = Real.exp (-lam.im * |t|) / (2 * ‖lam‖) := by
      simp [green, norm_mul, norm_div, Complex.norm_exp, Complex.mul_re, Complex.mul_im] <;> ring
    _ ≤ 1 / (2 * ‖lam‖) := div_le_div_of_nonneg_right hexp (by positivity)
    _ ≤ 1 / (2 * E) := one_div_le_one_div_of_le (by positivity) (by linarith)

lemma regulated_green_norm_le {E eps : ℝ} (hE : 0 < E) (heps : 0 ≤ eps) (t : ℝ) :
    ‖green (regulatorRoot E eps) t‖ ≤ 1 / (2 * E) :=
  green_norm_le hE (regulatorRoot_norm_ge hE eps) (regulatorRoot_im_nonneg hE heps) t

lemma regulated_green_tendsto {E : ℝ} (hE : 0 < E) (t : ℝ) :
    Tendsto (fun eps => green (regulatorRoot E eps) t) (𝓝 0) (𝓝 (green E t)) := by
  have hn : (2 * (E : ℂ)) ≠ 0 := by exact_mod_cast (ne_of_gt (by linarith : 0 < 2 * E))
  have hc : ContinuousAt (fun lam : ℂ => green lam t) E := by
    unfold green
    fun_prop (disch := exact hn)
  exact hc.tendsto.comp (regulatorRoot_tendsto_zero hE)

def squareMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L))

instance squareMeasure_finite (L : ℝ) : IsFiniteMeasure (squareMeasure L) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) L)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  unfold squareMeasure
  infer_instance

lemma squareMeasure_mass {L : ℝ} (hL : 0 ≤ L) : (squareMeasure L).real univ = L^2 := by
  rw [← univ_prod_univ, squareMeasure, measureReal_prod_prod]
  simp [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal hL, pow_two]

/-- The external source phase is exp(i*gamma*(z-x)), while tau=x-z. -/
def squareIntegrand (gamma : ℝ) (lam : ℂ) (p : ℝ × ℝ) : ℂ :=
  physicalPhase gamma (p.1 - p.2) * green lam (p.1 - p.2)

def timeSymbol (L gamma : ℝ) (lam : ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, squareIntegrand gamma lam p ∂squareMeasure L

lemma continuous_squareIntegrand (gamma : ℝ) (lam : ℂ) :
    Continuous (squareIntegrand gamma lam) := by
  unfold squareIntegrand physicalPhase green
  fun_prop

lemma squareIntegrand_norm_le {E eps : ℝ} (hE : 0 < E) (heps : 0 ≤ eps)
    (gamma : ℝ) (p : ℝ × ℝ) :
    ‖squareIntegrand gamma (regulatorRoot E eps) p‖ ≤ 1 / (2 * E) := by
  simpa only [squareIntegrand, norm_mul, physicalPhase_norm, one_mul] using
    regulated_green_norm_le hE heps (p.1 - p.2)

theorem timeSymbol_norm_le {L E gamma eps : ℝ}
    (hL : 0 ≤ L) (hg : 0 < gamma) (hEg : gamma ≤ E) (heps : 0 ≤ eps) :
    ‖timeSymbol L gamma (regulatorRoot E eps)‖ ≤ L^2 / (2 * gamma) := by
  have hE := lt_of_lt_of_le hg hEg
  have hb : ∀ᵐ p ∂squareMeasure L,
      ‖squareIntegrand gamma (regulatorRoot E eps) p‖ ≤ 1 / (2 * gamma) := by
    apply ae_of_all
    intro p
    exact (squareIntegrand_norm_le hE heps gamma p).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  have h := norm_integral_le_of_norm_le_const hb
  calc
    ‖timeSymbol L gamma (regulatorRoot E eps)‖ ≤
        (1 / (2 * gamma)) * (squareMeasure L).real univ := h
    _ = L^2 / (2 * gamma) := by rw [squareMeasure_mass hL]; ring

theorem boundary_timeSymbol_norm_le {L E gamma : ℝ}
    (hL : 0 ≤ L) (hg : 0 < gamma) (hEg : gamma ≤ E) :
    ‖timeSymbol L gamma (E : ℂ)‖ ≤ L^2 / (2 * gamma) := by
  have hE := lt_of_lt_of_le hg hEg
  simpa only [regulatorRoot_zero hE] using
    timeSymbol_norm_le (eps := 0) hL hg hEg (by rfl : (0 : ℝ) ≤ 0)

theorem squareIntegrand_integrable {L E eps : ℝ} (hE : 0 < E) (heps : 0 ≤ eps)
    (gamma : ℝ) : Integrable (squareIntegrand gamma (regulatorRoot E eps)) (squareMeasure L) :=
  (integrable_const (1 / (2 * E))).mono'
    (continuous_squareIntegrand gamma _).aestronglyMeasurable
    (ae_of_all _ (squareIntegrand_norm_le hE heps gamma))

/-- The product-measure square is precisely the printed two finite time integrals. -/
theorem timeSymbol_eq_iterated {L E eps : ℝ} (hE : 0 < E) (heps : 0 ≤ eps) (gamma : ℝ) :
    timeSymbol L gamma (regulatorRoot E eps) =
      ∫ x : ℝ in Icc 0 L, ∫ z : ℝ in Icc 0 L,
        physicalPhase gamma (x-z) * green (regulatorRoot E eps) (x-z) := by
  exact integral_prod _ (squareIntegrand_integrable hE heps gamma)

/-- Finite-square Abel boundary value. The limit is taken from eps>0;
the common bound is integrable because the square, rather than the time line,
has finite measure. No uniform full-line tail estimate is used. -/
theorem timeSymbol_tendsto {L E gamma : ℝ} (hE : 0 < E) :
    Tendsto (fun eps => timeSymbol L gamma (regulatorRoot E eps))
      (𝓝[>] (0 : ℝ)) (𝓝 (timeSymbol L gamma (E : ℂ))) := by
  let F : ℝ → (ℝ × ℝ) → ℂ := fun eps => squareIntegrand gamma (regulatorRoot E eps)
  have hm : ∀ᶠ eps in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F eps) (squareMeasure L) := by
    exact Eventually.of_forall (fun eps => (continuous_squareIntegrand gamma _).aestronglyMeasurable)
  have hb : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂squareMeasure L, ‖F eps p‖ ≤ 1 / (2 * E) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact ae_of_all _ (squareIntegrand_norm_le hE heps.le gamma)
  have hp : ∀ᵐ p ∂squareMeasure L, Tendsto (fun eps => F eps p) (𝓝[>] (0 : ℝ))
      (𝓝 (squareIntegrand gamma (E : ℂ) p)) := by
    apply ae_of_all
    intro p
    exact tendsto_const_nhds.mul ((regulated_green_tendsto hE (p.1 - p.2)).mono_left inf_le_left)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / (2 * E))
    hm hb (integrable_const _) hp

/-- The actual source q0 inverse is identified before integration on the square. -/
theorem timeSymbol_eq_source_integral {L E gamma eps : ℝ}
    (hE : 0 < E) (heps : 0 < eps) :
    timeSymbol L gamma (regulatorRoot E eps) =
      ∫ p : ℝ × ℝ, physicalPhase gamma (p.1 - p.2) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ q : ℝ,
          Complex.exp (Complex.I * (q : ℂ) * (p.1 - p.2)) * resolvent E eps q)
        ∂squareMeasure L := by
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have hi := inverse_regulated hE heps (p.1-p.2)
  push_cast at hi
  simpa only [squareIntegrand, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    congrArg (fun z : ℂ => physicalPhase gamma (p.1-p.2) * z) hi.symm

/-- The epsilon-down-to-zero finite-square source integral, with exactly its
+i*epsilon denominator, source phases and dq/(2*pi) normalization. -/
theorem source_square_tendsto {L E gamma : ℝ} (hE : 0 < E) :
    Tendsto (fun eps => ∫ p : ℝ × ℝ, physicalPhase gamma (p.1 - p.2) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ q : ℝ,
          Complex.exp (Complex.I * (q : ℂ) * (p.1 - p.2)) * resolvent E eps q)
        ∂squareMeasure L)
      (𝓝[>] (0 : ℝ)) (𝓝 (timeSymbol L gamma (E : ℂ))) := by
  apply (timeSymbol_tendsto (L := L) (gamma := gamma) hE).congr'
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  exact timeSymbol_eq_source_integral hE heps

end SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Regulated


/-! P6224 SOURCE ONLY. Append after the Source/Kernel/Coulomb components of the
SAME FIRST FiniteTimeScalarAdapter owner. No accepted object/module is imported
under a rebuilt name. All proofs below remain uncompiled until ROOT integration.
The source +prescription q⁰ identification belongs to the separate Regulated component. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set
open scoped ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Counterexample

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

/-- The actual massive line on the actual normalized sharp sphere vertices. -/
def sourceLine {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) : ℂ :=
  Kernel.massiveLine gamma L hg hL
    (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j)

theorem norm_sourceLine_le {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) :
    ‖sourceLine centers hG hM hR hg hL i j‖ ≤
      9 * (G * M) ^ 2 * L ^ 2 / (2 * gamma * R ^ 2) := by
  have hu := Source.vertex_norm_bound centers hG hM hR i
  have hv := Source.vertex_norm_bound centers hG hM hR j
  have hp : ‖Source.vertex centers hG hM hR i‖ *
      ‖Source.vertex centers hG hM hR j‖ ≤ (3 * G * M / R) * (3 * G * M / R) :=
    mul_le_mul hu hv (norm_nonneg _) (by positivity)
  calc
    ‖sourceLine centers hG hM hR hg hL i j‖ ≤
        (L ^ 2 / (2 * gamma)) * ‖Source.vertex centers hG hM hR i‖ *
          ‖Source.vertex centers hG hM hR j‖ := Kernel.norm_massiveLine_le hg hL _ _
    _ ≤ (L ^ 2 / (2 * gamma)) * ((3 * G * M / R) * (3 * G * M / R)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp
        (show 0 ≤ L ^ 2 / (2 * gamma) by positivity)
    _ = _ := by field_simp [hg.ne', hR.ne']; ring

def eta (gamma L R d : ℝ) : ℝ := 54 * L * (d + 2 * R) / (gamma * R ^ 3)

/-- No Coulomb/vertex/line estimate is a premise: all three are called at actual data. -/
theorem source_suppression {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 < L)
    (i j : Fin 4) (hsep : 2 * R < dist (centers i) (centers j)) :
    ‖sourceLine centers hG hM hR hg hL.le i j‖ /
      (L * Coulomb.J G M R centers i j) ≤
        eta gamma L R (dist (centers i) (centers j)) := by
  have hJ := Coulomb.J_positive centers hG hM hR i j hsep
  have hlow := (Coulomb.J_bounds centers hG hM hR i j hsep).1
  have hplus : 0 < dist (centers i) (centers j) + 2 * R := by positivity
  have he : 0 ≤ eta gamma L R (dist (centers i) (centers j)) := by
    unfold eta
    positivity
  apply (div_le_iff₀ (mul_pos hL hJ)).mpr
  calc
    ‖sourceLine centers hG hM hR hg hL.le i j‖ ≤
        9 * (G * M) ^ 2 * L ^ 2 / (2 * gamma * R ^ 2) :=
      norm_sourceLine_le centers hG hM hR hg hL.le i j
    _ = eta gamma L R (dist (centers i) (centers j)) *
        (L * (Source.ballVolume R * (G * M) ^ 2 /
          (16 * Real.pi * R ^ 2 * (dist (centers i) (centers j) + 2 * R)))) := by
      unfold eta Source.ballVolume
      field_simp [hg.ne', hR.ne', Real.pi_pos.ne', hplus.ne']
      <;> ring
    _ ≤ eta gamma L R (dist (centers i) (centers j)) *
        (L * Coulomb.J G M R centers i j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hL.le) he

theorem source_relative_discrepancy {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 < L)
    (i j : Fin 4) (hsep : 2 * R < dist (centers i) (centers j)) :
    1 - eta gamma L R (dist (centers i) (centers j)) ≤
      ‖sourceLine centers hG hM hR hg hL.le i j -
        ((L * Coulomb.J G M R centers i j : ℝ) : ℂ)‖ /
          (L * Coulomb.J G M R centers i j) := by
  have hJ := Coulomb.J_positive centers hG hM hR i j hsep
  have hA : 0 < L * Coulomb.J G M R centers i j := mul_pos hL hJ
  have hb := (div_le_iff₀ hA).mp (source_suppression centers hG hM hR hg hL i j hsep)
  have hn : ‖((L * Coulomb.J G M R centers i j : ℝ) : ℂ)‖ =
      L * Coulomb.J G M R centers i j := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hr := norm_sub_norm_le ((L * Coulomb.J G M R centers i j : ℝ) : ℂ)
    (sourceLine centers hG hM hR hg hL.le i j)
  rw [hn, norm_sub_rev] at hr
  apply (le_div_iff₀ hA).mpr
  nlinarith

/- The actual collinear four centers, on coordinate0 of Euclidean3. -/

def axis (a : ℝ) : Source.Space := EuclideanSpace.single (0 : Fin 3) a

theorem axis_dist (a b : ℝ) : dist (axis a) (axis b) = |a - b| := by
  simp only [axis, EuclideanSpace.dist_single_same, Real.dist_eq]

def centerCoordinate (Delta d : ℝ) : Fin 4 → ℝ := ![0, Delta, Delta + d, 2 * Delta + d]
def collinearCenters (Delta d : ℝ) (i : Fin 4) : Source.Space := axis (centerCoordinate Delta d i)

private theorem coordinate_bounds {Delta d : ℝ} (hD : 0 ≤ Delta) (hd : 0 ≤ d)
    (i : Fin 4) : 0 ≤ centerCoordinate Delta d i ∧ centerCoordinate Delta d i ≤ 2 * Delta + d := by
  fin_cases i <;> constructor <;> norm_num [centerCoordinate] <;> linarith

theorem collinear_distance_upper {Delta d : ℝ} (hD : 0 ≤ Delta) (hd : 0 ≤ d)
    (i j : Fin 4) : dist (collinearCenters Delta d i) (collinearCenters Delta d j) ≤ 2 * Delta + d := by
  rw [collinearCenters, collinearCenters, axis_dist]
  have hi := coordinate_bounds hD hd i
  have hj := coordinate_bounds hD hd j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem coordinate_gap {Delta d : ℝ} (hd : 0 ≤ d) (hD : d ≤ Delta)
    (i j : Fin 4) (hij : i < j) :
    d ≤ centerCoordinate Delta d j - centerCoordinate Delta d i := by
  fin_cases i <;> fin_cases j <;>
    simp_all [centerCoordinate] <;> linarith

theorem collinear_distance_lower {Delta d : ℝ} (hd : 0 ≤ d) (hD : d ≤ Delta)
    (i j : Fin 4) (hij : i ≠ j) :
    d ≤ dist (collinearCenters Delta d i) (collinearCenters Delta d j) := by
  rw [collinearCenters, collinearCenters, axis_dist]
  rcases lt_or_gt_of_ne hij with h | h
  · have hg := coordinate_gap hd hD i j h
    exact hg.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (coordinate_gap hd hD j i h).trans (le_abs_self _)

/- Planck units G=hbar=c=1, retaining an arbitrary positive occupation N+1. -/

def occupation (N : ℕ) : ℝ := (N + 1 : ℕ)
def familyGamma (N : ℕ) (K : ℝ) : ℝ := 1 / (occupation N * K ^ 4)
def familyMass (N : ℕ) (K : ℝ) : ℝ := occupation N * familyGamma N K
def familyRadius (N : ℕ) (K : ℝ) : ℝ := occupation N * K ^ 12
def familyDelta (N : ℕ) (K : ℝ) : ℝ := K ^ 2 * familyRadius N K
def familySeparation (N : ℕ) (K : ℝ) : ℝ := K * familyRadius N K
def familyDuration (N : ℕ) (K : ℝ) : ℝ := K ^ 3 * familyRadius N K
def familyCenters (N : ℕ) (K : ℝ) : Fin 4 → Source.Space :=
  collinearCenters (familyDelta N K) (familySeparation N K)

theorem occupation_positive (N : ℕ) : 0 < occupation N := by
  unfold occupation
  exact_mod_cast Nat.succ_pos N

theorem family_positive (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) :
    0 < familyGamma N K ∧ 0 < familyMass N K ∧ 0 < familyRadius N K ∧
      0 < familyDuration N K := by
  have hn := occupation_positive N
  have hk : 0 < K := by linarith
  dsimp [familyGamma, familyMass, familyRadius, familyDuration]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

theorem family_scales (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) :
    familyGamma N K * familyRadius N K = K ^ 8 ∧
    familyGamma N K * familyDuration N K = K ^ 11 ∧
    familyDuration N K / (familyGamma N K * familyRadius N K ^ 2) = 1 / K ^ 5 := by
  have hn := (occupation_positive N).ne'
  have hk : K ≠ 0 := ne_of_gt (by linarith : 0 < K)
  dsimp [familyGamma, familyRadius, familyDuration]
  constructor
  · field_simp [hn, hk]
    <;> ring
  · constructor <;> field_simp [hn, hk] <;> ring

theorem family_weak_coupling (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) :
    familyMass N K / familyRadius N K = 1 / (occupation N * K ^ 16) ∧
      0 < familyMass N K / familyRadius N K ∧ familyMass N K / familyRadius N K < 1 := by
  have hn := occupation_positive N
  have hnone : 1 ≤ occupation N := by unfold occupation; exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hk : 0 < K := by linarith
  have hpow : K ≤ K ^ 16 := le_self_pow₀ (by linarith : 1 ≤ K) (by decide)
  have hprod : K ^ 16 ≤ occupation N * K ^ 16 := by
    nlinarith [mul_nonneg (show 0 ≤ occupation N - 1 by linarith) (pow_nonneg hk.le 16)]
  have hid : familyMass N K / familyRadius N K = 1 / (occupation N * K ^ 16) := by
    dsimp [familyMass, familyGamma, familyRadius]
    field_simp [hn.ne', hk.ne']
    <;> ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    positivity
  · rw [hid]
    apply (div_lt_one (by positivity : 0 < occupation N * K ^ 16)).mpr
    nlinarith

/-- Literal positive Eq79 square-root amplitude in units G=hbar=c=1. -/
def claimedAmplitude (N : ℕ) (K : ℝ) : ℝ :=
  (6 / 25 : ℝ) * (familyGamma N K) ^ 2 * (familyMass N K) ^ 3 *
    familyRadius N K * familyDuration N K / familySeparation N K

theorem family_claimed_amplitude (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) :
    claimedAmplitude N K = 6 / (25 * occupation N * K ^ 6) ∧
      0 < claimedAmplitude N K ∧ claimedAmplitude N K < 1 := by
  have hn := occupation_positive N
  have hnone : 1 ≤ occupation N := by unfold occupation; exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hk : 0 < K := by linarith
  have hpow : K ≤ K ^ 6 := le_self_pow₀ (by linarith : 1 ≤ K) (by decide)
  have hprod : K ^ 6 ≤ occupation N * K ^ 6 := by
    nlinarith [mul_nonneg (show 0 ≤ occupation N - 1 by linarith) (pow_nonneg hk.le 6)]
  have hid : claimedAmplitude N K = 6 / (25 * occupation N * K ^ 6) := by
    dsimp [claimedAmplitude, familyGamma, familyMass, familyRadius,
      familyDuration, familySeparation]
    field_simp [hn.ne', hk.ne']
    <;> ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    positivity
  · rw [hid]
    apply (div_lt_one (by positivity : 0 < 25 * occupation N * K ^ 6)).mpr
    nlinarith

theorem family_separated (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) (i j : Fin 4) (hij : i ≠ j) :
    2 * familyRadius N K < dist (familyCenters N K i) (familyCenters N K j) := by
  have hR := (family_positive N hK).2.2.1
  have hk : 0 < K := by linarith
  have hD : familySeparation N K ≤ familyDelta N K := by
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by linarith : 1 ≤ K) (by decide : (2 : ℕ) ≠ 0)) hR.le
  have hg := collinear_distance_lower (show 0 ≤ familySeparation N K by
      dsimp [familySeparation]; positivity) hD i j hij
  have hsmall : 2 * familyRadius N K < familySeparation N K := by
    exact mul_lt_mul_of_pos_right (show (2 : ℝ) < K by linarith) hR
  exact hsmall.trans_le hg

theorem family_balls_disjoint (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (Metric.ball (familyCenters N K i) (familyRadius N K))
      (Metric.ball (familyCenters N K j) (familyRadius N K)) := by
  apply Metric.ball_disjoint_ball
  have h := family_separated N hK i j hij
  linarith

theorem family_timelike (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) (i j : Fin 4) :
    dist (familyCenters N K i) (familyCenters N K j) + 2 * familyRadius N K <
      familyDuration N K := by
  have hR := (family_positive N hK).2.2.1
  have hk : 0 < K := by linarith
  have hd := collinear_distance_upper
    (show 0 ≤ familyDelta N K by dsimp [familyDelta]; positivity)
    (show 0 ≤ familySeparation N K by dsimp [familySeparation]; positivity) i j
  have hp : 2 * K ^ 2 + K + 2 < K ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ K - 4 by linarith) (sq_nonneg K), sq_nonneg (K - 2)]
  have ht := mul_lt_mul_of_pos_right hp hR
  dsimp [familyCenters] at *
  dsimp [familyDelta, familySeparation, familyDuration] at *
  nlinarith

theorem family_eta_bound (N : ℕ) {K : ℝ} (hK : 1000 ≤ K) (i j : Fin 4) :
    eta (familyGamma N K) (familyDuration N K) (familyRadius N K)
      (dist (familyCenters N K i) (familyCenters N K j)) ≤ 162 / K ^ 3 := by
  have hp := family_positive N hK
  have hR := hp.2.2.1
  have hg := hp.1
  have hL := hp.2.2.2
  have hk : 0 < K := by linarith
  have hd := collinear_distance_upper
    (show 0 ≤ familyDelta N K by dsimp [familyDelta]; positivity)
    (show 0 ≤ familySeparation N K by dsimp [familySeparation]; positivity) i j
  have hpoly : K ^ 2 + K + 2 ≤ 2 * K ^ 2 := by nlinarith [sq_nonneg (K - 2)]
  have hnum : dist (familyCenters N K i) (familyCenters N K j) + 2 * familyRadius N K ≤
      3 * K ^ 2 * familyRadius N K := by
    have hmul := mul_le_mul_of_nonneg_right hpoly hp.2.2.1.le
    change dist (collinearCenters (familyDelta N K) (familySeparation N K) i)
      (collinearCenters (familyDelta N K) (familySeparation N K) j) + _ ≤ _
    dsimp [familyDelta, familySeparation] at hd ⊢
    nlinarith
  have hden : familyGamma N K * familyRadius N K ^ 3 = K ^ 8 * familyRadius N K ^ 2 := by
    calc
      _ = (familyGamma N K * familyRadius N K) * familyRadius N K ^ 2 := by ring
      _ = _ := by rw [(family_scales N hK).1]
  unfold eta
  calc
    _ ≤ 54 * familyDuration N K * (3 * K ^ 2 * familyRadius N K) /
        (familyGamma N K * familyRadius N K ^ 3) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
    _ = 162 / K ^ 3 := by
      rw [hden]
      dsimp [familyDuration]
      field_simp [hk.ne', hp.2.2.1.ne']
      <;> ring

/-- Final actual-source endpoint. Every positive occupation N+1 is retained.
The separate Regulated q⁰ bridge is still required for identification with AH Eq57. -/
theorem actual_family_relative_error (N : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) :
    let hp := family_positive N hK
    let centers := familyCenters N K
    let J := Coulomb.J 1 (familyMass N K) (familyRadius N K) centers i j
    0 < J ∧
      1 - 162 / K ^ 3 ≤
        ‖sourceLine (G := 1) centers (by norm_num) hp.2.1 hp.2.2.1 hp.1 hp.2.2.2.le i j -
          ((familyDuration N K * J : ℝ) : ℂ)‖ / (familyDuration N K * J) := by
  dsimp only
  have hp := family_positive N hK
  have hsep := family_separated N hK i j hij
  refine ⟨Coulomb.J_positive (G := 1) _ (by norm_num) hp.2.1 hp.2.2.1 i j hsep, ?_⟩
  have he := source_relative_discrepancy (familyCenters N K)
    (by norm_num : (0 : ℝ) < 1) hp.2.1 hp.2.2.1 hp.1 hp.2.2.2 i j hsep
  have hb := family_eta_bound N hK i j
  linarith

end SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Counterexample


/-!
P6225 SOURCE-ONLY FRAGMENT. Intended append after the owning source's
FiniteTimeScalarAdapter.{Source,Kernel,Coulomb,Regulated} namespaces.
No import of that final owner is used, to avoid a circular import.
No compiler or axiom checker has been run by this construction lane.

This fragment earns the spatial L2 pairing return from the actual +i*epsilon
q0 resolvent. The nested finite time integrals and q0 inverse are explicit.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.SourcePairing

/-- The literal q0 integral, with the source's inverse phase and dq0/(2*pi).
E is the actual relativistic spatial frequency, not a cutoff or surrogate. -/
def sourceTimeSymbol (gamma L eps : ℝ) (xi : Kernel.E) : ℂ :=
  ∫ t : ℝ in Icc 0 L, ∫ s : ℝ in Icc 0 L,
    Regulated.physicalPhase gamma (t-s) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ q0 : ℝ,
        Complex.exp (Complex.I * (q0 : ℂ) * (t-s)) *
          Regulated.resolvent (Kernel.massiveFrequency gamma xi) eps q0)

/-- The actual continuum spectral source pairing, with bra v and ket u. -/
def sourceAmplitude (gamma L eps : ℝ) (u v : Kernel.H) : ℂ :=
  ∫ xi : Kernel.E, sourceTimeSymbol gamma L eps xi *
    ⟪Kernel.fourier v xi, Kernel.fourier u xi⟫_ℂ

lemma massiveFrequency_pos {gamma : ℝ} (hg : 0 < gamma) (xi : Kernel.E) :
    0 < Kernel.massiveFrequency gamma xi :=
  lt_of_lt_of_le hg (Kernel.gamma_le_massiveFrequency hg xi)

theorem sourceQ0_integrable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (xi : Kernel.E) (tau : ℝ) :
    Integrable (fun q0 : ℝ => Complex.exp (Complex.I * (q0 : ℂ) * tau) *
      Regulated.resolvent (Kernel.massiveFrequency gamma xi) eps q0) :=
  Regulated.source_q_integrable heps tau

/-- The literal source integrand on the time square is integrable, independently
of its subsequent spatial pairing. The equality used is the proved q0 inversion. -/
theorem sourceSquare_integrable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) (xi : Kernel.E) :
    Integrable (fun p : ℝ × ℝ => Regulated.physicalPhase gamma (p.1-p.2) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ q0 : ℝ,
        Complex.exp (Complex.I * (q0 : ℂ) * (p.1-p.2)) *
          Regulated.resolvent (Kernel.massiveFrequency gamma xi) eps q0))
      (Regulated.squareMeasure L) := by
  have he := massiveFrequency_pos hg xi
  refine (Regulated.squareIntegrand_integrable (L := L) he heps.le gamma).congr ?_
  apply ae_of_all
  intro p
  have hi := Regulated.inverse_regulated he heps (p.1-p.2)
  push_cast at hi
  simpa only [Regulated.squareIntegrand, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    congrArg (fun z : ℂ => Regulated.physicalPhase gamma (p.1-p.2) * z) hi.symm

/-- No equality is asserted at epsilon=0 on the resolvent side. -/
theorem sourceTimeSymbol_eq_regulated {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) (xi : Kernel.E) :
    sourceTimeSymbol gamma L eps xi = Regulated.timeSymbol L gamma
      (Regulated.regulatorRoot (Kernel.massiveFrequency gamma xi) eps) := by
  have he := massiveFrequency_pos hg xi
  rw [Regulated.timeSymbol_eq_iterated he heps.le gamma]
  unfold sourceTimeSymbol
  apply integral_congr_ae
  apply ae_of_all
  intro t
  apply integral_congr_ae
  apply ae_of_all
  intro s
  have hi := Regulated.inverse_regulated he heps (t-s)
  push_cast at hi
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    congrArg (fun z : ℂ => Regulated.physicalPhase gamma (t-s) * z) hi

/-- Exact source phase comparison, including the coefficient -i/(2E).
The abs(s-t) equality is paid separately from the external phase equality. -/
lemma boundary_integrand_eq (gamma e s t : ℝ) :
    Regulated.physicalPhase gamma (t-s) * Regulated.green (e : ℂ) (t-s) =
      (-Complex.I / ((2 * e : ℝ) : ℂ)) * Kernel.timePhase gamma e s t := by
  have hp : -Complex.I * (gamma : ℂ) * ((t-s : ℝ) : ℂ) =
      ((gamma * (s-t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hk : Complex.I * (e : ℂ) * ((|t-s| : ℝ) : ℂ) =
      ((e * |s-t| : ℝ) : ℂ) * Complex.I := by
    rw [abs_sub_comm t s]
    push_cast
    ring
  unfold Regulated.physicalPhase Regulated.green Kernel.timePhase
  rw [hp, hk]
  push_cast
  ring

/-- Exact equality between the formerly separate finite-square definitions.
Fubini comes from Regulated.timeSymbol_eq_iterated, proved at epsilon=0;
the constant coefficient is moved through both integrals by integral_const_mul. -/
theorem boundary_timeSymbol_eq_massiveSymbol {gamma : ℝ} (hg : 0 < gamma)
    (L : ℝ) (xi : Kernel.E) :
    Regulated.timeSymbol L gamma (Kernel.massiveFrequency gamma xi : ℂ) =
      Kernel.massiveSymbol gamma L xi := by
  have he := massiveFrequency_pos hg xi
  have h := Regulated.timeSymbol_eq_iterated (L := L)
    (E := Kernel.massiveFrequency gamma xi) (eps := 0) he (le_refl (0 : ℝ)) gamma
  rw [Regulated.regulatorRoot_zero he] at h
  rw [h]
  unfold Kernel.massiveSymbol Kernel.timeSquare
  simp_rw [boundary_integrand_eq, integral_const_mul]

/-- The regulator root is a continuous function of actual spatial frequency.
Its nonzero denominator follows from gamma>0, not from an extra smoothness input. -/
lemma continuous_spatialRoot {gamma : ℝ} (hg : 0 < gamma) (eps : ℝ) :
    Continuous (fun xi : Kernel.E =>
      Regulated.regulatorRoot (Kernel.massiveFrequency gamma xi) eps) := by
  have hf : Continuous (Kernel.massiveFrequency gamma) := Kernel.continuous_massiveFrequency gamma
  have ha : Continuous (fun xi : Kernel.E =>
      Regulated.rootReal (Kernel.massiveFrequency gamma xi) eps) := by
    unfold Regulated.rootReal
    fun_prop
  have hn (xi : Kernel.E) :
      2 * Regulated.rootReal (Kernel.massiveFrequency gamma xi) eps ≠ 0 :=
    (mul_pos (by norm_num) (Regulated.rootReal_pos (massiveFrequency_pos hg xi) eps)).ne'
  have hb : Continuous (fun xi : Kernel.E =>
      Regulated.rootImag (Kernel.massiveFrequency gamma xi) eps) :=
    continuous_const.div (continuous_const.mul ha) hn
  change Continuous (fun xi : Kernel.E =>
    (Regulated.rootReal (Kernel.massiveFrequency gamma xi) eps : ℂ) +
      Complex.I * (Regulated.rootImag (Kernel.massiveFrequency gamma xi) eps : ℂ))
  exact (Complex.continuous_ofReal.comp ha).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hb))

/-- Joint measurability of the time kernel on actual spatial frequency times
the time square, with no measurability premise on the sought source amplitude. -/
lemma continuous_spatialSquareIntegrand {gamma : ℝ} (hg : 0 < gamma) (eps : ℝ) :
    Continuous (fun p : Kernel.E × (ℝ × ℝ) =>
      Regulated.squareIntegrand gamma
        (Regulated.regulatorRoot (Kernel.massiveFrequency gamma p.1) eps) p.2) := by
  have hr := continuous_spatialRoot hg eps
  have hn (xi : Kernel.E) :
      (2 : ℂ) * Regulated.regulatorRoot (Kernel.massiveFrequency gamma xi) eps ≠ 0 :=
    mul_ne_zero (by norm_num)
      (Regulated.regulatorRoot_ne_zero (massiveFrequency_pos hg xi) eps)
  have hc : Continuous (fun xi : Kernel.E =>
      -Complex.I / (2 * Regulated.regulatorRoot (Kernel.massiveFrequency gamma xi) eps)) :=
    continuous_const.div (continuous_const.mul hr) hn
  have hp : Continuous (fun p : Kernel.E × (ℝ × ℝ) =>
      Regulated.physicalPhase gamma (p.2.1-p.2.2)) := by
    unfold Regulated.physicalPhase
    fun_prop
  have hx : Continuous (fun p : Kernel.E × (ℝ × ℝ) =>
      Complex.exp (Complex.I *
        Regulated.regulatorRoot (Kernel.massiveFrequency gamma p.1) eps *
          ((|p.2.1-p.2.2| : ℝ) : ℂ))) := by
    have ht : Continuous (fun p : Kernel.E × (ℝ × ℝ) => |p.2.1-p.2.2|) :=
      (continuous_snd.fst.sub continuous_snd.snd).abs
    exact Complex.continuous_exp.comp ((continuous_const.mul (hr.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp ht))
  exact hp.mul ((hc.comp continuous_fst).mul hx)

lemma regulatedSymbol_aestronglyMeasurable {gamma : ℝ} (hg : 0 < gamma)
    (L eps : ℝ) : AEStronglyMeasurable
      (fun xi : Kernel.E => Regulated.timeSymbol L gamma
        (Regulated.regulatorRoot (Kernel.massiveFrequency gamma xi) eps)) volume := by
  have hj : AEStronglyMeasurable (fun p : Kernel.E × (ℝ × ℝ) =>
      Regulated.squareIntegrand gamma
        (Regulated.regulatorRoot (Kernel.massiveFrequency gamma p.1) eps) p.2)
      ((volume : Measure Kernel.E).prod (Regulated.squareMeasure L)) :=
    (continuous_spatialSquareIntegrand hg eps).aestronglyMeasurable
  exact hj.integral_prod_right'

theorem sourceTimeSymbol_aestronglyMeasurable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) : AEStronglyMeasurable (sourceTimeSymbol gamma L eps) volume := by
  have heq : sourceTimeSymbol gamma L eps = (fun xi : Kernel.E =>
      Regulated.timeSymbol L gamma
        (Regulated.regulatorRoot (Kernel.massiveFrequency gamma xi) eps)) :=
    funext (sourceTimeSymbol_eq_regulated hg heps L)
  rw [heq]
  exact regulatedSymbol_aestronglyMeasurable hg L eps

theorem norm_sourceTimeSymbol_le {gamma L eps : ℝ} (hg : 0 < gamma)
    (hL : 0 ≤ L) (heps : 0 < eps) (xi : Kernel.E) :
    ‖sourceTimeSymbol gamma L eps xi‖ ≤ L^2 / (2 * gamma) := by
  rw [sourceTimeSymbol_eq_regulated hg heps]
  exact Regulated.timeSymbol_norm_le hL hg (Kernel.gamma_le_massiveFrequency hg xi) heps.le

/-- Every fixed actual spatial frequency has the prescribed finite-square boundary. -/
theorem sourceTimeSymbol_tendsto {gamma : ℝ} (hg : 0 < gamma)
    (L : ℝ) (xi : Kernel.E) :
    Tendsto (fun eps : ℝ => sourceTimeSymbol gamma L eps xi) (𝓝[>] (0 : ℝ))
      (𝓝 (Kernel.massiveSymbol gamma L xi)) := by
  have h := Regulated.timeSymbol_tendsto (L := L) (gamma := gamma) (massiveFrequency_pos hg xi)
  rw [boundary_timeSymbol_eq_massiveSymbol hg] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  exact (sourceTimeSymbol_eq_regulated hg heps L xi).symm

/-- The continuum source integrand is genuinely L1 for every epsilon>0.
No energy, pointwise regularity or support hypothesis is imposed on u or v. -/
theorem sourceAmplitude_integrable {gamma L eps : ℝ} (hg : 0 < gamma)
    (hL : 0 ≤ L) (heps : 0 < eps) (u v : Kernel.H) :
    Integrable (fun xi : Kernel.E => sourceTimeSymbol gamma L eps xi *
      ⟪Kernel.fourier v xi, Kernel.fourier u xi⟫_ℂ) volume := by
  have hi : Integrable (fun xi : Kernel.E =>
      ⟪Kernel.fourier v xi, Kernel.fourier u xi⟫_ℂ) volume :=
    L2.integrable_inner (Kernel.fourier v) (Kernel.fourier u)
  refine (hi.norm.const_mul (L^2 / (2 * gamma))).mono' ?_ ?_
  · exact (sourceTimeSymbol_aestronglyMeasurable hg heps L).mul hi.aestronglyMeasurable
  · exact ae_of_all _ (fun xi => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_sourceTimeSymbol_le hg hL heps xi) (norm_nonneg _))

/-- FINAL SPATIAL RETURN: the literal source q0/time-square amplitude tends to
the actual continuum L2 massiveLine. The uniform square bound is integrated
against the actual L1 Fourier inner product, and the return uses the already
constructed multiplier pairing rather than assuming it as data. -/
theorem sourceAmplitude_tendsto_massiveLine {gamma L : ℝ} (hg : 0 < gamma)
    (hL : 0 ≤ L) (u v : Kernel.H) :
    Tendsto (fun eps : ℝ => sourceAmplitude gamma L eps u v) (𝓝[>] (0 : ℝ))
      (𝓝 (Kernel.massiveLine gamma L hg hL u v)) := by
  let g : Kernel.E → ℂ := fun xi => ⟪Kernel.fourier v xi, Kernel.fourier u xi⟫_ℂ
  let C : ℝ := L^2 / (2 * gamma)
  have hgint : Integrable g volume := L2.integrable_inner (Kernel.fourier v) (Kernel.fourier u)
  have hm : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun xi : Kernel.E => sourceTimeSymbol gamma L eps xi * g xi) volume := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact (sourceTimeSymbol_aestronglyMeasurable hg heps L).mul hgint.aestronglyMeasurable
  have hb : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ xi ∂volume,
      ‖sourceTimeSymbol gamma L eps xi * g xi‖ ≤ C * ‖g xi‖ := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact ae_of_all _ (fun xi => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_sourceTimeSymbol_le hg hL heps xi) (norm_nonneg _))
  have hp : ∀ᵐ xi ∂volume, Tendsto
      (fun eps : ℝ => sourceTimeSymbol gamma L eps xi * g xi) (𝓝[>] (0 : ℝ))
      (𝓝 (Kernel.massiveSymbol gamma L xi * g xi)) :=
    ae_of_all _ (fun xi => (sourceTimeSymbol_tendsto hg L xi).mul_const (g xi))
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Kernel.E)) (fun xi => C * ‖g xi‖)
    (F := fun eps xi => sourceTimeSymbol gamma L eps xi * g xi)
    (f := fun xi => Kernel.massiveSymbol gamma L xi * g xi)
    hm hb (hgint.norm.const_mul C) hp
  rw [Kernel.massiveLine_eq_integral hg hL]
  exact hd

/-- The limit just identified satisfies the native continuum Hilbert bound. -/
theorem sourceAmplitude_limit_norm_le {gamma L : ℝ} (hg : 0 < gamma)
    (hL : 0 ≤ L) (u v : Kernel.H) :
    ‖Kernel.massiveLine gamma L hg hL u v‖ ≤
      (L^2 / (2 * gamma)) * ‖u‖ * ‖v‖ :=
  Kernel.norm_massiveLine_le hg hL u v

end SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.SourcePairing



namespace SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Counterexample

/-- Phase-independent discrepancy with the actual positive Coulomb line. -/
theorem source_phase_relative_discrepancy {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 < L)
    (i j : Fin 4) (hsep : 2 * R < dist (centers i) (centers j))
    (zeta : ℂ) (hzeta : ‖zeta‖ = 1) :
    1 - eta gamma L R (dist (centers i) (centers j)) ≤
      ‖sourceLine centers hG hM hR hg hL.le i j -
        zeta * ((L * Coulomb.J G M R centers i j : ℝ) : ℂ)‖ /
          (L * Coulomb.J G M R centers i j) := by
  have hJ := Coulomb.J_positive centers hG hM hR i j hsep
  have hA : 0 < L * Coulomb.J G M R centers i j := mul_pos hL hJ
  have hb := (div_le_iff₀ hA).mp (source_suppression centers hG hM hR hg hL i j hsep)
  have hn : ‖zeta * ((L * Coulomb.J G M R centers i j : ℝ) : ℂ)‖ =
      L * Coulomb.J G M R centers i j := by
    rw [norm_mul, hzeta, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hr := norm_sub_norm_le (zeta * ((L * Coulomb.J G M R centers i j : ℝ) : ℂ))
    (sourceLine centers hG hM hR hg hL.le i j)
  rw [hn, norm_sub_rev] at hr
  apply (le_div_iff₀ hA).mpr
  nlinarith

/-- The literal regulated q0/time/spatial source integral on actual sphere vertices. -/
def sphereAmplitude {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (gamma L eps : ℝ) (i j : Fin 4) : ℂ :=
  SourcePairing.sourceAmplitude gamma L eps
    (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j)

/-- The source integral returns to the very same line used by the counterexample. -/
theorem sphereAmplitude_tendsto_sourceLine {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) :
    Tendsto (fun eps : ℝ => sphereAmplitude centers hG hM hR gamma L eps i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (sourceLine centers hG hM hR hg hL i j)) :=
  SourcePairing.sourceAmplitude_tendsto_massiveLine hg hL _ _

/-- Full scalar return: an actual regulated source limit, positive Coulomb coefficient
and phase-independent order-one error on the constructed timelike family. -/
theorem actual_family_source_counterexample (N : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) (zeta : ℂ) (hzeta : ‖zeta‖ = 1) :
    let hp := family_positive N hK
    let centers := familyCenters N K
    let J := Coulomb.J 1 (familyMass N K) (familyRadius N K) centers i j
    ∃ I : ℂ,
      Tendsto (fun eps : ℝ => sphereAmplitude (G := 1) centers (by norm_num)
        hp.2.1 hp.2.2.1 (familyGamma N K) (familyDuration N K) eps i j)
        (𝓝[>] (0 : ℝ)) (𝓝 I) ∧
      0 < J ∧ 1 - 162 / K ^ 3 ≤
        ‖I - zeta * ((familyDuration N K * J : ℝ) : ℂ)‖ / (familyDuration N K * J) := by
  dsimp only
  have hp := family_positive N hK
  have hsep := family_separated N hK i j hij
  refine ⟨sourceLine (G := 1) (familyCenters N K) (by norm_num)
    hp.2.1 hp.2.2.1 hp.1 hp.2.2.2.le i j, ?_, ?_, ?_⟩
  · exact sphereAmplitude_tendsto_sourceLine _ _ _ _ _ _ _ _
  · exact Coulomb.J_positive (G := 1) _ (by norm_num) hp.2.1 hp.2.2.1 i j hsep
  · have he := source_phase_relative_discrepancy (familyCenters N K)
      (by norm_num : (0 : ℝ) < 1) hp.2.1 hp.2.2.1 hp.1 hp.2.2.2 i j hsep zeta hzeta
    have hb := family_eta_bound N hK i j
    linarith

end SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Counterexample

end
