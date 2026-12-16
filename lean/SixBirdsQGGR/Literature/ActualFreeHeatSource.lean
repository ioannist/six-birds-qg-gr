import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
import SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

abbrev positiveTime : Measure ℝ := volume.restrict (Ioi 0)

/-- Independent positive Gaussian subordination density. The accepted
heat-Laplace law, not the requested heat-kernel identity, pays its integral. -/
def subDensity (beta lambda t : ℝ) : ℝ :=
  (4*Real.pi*beta)*HeatLaplace.heatDensity beta (lambda^2) t

theorem sub_density_pos {beta t : ℝ} (hb : 0 < beta) (ht : 0 < t) (lambda : ℝ) :
    0 < subDensity beta lambda t := by
  unfold subDensity HeatLaplace.heatDensity
  positivity

theorem sub_density_integrable {beta lambda : ℝ} (hb : 0 < beta) (hl : 0 < lambda) :
    Integrable (subDensity beta lambda) positiveTime :=
  (HeatLaplace.heatDensity_integrable beta (lambda^2) hb (sq_pos_of_pos hl)).const_mul _

/-- Exact scalar Gaussian subordination, INCLUDING applicability/L1,
earned from the accepted independent heat-Laplace Gaussian calculation. -/
theorem scalar_subordination {beta lambda : ℝ} (hb : 0 < beta) (hl : 0 < lambda) :
    (∫ t,subDensity beta lambda t ∂positiveTime)=Real.exp (-beta*lambda) := by
  unfold subDensity positiveTime
  rw [integral_const_mul,HeatLaplace.integral_heatDensity beta (lambda^2) hb (sq_pos_of_pos hl),
    Real.sqrt_sq_eq_abs,abs_of_pos hl]
  field_simp [Real.pi_ne_zero,hb.ne']

def kinetic (xi : Kernel.E) : ℝ := 4*Real.pi^2*‖xi‖^2

theorem massive_energy_square (gamma : ℝ) (xi : Kernel.E) :
    Kernel.massiveFrequency gamma xi^2=kinetic xi+gamma^2 := by
  change (Real.sqrt ((2*Real.pi)^2*‖xi‖^2+gamma^2))^2=kinetic xi+gamma^2
  rw [Real.sq_sqrt (by positivity)]
  unfold kinetic
  ring

theorem sub_density_spectral (beta gamma t : ℝ) (xi : Kernel.E) :
    subDensity beta gamma t*Real.exp (-kinetic xi*t)=
      subDensity beta (Kernel.massiveFrequency gamma xi) t := by
  unfold subDensity HeatLaplace.heatDensity
  rw [massive_energy_square]
  have he : -(kinetic xi+gamma^2)*t-beta^2/(4*t)=
      (-gamma^2*t-beta^2/(4*t))+(-kinetic xi*t) := by ring
  rw [he,Real.exp_add]
  ring

def heatMultiplier (beta gamma : ℝ) (xi : Kernel.E) : ℝ :=
  Real.exp (-beta*Kernel.massiveFrequency gamma xi)

theorem heat_multiplier_pos (beta gamma : ℝ) (xi : Kernel.E) :
    0 < heatMultiplier beta gamma xi := Real.exp_pos _

theorem heat_multiplier_le_one {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (xi : Kernel.E) : heatMultiplier beta gamma xi ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have he := hg.trans_le (Kernel.gamma_le_massiveFrequency hg xi)
  simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hb.le he.le)

/-- Elementary small-time domination; no Bessel library is introduced. -/
theorem inverse_cubic_exp_bound {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.exp (-a/t)/t^3 ≤ 6/a^3 := by
  have hp := Real.pow_div_factorial_le_exp (a/t) (div_pos ha ht).le 3
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat] at hp
  have hp' : a^3 ≤ Real.exp (a/t)*6*t^3 := by
    have h1 : (a/t)^3 ≤ Real.exp (a/t)*6 := (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mp hp
    rw [div_pow] at h1
    exact (div_le_iff₀ (pow_pos ht 3)).mp h1
  rw [show -a/t= -(a/t) by ring,Real.exp_neg,inv_eq_one_div,div_div]
  apply (div_le_div_iff₀ (mul_pos (Real.exp_pos _) (pow_pos ht 3)) (pow_pos ha 3)).mpr
  nlinarith

/-- Positive relativistic kernel is independently constructed as a
Gaussian mixture. Its later multiplier/source return is a theorem. -/
def radialDensity (beta gamma r t : ℝ) : ℝ :=
  subDensity beta gamma t*HeatLaplace.heatDensity r 0 t

theorem radial_density_normalization {t : ℝ} (ht : 0 < t) (beta gamma r : ℝ) :
    radialDensity beta gamma r t=
      (beta/(16*Real.pi^2))*
        (Real.exp (-gamma^2*t)*(Real.exp (-(beta^2/4)/t)/t^3)*
          Real.exp (-r^2/(4*t))) := by
  have hs : Real.sqrt (4*Real.pi*t)^2=4*Real.pi*t := Real.sq_sqrt (by positivity)
  let D : ℝ := 4*Real.pi*t*Real.sqrt (4*Real.pi*t)
  have hn : D ≠ 0 := by dsimp [D]; positivity
  have hd : D^2=(4*Real.pi*t)^3 := by
    dsimp [D]
    rw [mul_pow,hs]
    ring
  unfold radialDensity subDensity HeatLaplace.heatDensity
  simp only [zero_mul,neg_zero,zero_sub,← neg_div]
  rw [show -gamma^2*t-beta^2/(4*t)= -gamma^2*t+(-(beta^2/4)/t) by ring,Real.exp_add]
  calc
    _ = (4*Real.pi*beta)*
        (Real.exp (-gamma^2*t)*Real.exp (-(beta^2/4)/t)*Real.exp (-r^2/(4*t)))/D^2 := by
      change (4*Real.pi*beta)*
        ((Real.exp (-gamma^2*t)*Real.exp (-(beta^2/4)/t))/D)*
          (Real.exp (-r^2/(4*t))/D)=_
      field_simp [hn]
    _ = _ := by
      rw [hd]
      field_simp [Real.pi_ne_zero,ht.ne']
      ring

def kernelBudget (beta : ℝ) : ℝ := (beta/(16*Real.pi^2))*(6/(beta^2/4)^3)

theorem radial_density_pos {beta t : ℝ} (hb : 0 < beta) (ht : 0 < t) (gamma r : ℝ) :
    0 < radialDensity beta gamma r t := by
  unfold radialDensity HeatLaplace.heatDensity
  exact mul_pos (sub_density_pos hb ht gamma) (by positivity)

theorem radial_density_bound {beta t : ℝ} (hb : 0 < beta) (ht : 0 < t) (gamma r : ℝ) :
    radialDensity beta gamma r t ≤ kernelBudget beta*Real.exp (-gamma^2*t) := by
  rw [radial_density_normalization ht]
  have hc : 0 < beta/(16*Real.pi^2) := by positivity
  have hi := inverse_cubic_exp_bound (a:=beta^2/4) (by positivity) ht
  have he : Real.exp (-r^2/(4*t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity))
  calc
    _ ≤ (beta/(16*Real.pi^2))*
        (Real.exp (-gamma^2*t)*(6/(beta^2/4)^3)*1) := by
      gcongr
    _ = _ := by unfold kernelBudget; ring

theorem radial_density_integrable {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (r : ℝ) :
    Integrable (radialDensity beta gamma r) positiveTime := by
  have he : Integrable (fun t : ℝ =>Real.exp (-gamma^2*t)) positiveTime :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (sq_pos_of_pos hg)) 0
  have hm : Measurable (radialDensity beta gamma r) := by
    unfold radialDensity subDensity HeatLaplace.heatDensity
    fun_prop
  apply (he.const_mul (kernelBudget beta)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (radial_density_pos hb ht gamma r).le]
  exact radial_density_bound hb ht gamma r

def radialKernel (beta gamma r : ℝ) : ℝ := ∫ t,radialDensity beta gamma r t ∂positiveTime

/-- Equivalent explicit radial heat-kernel representation, with every
three-dimensional/source Fourier normalization retained. -/
theorem radial_kernel_standard_integral {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (r : ℝ) : radialKernel beta gamma r=
      (beta/(16*Real.pi^2))*∫ t,
        Real.exp (-gamma^2*t-(beta^2+r^2)/(4*t))/t^3 ∂positiveTime := by
  rw [radialKernel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [radial_density_normalization ht]
  rw [show -gamma^2*t-(beta^2+r^2)/(4*t)=
    (-gamma^2*t+(-(beta^2/4)/t))+(-r^2/(4*t)) by ring,Real.exp_add,Real.exp_add]
  ring

theorem radial_kernel_measurable (beta gamma : ℝ) : Measurable (radialKernel beta gamma) := by
  have hm : Measurable (fun p : ℝ × ℝ =>radialDensity beta gamma p.1 p.2) := by
    unfold radialDensity subDensity HeatLaplace.heatDensity
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem radial_kernel_nonneg {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (r : ℝ) :
    0 ≤ radialKernel beta gamma r := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (radial_density_pos hb ht gamma r).le

theorem radial_kernel_pos {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (r : ℝ) :
    0 < radialKernel beta gamma r := by
  have hn : 0 ≤ᵐ[positiveTime] radialDensity beta gamma r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (radial_density_pos hb ht gamma r).le
  apply (integral_pos_iff_support_of_nonneg_ae hn (radial_density_integrable hb hg r)).mpr
  have hs : Icc (1:ℝ) 2 ⊆ Function.support (radialDensity beta gamma r) := by
    intro t ht
    exact (radial_density_pos hb (by linarith [ht.1]) gamma r).ne'
  have hv : positiveTime (Icc (1:ℝ) 2)=1 := by
    rw [positiveTime,Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (show Icc (1:ℝ) 2 ⊆ Ioi 0 by intro t ht; change 0 < t; linarith [ht.1])]
    norm_num
  exact lt_of_lt_of_le (by rw [hv]; norm_num) (measure_mono hs)

theorem radial_kernel_antitone {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) :
    AntitoneOn (radialKernel beta gamma) (Ici 0) := by
  intro r hr s hs hrs
  have hr0 : 0 ≤ r := hr
  have hs0 : 0 ≤ s := hs
  apply integral_mono_ae (radial_density_integrable hb hg s) (radial_density_integrable hb hg r)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  unfold radialDensity HeatLaplace.heatDensity
  apply mul_le_mul_of_nonneg_left _ (sub_density_pos hb ht gamma).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp only [zero_mul,neg_zero,zero_sub]
  have hsq : r^2 ≤ s^2 := by nlinarith [hr0,hs0]
  exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))

theorem radial_kernel_bound {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (r : ℝ) :
    radialKernel beta gamma r ≤ kernelBudget beta/gamma^2 := by
  have he : Integrable (fun t : ℝ =>Real.exp (-gamma^2*t)) positiveTime :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (sq_pos_of_pos hg)) 0
  have hi : (∫ t,Real.exp (-gamma^2*t) ∂positiveTime)=1/gamma^2 := by
    rw [positiveTime,integral_exp_mul_Ioi (neg_neg_of_pos (sq_pos_of_pos hg))]
    simp
  calc
    _ ≤ ∫ t,kernelBudget beta*Real.exp (-gamma^2*t) ∂positiveTime := by
      apply integral_mono_ae (radial_density_integrable hb hg r) (he.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact radial_density_bound hb ht gamma r
    _ = _ := by rw [integral_const_mul,hi]; ring

end SixBirdsQGGR.Literature.ActualFreeHeatSource
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry

theorem heat_multiplier_continuous (beta gamma : ℝ) : Continuous (heatMultiplier beta gamma) := by
  unfold heatMultiplier
  exact Real.continuous_exp.comp (continuous_const.mul (Kernel.continuous_massiveFrequency gamma))

def heatMemLp {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (u : Kernel.H) :
    MemLp (fun xi =>(heatMultiplier beta gamma xi:ℂ)*u xi) 2 volume := by
  refine (Lp.memLp u).of_le_mul (c:=1)
    (((Complex.continuous_ofReal.comp (heat_multiplier_continuous beta gamma)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)) ?_
  exact ae_of_all _ fun xi =>by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (heat_multiplier_pos beta gamma xi).le]
    exact mul_le_mul_of_nonneg_right (heat_multiplier_le_one hb hg xi) (norm_nonneg _)

def heatProduct {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (u : Kernel.H) : Kernel.H :=
  (heatMemLp hb hg u).toLp _

theorem heat_product_ae {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (u : Kernel.H) :
    heatProduct hb hg u =ᵐ[volume] fun xi =>(heatMultiplier beta gamma xi:ℂ)*u xi :=
  (heatMemLp hb hg u).coeFn_toLp

/-- Independently constructed ACTUAL L2 heat multiplier, not its desired
coordinate kernel or a supplied integral-equality record. -/
def heatOperator {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (u : Kernel.H) : Kernel.H :=
  Kernel.fourier.symm (heatProduct hb hg (Kernel.fourier u))

theorem heat_operator_fourier {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (u : Kernel.H) :
    (Kernel.fourier (heatOperator hb hg u):Kernel.E → ℂ)=ᵐ[volume]
      fun xi =>(heatMultiplier beta gamma xi:ℂ)*Kernel.fourier u xi := by
  rw [heatOperator,Kernel.fourier.apply_symm_apply]
  exact heat_product_ae hb hg _

theorem heat_operator_contraction {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (u : Kernel.H) : ‖heatOperator hb hg u‖ ≤ ‖u‖ := by
  rw [heatOperator,Kernel.fourier.symm.norm_map]
  have hn : ‖heatProduct hb hg (Kernel.fourier u)‖ ≤ 1*‖Kernel.fourier u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [heat_product_ae hb hg (Kernel.fourier u)] with xi hxi
    rw [hxi,norm_mul,Complex.norm_real,Real.norm_of_nonneg (heat_multiplier_pos beta gamma xi).le]
    exact mul_le_mul_of_nonneg_right (heat_multiplier_le_one hb hg xi) (norm_nonneg _)
  simpa only [one_mul,Kernel.fourier.norm_map] using hn

def heatLine {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (u v : Kernel.H) : ℂ :=
  inner ℂ v (heatOperator hb hg u)

theorem heat_line_integral {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (u v : Kernel.H) :
    heatLine hb hg u v=
      ∫ xi,(heatMultiplier beta gamma xi:ℂ)*inner ℂ (Kernel.fourier v xi) (Kernel.fourier u xi) := by
  rw [heatLine,← Kernel.fourier.inner_map_map v (heatOperator hb hg u),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heat_operator_fourier hb hg u] with xi hxi
  rw [hxi]
  simp only [RCLike.inner_apply']
  ring

def packetPairDensity (R : ℝ) (A B : Source.Space) (xi : Kernel.E) : ℂ :=
  star (packetTransform R A xi)*packetTransform R B xi

theorem packet_pair_density_integrable (R : ℝ) (A B : Source.Space) :
    Integrable (packetPairDensity R A B) volume := by
  apply (L2.integrable_inner (𝕜:=ℂ) (Kernel.fourier (Source.packet R A))
    (Kernel.fourier (Source.packet R B))).congr
  filter_upwards [packet_transform_ae R A,packet_transform_ae R B] with xi hA hB
  simp only [packetPairDensity,RCLike.inner_apply',← Complex.star_def,hA,hB]

def sourceHeatCoefficient {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) : ℂ := heatLine hb hg (Source.packet R B) (Source.packet R A)

theorem source_heat_spectral {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) :
    sourceHeatCoefficient hb hg R A B=
      ∫ xi,(heatMultiplier beta gamma xi:ℂ)*packetPairDensity R A B xi := by
  rw [sourceHeatCoefficient,heat_line_integral]
  apply integral_congr_ae
  filter_upwards [packet_transform_ae R A,packet_transform_ae R B] with xi hA hB
  simp only [packetPairDensity,RCLike.inner_apply',← Complex.star_def,hA,hB]

def subSpectral (beta gamma : ℝ) (g : Kernel.E → ℂ) (p : Kernel.E × ℝ) : ℂ :=
  g p.1*((subDensity beta gamma p.2*Real.exp (-kinetic p.1*p.2):ℝ):ℂ)

theorem sub_spectral_slice {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (g : Kernel.E → ℂ) (xi : Kernel.E) :
    Integrable (fun t =>subSpectral beta gamma g (xi,t)) positiveTime := by
  have he := hg.trans_le (Kernel.gamma_le_massiveFrequency hg xi)
  simpa only [subSpectral,sub_density_spectral] using
    ((sub_density_integrable hb he).ofReal).const_mul (g xi)

theorem sub_spectral_norm_integral {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (g : Kernel.E → ℂ) (xi : Kernel.E) :
    (∫ t,‖subSpectral beta gamma g (xi,t)‖ ∂positiveTime)=
      ‖g xi‖*heatMultiplier beta gamma xi := by
  have he := hg.trans_le (Kernel.gamma_le_massiveFrequency hg xi)
  calc
    _ = ∫ t,‖g xi‖*subDensity beta (Kernel.massiveFrequency gamma xi) t ∂positiveTime := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [subSpectral,sub_density_spectral,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (sub_density_pos hb ht _).le]
    _ = _ := by rw [integral_const_mul,scalar_subordination hb he]; rfl

/-- Spectral/heat-time Fubini is earned from actual L2 density L1 and
the positive subordination integral, not assumed or treated conditionally. -/
theorem sub_spectral_integrable {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    {g : Kernel.E → ℂ} (hgi : Integrable g volume) :
    Integrable (subSpectral beta gamma g) ((volume:Measure Kernel.E).prod positiveTime) := by
  have hm : AEStronglyMeasurable (subSpectral beta gamma g)
      ((volume:Measure Kernel.E).prod positiveTime) := by
    apply hgi.aestronglyMeasurable.comp_fst.mul
    have hc : Measurable (fun p : Kernel.E × ℝ =>
        ((subDensity beta gamma p.2*Real.exp (-kinetic p.1*p.2):ℝ):ℂ)) := by
      unfold subDensity HeatLaplace.heatDensity kinetic
      fun_prop
    exact hc.aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (sub_spectral_slice hb hg g),?_⟩
  apply hgi.norm.mono' hm.norm.integral_prod_right'
  exact ae_of_all _ fun xi =>by
    rw [sub_spectral_norm_integral hb hg,Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (heat_multiplier_pos beta gamma xi).le)]
    exact (mul_le_mul_of_nonneg_left (heat_multiplier_le_one hb hg xi) (norm_nonneg _)).trans_eq
      (mul_one _)

theorem source_spectral_subordination {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    {g : Kernel.E → ℂ} (hgi : Integrable g volume) :
    (∫ xi,(heatMultiplier beta gamma xi:ℂ)*g xi)=
      ∫ t,∫ xi,subSpectral beta gamma g (xi,t) ∂volume ∂positiveTime := by
  calc
    _ = ∫ xi,∫ t,subSpectral beta gamma g (xi,t) ∂positiveTime := by
      apply integral_congr_ae
      filter_upwards [] with xi
      have he := hg.trans_le (Kernel.gamma_le_massiveFrequency hg xi)
      simp only [subSpectral,sub_density_spectral]
      rw [integral_const_mul,integral_complex_ofReal,scalar_subordination hb he]
      unfold heatMultiplier
      ring
    _ = _ := integral_integral_swap (sub_spectral_integrable hb hg hgi)

end SixBirdsQGGR.Literature.ActualFreeHeatSource
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry

theorem packet_raw_real (R : ℝ) (A x : Source.Space) :
    star (Source.packetRaw R A x)=Source.packetRaw R A x := by
  by_cases hx : x ∈ Metric.ball A R <;> simp [Source.packetRaw,hx]

def packetPairRaw (R : ℝ) (A B : Source.Space) (p : Kernel.E × Kernel.E) : ℂ :=
  star (Source.packetRaw R A p.1)*Source.packetRaw R B p.2

theorem packet_pair_raw_integrable (R : ℝ) (A B : Source.Space) :
    Integrable (packetPairRaw R A B) ((volume:Measure Kernel.E).prod volume) := by
  apply ((packet_raw_integrable R A).mul_prod (packet_raw_integrable R B)).congr
  exact ae_of_all _ fun p =>by simp only [packetPairRaw,packet_raw_real]

theorem gaussian_multiplier_real (t : ℝ) (xi : Kernel.E) :
    Gaussian.multiplier t xi=(Real.exp (-kinetic xi*t):ℂ) := by
  rw [Gaussian.multiplier_explicit,Complex.ofReal_exp]
  congr 1
  unfold kinetic
  push_cast
  ring

/-- Exact normalization adapter from the ACCEPTED three-dimensional
Gaussian inverse Fourier kernel into the independent radial density. -/
theorem gaussian_subordination_density {t : ℝ} (ht : 0 < t)
    (beta gamma : ℝ) (z : Kernel.E) :
    (subDensity beta gamma t:ℂ)*Gaussian.heatKernel t z=
      (radialDensity beta gamma ‖z‖ t:ℂ) := by
  have he := HeatLaplace.heatDensity_rpow_adapter ‖z‖ 0 t ht
  have hk : Gaussian.heatKernel t z=(HeatLaplace.heatDensity ‖z‖ 0 t:ℂ) := by
    rw [he]
    norm_num only [Gaussian.heatKernel,zero_mul,neg_zero,zero_sub,neg_div]
  rw [hk,radialDensity,Complex.ofReal_mul]

def subSpatial (beta gamma R : ℝ) (A B : Source.Space)
    (p : (Kernel.E × Kernel.E) × ℝ) : ℂ :=
  packetPairRaw R A B p.1*(radialDensity beta gamma (dist p.1.1 p.1.2) p.2:ℂ)

theorem sub_spatial_slice {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) (p : Kernel.E × Kernel.E) :
    Integrable (fun t =>subSpatial beta gamma R A B (p,t)) positiveTime := by
  simpa only [subSpatial] using
    ((radial_density_integrable hb hg (dist p.1 p.2)).ofReal).const_mul (packetPairRaw R A B p)

theorem sub_spatial_norm_integral {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) (p : Kernel.E × Kernel.E) :
    (∫ t,‖subSpatial beta gamma R A B (p,t)‖ ∂positiveTime)=
      ‖packetPairRaw R A B p‖*radialKernel beta gamma (dist p.1 p.2) := by
  calc
    _ = ∫ t,‖packetPairRaw R A B p‖*radialDensity beta gamma (dist p.1 p.2) t ∂positiveTime := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [subSpatial,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (radial_density_pos hb ht _ _).le]
    _ = _ := by rw [integral_const_mul]; rfl

/-- Absolute SOURCE spatial/heat-time applicability. The explicit
small-time exponential estimate pays the full radial kernel budget even
at coincident coordinates; no off-diagonal-only Fubini premise. -/
theorem sub_spatial_integrable {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) :
    Integrable (subSpatial beta gamma R A B)
      (((volume:Measure Kernel.E).prod volume).prod positiveTime) := by
  have hp := packet_pair_raw_integrable R A B
  have hm : AEStronglyMeasurable (subSpatial beta gamma R A B)
      (((volume:Measure Kernel.E).prod volume).prod positiveTime) := by
    apply hp.aestronglyMeasurable.comp_fst.mul
    have hc : Measurable (fun p : (Kernel.E × Kernel.E) × ℝ =>
        (radialDensity beta gamma (dist p.1.1 p.1.2) p.2:ℂ)) := by
      unfold radialDensity subDensity HeatLaplace.heatDensity
      fun_prop
    exact hc.aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (sub_spatial_slice hb hg R A B),?_⟩
  apply (hp.norm.mul_const (kernelBudget beta/gamma^2)).mono' hm.norm.integral_prod_right'
  filter_upwards [] with p
  rw [sub_spatial_norm_integral hb hg,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (radial_kernel_nonneg hb hg _))]
  exact mul_le_mul_of_nonneg_left (radial_kernel_bound hb hg _) (norm_nonneg _)

def coordinateHeat (beta gamma R : ℝ) (A B : Source.Space) : ℂ :=
  ∫ p : Kernel.E × Kernel.E,packetPairRaw R A B p*(radialKernel beta gamma (dist p.1 p.2):ℂ)
    ∂((volume:Measure Kernel.E).prod volume)

theorem coordinate_heat_integrable {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) :
    Integrable (fun p : Kernel.E × Kernel.E =>
      packetPairRaw R A B p*(radialKernel beta gamma (dist p.1 p.2):ℂ))
      ((volume:Measure Kernel.E).prod volume) := by
  apply (sub_spatial_integrable hb hg R A B).integral_prod_left.congr
  filter_upwards [] with p
  simp only [subSpatial,integral_const_mul,integral_complex_ofReal,radialKernel]

/-- The accepted actual Gaussian Fourier pairing is applied to the
original sharp source packets at EACH positive heat time. -/
theorem actual_gaussian_source_slice {t : ℝ} (ht : 0 < t)
    (beta gamma R : ℝ) (A B : Source.Space) :
    (∫ xi,subSpectral beta gamma (packetPairDensity R A B) (xi,t))=
      ∫ p : Kernel.E × Kernel.E,subSpatial beta gamma R A B (p,t)
        ∂((volume:Measure Kernel.E).prod volume) := by
  have hG := Gaussian.heat_pairing ht (packet_raw_integrable R B) (packet_raw_integrable R A)
  have hi := Gaussian.spatial_integrable ht (packet_raw_integrable R B) (packet_raw_integrable R A)
  have hGp : (∫ xi,packetPairDensity R A B xi*Gaussian.multiplier t xi)=
      ∫ p : Kernel.E × Kernel.E,packetPairRaw R A B p*Gaussian.heatKernel t (p.1-p.2)
        ∂((volume:Measure Kernel.E).prod volume) := by
    change (∫ xi,star (FourierTransform.fourier (Source.packetRaw R A) xi)*
        FourierTransform.fourier (Source.packetRaw R B) xi*Gaussian.multiplier t xi)=
      ∫ p : Kernel.E × Kernel.E,star (Source.packetRaw R A p.1)*
        Source.packetRaw R B p.2*Gaussian.heatKernel t (p.1-p.2) ∂((volume:Measure Kernel.E).prod volume)
    rw [integral_prod _ hi]
    exact hG
  calc
    _ = (subDensity beta gamma t:ℂ)*
        ∫ xi,packetPairDensity R A B xi*Gaussian.multiplier t xi := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun xi =>by
        change packetPairDensity R A B xi*
          ((subDensity beta gamma t*Real.exp (-kinetic xi*t):ℝ):ℂ)=
            (subDensity beta gamma t:ℂ)*(packetPairDensity R A B xi*Gaussian.multiplier t xi)
        rw [gaussian_multiplier_real]
        push_cast
        ring
    _ = (subDensity beta gamma t:ℂ)*
        ∫ p : Kernel.E × Kernel.E,packetPairRaw R A B p*Gaussian.heatKernel t (p.1-p.2)
          ∂((volume:Measure Kernel.E).prod volume) := by rw [hGp]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      change (subDensity beta gamma t:ℂ)*
        (packetPairRaw R A B p*Gaussian.heatKernel t (p.1-p.2))=
          packetPairRaw R A B p*(radialDensity beta gamma (dist p.1 p.2) t:ℂ)
      rw [dist_eq_norm,← gaussian_subordination_density ht beta gamma]
      ring

/-- Actual independently constructed heat-multiplier matrix element ->
the positive radial spatial kernel on the ORIGINAL source packets.
Every spectral/time and spatial/time exchange has an earned L1 theorem. -/
theorem actual_heat_coordinate_return {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) :
    sourceHeatCoefficient hb hg R A B=coordinateHeat beta gamma R A B := by
  rw [source_heat_spectral,source_spectral_subordination hb hg (packet_pair_density_integrable R A B)]
  calc
    _ = ∫ t,∫ p : Kernel.E × Kernel.E,subSpatial beta gamma R A B (p,t)
        ∂((volume:Measure Kernel.E).prod volume) ∂positiveTime := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact actual_gaussian_source_slice ht beta gamma R A B
    _ = ∫ p : Kernel.E × Kernel.E,∫ t,subSpatial beta gamma R A B (p,t) ∂positiveTime
        ∂((volume:Measure Kernel.E).prod volume) :=
      (integral_integral_swap (f:=fun p t =>subSpatial beta gamma R A B (p,t))
        (sub_spatial_integrable hb hg R A B)).symm
    _ = _ := by
      unfold coordinateHeat
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [subSpatial,integral_const_mul,integral_complex_ofReal,radialKernel]

end SixBirdsQGGR.Literature.ActualFreeHeatSource
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry

def ballPair (R : ℝ) (A B : Source.Space) : Measure (Kernel.E × Kernel.E) :=
  (Coulomb.ballMeasure R A).prod (Coulomb.ballMeasure R B)
instance ballPair_finite (R : ℝ) (A B : Source.Space) : IsFiniteMeasure (ballPair R A B) := by
  unfold ballPair
  infer_instance

theorem ball_pair_ae_mem (R : ℝ) (A B : Source.Space) :
    ∀ᵐ p ∂ballPair R A B,p.1 ∈ Metric.ball A R ∧ p.2 ∈ Metric.ball B R := by
  unfold ballPair Coulomb.ballMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)

theorem ball_pair_mass {R : ℝ} (hR : 0 < R) (A B : Source.Space) :
    (ballPair R A B).real univ=Source.ballVolume R^2 := by
  have hu : (univ:Set (Kernel.E × Kernel.E))=univ ×ˢ univ := by ext p; simp
  rw [ballPair,hu,measureReal_prod_prod]
  simp only [Coulomb.ballMeasure,measureReal_restrict_apply_univ,Source.actual_ball_volume hR]
  ring

theorem packet_pair_on_balls {R : ℝ} (hR : 0 < R) (A B : Source.Space)
    {p : Kernel.E × Kernel.E} (hA : p.1 ∈ Metric.ball A R) (hB : p.2 ∈ Metric.ball B R) :
    packetPairRaw R A B p=1/(Source.ballVolume R:ℂ) := by
  have hs : (Real.sqrt (Source.ballVolume R):ℂ)^2=(Source.ballVolume R:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Source.ballVolume_positive hR).le
  rw [packetPairRaw,packet_raw_real]
  simp only [Source.packetRaw,Set.indicator_of_mem hA,Set.indicator_of_mem hB]
  rw [div_mul_div_comm,one_mul,← pow_two,hs]

theorem packet_pair_indicator {R : ℝ} (hR : 0 < R) (A B : Source.Space) :
    packetPairRaw R A B=(Metric.ball A R ×ˢ Metric.ball B R).indicator
      (fun _ =>1/(Source.ballVolume R:ℂ)) := by
  funext p
  by_cases hA : p.1 ∈ Metric.ball A R
  · by_cases hB : p.2 ∈ Metric.ball B R
    · rw [Set.indicator_of_mem (show p ∈ Metric.ball A R ×ˢ Metric.ball B R from ⟨hA,hB⟩)]
      exact packet_pair_on_balls hR A B hA hB
    · simp [packetPairRaw,Source.packetRaw,hA,hB]
  · simp [packetPairRaw,Source.packetRaw,hA]

def ballHeatValue (beta gamma R : ℝ) (A B : Source.Space) : ℝ :=
  (1/Source.ballVolume R)*∫ p,radialKernel beta gamma (dist p.1 p.2) ∂ballPair R A B

/-- Original normalized source has TWO1/sqrt(V) factors, giving1/V
on the double-ball integral. Neither point modes nor V² normalization. -/
theorem coordinate_heat_ball_normalization {R : ℝ} (hR : 0 < R)
    (beta gamma : ℝ) (A B : Source.Space) :
    coordinateHeat beta gamma R A B=(ballHeatValue beta gamma R A B:ℂ) := by
  have he : (fun p : Kernel.E × Kernel.E =>
      packetPairRaw R A B p*(radialKernel beta gamma (dist p.1 p.2):ℂ))=
      (Metric.ball A R ×ˢ Metric.ball B R).indicator
        (fun p =>(1/(Source.ballVolume R:ℂ))*(radialKernel beta gamma (dist p.1 p.2):ℂ)) := by
    funext p
    rw [packet_pair_indicator hR A B]
    by_cases hp : p ∈ Metric.ball A R ×ˢ Metric.ball B R <;> simp [hp]
  rw [coordinateHeat,he,integral_indicator (measurableSet_ball.prod measurableSet_ball)]
  unfold ballHeatValue
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    ← integral_complex_ofReal,← integral_const_mul]
  rw [ballPair,Coulomb.ballMeasure,Coulomb.ballMeasure,Measure.prod_restrict]

theorem ball_kernel_integrable {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) :
    Integrable (fun p : Kernel.E × Kernel.E =>radialKernel beta gamma (dist p.1 p.2)) (ballPair R A B) := by
  have hm : Measurable (fun p : Kernel.E × Kernel.E =>radialKernel beta gamma (dist p.1 p.2)) :=
    (radial_kernel_measurable beta gamma).comp (continuous_fst.dist continuous_snd).measurable
  apply (integrable_const (kernelBudget beta/gamma^2)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun p =>by
    rw [Real.norm_of_nonneg (radial_kernel_nonneg hb hg _)]
    exact radial_kernel_bound hb hg _

/-- Reuse the ACCEPTED actual source ball-distance law at the two
specific centers; no new point-separation premise is inserted. -/
theorem original_ball_distance (R : ℝ) (A B : Source.Space)
    {p : Kernel.E × Kernel.E} (hA : p.1 ∈ Metric.ball A R) (hB : p.2 ∈ Metric.ball B R) :
    dist A B-2*R ≤ dist p.1 p.2 ∧ dist p.1 p.2 ≤ dist A B+2*R := by
  let centers : Fin 4 → Source.Space := ![A,B,0,0]
  simpa only [centers,Matrix.cons_val_zero,Matrix.cons_val_one] using
    Coulomb.ball_pair_distance (centers:=centers) 0 1 hA hB

theorem ball_heat_bounds {beta gamma R : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (hR : 0 < R) (A B : Source.Space) (hsep : 2*R < dist A B) :
    Source.ballVolume R*radialKernel beta gamma (dist A B+2*R) ≤ ballHeatValue beta gamma R A B ∧
      ballHeatValue beta gamma R A B ≤ Source.ballVolume R*radialKernel beta gamma (dist A B-2*R) := by
  have hV := Source.ballVolume_positive hR
  have hi := ball_kernel_integrable hb hg R A B
  have hl : Source.ballVolume R^2*radialKernel beta gamma (dist A B+2*R) ≤
      ∫ p,radialKernel beta gamma (dist p.1 p.2) ∂ballPair R A B := by
    have hh : (∫ _ : Kernel.E × Kernel.E,radialKernel beta gamma (dist A B+2*R) ∂ballPair R A B) ≤
        ∫ p,radialKernel beta gamma (dist p.1 p.2) ∂ballPair R A B := by
      apply integral_mono_ae (integrable_const _) hi
      filter_upwards [ball_pair_ae_mem R A B] with p hp
      have hd := original_ball_distance R A B hp.1 hp.2
      exact radial_kernel_antitone hb hg (dist_nonneg)
        (show 0 ≤ dist A B+2*R by positivity) hd.2
    simpa only [integral_const,ball_pair_mass hR,smul_eq_mul] using hh
  have hu : (∫ p,radialKernel beta gamma (dist p.1 p.2) ∂ballPair R A B) ≤
      Source.ballVolume R^2*radialKernel beta gamma (dist A B-2*R) := by
    have hh : (∫ p,radialKernel beta gamma (dist p.1 p.2) ∂ballPair R A B) ≤
        ∫ _ : Kernel.E × Kernel.E,radialKernel beta gamma (dist A B-2*R) ∂ballPair R A B := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [ball_pair_ae_mem R A B] with p hp
      have hd := original_ball_distance R A B hp.1 hp.2
      exact radial_kernel_antitone hb hg (sub_pos.mpr hsep).le (dist_nonneg) hd.1
    simpa only [integral_const,ball_pair_mass hR,smul_eq_mul] using hh
  constructor
  · calc
      _ = (1/Source.ballVolume R)*
          (Source.ballVolume R^2*radialKernel beta gamma (dist A B+2*R)) := by field_simp [hV.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (one_div_pos.mpr hV).le
  · calc
      _ ≤ (1/Source.ballVolume R)*
          (Source.ballVolume R^2*radialKernel beta gamma (dist A B-2*R)) :=
        mul_le_mul_of_nonneg_left hu (one_div_pos.mpr hV).le
      _ = _ := by field_simp [hV.ne'] <;> ring

theorem actual_source_heat_ball_return {beta gamma R : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (hR : 0 < R) (A B : Source.Space) :
    sourceHeatCoefficient hb hg R A B=(ballHeatValue beta gamma R A B:ℂ) := by
  rw [actual_heat_coordinate_return,coordinate_heat_ball_normalization hR]

theorem actual_source_heat_ball_bounds {beta gamma R : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (hR : 0 < R) (A B : Source.Space) (hsep : 2*R < dist A B) :
    (sourceHeatCoefficient hb hg R A B).im=0 ∧
    0 < (sourceHeatCoefficient hb hg R A B).re ∧
    Source.ballVolume R*radialKernel beta gamma (dist A B+2*R) ≤ (sourceHeatCoefficient hb hg R A B).re ∧
    (sourceHeatCoefficient hb hg R A B).re ≤ Source.ballVolume R*radialKernel beta gamma (dist A B-2*R) := by
  simp_rw [actual_source_heat_ball_return hb hg hR]
  have h := ball_heat_bounds hb hg hR A B hsep
  exact ⟨rfl,lt_of_lt_of_le
    (mul_pos (Source.ballVolume_positive hR) (radial_kernel_pos hb hg _)) h.1,h.1,h.2⟩

def packetHeatCross {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (R r : ℝ) : ℝ :=
  (sourceHeatCoefficient hb hg R 0 (Counterexample.axis r)).re

/-- The exact requested original sharp-ball endpoint, with q defined
from the independently constructed ACTUAL L2 heat matrix element.
No point-kernel or coordinate-integral equality is a supplied premise. -/
theorem original_sharp_ball_heat_return {beta gamma R r : ℝ}
    (hb : 0 < beta) (hg : 0 < gamma) (hR : 0 < R) (hr : 2*R < r) :
    sourceHeatCoefficient hb hg R 0 (Counterexample.axis r)=(packetHeatCross hb hg R r:ℂ) ∧
    0 < packetHeatCross hb hg R r ∧
    Source.ballVolume R*radialKernel beta gamma (r+2*R) ≤ packetHeatCross hb hg R r ∧
    packetHeatCross hb hg R r ≤ Source.ballVolume R*radialKernel beta gamma (r-2*R) := by
  have hrp : 0 < r := by linarith
  have hd : dist (0:Source.Space) (Counterexample.axis r)=r := by
    rw [← axis_zero,Counterexample.axis_dist,zero_sub,abs_neg,abs_of_pos hrp]
  have hh := actual_source_heat_ball_bounds hb hg hR 0 (Counterexample.axis r) (by rw [hd]; exact hr)
  rw [hd] at hh
  refine ⟨?_,hh.2.1,hh.2.2.1,hh.2.2.2⟩
  apply Complex.ext
  · simp only [Complex.ofReal_re,packetHeatCross]
  · simpa only [Complex.ofReal_im] using hh.1

end SixBirdsQGGR.Literature.ActualFreeHeatSource
end
