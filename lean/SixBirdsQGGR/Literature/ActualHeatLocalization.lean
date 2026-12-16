import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import SixBirdsQGGR.Literature.ActualPhysicalFourierState
import SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-! P6445: candidate on the ACTUAL position/physical-momentum carrier.
No Lean invocation has been made by this source lane. ROOT owns compilation.
ROOT joins the frozen exterior continuation below; focused qualification pending.
No desired Fourier/kernel equality or localized estimate is assumed in a record.
The actual time profile and its Parseval identity are defined independently.
The Gaussian heat-time derivative is constructed by dominated differentiation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace SixBirdsQGGR.Literature.ActualHeatLocalization

namespace PF
export ActualPhysicalFourierState (PositionHilbert MomentumHilbert physicalFourier
  physicalPacket physical_packet_integral_ae sharpPacketIntegral toMomentum twoPi
  twoPi_pos toMomentum_measurePreserving momentumCoordinates)
end PF
namespace PK
export ActualPhysicalSourceKernel (Space omega momentumMeasure phase norm_phase)
end PK
namespace G
export HelmholtzCoordinateReturn.Gaussian (modulated rate multiplier heatKernel
  modulated_fourier modulated_integrable multiplier_integrable)
end G

abbrev Space := PK.Space
abbrev Position := PF.PositionHilbert
abbrev Momentum := PF.MomentumHilbert

def massiveSquare (mu : ℝ) (k : Space) : ℝ := ‖k‖^2+mu^2

theorem massive_square_nonneg (mu : ℝ) (k : Space) :
    0 ≤ massiveSquare mu k := by unfold massiveSquare; positivity

theorem omega_sq (mu : ℝ) (k : Space) :
    PK.omega 1 mu k ^ 2 = massiveSquare mu k := by
  unfold PK.omega massiveSquare
  norm_num only [one_pow,one_mul]
  exact Real.sq_sqrt (by positivity)

/-- This is lambda^(1/4) exp(-epsilon lambda), lambda=|k|^2+mu^2.
The nested sqrt keeps its SQUARED normalization literally omega. -/
def timeMultiplier (mu epsilon : ℝ) (k : Space) : ℝ :=
  Real.sqrt (PK.omega 1 mu k)*Real.exp (-epsilon*massiveSquare mu k)

theorem time_multiplier_eq_rpow (mu epsilon : ℝ) (k : Space) :
    timeMultiplier mu epsilon k =
      massiveSquare mu k ^ (1/4:ℝ)*Real.exp (-epsilon*massiveSquare mu k) := by
  unfold timeMultiplier PK.omega
  norm_num only [one_pow,one_mul]
  have h : ‖k‖^2+mu^2 = massiveSquare mu k := rfl
  rw [h]
  simp_rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (massive_square_nonneg mu k)]
  norm_num

theorem time_multiplier_nonneg (mu epsilon : ℝ) (k : Space) :
    0 ≤ timeMultiplier mu epsilon k := by unfold timeMultiplier; positivity

theorem time_multiplier_continuous (mu epsilon : ℝ) :
    Continuous (timeMultiplier mu epsilon) := by
  unfold timeMultiplier PK.omega massiveSquare
  fun_prop

private theorem linear_exp_bound {a : ℝ} (ha : 0< a) (x : ℝ) :
    x*Real.exp (-a*x) ≤ 1/a := by
  have h := Real.mul_exp_neg_le_exp_neg_one (a*x)
  have he : Real.exp (-1:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  apply (le_div_iff₀ ha).mpr
  calc
    x*Real.exp (-a*x)*a = (a*x)*Real.exp (-(a*x)) := by ring
    _ ≤ Real.exp (-1) := h
    _ ≤ 1 := he

theorem time_multiplier_bound {epsilon : ℝ} (he : 0< epsilon)
    (mu : ℝ) (k : Space) :
    timeMultiplier mu epsilon k ≤ 2+1/epsilon := by
  have hl := massive_square_nonneg mu k
  have hw : 0 ≤ PK.omega 1 mu k := Real.sqrt_nonneg _
  have hs : 0 ≤ Real.sqrt (PK.omega 1 mu k) := Real.sqrt_nonneg _
  have hws := omega_sq mu k
  have hss := Real.sq_sqrt hw
  have hb : Real.sqrt (PK.omega 1 mu k) ≤ massiveSquare mu k+2 := by
    nlinarith [sq_nonneg (PK.omega 1 mu k-1),
      sq_nonneg (Real.sqrt (PK.omega 1 mu k)-1)]
  have hxp : 0 ≤ Real.exp (-epsilon*massiveSquare mu k) := (Real.exp_pos _).le
  have hx1 : Real.exp (-epsilon*massiveSquare mu k) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) hl
  have hlin := linear_exp_bound he (massiveSquare mu k)
  unfold timeMultiplier
  nlinarith [mul_le_mul_of_nonneg_right hb hxp]

def productMemLp {epsilon : ℝ} (he : 0< epsilon) (mu : ℝ) (f : Momentum) :
    MemLp (fun k => (timeMultiplier mu epsilon k:ℂ)*f k) 2 PK.momentumMeasure := by
  refine (Lp.memLp f).of_le_mul (c:=2+1/epsilon)
    (((Complex.continuous_ofReal.comp (time_multiplier_continuous mu epsilon)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)) ?_
  exact ae_of_all _ fun k => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (time_multiplier_nonneg mu epsilon k)]
    exact mul_le_mul_of_nonneg_right (time_multiplier_bound he mu k) (norm_nonneg _)

def spectralProduct {epsilon : ℝ} (he : 0< epsilon) (mu : ℝ) (f : Momentum) : Momentum :=
  (productMemLp he mu f).toLp _

theorem spectral_product_ae {epsilon : ℝ} (he : 0< epsilon) (mu : ℝ) (f : Momentum) :
    spectralProduct he mu f =ᵐ[PK.momentumMeasure]
      fun k => (timeMultiplier mu epsilon k:ℂ)*f k :=
  (productMemLp he mu f).coeFn_toLp

/-- Actual T_epsilon, defined BEFORE any spatial representation or estimate. -/
def timeProfile {epsilon : ℝ} (he : 0< epsilon) (mu : ℝ) (u : Position) : Position :=
  PF.physicalFourier.symm (spectralProduct he mu (PF.physicalFourier u))

theorem time_profile_fourier {epsilon : ℝ} (he : 0< epsilon) (mu : ℝ) (u : Position) :
    (PF.physicalFourier (timeProfile he mu u):Space → ℂ) =ᵐ[PK.momentumMeasure]
      fun k => (timeMultiplier mu epsilon k:ℂ)*PF.physicalFourier u k := by
  rw [timeProfile,PF.physicalFourier.apply_symm_apply]
  exact spectral_product_ae he mu _

theorem time_multiplier_sq (mu epsilon : ℝ) (k : Space) :
    timeMultiplier mu epsilon k ^ 2 =
      PK.omega 1 mu k*Real.exp (-2*epsilon*massiveSquare mu k) := by
  unfold timeMultiplier
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ PK.omega 1 mu k from Real.sqrt_nonneg _),pow_two,← Real.exp_add]
  congr 1
  ring

private theorem lp_norm_sq {alpha : Type*} [MeasurableSpace alpha]
    (measure : Measure alpha) (f : Lp ℂ 2 measure) :
    ‖f‖^2 = ∫ k, ‖f k‖^2 ∂measure := by
  have hi := congrArg (fun z : ℂ => RCLike.re z) (L2.inner_def f f)
  change RCLike.re (inner ℂ f f) =
    RCLike.re (∫ a, inner ℂ (f a) (f a) ∂measure) at hi
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner f f)] at hi
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using hi

/-- Exact Parseval return to the globally weighted ACTUAL physical coefficient.
This is the interface consumed by P6444's independent energy-divergence lane. -/
theorem time_profile_norm_sq {epsilon : ℝ} (he : 0< epsilon)
    (mu : ℝ) (u : Position) :
    ‖timeProfile he mu u‖^2 = ∫ k,
      PK.omega 1 mu k*Real.exp (-2*epsilon*massiveSquare mu k)*
        ‖PF.physicalFourier u k‖^2 ∂PK.momentumMeasure := by
  rw [timeProfile,PF.physicalFourier.symm.norm_map,
    lp_norm_sq PK.momentumMeasure]
  apply integral_congr_ae
  filter_upwards [spectral_product_ae he mu (PF.physicalFourier u)] with k hk
  rw [hk,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (time_multiplier_nonneg mu epsilon k),time_multiplier_sq]

/-- Literal ORIGINAL sharp coefficient, not a cutoff or analytic surrogate. -/
theorem sharp_time_profile_norm_sq {epsilon : ℝ} (he : 0< epsilon)
    (mu R : ℝ) (X : Space) :
    ‖timeProfile he mu (FiniteTimeScalarAdapter.Source.packet R X)‖^2 = ∫ k,
      PK.omega 1 mu k*Real.exp (-2*epsilon*massiveSquare mu k)*
        ‖PF.sharpPacketIntegral R X k‖^2 ∂PK.momentumMeasure := by
  rw [time_profile_norm_sq]
  apply integral_congr_ae
  filter_upwards [PF.physical_packet_integral_ae R X] with k hk
  change PK.omega 1 mu k*Real.exp (-2*epsilon*massiveSquare mu k)*
      ‖PF.physicalPacket R X k‖^2 = _
  rw [hk]

/-! The positive-time DERIVATIVE Gaussian identity is earned next.
This is still a scalar inverse kernel, not an asserted L2 localization law. -/

def kinetic (xi : Space) : ℝ := 4*Real.pi^2*‖xi‖^2

theorem kinetic_nonneg (xi : Space) : 0 ≤ kinetic xi := by unfold kinetic; positivity

theorem modulated_factor (t : ℝ) (z xi : Space) :
    G.modulated t z xi = (Real.exp (-t*kinetic xi):ℂ)*
      PK.phase (2*Real.pi*inner ℝ z xi) := by
  unfold G.modulated G.rate kinetic PK.phase
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem modulated_norm (t : ℝ) (z xi : Space) :
    ‖G.modulated t z xi‖ = Real.exp (-t*kinetic xi) := by
  rw [modulated_factor,norm_mul,PK.norm_phase,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem modulated_hasDerivAt (t : ℝ) (z xi : Space) :
    HasDerivAt (fun s : ℝ => G.modulated s z xi)
      (-(kinetic xi:ℂ)*G.modulated t z xi) t := by
  have h := (((hasDerivAt_id t).const_mul (-kinetic xi)).exp).ofReal_comp
  simp only [id_eq] at h
  have hf : (fun s : ℝ => G.modulated s z xi) =
      (fun s : ℝ => (Real.exp (-kinetic xi*s):ℂ)*
        PK.phase (2*Real.pi*inner ℝ z xi)) := by
    funext s
    rw [modulated_factor]
    congr 2
    ring
  rw [hf,modulated_factor]
  convert h.mul_const (PK.phase (2*Real.pi*inner ℝ z xi)) using 1 <;>
    push_cast <;> ring

theorem multiplier_norm (t : ℝ) (xi : Space) :
    ‖G.multiplier t xi‖ = Real.exp (-t*kinetic xi) := by
  have hm := modulated_factor t (0:Space) xi
  simpa [G.modulated,G.multiplier,inner_zero_left,PK.phase] using
    modulated_norm t (0:Space) xi

private theorem derivative_gaussian_bound {s : ℝ} (hs : 0< s)
    {t : ℝ} (ht : s/2< t) (z xi : Space) :
    ‖-(kinetic xi:ℂ)*G.modulated t z xi‖ ≤
      (4/s)*‖G.multiplier (s/4) xi‖ := by
  have hx := kinetic_nonneg xi
  have he : Real.exp (-t*kinetic xi) ≤ Real.exp (-(s/2)*kinetic xi) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hl := linear_exp_bound (show 0< s/4 by positivity) (kinetic xi)
  have hexp : Real.exp (-(s/2)*kinetic xi) =
      Real.exp (-(s/4)*kinetic xi)*Real.exp (-(s/4)*kinetic xi) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hx,
    modulated_norm,multiplier_norm]
  calc
    _ ≤ kinetic xi*Real.exp (-(s/2)*kinetic xi) :=
      mul_le_mul_of_nonneg_left he hx
    _ = (kinetic xi*Real.exp (-(s/4)*kinetic xi))*
          Real.exp (-(s/4)*kinetic xi) := by rw [hexp]; ring
    _ ≤ (1/(s/4))*Real.exp (-(s/4)*kinetic xi) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = _ := by congr 1; field_simp <;> ring

theorem modulated_integral {t : ℝ} (ht : 0< t) (z : Space) :
    (∫ xi, G.modulated t z xi) = G.heatKernel t z := by
  have h := G.modulated_fourier ht z (0:Space)
  simpa [Real.fourier_eq,VectorFourier.fourierIntegral] using h

def heatDerivativeKernel (s : ℝ) (z : Space) : ℂ :=
  (((3:ℝ)/(2*s)-‖z‖^2/(4*s^2)):ℂ)*G.heatKernel s z

theorem heat_kernel_hasDerivAt {s : ℝ} (hs : 0< s) (z : Space) :
    HasDerivAt (fun t : ℝ => G.heatKernel t z) (-heatDerivativeKernel s z) s := by
  have hp : 0<4*Real.pi*s := by positivity
  have ha := (((hasDerivAt_id s).const_mul (4*Real.pi)).rpow_const
    (p:=-(3/2:ℝ)) (Or.inl hp.ne'))
  have hb := (((hasDerivAt_const s (-‖z‖^2)).div
    ((hasDerivAt_id s).const_mul 4) (by positivity)).exp)
  have h := (ha.mul hb).ofReal_comp
  convert h using 1
  simp only [id_eq,Pi.div_apply,Pi.mul_apply]
  rw [Real.rpow_sub_one hp.ne']
  unfold heatDerivativeKernel G.heatKernel
  push_cast
  field_simp [hs.ne',Real.pi_ne_zero] <;> ring

/-- The heat-time derivative is proved by dominated differentiation of the
accepted Gaussian Fourier law. The dominating Gaussian is time s/4. -/
theorem derivative_gaussian_integral {s : ℝ} (hs : 0< s) (z : Space) :
    Integrable (fun xi => (kinetic xi:ℂ)*G.modulated s z xi) volume ∧
      (∫ xi, (kinetic xi:ℂ)*G.modulated s z xi) = heatDerivativeKernel s z := by
  let F : ℝ → Space → ℂ := fun t xi => G.modulated t z xi
  let F' : ℝ → Space → ℂ := fun t xi => -(kinetic xi:ℂ)*G.modulated t z xi
  let bound : Space → ℝ := fun xi => (4/s)*‖G.multiplier (s/4) xi‖
  have hb : Integrable bound volume :=
    ((G.multiplier_integrable (show 0< s/4 by positivity)).norm).const_mul (4/s)
  have hmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) volume := by
    exact Eventually.of_forall fun t => by
      unfold F G.modulated G.rate
      fun_prop
  have hmeas' : AEStronglyMeasurable (F' s) volume := by
    unfold F' kinetic G.modulated G.rate
    fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=F') (bound:=bound)
    (s:=Ioo (s/2) (3*s/2)) (Ioo_mem_nhds (by linarith) (by linarith))
    hmeas (G.modulated_integrable hs z) hmeas'
    (ae_of_all _ fun xi t ht => derivative_gaussian_bound hs ht.1 z xi)
    hb (ae_of_all _ fun xi t _ => modulated_hasDerivAt t z xi)
  have heq : (fun t : ℝ => G.heatKernel t z) =ᶠ[𝓝 s]
      (fun t : ℝ => ∫ xi, F t xi) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (modulated_integral ht z).symm
  have he := (hd.2.congr_of_eventuallyEq heq).unique (heat_kernel_hasDerivAt hs z)
  have hi : Integrable (fun xi => (kinetic xi:ℂ)*G.modulated s z xi) volume := by
    have hn := hd.1.neg
    have heq : -(F' s) = (fun xi => (kinetic xi:ℂ)*G.modulated s z xi) := by
      funext xi
      change -(-(kinetic xi:ℂ)*G.modulated s z xi) = _
      ring
    rw [heq] at hn
    exact hn
  refine ⟨hi,?_⟩
  change (∫ xi, -(kinetic xi:ℂ)*G.modulated s z xi) = -heatDerivativeKernel s z at he
  simp only [neg_mul,integral_neg] at he
  exact neg_injective he

/-- Literal massive derivative-heat kernel, in the source spatial convention. -/
def massiveDerivativeKernel (mu s : ℝ) (z : Space) : ℂ :=
  (Real.exp (-mu^2*s):ℂ)*
    (((mu^2+3/(2*s)-‖z‖^2/(4*s^2):ℝ):ℂ)*G.heatKernel s z)

theorem massive_derivative_gaussian_integral {s : ℝ} (hs : 0< s)
    (mu : ℝ) (z : Space) :
    (∫ xi, ((kinetic xi+mu^2:ℝ):ℂ)*(Real.exp (-mu^2*s):ℂ)*G.modulated s z xi) =
      massiveDerivativeKernel mu s z := by
  have hD := derivative_gaussian_integral hs z
  calc
    _ = (Real.exp (-mu^2*s):ℂ)*
        ((∫ xi, (kinetic xi:ℂ)*G.modulated s z xi)+
          (mu^2:ℂ)*(∫ xi, G.modulated s z xi)) := by
      have heq : (fun xi : Space => ((kinetic xi+mu^2:ℝ):ℂ)*
          (Real.exp (-mu^2*s):ℂ)*G.modulated s z xi) =
          (fun xi => (Real.exp (-mu^2*s):ℂ)*
            ((kinetic xi:ℂ)*G.modulated s z xi+(mu^2:ℂ)*G.modulated s z xi)) := by
        funext xi
        push_cast
        ring
      rw [heq,integral_const_mul,
        integral_add hD.1 ((G.modulated_integrable hs z).const_mul (mu^2:ℂ)),
        integral_const_mul]
    _ = massiveDerivativeKernel mu s z := by
      rw [hD.2,modulated_integral hs z]
      unfold massiveDerivativeKernel heatDerivativeKernel
      push_cast
      ring

theorem massive_square_toMomentum (mu : ℝ) (xi : Space) :
    massiveSquare mu (PF.toMomentum xi) = kinetic xi+mu^2 := by
  unfold massiveSquare PF.toMomentum
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos PF.twoPi_pos]
  unfold PF.twoPi kinetic
  ring

private theorem physical_derivative_integrand (mu s : ℝ) (z xi : Space) :
    ((massiveSquare mu (PF.toMomentum xi)*
        Real.exp (-s*massiveSquare mu (PF.toMomentum xi)):ℝ):ℂ)*
      PK.phase (inner ℝ (PF.toMomentum xi) z) =
    ((kinetic xi+mu^2:ℝ):ℂ)*(Real.exp (-mu^2*s):ℂ)*G.modulated s z xi := by
  have hp : inner ℝ (PF.toMomentum xi) z = 2*Real.pi*inner ℝ z xi := by
    unfold PF.toMomentum PF.twoPi
    rw [real_inner_smul_left,real_inner_comm xi z]
  rw [massive_square_toMomentum,hp,modulated_factor]
  rw [show -s*(kinetic xi+mu^2) = -mu^2*s+(-s*kinetic xi) by ring,
    Real.exp_add]
  push_cast
  ring

/-- ACTUAL dk/(2pi)^3 normalization of the positive-time derivative kernel.
This identity is earned from Gaussian differentiation and the accepted Jacobian;
it is not a hypothesis in the definition of timeProfile. -/
theorem physical_derivative_kernel_integral {s : ℝ} (hs : 0< s)
    (mu : ℝ) (z : Space) :
    (∫ k, ((massiveSquare mu k*Real.exp (-s*massiveSquare mu k):ℝ):ℂ)*
      PK.phase (inner ℝ k z) ∂PK.momentumMeasure) =
      massiveDerivativeKernel mu s z := by
  let f : Space → ℂ := fun k =>
    ((massiveSquare mu k*Real.exp (-s*massiveSquare mu k):ℝ):ℂ)*
      PK.phase (inner ℝ k z)
  have hm := PF.toMomentum_measurePreserving.integral_comp
    PF.momentumCoordinates.measurableEmbedding f
  calc
    _ = ∫ xi, f (PF.toMomentum xi) := hm.symm
    _ = ∫ xi, ((kinetic xi+mu^2:ℝ):ℂ)*(Real.exp (-mu^2*s):ℂ)*
        G.modulated s z xi := by
      apply integral_congr_ae
      exact ae_of_all _ (physical_derivative_integrand mu s z)
    _ = massiveDerivativeKernel mu s z :=
      massive_derivative_gaussian_integral hs mu z

end SixBirdsQGGR.Literature.ActualHeatLocalization

end

/-! Continuation of the SAME P6445 endpoint. The first candidate and its RESULT
are frozen. This file uses scalar weak subordination on the actual Fourier
carrier; no L2-valued functional-calculus representation is assumed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter FourierTransform
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal

namespace SixBirdsQGGR.Literature.ActualHeatLocalization.Continuation

local instance momentumSFinite : SFinite PK.momentumMeasure := by
  change SFinite ((ENNReal.ofReal ((2*Real.pi)^3))⁻¹ • (volume : Measure Space))
  infer_instance

open FiniteTimeScalarAdapter

abbrev positiveTime : Measure ℝ := volume.restrict (Ioi 0)

def gammaWeight (t : ℝ) : ℝ := t^(-(1/4:ℝ))

theorem gamma_weight_pos {t : ℝ} (ht : 0< t) : 0< gammaWeight t :=
  Real.rpow_pos_of_pos ht _

theorem gamma_const_pos : 0< Real.Gamma (3/4:ℝ) :=
  Real.Gamma_pos_of_pos (by norm_num)

def derivativeWeight (mu s : ℝ) (k : Space) : ℝ :=
  massiveSquare mu k*Real.exp (-s*massiveSquare mu k)

def scalarSub (epsilon lambda t : ℝ) : ℝ :=
  gammaWeight t*lambda*Real.exp (-(t+epsilon)*lambda)

theorem scalar_sub_integrable {epsilon lambda : ℝ} (hl : 0< lambda) :
    Integrable (scalarSub epsilon lambda) positiveTime := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p:=1) (s:=-(1/4:ℝ)) (b:=lambda) (by norm_num) (by norm_num) hl
  have he : scalarSub epsilon lambda = fun t =>
      (lambda*Real.exp (-epsilon*lambda))*
        (t^(-(1/4:ℝ))*Real.exp (-lambda*t)) := by
    funext t
    unfold scalarSub gammaWeight
    rw [show -(t+epsilon)*lambda = -epsilon*lambda+(-lambda*t) by ring,
      Real.exp_add]
    ring
  rw [he]
  have hi' : Integrable (fun t : ℝ => t^(-(1/4:ℝ))*Real.exp (-lambda*t)) positiveTime := by
    simpa using hi
  exact hi'.const_mul _

theorem scalar_sub_integral {epsilon lambda : ℝ} (hl : 0< lambda) :
    (∫ t, scalarSub epsilon lambda t ∂positiveTime) =
      Real.Gamma (3/4:ℝ)*lambda^(1/4:ℝ)*Real.exp (-epsilon*lambda) := by
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a:=(3/4:ℝ)) (r:=lambda) (by norm_num) hl
  have hp : lambda*(1/lambda)^(3/4:ℝ) = lambda^(1/4:ℝ) := by
    rw [one_div,← Real.rpow_neg_eq_inv_rpow]
    conv_lhs => lhs; rw [← Real.rpow_one lambda]
    rw [← Real.rpow_add hl]
    norm_num
  calc
    _ = (lambda*Real.exp (-epsilon*lambda))*
        (∫ t : ℝ in Ioi 0,t^(-(1/4:ℝ))*Real.exp (-lambda*t)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      unfold scalarSub gammaWeight
      rw [show -(t+epsilon)*lambda = -epsilon*lambda+(-lambda*t) by ring,
        Real.exp_add]
      ring
    _ = _ := by
      have hi' : (∫ t : ℝ in Ioi 0,t^(-(1/4:ℝ))*Real.exp (-lambda*t)) =
          (1/lambda)^(3/4:ℝ)*Real.Gamma (3/4:ℝ) := by norm_num at hi ⊢; exact hi
      rw [hi']
      calc
        _ = (lambda*(1/lambda)^(3/4:ℝ))*Real.Gamma (3/4:ℝ)*
            Real.exp (-epsilon*lambda) := by ring
        _ = _ := by rw [hp]; ring

def pairDensity (g u : Position) (k : Space) : ℂ :=
  inner ℂ (PF.physicalFourier g k) (PF.physicalFourier u k)

theorem pair_density_integrable (g u : Position) :
    Integrable (pairDensity g u) PK.momentumMeasure :=
  L2.integrable_inner _ _

def derivativePair (mu s : ℝ) (g u : Position) : ℂ :=
  ∫ k,(derivativeWeight mu s k:ℂ)*pairDensity g u k ∂PK.momentumMeasure

def weakSubIntegrand (mu epsilon : ℝ) (g u : Position)
    (p : Space × ℝ) : ℂ :=
  (scalarSub epsilon (massiveSquare mu p.1) p.2:ℂ)*pairDensity g u p.1

theorem massive_square_pos {mu : ℝ} (hm : 0< mu) (k : Space) :
    0< massiveSquare mu k := by
  unfold massiveSquare
  nlinarith [sq_nonneg ‖k‖,sq_pos_of_pos hm]

theorem weak_sub_slice {mu epsilon : ℝ} (hm : 0< mu)
    (g u : Position) (k : Space) :
    Integrable (fun t => weakSubIntegrand mu epsilon g u (k,t)) positiveTime :=
  ((scalar_sub_integrable (epsilon:=epsilon) (massive_square_pos hm k)).ofReal).mul_const (pairDensity g u k)

theorem weak_sub_norm_integral {mu epsilon : ℝ} (hm : 0< mu)
    (g u : Position) (k : Space) :
    (∫ t,‖weakSubIntegrand mu epsilon g u (k,t)‖ ∂positiveTime) =
      Real.Gamma (3/4:ℝ)*timeMultiplier mu epsilon k*‖pairDensity g u k‖ := by
  calc
    _ = (∫ t,scalarSub epsilon (massiveSquare mu k) t ∂positiveTime)*
        ‖pairDensity g u k‖ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change ‖(scalarSub epsilon (massiveSquare mu k) t:ℂ)*pairDensity g u k‖ = _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ scalarSub epsilon (massiveSquare mu k) t from
        mul_nonneg (mul_nonneg (gamma_weight_pos ht).le
          (massive_square_pos hm k).le) (Real.exp_pos _).le)]
    _ = _ := by
      rw [scalar_sub_integral (massive_square_pos hm k),time_multiplier_eq_rpow]
      ring

theorem weak_sub_integrable {mu epsilon : ℝ} (hm : 0< mu) (he : 0< epsilon)
    (g u : Position) :
    Integrable (weakSubIntegrand mu epsilon g u)
      (PK.momentumMeasure.prod positiveTime) := by
  have hP := pair_density_integrable g u
  have hM : AEStronglyMeasurable (weakSubIntegrand mu epsilon g u)
      (PK.momentumMeasure.prod positiveTime) := by
    have hc : Measurable (fun p : Space × ℝ =>
        (scalarSub epsilon (massiveSquare mu p.1) p.2:ℂ)) := by
      unfold scalarSub gammaWeight massiveSquare
      fun_prop
    exact hc.aestronglyMeasurable.mul hP.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff hM).mpr
    ⟨ae_of_all _ (weak_sub_slice hm g u),?_⟩
  apply (hP.norm.const_mul (Real.Gamma (3/4:ℝ)*(2+1/epsilon))).mono'
    hM.norm.integral_prod_right'
  exact ae_of_all _ fun k => by
    rw [weak_sub_norm_integral hm,Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg gamma_const_pos.le (time_multiplier_nonneg mu epsilon k))
        (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (time_multiplier_bound he mu k) gamma_const_pos.le)
      (norm_nonneg _)

theorem time_profile_pair_integral {epsilon : ℝ} (he : 0< epsilon)
    (mu : ℝ) (g u : Position) :
    inner ℂ g (timeProfile he mu u) =
      ∫ k,(timeMultiplier mu epsilon k:ℂ)*pairDensity g u k ∂PK.momentumMeasure := by
  rw [← ActualPhysicalFourierState.physical_fourier_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [time_profile_fourier he mu u] with k hk
  rw [hk]
  simp only [pairDensity,RCLike.inner_apply',map_mul]
  ring

/-- Weak subordination on the ACTUAL physical Fourier carrier, with absolute
spectral/time Fubini earned at the fixed epsilon before the spatial estimate. -/
theorem actual_weak_subordination {mu epsilon : ℝ} (hm : 0< mu) (he : 0< epsilon)
    (g u : Position) :
    (Real.Gamma (3/4:ℝ):ℂ)*inner ℂ g (timeProfile he mu u) =
      ∫ t,(gammaWeight t:ℂ)*derivativePair mu (t+epsilon) g u ∂positiveTime := by
  rw [time_profile_pair_integral he]
  calc
    _ = ∫ k,∫ t,weakSubIntegrand mu epsilon g u (k,t)
        ∂positiveTime ∂PK.momentumMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        dsimp only
        unfold weakSubIntegrand
        dsimp only
        rw [integral_mul_const,integral_complex_ofReal,
          scalar_sub_integral (massive_square_pos hm k),time_multiplier_eq_rpow]
        push_cast
        ring
    _ = ∫ t,∫ k,weakSubIntegrand mu epsilon g u (k,t)
        ∂PK.momentumMeasure ∂positiveTime :=
      integral_integral_swap (weak_sub_integrable hm he g u)
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        dsimp only
        unfold derivativePair
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun k => by
          unfold weakSubIntegrand scalarSub derivativeWeight
          push_cast
          ring

def gaussian (s : ℝ) (z : Space) : ℝ :=
  (4*Real.pi*s)^(-(3/2:ℝ))*Real.exp (-‖z‖^2/(4*s))

theorem gaussian_nonneg {s : ℝ} (hs : 0< s) (z : Space) : 0≤ gaussian s z := by
  unfold gaussian
  positivity

theorem heat_kernel_gaussian (s : ℝ) (z : Space) : G.heatKernel s z=(gaussian s z:ℂ) := rfl

theorem gaussian_integrable {s : ℝ} (hs : 0< s) : Integrable (gaussian s) volume := by
  have hb : 0<((1/(4*s):ℝ):ℂ).re := by simpa using (show 0<1/(4*s) by positivity)
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V:=Space) (b:=((1/(4*s):ℝ):ℂ)) hb 0 (0:Space)
  have hr : Integrable (fun z : Space => Real.exp (-‖z‖^2/(4*s))) volume := by
    apply hi.norm.congr
    exact ae_of_all _ fun z => by
      have harg : -((1/(4*s):ℝ):ℂ)*(‖z‖:ℂ)^2 = ((-‖z‖^2/(4*s):ℝ):ℂ) := by
        push_cast
        ring
      simp only [zero_mul,add_zero,harg,← Complex.ofReal_exp,Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hr.const_mul _

theorem gaussian_integral {s : ℝ} (hs : 0< s) : (∫ z,gaussian s z)=1 := by
  have hi := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V:=Space) (b:=1/(4*s)) (show 0<1/(4*s) by positivity)
  have hr : (∫ z : Space,Real.exp (-‖z‖^2/(4*s))) =
      (4*Real.pi*s)^(3/2:ℝ) := by
    convert hi using 1
    · congr 1
      funext z
      congr 1
      ring
    · simp only [finrank_euclideanSpace_fin]
      congr 1
      field_simp <;> ring
  unfold gaussian
  rw [integral_const_mul,hr,← Real.rpow_add (show 0<4*Real.pi*s by positivity)]
  norm_num

private theorem gaussian_doubling {s : ℝ} (hs : 0< s) (z : Space) :
    gaussian s z = (2:ℝ)^(3/2:ℝ)*Real.exp (-‖z‖^2/(8*s))*gaussian (2*s) z := by
  have hp : 0<4*Real.pi*s := by positivity
  have hc : (2:ℝ)^(3/2:ℝ)*(4*Real.pi*(2*s))^(-(3/2:ℝ)) =
      (4*Real.pi*s)^(-(3/2:ℝ)) := by
    rw [show 4*Real.pi*(2*s)=2*(4*Real.pi*s) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp.le]
    rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  have he : Real.exp (-‖z‖^2/(8*s))*Real.exp (-‖z‖^2/(4*(2*s))) =
      Real.exp (-‖z‖^2/(4*s)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold gaussian
  calc
    _ = ((2:ℝ)^(3/2:ℝ)*(4*Real.pi*(2*s))^(-(3/2:ℝ)))*
        (Real.exp (-‖z‖^2/(8*s))*Real.exp (-‖z‖^2/(4*(2*s)))) := by rw [hc,he]
    _ = _ := by ring

private theorem two_three_halves_sq : ((2:ℝ)^(3/2:ℝ))^2=8 := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  norm_num

private theorem derivative_kernel_gaussian_bound {s : ℝ} (hs : 0< s)
    (mu : ℝ) (z : Space) :
    ‖massiveDerivativeKernel mu s z‖ ≤
      (2:ℝ)^(3/2:ℝ)*Real.exp (-mu^2*s)*(mu^2+7/(2*s))*gaussian (2*s) z := by
  have hr : 0≤‖z‖^2/(4*s^2) := by positivity
  have ha : 0≤ mu^2+3/(2*s) := by positivity
  have hab : |mu^2+3/(2*s)-‖z‖^2/(4*s^2)| ≤ mu^2+3/(2*s)+‖z‖^2/(4*s^2) :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have he0 : Real.exp (-‖z‖^2/(8*s)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hex := Real.mul_exp_neg_le_exp_neg_one (‖z‖^2/(8*s))
  have he1 : Real.exp (-1:ℝ)≤1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpoly : (‖z‖^2/(4*s^2))*Real.exp (-‖z‖^2/(8*s)) ≤ 2/s := by
    have h := mul_le_mul_of_nonneg_left (hex.trans he1) (show 0≤2/s by positivity)
    convert h using 1 <;> field_simp <;> ring
  have hd := gaussian_doubling hs z
  rw [massiveDerivativeKernel,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_real,
    heat_kernel_gaussian,Complex.norm_real,Real.norm_of_nonneg (gaussian_nonneg hs z)]
  calc
    _ ≤ Real.exp (-mu^2*s)*(mu^2+3/(2*s)+‖z‖^2/(4*s^2))*gaussian s z := by
      simpa only [Real.norm_eq_abs,mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hab (Real.exp_pos (-mu^2*s)).le) (gaussian_nonneg hs z)
    _ = (2:ℝ)^(3/2:ℝ)*Real.exp (-mu^2*s)*
        ((mu^2+3/(2*s))*Real.exp (-‖z‖^2/(8*s))+
          (‖z‖^2/(4*s^2))*Real.exp (-‖z‖^2/(8*s)))*gaussian (2*s) z := by
      rw [hd]
      ring
    _ ≤ (2:ℝ)^(3/2:ℝ)*Real.exp (-mu^2*s)*(mu^2+7/(2*s))*gaussian (2*s) z := by
      have hh := mul_le_mul_of_nonneg_left he0 ha
      have hadd : (mu^2+3/(2*s))*Real.exp (-‖z‖^2/(8*s))+
          (‖z‖^2/(4*s^2))*Real.exp (-‖z‖^2/(8*s)) ≤ mu^2+7/(2*s) := by
        calc
          _ ≤ (mu^2+3/(2*s))+2/s := add_le_add (by simpa only [mul_one] using hh) hpoly
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hadd (by positivity)) (gaussian_nonneg (by positivity) z)

def tailKernel (mu s delta : ℝ) (z : Space) : ℝ :=
  {z : Space | delta≤‖z‖}.indicator (fun z => ‖massiveDerivativeKernel mu s z‖) z

def tailBudget (mu s delta : ℝ) : ℝ :=
  8*(mu^2+7/(2*s))*Real.exp (-mu^2*s-delta^2/(16*s))

theorem tail_kernel_nonneg (mu s delta : ℝ) (z : Space) : 0≤ tailKernel mu s delta z := by
  unfold tailKernel
  by_cases hz : z ∈ {w : Space | delta ≤ ‖w‖}
  · rw [Set.indicator_of_mem hz]; exact norm_nonneg _
  · rw [Set.indicator_of_notMem hz]

theorem tail_kernel_bound {s delta : ℝ} (hs : 0< s) (hd : 0< delta)
    (mu : ℝ) (z : Space) :
    tailKernel mu s delta z ≤ tailBudget mu s delta*gaussian (4*s) z := by
  by_cases hz : delta≤‖z‖
  · rw [tailKernel,Set.indicator_of_mem (show z ∈ {w : Space | delta ≤ ‖w‖} from hz)]
    have hr : delta^2≤‖z‖^2 := (sq_le_sq₀ hd.le (norm_nonneg z)).mpr hz
    have hgauss := gaussian_doubling (show 0<2*s by positivity) z
    have he : Real.exp (-‖z‖^2/(8*(2*s)))≤ Real.exp (-delta^2/(16*s)) := by
      apply Real.exp_le_exp.mpr
      rw [show 8*(2*s)=16*s by ring]
      apply div_le_div_of_nonneg_right (neg_le_neg hr) (by positivity)
    calc
      _ ≤ (2:ℝ)^(3/2:ℝ)*Real.exp (-mu^2*s)*(mu^2+7/(2*s))*gaussian (2*s) z :=
        derivative_kernel_gaussian_bound hs mu z
      _ ≤ ((2:ℝ)^(3/2:ℝ))^2*Real.exp (-mu^2*s)*(mu^2+7/(2*s))*
          Real.exp (-delta^2/(16*s))*gaussian (4*s) z := by
        rw [hgauss]
        have hcoef : 0≤(2:ℝ)^(3/2:ℝ)*Real.exp (-mu^2*s)*(mu^2+7/(2*s)) := by positivity
        have hh := mul_le_mul_of_nonneg_left he hcoef
        have hg := mul_le_mul_of_nonneg_right hh
          (show 0 ≤ (2:ℝ)^(3/2:ℝ)*gaussian (4*s) z from
            mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
              (gaussian_nonneg (show 0 < 4*s by positivity) z))
        have hc : 2*(2*s)=4*s := by ring
        rw [hc]
        convert hg using 1 <;> ring
      _ = _ := by
        rw [two_three_halves_sq]
        unfold tailBudget
        rw [show -mu^2*s-delta^2/(16*s) = -mu^2*s+(-delta^2/(16*s)) by ring,Real.exp_add]
        ring
  · rw [tailKernel,Set.indicator_of_notMem (show z ∉ {w : Space | delta ≤ ‖w‖} from hz)]
    unfold tailBudget
    exact mul_nonneg (by positivity) (gaussian_nonneg (by positivity) z)

theorem tail_kernel_integrable {s delta : ℝ} (hs : 0< s) (hd : 0< delta) (mu : ℝ) :
    Integrable (tailKernel mu s delta) volume := by
  have hm : AEStronglyMeasurable (tailKernel mu s delta) volume := by
    have hc : Continuous (fun z : Space => ‖massiveDerivativeKernel mu s z‖) := by
      unfold massiveDerivativeKernel G.heatKernel
      fun_prop
    exact hc.aestronglyMeasurable.indicator (measurableSet_le measurable_const continuous_norm.measurable)
  apply ((gaussian_integrable (show 0<4*s by positivity)).const_mul
    (tailBudget mu s delta)).mono' hm
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (tail_kernel_nonneg mu s delta z)]
    exact tail_kernel_bound hs hd mu z

theorem tail_kernel_integral {s delta : ℝ} (hs : 0< s) (hd : 0< delta) (mu : ℝ) :
    (∫ z,tailKernel mu s delta z) ≤ tailBudget mu s delta := by
  calc
    _ ≤ ∫ z,tailBudget mu s delta*gaussian (4*s) z :=
      integral_mono (tail_kernel_integrable hs hd mu)
        ((gaussian_integrable (by positivity)).const_mul _) (tail_kernel_bound hs hd mu)
    _ = _ := by rw [integral_const_mul,gaussian_integral (by positivity),mul_one]

def uniformTailBudget (mu delta : ℝ) : ℝ := 8*(mu^2+56/(Real.exp 1*delta^2))

theorem tail_budget_uniform {s delta : ℝ} (hs : 0< s) (hd : 0< delta) (mu : ℝ) :
    tailBudget mu s delta ≤ uniformTailBudget mu delta*Real.exp (-mu^2*s) := by
  have hx := Real.mul_exp_neg_le_exp_neg_one (delta^2/(16*s))
  have heone : Real.exp (-1:ℝ)=1/Real.exp 1 := by rw [Real.exp_neg,one_div]
  rw [heone] at hx
  have hb : (1/s)*Real.exp (-delta^2/(16*s)) ≤ 16/(Real.exp 1*delta^2) := by
    have hh := mul_le_mul_of_nonneg_left hx (show 0≤16/delta^2 by positivity)
    simp only [neg_div] at hh ⊢
    convert hh using 1 <;> field_simp <;> ring
  have he : Real.exp (-delta^2/(16*s)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hadd : (mu^2+7/(2*s))*Real.exp (-delta^2/(16*s)) ≤
      mu^2+56/(Real.exp 1*delta^2) := by
    have hm := mul_le_mul_of_nonneg_left he (sq_nonneg mu)
    have hb' := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 7/2 by norm_num)
    have heq : (7/2:ℝ)*(1/s)*Real.exp (-delta^2/(16*s)) =
        (7/(2*s))*Real.exp (-delta^2/(16*s)) := by ring
    have heq' : (7/2:ℝ)*(16/(Real.exp 1*delta^2)) = 56/(Real.exp 1*delta^2) := by ring
    nlinarith [heq,heq']
  unfold tailBudget uniformTailBudget
  rw [show -mu^2*s-delta^2/(16*s) = -mu^2*s+(-delta^2/(16*s)) by ring,
    Real.exp_add]
  have h := mul_le_mul_of_nonneg_left hadd
    (show 0≤8*Real.exp (-mu^2*s) by positivity)
  convert h using 1 <;> ring

def frequencyDerivative (mu s : ℝ) (xi : Space) : ℂ :=
  (((kinetic xi+mu^2)*Real.exp (-s*(kinetic xi+mu^2)):ℝ):ℂ)

def derivativeModulated (mu s : ℝ) (x xi : Space) : ℂ :=
  ((kinetic xi+mu^2:ℝ):ℂ)*(Real.exp (-mu^2*s):ℂ)*G.modulated s x xi

theorem derivative_modulated_integrable {s : ℝ} (hs : 0< s) (mu : ℝ) (x : Space) :
    Integrable (derivativeModulated mu s x) volume := by
  have hi := (derivative_gaussian_integral hs x).1.add
    ((G.modulated_integrable hs x).const_mul (mu^2:ℂ))
  apply (hi.const_mul (Real.exp (-mu^2*s):ℂ)).congr
  exact ae_of_all _ fun xi => by
    dsimp only [Pi.add_apply]
    unfold derivativeModulated
    push_cast
    ring

theorem derivative_modulated_factor (mu s : ℝ) (x xi : Space) :
    derivativeModulated mu s x xi = frequencyDerivative mu s xi*
      PK.phase (2*Real.pi*inner ℝ x xi) := by
  unfold derivativeModulated frequencyDerivative
  rw [modulated_factor,show -s*(kinetic xi+mu^2) = -mu^2*s+(-s*kinetic xi) by ring,
    Real.exp_add]
  push_cast
  ring

theorem frequency_derivative_integrable {s : ℝ} (hs : 0< s) (mu : ℝ) :
    Integrable (frequencyDerivative mu s) volume := by
  apply (derivative_modulated_integrable hs mu (0:Space)).congr
  exact ae_of_all _ fun xi => by
    rw [derivative_modulated_factor]
    simp [PK.phase]

theorem derivative_modulated_fourier {s : ℝ} (hs : 0< s)
    (mu : ℝ) (x y : Space) :
    𝓕 (derivativeModulated mu s x) y = massiveDerivativeKernel mu s (x-y) := by
  calc
    _ = ∫ xi,derivativeModulated mu s (x-y) xi := by
      simp only [Real.fourier_eq,VectorFourier.fourierIntegral,
        Circle.smul_def,Real.fourierChar_apply,smul_eq_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun xi => by
        dsimp only
        rw [derivative_modulated_factor,derivative_modulated_factor]
        unfold PK.phase
        have hp : Complex.exp (↑(2*Real.pi*(-inner ℝ xi y))*Complex.I)*
            Complex.exp (↑(2*Real.pi*inner ℝ x xi)*Complex.I) =
            Complex.exp (↑(2*Real.pi*inner ℝ (x-y) xi)*Complex.I) := by
          rw [← Complex.exp_add,inner_sub_left,real_inner_comm xi y]
          congr 1
          push_cast
          ring
        calc
          _ = frequencyDerivative mu s xi *
              (Complex.exp (↑(2*Real.pi*(-inner ℝ xi y))*Complex.I)*
                Complex.exp (↑(2*Real.pi*inner ℝ x xi)*Complex.I)) := by ring
          _ = _ := by rw [hp]
    _ = _ := massive_derivative_gaussian_integral hs mu (x-y)

theorem derivative_weighted_fourier_integrable {s : ℝ} (hs : 0< s)
    (mu : ℝ) {u : Space → ℂ} (hu : Integrable u volume) :
    Integrable (fun xi => 𝓕 u xi*frequencyDerivative mu s xi) volume := by
  exact (frequency_derivative_integrable hs mu).bdd_mul
    (HelmholtzCoordinateReturn.Gaussian.fourier_continuous hu).aestronglyMeasurable
    (ae_of_all _ (HelmholtzCoordinateReturn.Gaussian.fourier_bound u))

theorem inverse_derivative_source {s : ℝ} (hs : 0< s) (mu : ℝ)
    {u : Space → ℂ} (hu : Integrable u volume) (x : Space) :
    𝓕⁻ (fun xi => 𝓕 u xi*frequencyDerivative mu s xi) x =
      ∫ y,u y*massiveDerivativeKernel mu s (x-y) := by
  have hswap : (∫ xi,𝓕 u xi*derivativeModulated mu s x xi) =
      ∫ y,u y*𝓕 (derivativeModulated mu s x) y := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L:=innerₗ Space)
      (μ:=(volume:Measure Space)) (ν:=(volume:Measure Space))
      Real.continuous_fourierChar continuous_inner hu
      (derivative_modulated_integrable hs mu x)
    simpa [Real.fourier_eq,VectorFourier.fourierIntegral,real_inner_comm] using h
  calc
    _ = ∫ xi,𝓕 u xi*derivativeModulated mu s x xi := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      exact ae_of_all _ fun xi => by
        dsimp only
        rw [derivative_modulated_factor]
        unfold PK.phase
        rw [smul_eq_mul]
        rw [real_inner_comm xi x]
        push_cast
        ring
    _ = _ := by rw [hswap]; simp_rw [derivative_modulated_fourier hs]

theorem derivative_integral_pairing {s : ℝ} (hs : 0< s) (mu : ℝ)
    {u g : Space → ℂ} (hu : Integrable u volume) (hg : Integrable g volume) :
    (∫ xi,star (𝓕 g xi)*𝓕 u xi*frequencyDerivative mu s xi) =
      ∫ x,∫ y,star (g x)*u y*massiveDerivativeKernel mu s (x-y) := by
  have hswap : (∫ xi,star (𝓕 g xi)*(𝓕 u xi*frequencyDerivative mu s xi)) =
      ∫ x,star (g x)*𝓕⁻ (fun xi => 𝓕 u xi*frequencyDerivative mu s xi) x := by
    have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ) (L:=innerₗ Space)
      (μ:=(volume:Measure Space)) (ν:=(volume:Measure Space))
      Real.continuous_fourierChar continuous_inner hg
      (derivative_weighted_fourier_integrable hs mu hu)
    simpa [Real.fourier_eq,Real.fourierInv_eq,VectorFourier.fourierIntegral,
      innerSL_apply_apply,RCLike.inner_apply',real_inner_comm,mul_comm] using h
  calc
    _ = ∫ xi,star (𝓕 g xi)*(𝓕 u xi*frequencyDerivative mu s xi) := by
      simp_rw [mul_assoc]
    _ = _ := by rw [hswap]; simp_rw [inverse_derivative_source hs mu hu,
      ← integral_const_mul,mul_assoc]

/-- Exact physical-momentum-to-position pairing, under actual L1 hypotheses.
The exterior tests used below are finite-measure masks, so these are earned. -/
theorem actual_derivative_pair_coordinate {s : ℝ} (hs : 0< s) (mu : ℝ)
    (g u : Position) (hg : Integrable (g:Space → ℂ) volume)
    (hu : Integrable (u:Space → ℂ) volume) :
    derivativePair mu s g u =
      ∫ x,∫ y,star (g x)*u y*massiveDerivativeKernel mu s (x-y) := by
  let f : Space → ℂ := fun xi => frequencyDerivative mu s xi*
    inner ℂ (Kernel.fourier g xi) (Kernel.fourier u xi)
  have hP : derivativePair mu s g u = ∫ xi,f xi := by
    rw [← ActualPhysicalFourierState.momentum_measure_integral f]
    apply integral_congr_ae
    filter_upwards [ActualPhysicalFourierState.physical_fourier_pullback_ae g,
      ActualPhysicalFourierState.physical_fourier_pullback_ae u] with k hkg hku
    have hL : kinetic (ActualPhysicalFourierState.toFrequency k)+mu^2 = massiveSquare mu k := by
      simpa only [ActualPhysicalFourierState.momentum_frequency] using
        (massive_square_toMomentum mu (ActualPhysicalFourierState.toFrequency k)).symm
    unfold pairDensity derivativeWeight f frequencyDerivative
    rw [hkg,hku,hL]
  rw [hP]
  calc
    _ = ∫ xi,star (𝓕 (g:Space → ℂ) xi)*𝓕 (u:Space → ℂ) xi*
        frequencyDerivative mu s xi := by
      apply integral_congr_ae
      filter_upwards [CompleteStationaryExchange.FourierReturn.integralFourier_ae g hg,
        CompleteStationaryExchange.FourierReturn.integralFourier_ae u hu] with xi hgi hui
      unfold f
      rw [hgi,hui]
      simp only [RCLike.inner_apply',starRingEnd_apply]
      ring
    _ = _ := derivative_integral_pairing hs mu hu hg

private def normPosition (g : Position) : Lp ℝ 2 (volume:Measure Space) :=
  (Lp.memLp g).norm.toLp (fun x => ‖g x‖)

private theorem norm_position_ae (g : Position) :
    normPosition g =ᵐ[volume] fun x => ‖g x‖ := (Lp.memLp g).norm.coeFn_toLp

private theorem norm_position_norm (g : Position) : ‖normPosition g‖=‖g‖ := by
  rw [normPosition,Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]

private theorem norm_cross_integrable (g u : Position) :
    Integrable (fun x => ‖g x‖*‖u x‖) volume := by
  apply (L2.integrable_inner (normPosition g) (normPosition u)).congr
  filter_upwards [norm_position_ae g,norm_position_ae u] with x hg hu
  simp [hg,hu,RCLike.inner_apply',mul_comm]

private theorem norm_cross_bound (g u : Position) :
    (∫ x,‖g x‖*‖u x‖) ≤ ‖g‖*‖u‖ := by
  have he : (∫ x,‖g x‖*‖u x‖)=inner ℝ (normPosition g) (normPosition u) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [norm_position_ae g,norm_position_ae u] with x hg hu
    simp [hg,hu,RCLike.inner_apply']
    ring
  rw [he]
  calc
    _ ≤ ‖inner ℝ (normPosition g) (normPosition u)‖ := le_abs_self _
    _ ≤ ‖normPosition g‖*‖normPosition u‖ := norm_inner_le_norm _ _
    _ = _ := by rw [norm_position_norm,norm_position_norm]

private def shifted (z : Space) (g : Position) : Position :=
  Lp.compMeasurePreserving (fun y => z+y) (measurePreserving_add_left volume z) g

private theorem shifted_ae (z : Space) (g : Position) :
    shifted z g =ᵐ[volume] fun y => g (z+y) :=
  Lp.coeFn_compMeasurePreserving _ _

private theorem shifted_norm (z : Space) (g : Position) : ‖shifted z g‖=‖g‖ :=
  Lp.norm_compMeasurePreserving _ _

private theorem shifted_norm_cross_integrable (z : Space) (g u : Position) :
    Integrable (fun y => ‖g (z+y)‖*‖u y‖) volume := by
  apply (norm_cross_integrable (shifted z g) u).congr
  filter_upwards [shifted_ae z g] with y hy
  rw [hy]

private theorem shifted_norm_cross_bound (z : Space) (g u : Position) :
    (∫ y,‖g (z+y)‖*‖u y‖) ≤ ‖g‖*‖u‖ := by
  have he : (∫ y,‖g (z+y)‖*‖u y‖) = ∫ y,‖shifted z g y‖*‖u y‖ := by
    apply integral_congr_ae
    filter_upwards [shifted_ae z g] with y hy
    rw [hy]
  rw [he]
  simpa only [shifted_norm] using norm_cross_bound (shifted z g) u

private def shear : (Space × Space) ≃ᵐ (Space × Space) where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv := by intro p; ext <;> simp
  right_inv := by intro p; ext <;> simp
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

private theorem shear_preserving :
    MeasurePreserving shear ((volume:Measure Space).prod volume)
      ((volume:Measure Space).prod volume) := measurePreserving_add_prod _ _

private def youngIntegrand (mu s delta : ℝ) (g u : Position) (p : Space × Space) : ℝ :=
  tailKernel mu s delta p.1*‖g (p.1+p.2)‖*‖u p.2‖

private theorem young_integrable {s delta : ℝ} (hs : 0< s) (hd : 0< delta)
    (mu : ℝ) (g u : Position) :
    Integrable (youngIntegrand mu s delta g u) ((volume:Measure Space).prod volume) := by
  have hK := tail_kernel_integrable hs hd mu
  have hshift : AEStronglyMeasurable (fun p : Space × Space => g (p.1+p.2))
      ((volume:Measure Space).prod volume) := by
    exact (Lp.aestronglyMeasurable g).comp_fst.comp_measurePreserving shear_preserving
  have hm : AEStronglyMeasurable (youngIntegrand mu s delta g u)
      ((volume:Measure Space).prod volume) :=
    (hK.aestronglyMeasurable.comp_fst.mul hshift.norm).mul
      (Lp.aestronglyMeasurable u).comp_snd.norm
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun z => ?_,?_⟩
  · apply ((shifted_norm_cross_integrable z g u).const_mul (tailKernel mu s delta z)).congr
    exact ae_of_all _ fun y => by unfold youngIntegrand; ring
  · apply (hK.mul_const (‖g‖*‖u‖)).mono' hm.norm.integral_prod_right'
    exact ae_of_all _ fun z => by
      have he : (∫ y,‖youngIntegrand mu s delta g u (z,y)‖) =
          tailKernel mu s delta z*(∫ y,‖g (z+y)‖*‖u y‖) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          dsimp only
          rw [Real.norm_of_nonneg (by
            unfold youngIntegrand
            exact mul_nonneg (mul_nonneg (tail_kernel_nonneg mu s delta z)
              (norm_nonneg _)) (norm_nonneg _))]
          unfold youngIntegrand
          ring
      rw [he,Real.norm_of_nonneg (mul_nonneg (tail_kernel_nonneg mu s delta z)
        (integral_nonneg (fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _))))]
      exact mul_le_mul_of_nonneg_left (shifted_norm_cross_bound z g u)
        (tail_kernel_nonneg mu s delta z)

private theorem young_integral_bound {s delta : ℝ} (hs : 0< s) (hd : 0< delta)
    (mu : ℝ) (g u : Position) :
    (∫ p : Space × Space,youngIntegrand mu s delta g u p) ≤
      tailBudget mu s delta*‖g‖*‖u‖ := by
  rw [MeasureTheory.Measure.volume_eq_prod,integral_prod _ (young_integrable hs hd mu g u)]
  calc
    _ = ∫ z,tailKernel mu s delta z*(∫ y,‖g (z+y)‖*‖u y‖) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by unfold youngIntegrand; ring
    _ ≤ ∫ z,tailKernel mu s delta z*(‖g‖*‖u‖) := by
      apply integral_mono_ae
        ((young_integrable hs hd mu g u).integral_prod_left.congr
          (ae_of_all _ fun z => by
            dsimp only
            rw [← integral_const_mul]
            apply integral_congr_ae
            exact ae_of_all _ fun y => by dsimp [youngIntegrand]; ring))
        ((tail_kernel_integrable hs hd mu).mul_const _)
      exact ae_of_all _ fun z =>
        mul_le_mul_of_nonneg_left (shifted_norm_cross_bound z g u)
          (tail_kernel_nonneg mu s delta z)
    _ = (∫ z,tailKernel mu s delta z)*‖g‖*‖u‖ := by rw [integral_mul_const]; ring
    _ ≤ _ := by gcongr; exact tail_kernel_integral hs hd mu

private theorem off_support_coordinate_pair_bound {s delta R : ℝ}
    (hs : 0< s) (hd : 0< delta) (mu : ℝ) (X : Space) (g u : Position)
    (hg : ∀ᵐ x ∂volume,g x≠0 → R+delta< dist x X)
    (hu : ∀ᵐ y ∂volume,u y≠0 → dist y X< R) :
    ‖∫ x,∫ y,star (g x)*u y*massiveDerivativeKernel mu s (x-y)‖ ≤
      tailBudget mu s delta*‖g‖*‖u‖ := by
  let H : Space × Space → ℂ := fun p =>
    star (g p.1)*u p.2*massiveDerivativeKernel mu s (p.1-p.2)
  have hG : ∀ᵐ p ∂((volume:Measure Space).prod volume),
      g (p.1+p.2)≠0 → R+delta< dist (p.1+p.2) X := by
    exact shear_preserving.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hg)
  have hU : ∀ᵐ p ∂((volume:Measure Space).prod volume),
      u p.2≠0 → dist p.2 X< R := Measure.quasiMeasurePreserving_snd.ae hu
  have hnorm : ∀ᵐ p ∂((volume:Measure Space).prod volume),
      ‖H (shear p)‖ ≤ youngIntegrand mu s delta g u p := by
    filter_upwards [hG,hU] with p hgp hup
    by_cases hgz : g (p.1+p.2)=0
    · simp [H,shear,youngIntegrand,hgz]
    by_cases huz : u p.2=0
    · simp [H,shear,youngIntegrand,huz]
    have ht := dist_triangle (p.1+p.2) p.2 X
    have hz : delta≤‖p.1‖ := by
      have hg' := hgp hgz
      have hu' := hup huz
      rw [show dist (p.1+p.2) p.2 = ‖p.1‖ by rw [dist_eq_norm,add_sub_cancel_right]] at ht
      linarith
    change ‖star (g (p.1+p.2))*u p.2*
      massiveDerivativeKernel mu s ((p.1+p.2)-p.2)‖ ≤ _
    rw [add_sub_cancel_right,norm_mul,norm_mul,norm_star]
    unfold youngIntegrand tailKernel
    rw [Set.indicator_of_mem (show p.1 ∈ {z : Space | delta ≤ ‖z‖} from hz)]
    exact le_of_eq (by ring)
  have hmeas : AEStronglyMeasurable (H ∘ shear)
      ((volume:Measure Space).prod volume) := by
    have hgm := (Lp.aestronglyMeasurable g).comp_fst.comp_measurePreserving shear_preserving
    have hkernel : Continuous (fun p : Space × Space => massiveDerivativeKernel mu s p.1) := by
      unfold massiveDerivativeKernel G.heatKernel
      fun_prop
    apply ((hgm.star.mul (Lp.aestronglyMeasurable u).comp_snd).mul
      hkernel.aestronglyMeasurable).congr
    exact ae_of_all _ fun p => by simp [H,shear,Function.comp_def]
  have hHI : Integrable (H ∘ shear) ((volume:Measure Space).prod volume) :=
    (young_integrable hs hd mu g u).mono' hmeas hnorm
  have hH : Integrable H ((volume:Measure Space).prod volume) :=
    (shear_preserving.integrable_comp_emb shear.measurableEmbedding).mp hHI
  calc
    _ = ‖∫ p : Space × Space,H p‖ := congrArg norm (integral_prod H hH).symm
    _ = ‖∫ p : Space × Space,H (shear p)‖ := by
      exact congrArg norm (shear_preserving.integral_comp shear.measurableEmbedding H).symm
    _ ≤ ∫ p : Space × Space,‖H (shear p)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p : Space × Space,youngIntegrand mu s delta g u p :=
      integral_mono_ae hHI.norm (young_integrable hs hd mu g u) hnorm
    _ ≤ _ := young_integral_bound hs hd mu g u

private theorem packet_support_ae (R : ℝ) (X : Space) :
    ∀ᵐ y ∂volume,Source.packet R X y≠0 → dist y X< R := by
  filter_upwards [Source.packet_coe R X] with y hy hne
  by_contra hh
  have hnot : y∉Metric.ball X R := by simpa [Metric.mem_ball,dist_comm] using hh
  rw [hy] at hne
  simp [Source.packetRaw,hnot] at hne

private theorem packet_integrable (R : ℝ) (X : Space) :
    Integrable (Source.packet R X:Space → ℂ) volume :=
  (ActualFreeSourceSymmetry.packet_raw_integrable R X).congr (Source.packet_coe R X).symm

theorem actual_derivative_exterior_pair_bound {s delta R : ℝ}
    (hs : 0< s) (hd : 0< delta) (hR : 0< R) (mu : ℝ) (X : Space)
    (g : Position) (hgi : Integrable (g:Space → ℂ) volume)
    (hg : ∀ᵐ x ∂volume,g x≠0 → R+delta< dist x X) :
    ‖derivativePair mu s g (Source.packet R X)‖ ≤
      uniformTailBudget mu delta*Real.exp (-mu^2*s)*‖g‖ := by
  rw [actual_derivative_pair_coordinate hs mu g _ hgi (packet_integrable R X)]
  calc
    _ ≤ tailBudget mu s delta*‖g‖*‖Source.packet R X‖ :=
      off_support_coordinate_pair_bound hs hd mu X g _ hg (packet_support_ae R X)
    _ = tailBudget mu s delta*‖g‖ := by rw [Source.packet_norm hR,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (tail_budget_uniform hs hd mu) (norm_nonneg g)

def exteriorConstant (mu delta : ℝ) : ℝ := uniformTailBudget mu delta*mu^(-(3/2:ℝ))

theorem exterior_constant_nonneg {mu delta : ℝ} (hm : 0< mu) (hd : 0< delta) :
    0≤ exteriorConstant mu delta := by unfold exteriorConstant uniformTailBudget; positivity

private theorem gamma_mass_integrable {mu epsilon : ℝ} (hm : 0< mu) :
    Integrable (fun t => gammaWeight t*Real.exp (-mu^2*(t+epsilon))) positiveTime := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p:=1) (s:=-(1/4:ℝ)) (b:=mu^2) (by norm_num) (by norm_num) (sq_pos_of_pos hm)
  have hi' : Integrable (fun t : ℝ => gammaWeight t*Real.exp (-mu^2*t)) positiveTime := by
    simpa only [Real.rpow_one,gammaWeight] using hi
  apply (hi'.mul_const (Real.exp (-mu^2*epsilon))).congr
  exact ae_of_all _ fun t => by
    change gammaWeight t*Real.exp (-mu^2*t)*Real.exp (-mu^2*epsilon) = _
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring

private theorem gamma_mass_integral {mu epsilon : ℝ} (hm : 0< mu) :
    (∫ t,gammaWeight t*Real.exp (-mu^2*(t+epsilon)) ∂positiveTime) =
      Real.Gamma (3/4:ℝ)*mu^(-(3/2:ℝ))*Real.exp (-mu^2*epsilon) := by
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a:=(3/4:ℝ)) (r:=mu^2) (by norm_num) (sq_pos_of_pos hm)
  have hp : (1/mu^2)^(3/4:ℝ)=mu^(-(3/2:ℝ)) := by
    rw [one_div,← Real.rpow_neg_eq_inv_rpow,← Real.rpow_natCast,
      ← Real.rpow_mul hm.le]
    norm_num
  calc
    _ = (∫ t : ℝ in Ioi 0,t^(-(1/4:ℝ))*Real.exp (-mu^2*t))*
        Real.exp (-mu^2*epsilon) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change gammaWeight t*Real.exp (-mu^2*(t+epsilon)) =
          gammaWeight t*Real.exp (-mu^2*t)*Real.exp (-mu^2*epsilon)
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
    _ = _ := by
      have hi' : (∫ t : ℝ in Ioi 0,t^(-(1/4:ℝ))*Real.exp (-mu^2*t)) =
          (1/mu^2)^(3/4:ℝ)*Real.Gamma (3/4:ℝ) := by norm_num at hi ⊢; exact hi
      rw [hi',hp]
      ring

/-- Actual weak exterior estimate. L1 is required only of the test vector,
which will be an explicitly finite-measure truncation of the exterior profile. -/
theorem actual_time_exterior_test_bound {mu epsilon delta R : ℝ}
    (hm : 0< mu) (he : 0< epsilon) (hd : 0< delta) (hR : 0< R)
    (X : Space) (g : Position) (hgi : Integrable (g:Space → ℂ) volume)
    (hg : ∀ᵐ x ∂volume,g x≠0 → R+delta< dist x X) :
    ‖inner ℂ g (timeProfile he mu (Source.packet R X))‖ ≤
      exteriorConstant mu delta*‖g‖ := by
  have hweak := actual_weak_subordination hm he g (Source.packet R X)
  have hB : Integrable (fun t => gammaWeight t*uniformTailBudget mu delta*
      Real.exp (-mu^2*(t+epsilon))*‖g‖) positiveTime := by
    apply ((gamma_mass_integrable (epsilon:=epsilon) hm).mul_const
      (uniformTailBudget mu delta*‖g‖)).congr
    exact ae_of_all _ fun t => by ring
  have hpoint : ∀ᵐ t ∂positiveTime,
      ‖(gammaWeight t:ℂ)*derivativePair mu (t+epsilon) g (Source.packet R X)‖ ≤
        gammaWeight t*uniformTailBudget mu delta*Real.exp (-mu^2*(t+epsilon))*‖g‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_weight_pos ht).le]
    have h := actual_derivative_exterior_pair_bound
      (show 0< t+epsilon from add_pos ht he) hd hR mu X g hgi hg
    have hh := mul_le_mul_of_nonneg_left h (gamma_weight_pos ht).le
    convert hh using 1 <;> ring
  have hnorm := norm_integral_le_of_norm_le hB hpoint
  rw [← hweak,norm_mul,Complex.norm_real,Real.norm_of_nonneg gamma_const_pos.le] at hnorm
  have hI : (∫ t,gammaWeight t*uniformTailBudget mu delta*
      Real.exp (-mu^2*(t+epsilon))*‖g‖ ∂positiveTime) =
      Real.Gamma (3/4:ℝ)*exteriorConstant mu delta*Real.exp (-mu^2*epsilon)*‖g‖ := by
    calc
      _ = (∫ t,gammaWeight t*Real.exp (-mu^2*(t+epsilon)) ∂positiveTime)*
          uniformTailBudget mu delta*‖g‖ := by
        rw [← integral_mul_const,← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun t => by ring
      _ = _ := by rw [gamma_mass_integral hm]; unfold exteriorConstant; ring
  rw [hI] at hnorm
  have hexp : Real.exp (-mu^2*epsilon)≤1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg mu)) he.le
  have hIle : Real.Gamma (3/4:ℝ)*exteriorConstant mu delta*
      Real.exp (-mu^2*epsilon)*‖g‖ ≤
      Real.Gamma (3/4:ℝ)*(exteriorConstant mu delta*‖g‖) := by
    have h := mul_le_mul_of_nonneg_left hexp
      (show 0≤ Real.Gamma (3/4:ℝ)*exteriorConstant mu delta*‖g‖ by
        exact mul_nonneg (mul_nonneg gamma_const_pos.le (exterior_constant_nonneg hm hd))
          (norm_nonneg g))
    convert h using 1 <;> ring
  exact (mul_le_mul_iff_right₀ gamma_const_pos).mp (hnorm.trans hIle)

def exteriorSet (R delta : ℝ) (X : Space) : Set Space := {x | R+delta< dist x X}

theorem exterior_set_measurable (R delta : ℝ) (X : Space) :
    MeasurableSet (exteriorSet R delta X) := by
  exact measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable

def mask (S : Set Space) (hS : MeasurableSet S) (v : Position) : Position :=
  ((Lp.memLp v).indicator hS).toLp (S.indicator (v:Space → ℂ))

theorem mask_ae (S : Set Space) (hS : MeasurableSet S) (v : Position) :
    mask S hS v =ᵐ[volume] S.indicator (v:Space → ℂ) :=
  ((Lp.memLp v).indicator hS).coeFn_toLp

private theorem position_norm_sq (v : Position) : ‖v‖^2=∫ x,‖v x‖^2 := by
  have hi := congrArg (fun z : ℂ => RCLike.re z) (L2.inner_def v v)
  change RCLike.re (inner ℂ v v) = RCLike.re (∫ a, inner ℂ (v a) (v a)) at hi
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner v v)] at hi
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using hi

private theorem mask_ball_integrable (v : Position) (n : ℕ) :
    Integrable (mask (Metric.ball (0:Space) ((n:ℝ)+1)) measurableSet_ball v:Space → ℂ) volume := by
  let B : Set Space := Metric.ball 0 ((n:ℝ)+1)
  letI : IsFiniteMeasure ((volume:Measure Space).restrict B) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : (volume:Measure Space) B<∞)⟩
  have hOn : IntegrableOn (v:Space → ℂ) B volume :=
    MemLp.integrable (by norm_num) ((Lp.memLp v).mono_measure Measure.restrict_le_self)
  have hi := (integrable_indicator_iff measurableSet_ball).mpr hOn
  exact hi.congr (mask_ae B measurableSet_ball v).symm

private theorem ball_mask_norm_sq_tendsto (v : Position) :
    Tendsto (fun n : ℕ => ‖mask (Metric.ball (0:Space) ((n:ℝ)+1)) measurableSet_ball v‖^2)
      atTop (𝓝 (‖v‖^2)) := by
  let F : ℕ → Space → ℝ := fun n x =>
    ‖(Metric.ball (0:Space) ((n:ℝ)+1)).indicator (v:Space → ℂ) x‖^2
  have hi : Integrable (fun x => ‖v x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hlim : ∀ᵐ x ∂volume,Tendsto (fun n => F n x) atTop (𝓝 (‖v x‖^2)) := by
    exact ae_of_all _ fun x => by
      have hevent : ∀ᶠ n : ℕ in atTop,x∈Metric.ball (0:Space) ((n:ℝ)+1) := by
        obtain ⟨n0,hn0⟩ := exists_nat_gt ‖x‖
        filter_upwards [eventually_ge_atTop n0] with n hn
        rw [Metric.mem_ball,dist_zero_right]
        have hle : (n0:ℝ)≤(n:ℝ) := by exact_mod_cast hn
        linarith
      apply tendsto_const_nhds.congr'
      filter_upwards [hevent] with n hn
      simp only [F,Set.indicator_of_mem hn]
  have hdom : ∀ n,∀ᵐ x ∂volume,‖F n x‖≤‖v x‖^2 := by
    intro n
    exact ae_of_all _ fun x => by
      unfold F
      by_cases hx : x∈Metric.ball (0:Space) ((n:ℝ)+1)
      · simp [hx]
      · simp [hx,sq_nonneg]
  have h := tendsto_integral_of_dominated_convergence (fun x => ‖v x‖^2)
    (F:=F) (fun n => (((Lp.aestronglyMeasurable v).indicator measurableSet_ball).norm).pow 2) hi hdom hlim
  have hN (n : ℕ) : ‖mask (Metric.ball (0:Space) ((n:ℝ)+1)) measurableSet_ball v‖^2 = ∫ x,F n x := by
    rw [position_norm_sq]
    apply integral_congr_ae
    filter_upwards [mask_ae (Metric.ball (0:Space) ((n:ℝ)+1)) measurableSet_ball v] with x hx
    rw [hx]
  simpa only [← hN,← position_norm_sq] using h

/-- The original localized law, on the ACTUAL physical Fourier multiplier and
ORIGINAL normalized sharp packet, with the larger explicit C' budget.
No kernel representation, weak identity or exterior bound is supplied as input. -/
theorem actual_sharp_exterior_norm {mu epsilon delta R : ℝ}
    (hm : 0< mu) (he : 0< epsilon) (hd : 0< delta) (hR : 0< R) (X : Space) :
    ‖mask (exteriorSet R delta X) (exterior_set_measurable R delta X)
      (timeProfile he mu (Source.packet R X))‖ ≤ exteriorConstant mu delta := by
  let v : Position := timeProfile he mu (Source.packet R X)
  let O : Set Space := exteriorSet R delta X
  let hO : MeasurableSet O := exterior_set_measurable R delta X
  let w : Position := mask O hO v
  let wN : ℕ → Position := fun n => mask (Metric.ball (0:Space) ((n:ℝ)+1)) measurableSet_ball w
  have hC := exterior_constant_nonneg hm hd
  have hN (n : ℕ) : ‖wN n‖≤ exteriorConstant mu delta := by
    have hsup : ∀ᵐ x ∂volume,wN n x≠0 → R+delta< dist x X := by
      filter_upwards [mask_ae (Metric.ball (0:Space) ((n:ℝ)+1)) measurableSet_ball w,
        mask_ae O hO v] with x hx hw hne
      by_cases hB : x∈Metric.ball (0:Space) ((n:ℝ)+1)
      · rw [Set.indicator_of_mem hB] at hx
        have hxo : x∈O := by
          by_contra hh
          rw [hw,Set.indicator_of_notMem hh] at hx
          exact hne hx
        exact hxo
      · rw [Set.indicator_of_notMem hB] at hx
        exact (hne hx).elim
    have hp := actual_time_exterior_test_bound hm he hd hR X (wN n)
      (mask_ball_integrable w n) hsup
    have hinner : inner ℂ (wN n) v=((‖wN n‖^2:ℝ):ℂ) := by
      have hself : inner ℂ (wN n) (wN n) = ((‖wN n‖^2:ℝ):ℂ) := by
        simpa only [Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (wN n))
      apply Eq.trans (b := inner ℂ (wN n) (wN n)) ?_ hself
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [mask_ae (Metric.ball (0:Space) ((n:ℝ)+1)) measurableSet_ball w,
        mask_ae O hO v] with x hx hw
      by_cases hB : x∈Metric.ball (0:Space) ((n:ℝ)+1)
      · by_cases ho : x∈O
        · simp only [Set.indicator_of_mem hB,Set.indicator_of_mem ho] at hx hw
          rw [hx,hw]
        · simp only [Set.indicator_of_mem hB] at hx
          simp only [Set.indicator_of_notMem ho] at hw
          rw [hx,hw]
          simp
      · simp only [Set.indicator_of_notMem hB] at hx
        rw [hx]
        simp
    change ‖inner ℂ (wN n) v‖≤ exteriorConstant mu delta*‖wN n‖ at hp
    rw [hinner,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hp
    nlinarith [norm_nonneg (wN n)]
  have hsq : ‖w‖^2≤(exteriorConstant mu delta)^2 := by
    have hlim := ball_mask_norm_sq_tendsto w
    apply le_of_tendsto hlim
    exact Eventually.of_forall fun n =>
      (sq_le_sq₀ (norm_nonneg (wN n)) hC).mpr (hN n)
  change ‖w‖≤ exteriorConstant mu delta
  nlinarith [norm_nonneg w]

theorem actual_sharp_exterior_eLpNorm {mu epsilon delta R : ℝ}
    (hm : 0< mu) (he : 0< epsilon) (hd : 0< delta) (hR : 0< R) (X : Space) :
    eLpNorm ((exteriorSet R delta X).indicator
      (timeProfile he mu (Source.packet R X):Space → ℂ)) 2 volume ≤
      ENNReal.ofReal (8*(mu^2+56/(Real.exp 1*delta^2))*mu^(-(3/2:ℝ))) := by
  have hn := actual_sharp_exterior_norm hm he hd hR X
  rw [← eLpNorm_congr_ae (mask_ae (exteriorSet R delta X)
    (exterior_set_measurable R delta X) (timeProfile he mu (Source.packet R X))),
    ← Lp.enorm_def,← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal hn

end SixBirdsQGGR.Literature.ActualHeatLocalization.Continuation

end
