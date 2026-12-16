import SixBirdsQGGR.Routes.TaylorQuantum

noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval
namespace SixBirdsQGGR.Routes.TaylorRemainder
open Jensen

theorem residual_at_center (f : ℝ → ℝ) (μ κ : ℝ) : residual f μ κ μ=0 := by simp [residual]

theorem zero_spread_return {A : Type*} [Fintype A] (p : Law A) (s : A → ℝ)
 (f : ℝ → ℝ) (hv : variance p s=0) : defect p s f=0 ∧ thirdMoment p s=0 := by
 have hs := (variance_zero_iff_support p s).mp hv
 have ht (a : A) : p.mass a*f (s a)=p.mass a*f (mean p s) := by
  by_cases hp : 0<p.mass a
  · rw [hs a hp]
  · have hz : p.mass a=0 := le_antisymm (not_lt.mp hp) (p.nonneg a)
    rw [hz,zero_mul,zero_mul]
 constructor
 · unfold defect
   simp only [ht,← Finset.sum_mul,p.total,one_mul,sub_self]
 · unfold thirdMoment
   apply Finset.sum_eq_zero
   intro a _
   by_cases hp : 0<p.mass a
   · rw [hs a hp,sub_self,abs_zero,zero_pow (by decide),mul_zero]
   · have hz : p.mass a=0 := le_antisymm (not_lt.mp hp) (p.nonneg a)
     rw [hz,zero_mul]

theorem zero_spread_remainder {A : Type*} [Fintype A] (p : Law A) (s : A → ℝ)
 (f : ℝ → ℝ) (κ M : ℝ) (hv : variance p s=0) :
 |defect p s f-(κ/2)*variance p s|=(M/6)*thirdMoment p s := by
 obtain ⟨hd,hm⟩:=zero_spread_return p s f hv
 rw [hd,hm,hv,mul_zero,mul_zero,sub_zero,abs_zero]

theorem zero_spread_actual_readout {I A K : Type*} [Fintype I] [DecidableEq I]
 [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
 (labels : I → A) (ρ : Density I) (τ : Density K) (s : A → ℝ)
 (U : ℝ → CMatrix K K) (O : CMatrix K K) (hv : variance (sectorLaw labels ρ) s=0) :
 actualReadout ρ τ (fun i=>U (s (labels i))) O-response τ U O (mean (sectorLaw labels ρ) s)=0 ∧
 thirdMoment (sectorLaw labels ρ) s=0 := by
 rw [actual_sector_mixture]
 exact zero_spread_return (sectorLaw labels ρ) s (response τ U O) hv

def radialExample (x : ℝ) : ℝ := x^3/6-x^5/20
def radialExampleD1 (x : ℝ) : ℝ := x^2/2-x^4/4
def radialExampleD2 (x : ℝ) : ℝ := x-x^3

theorem radialExample_hasDeriv (x : ℝ) : HasDerivAt radialExample (radialExampleD1 x) x := by
 convert (((hasDerivAt_id x).pow 3).div_const 6).sub (((hasDerivAt_id x).pow 5).div_const 20) using 1 <;>
   simp [radialExample,radialExampleD1] <;> ring

theorem radialExampleD1_hasDeriv (x : ℝ) : HasDerivAt radialExampleD1 (radialExampleD2 x) x := by
 convert (((hasDerivAt_id x).pow 2).div_const 2).sub (((hasDerivAt_id x).pow 4).div_const 4) using 1 <;>
   simp [radialExampleD1,radialExampleD2] <;> ring

theorem radialExampleD2_hasDeriv (x : ℝ) : HasDerivAt radialExampleD2 (1-3*x^2) x := by
 convert (hasDerivAt_id x).sub ((hasDerivAt_id x).pow 3) using 1 <;>
   simp [radialExampleD2] <;> ring

theorem radialExample_deriv : deriv radialExample=radialExampleD1 := funext (fun x=>(radialExample_hasDeriv x).deriv)
theorem radialExample_second : deriv (deriv radialExample)=radialExampleD2 := by
 rw [radialExample_deriv]
 exact funext (fun x=>(radialExampleD1_hasDeriv x).deriv)

theorem radialExample_third (x : ℝ) : deriv (deriv (deriv radialExample)) x=1-3*x^2 := by
 rw [radialExample_second]
 exact (radialExampleD2_hasDeriv x).deriv

theorem radial_premise_without_uniform_third :
 (ContDiff ℝ 2 radialExample) ∧
 (∀ x∈Icc (-1:ℝ) 1, |deriv (deriv radialExample) x-0|≤1*|x-0|) ∧
 ¬ (∀ x∈Icc (-1:ℝ) 1, |deriv (deriv (deriv radialExample)) x|≤1) := by
 refine ⟨by unfold radialExample; fun_prop,?_,?_⟩
 · intro x hx
   rw [radialExample_second]
   simp only [sub_zero,one_mul]
   have hn : 0≤1-x^2 := by nlinarith [hx.1,hx.2]
   have hu : 1-x^2≤1 := by nlinarith [sq_nonneg x]
   have he : radialExampleD2 x=x*(1-x^2) := by unfold radialExampleD2; ring
   rw [he,abs_mul,abs_of_nonneg hn]
   exact mul_le_of_le_one_right (abs_nonneg x) hu
 · intro h
   have ht := h 1 (by constructor <;> norm_num)
   rw [radialExample_third] at ht
   norm_num at ht

def cubicExample (x : ℝ) : ℝ := x^3/6

theorem cubicExample_hasDeriv (x : ℝ) : HasDerivAt cubicExample (x^2/2) x := by
 convert ((hasDerivAt_id x).pow 3).div_const 6 using 1 <;> simp [cubicExample] <;> ring

theorem cubicExample_second (x : ℝ) : deriv (deriv cubicExample) x=x := by
 have he : deriv cubicExample=(fun y:ℝ=>y^2/2) := funext (fun y=>(cubicExample_hasDeriv y).deriv)
 rw [he]
 have h := (((hasDerivAt_id x).pow 2).div_const 2).deriv
 convert h using 1 <;> simp <;> ring

theorem cubic_radial_hypothesis : ContDiff ℝ 2 cubicExample ∧
 (∀ t:ℝ, |deriv (deriv cubicExample) t-0|≤1*|t-0|) := by
 refine ⟨by unfold cubicExample; fun_prop,?_⟩
 intro t
 rw [cubicExample_second]
 simp

theorem exact_sixth_residual (x : ℝ) :
 |residual cubicExample 0 0 x|=(1/6:ℝ)*|x|^3 := by
 have hd : deriv cubicExample 0=0 := by simpa using (cubicExample_hasDeriv 0).deriv
 simp [residual,cubicExample,hd,abs_div,abs_pow]
 ring

theorem wrong_twelfth_rejected :
 ¬ (|residual cubicExample 0 0 1|≤(1/12:ℝ)*|1-0|^3) := by
 rw [exact_sixth_residual]
 norm_num

end SixBirdsQGGR.Routes.TaylorRemainder
