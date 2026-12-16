import Lean.Util.CollectAxioms
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
import SixBirdsQGGR.Process.TangentEnergy
import SixBirdsQGGR.Process.WitnessMeasurement

/-! P1170 SOURCE ONLY, uncompiled. Explicit finite laws and two independent
fair bits; no signed witness is asserted to be a POVM. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Process.D4Likelihood.Randomization

abbrev Coins := Fin 2 × Fin 2
def coinMass (_ : Coins) : ℝ := 1/4
def accepts (high : Bool) (c : Coins) : Prop :=
  if high then c.1=1 ∨ c.2=1 else c.1=1 ∧ c.2=1
instance acceptsDecidable (high : Bool) (c : Coins) : Decidable (accepts high c) := by
  unfold accepts
  infer_instance
def kernel (high : Bool) : ℝ := ∑ c : Coins, if accepts high c then coinMass c else 0

theorem coin_product (c : Coins) : coinMass c=(1/2 : ℝ)*(1/2) := by norm_num [coinMass]
theorem coin_sum : (∑ c : Coins, coinMass c)=1 := by
  norm_num [coinMass,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem kernel_low : kernel false=1/4 := by
  norm_num [kernel,accepts,coinMass,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem kernel_high : kernel true=3/4 := by
  norm_num [kernel,accepts,coinMass,Fintype.sum_prod_type,Fin.sum_univ_two]

variable {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
def mass (w : I → ℝ) : ℝ := ∑ i, |w i|
def choice (w : I → ℝ) (i : I) : ℝ := |w i|/mass w
def high (w : ℝ) (o selected : O) : Bool :=
  if 0 ≤ w then decide (o=selected) else !decide (o=selected)
def conditional (w : ℝ) (b : O → ℝ) (selected : O) : ℝ :=
  ∑ o, b o*kernel (high w o selected)
def score (w : I → ℝ) (b : I → O → ℝ) (selected : O) : ℝ := ∑ i, w i*b i selected
def joint (w : I → ℝ) (b : I → O → ℝ) (i : I) (o : O) (c : Coins) : ℝ :=
  choice w i*b i o*coinMass c
def success (w : I → ℝ) (b : I → O → ℝ) (selected : O) : ℝ :=
  ∑ i, ∑ o, ∑ c : Coins,
    if accepts (high (w i) o selected) c then joint w b i o c else 0
def failure (w : I → ℝ) (b : I → O → ℝ) (selected : O) : ℝ :=
  ∑ i, ∑ o, ∑ c : Coins,
    if accepts (high (w i) o selected) c then 0 else joint w b i o c
def reportExpectation (w : I → ℝ) (b : I → O → ℝ) (selected : O) (u v : ℝ) : ℝ :=
  ∑ i, ∑ o, ∑ c : Coins, joint w b i o c *
    (if accepts (high (w i) o selected) c then u else v)

theorem mass_nonneg (w : I → ℝ) : 0 ≤ mass w :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
theorem mass_pos_of_score_ne_zero (w : I → ℝ) (b : I → O → ℝ) (selected : O)
    (hs : score w b selected ≠ 0) : 0 < mass w := by
  by_contra hn
  have hz : mass w=0 := le_antisymm (le_of_not_gt hn) (mass_nonneg w)
  have hw (i : I) : w i=0 := by
    have hi : |w i| ≤ mass w :=
      Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
    rw [hz] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  apply hs
  simp [score,hw]
theorem choice_nonneg (w : I → ℝ) : ∀ i, 0 ≤ choice w i :=
  fun i => div_nonneg (abs_nonneg _) (mass_nonneg w)
theorem choice_sum (w : I → ℝ) (hm : 0 < mass w) : (∑ i, choice w i)=1 := by
  change (∑ i, |w i| / mass w)=1
  rw [← Finset.sum_div]
  exact div_self hm.ne'

theorem kernel_affine (w : ℝ) (o selected : O) :
    kernel (high w o selected)=
      if 0 ≤ w then 1/4+(if o=selected then 1/2 else 0)
      else 3/4-(if o=selected then 1/2 else 0) := by
  by_cases hw : 0 ≤ w <;> by_cases ho : o=selected <;>
    norm_num [high,hw,ho,kernel_low,kernel_high]

theorem conditional_formula (w : ℝ) (b : O → ℝ) (selected : O)
    (hb : (∑ o, b o)=1) :
    conditional w b selected=if 0 ≤ w then 1/4+b selected/2 else 3/4-b selected/2 := by
  have hh : (∑ o, b o*(if o=selected then (1/2 : ℝ) else 0))=b selected/2 := by
    simp [mul_ite,div_eq_mul_inv]
  simp_rw [conditional,kernel_affine]
  by_cases hw : 0 ≤ w
  · simp only [if_pos hw,mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hb,hh]
    ring
  · simp only [if_neg hw,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,hb,hh]
    ring

theorem conditional_bounds (w : ℝ) (b : O → ℝ) (selected : O)
    (hb0 : ∀ o, 0 ≤ b o) (hb1 : (∑ o, b o)=1) :
    1/4 ≤ conditional w b selected ∧ conditional w b selected ≤ 3/4 := by
  have hq0 := hb0 selected
  have hq1 : b selected ≤ 1 := by
    rw [← hb1]
    exact Finset.single_le_sum (fun o _ => hb0 o) (Finset.mem_univ selected)
  rw [conditional_formula w b selected hb1]
  split_ifs <;> constructor <;> linarith

theorem joint_nonneg (w : I → ℝ) (b : I → O → ℝ)
    (hb0 : ∀ i o, 0 ≤ b i o) (i : I) (o : O) (c : Coins) : 0 ≤ joint w b i o c := by
  exact mul_nonneg (mul_nonneg (choice_nonneg w i) (hb0 i o)) (by norm_num [coinMass])
theorem joint_sum (w : I → ℝ) (hm : 0 < mass w) (b : I → O → ℝ)
    (hb1 : ∀ i, (∑ o, b i o)=1) : (∑ i, ∑ o, ∑ c : Coins, joint w b i o c)=1 := by
  simp_rw [joint,← Finset.mul_sum,coin_sum,mul_one]
  simp_rw [← Finset.mul_sum,hb1,mul_one]
  exact choice_sum w hm

/-- Both deterministic public reports partition the SAME complete atomic
law. This proves the returned output is Bernoulli, not merely a score range. -/
theorem success_failure_sum (w : I → ℝ) (hm : 0 < mass w) (b : I → O → ℝ)
    (selected : O) (hb1 : ∀ i, (∑ o, b i o)=1) :
    success w b selected+failure w b selected=1 := by
  unfold success failure
  simp_rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ∑ o, ∑ c : Coins, joint w b i o c := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro o ho
      apply Finset.sum_congr rfl
      intro c hc
      by_cases h : accepts (high (w i) o selected) c <;> simp [h]
    _ = 1 := joint_sum w hm b hb1

theorem reportExpectation_return (w : I → ℝ) (b : I → O → ℝ)
    (selected : O) (u v : ℝ) :
    reportExpectation w b selected u v=success w b selected*u+failure w b selected*v := by
  unfold reportExpectation success failure
  simp_rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro o ho
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h : accepts (high (w i) o selected) c <;> simp [h]

theorem coin_return (a : ℝ) (high : Bool) :
    (∑ c : Coins, if accepts high c then a*coinMass c else 0)=a*kernel high := by
  rw [kernel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h : accepts high c <;> simp [h]
theorem success_mixture (w : I → ℝ) (b : I → O → ℝ) (selected : O) :
    success w b selected=∑ i, choice w i*conditional (w i) (b i) selected := by
  unfold success
  simp_rw [joint,coin_return,conditional,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro o ho
  ring

theorem success_bounds (w : I → ℝ) (hm : 0 < mass w) (b : I → O → ℝ) (selected : O)
    (hb0 : ∀ i o, 0 ≤ b i o) (hb1 : ∀ i, (∑ o, b i o)=1) :
    1/4 ≤ success w b selected ∧ success w b selected ≤ 3/4 := by
  rw [success_mixture]
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (conditional_bounds (w i) (b i) selected (hb0 i) (hb1 i)).1 (choice_nonneg w i))
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (conditional_bounds (w i) (b i) selected (hb0 i) (hb1 i)).2 (choice_nonneg w i))
  rw [← Finset.sum_mul,choice_sum w hm,one_mul] at hlo hhi
  exact ⟨hlo,hhi⟩

theorem weighted_conditional (w : ℝ) (b : O → ℝ) (selected : O) (hb1 : (∑ o, b o)=1) :
    |w| *conditional w b selected=|w|/2+(w*b selected-w/2)/2 := by
  rw [conditional_formula w b selected hb1]
  by_cases hw : 0 ≤ w
  · rw [if_pos hw,abs_of_nonneg hw]
    ring
  · rw [if_neg hw,abs_of_neg (lt_of_not_ge hw)]
    ring

theorem success_score (w : I → ℝ) (hm : 0 < mass w) (b : I → O → ℝ) (selected : O)
    (hb1 : ∀ i, (∑ o, b i o)=1) :
    success w b selected=1/2+(score w b selected-(∑ i, w i)/2)/(2*mass w) := by
  have hs : (∑ i, |w i| *conditional (w i) (b i) selected)=
      mass w/2+(score w b selected-(∑ i, w i)/2)/2 := by
    simp_rw [weighted_conditional _ _ selected (hb1 _)]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,mass,score]
  rw [success_mixture]
  calc
    (∑ i, choice w i*conditional (w i) (b i) selected)=
        (∑ i, |w i| *conditional (w i) (b i) selected)/mass w := by
      simp only [choice,div_mul_eq_mul_div,Finset.sum_div]
    _ = _ := by rw [hs]; field_simp [hm.ne'] <;> ring

end SixBirdsQGGR.Process.D4Likelihood.Randomization

/-! P1170 SOURCE ONLY. Reusable real analytic likelihood lemmas, not an
assumed optimizer result or a finite realized-data/cosmological likelihood. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Process.D4Likelihood.Bernoulli

def logL (p θ : ℝ) : ℝ := p*Real.log θ+(1-p)*Real.log (1-θ)
def kl (p q : ℝ) : ℝ := p*Real.log (p/q)+(1-p)*Real.log ((1-p)/(1-q))
/-- Eq. dchi_def: FIRST argument is TEST population, second is TRAIN fit. -/
def delta (test train : ℝ) : ℝ := -2*(logL test train-logL test test)
def Interior (p : ℝ) : Prop := 0 < p ∧ p < 1
def ParameterDomain : Set ℝ := Set.Icc (1/4) (3/4)

theorem logL_difference (p q : ℝ) (hp : Interior p) (hq : Interior q) :
    logL p q-logL p p=p*Real.log (q/p)+(1-p)*Real.log ((1-q)/(1-p)) := by
  rw [Real.log_div hq.1.ne' hp.1.ne',
    Real.log_div (sub_pos.mpr hq.2).ne' (sub_pos.mpr hp.2).ne']
  unfold logL
  ring

/-- GLOBAL maximum on the entire open unit interval, hence on the compact
domain below. No supplied maximizer, derivative sign or optimizer flag. -/
theorem global_max (p q : ℝ) (hp : Interior p) (hq : Interior q) : logL p q ≤ logL p p := by
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq.1 hp.1)) hp.1.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq.2) (sub_pos.mpr hp.2)))
    (sub_pos.mpr hp.2).le
  have hz : p*(q/p-1)+(1-p)*((1-q)/(1-p)-1)=0 := by
    field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne']
    ring
  have h := add_le_add h1 h2
  rw [hz,← logL_difference p q hp hq] at h
  linarith

theorem domain_interior {p : ℝ} (hp : p ∈ ParameterDomain) : Interior p := by
  constructor <;> dsimp [ParameterDomain] at hp <;> linarith [hp.1,hp.2]
theorem fitted_global_max (p : ℝ) (hp : p ∈ ParameterDomain) :
    p ∈ ParameterDomain ∧ ∀ θ ∈ ParameterDomain, logL p θ ≤ logL p p :=
  ⟨hp,fun θ hθ => global_max p θ (domain_interior hp) (domain_interior hθ)⟩

theorem delta_eq_two_kl (p q : ℝ) (hp : Interior p) (hq : Interior q) : delta p q=2*kl p q := by
  unfold delta kl logL
  rw [Real.log_div hp.1.ne' hq.1.ne',
    Real.log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hq.2).ne']
  ring
theorem delta_nonneg (p q : ℝ) (hp : Interior p) (hq : Interior q) : 0 ≤ delta p q := by
  have h := global_max p q hp hq
  unfold delta
  linarith

/-- The upper bound is independently derived from log x≤x−1 in BOTH terms.
The denominator belongs to the SECOND KL argument (the transferred fit). -/
theorem kl_quadratic_bound (p q : ℝ) (hp : Interior p) (hq : Interior q) :
    kl p q ≤ (p-q)^2/(q*(1-q)) := by
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hp.1 hq.1)) hp.1.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)))
    (sub_pos.mpr hp.2).le
  have he : p*(p/q-1)+(1-p)*((1-p)/(1-q)-1)=(p-q)^2/(q*(1-q)) := by
    field_simp [hq.1.ne',(sub_pos.mpr hq.2).ne']
    ring
  exact (add_le_add h1 h2).trans_eq he

theorem denominator_lower {q : ℝ} (hq : q ∈ ParameterDomain) : 3/16 ≤ q*(1-q) := by
  have h : 0 ≤ (q-1/4)*(3/4-q) := mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2)
  nlinarith
theorem delta_quadratic_bound (p q : ℝ) (hp : p ∈ ParameterDomain) (hq : q ∈ ParameterDomain) :
    0 ≤ delta p q ∧ delta p q ≤ (32/3)*(p-q)^2 := by
  have hpi := domain_interior hp
  have hqi := domain_interior hq
  have hden : 0 < q*(1-q) := mul_pos hqi.1 (sub_pos.mpr hqi.2)
  have hkl := kl_quadratic_bound p q hpi hqi
  have hd := denominator_lower hq
  have hdiv : (p-q)^2/(q*(1-q)) ≤ (p-q)^2/(3/16) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd
  refine ⟨delta_nonneg p q hpi hqi,?_⟩
  rw [delta_eq_two_kl p q hpi hqi]
  have h := mul_le_mul_of_nonneg_left (hkl.trans hdiv) (show (0 : ℝ) ≤ 2 by norm_num)
  convert h using 1 <;> ring

def dyadic (n : ℕ) : ℝ := (1/2)^n
def majorant (M : ℝ) (n : ℕ) : ℝ := (32/(3*M^2))*(1/4)^(n+1)
theorem dyadic_bounds (n : ℕ) : 0 ≤ dyadic n ∧ dyadic n ≤ 1 := by
  induction n with
  | zero => norm_num [dyadic]
  | succ n hn =>
      simp only [dyadic,pow_succ] at *
      constructor <;> nlinarith [hn.1,hn.2]
theorem dyadic_step (n : ℕ) : dyadic n-dyadic (n+1)=(1/2 : ℝ)^(n+1) := by
  simp only [dyadic,pow_succ]
  ring
theorem dyadic_step_square (n : ℕ) : (dyadic n-dyadic (n+1))^2=(1/4 : ℝ)^(n+1) := by
  rw [dyadic_step,pow_two,← mul_pow]
  norm_num
theorem majorant_nonneg (M : ℝ) (n : ℕ) : 0 ≤ majorant M n := by
  unfold majorant
  positivity
theorem majorant_summable (M : ℝ) : Summable (majorant M) := by
  have h : Summable (fun n : ℕ => (1/4 : ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs := h.mul_left ((32/(3*M^2))*(1/4))
  convert hs using 1
  funext n
  simp only [majorant,pow_succ]
  ring

/-- Reusable path-to-audit bridge. Affine slope and interiority are explicit
generic premises; the actual process module DERIVES and supplies both. -/
theorem adjacent_bounds (p : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hp : ∀ t, 0 ≤ t → t ≤ 1 → p t ∈ ParameterDomain)
    (hslope : ∀ t s, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 → p t-p s=(t-s)/M) (n : ℕ) :
    (0 ≤ delta (p (dyadic (n+1))) (p (dyadic n)) ∧
      delta (p (dyadic (n+1))) (p (dyadic n)) ≤ majorant M n) ∧
    (0 ≤ delta (p (dyadic n)) (p (dyadic (n+1))) ∧
      delta (p (dyadic n)) (p (dyadic (n+1))) ≤ majorant M n) := by
  have hn := dyadic_bounds n
  have hn1 := dyadic_bounds (n+1)
  have hp0 := hp _ hn.1 hn.2
  have hp1 := hp _ hn1.1 hn1.2
  have hg : (p (dyadic n)-p (dyadic (n+1)))^2=
      (1/4 : ℝ)^(n+1)/M^2 := by
    rw [hslope _ _ hn.1 hn.2 hn1.1 hn1.2,div_pow,dyadic_step_square]
  have hg' : (p (dyadic (n+1))-p (dyadic n))^2=
      (1/4 : ℝ)^(n+1)/M^2 := by
    rw [sub_sq_comm,hg]
  have he : (32/3 : ℝ)*((1/4 : ℝ)^(n+1)/M^2)=majorant M n := by
    unfold majorant
    field_simp [hM.ne'] <;> ring
  have hf := delta_quadratic_bound _ _ hp1 hp0
  have hr := delta_quadratic_bound _ _ hp0 hp1
  rw [hg',he] at hf
  rw [hg,he] at hr
  exact ⟨hf,hr⟩

end SixBirdsQGGR.Process.D4Likelihood.Bernoulli

/-! P1170 SOURCE ONLY. Actual lawful protocol on the existing original
processPath. No endpoint/probability/fit/majorant field is assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.D4Likelihood
open ProductFrame

abbrev Outcome := Qubit × Qubit × Qubit
abbrev weight := WitnessMeasurement.weight
def selected : Outcome := (0,0,0)
def base (t : ℝ) (r : Settings) (o : Outcome) : ℝ :=
  (MeasurementReturn.probability r o.1 o.2.1 o.2.2 (TangentEnergy.processPath t)).re
def realScore (t : ℝ) : ℝ := Randomization.score weight (base t) selected
def M : ℝ := Randomization.mass weight
def p (t : ℝ) : ℝ := Randomization.success weight (base t) selected

theorem base_law (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : Settings) (o : Outcome) :
    0 ≤ base t r o ∧ base t r o ≤ 1 := by
  have h : 0 ≤ MeasurementReturn.probability r o.1 o.2.1 o.2.2 (TangentEnergy.processPath t) ∧
      MeasurementReturn.probability r o.1 o.2.1 o.2.2 (TangentEnergy.processPath t) ≤ 1 := by
    rw [← TangentEnergy.processPath_return t ht0 ht1]
    exact MeasurementReturn.probability_law r o.1 o.2.1 o.2.2
      WitnessModel.target WitnessModel.target_normalized
        (Density.mix t ht0 ht1 (diagonalDensity WitnessModel.control) WitnessModel.control)
  exact ⟨(Complex.nonneg_iff.mp h.1).1,(Complex.le_def.mp h.2).1⟩

theorem base_normalized (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : Settings) :
    (∑ o : Outcome, base t r o)=1 := by
  have h := MeasurementReturn.probability_normalized r WitnessModel.target WitnessModel.target_normalized
    (Density.mix t ht0 ht1 (diagonalDensity WitnessModel.control) WitnessModel.control)
  rw [TangentEnergy.processPath_return t ht0 ht1] at h
  have hr := congrArg Complex.re h
  simpa [base,Fintype.sum_prod_type] using hr

/-- All selected-event weights are the ACTUAL WitnessMeasurement weights. -/
theorem realScore_return (t : ℝ) :
    realScore t=(WitnessMeasurement.measured (TangentEnergy.processPath t)).re := by
  rw [WitnessMeasurement.measured_selected]
  simp [realScore,Randomization.score,MeasurementReturn.measured,base,selected,
    WitnessMeasurement.weight,Complex.mul_re]

/-- Exact real score on the entire affine matrix path, including both actual
endpoints. Lawful protocol use below is restricted to 0≤t≤1. -/
theorem realScore_affine (t : ℝ) : realScore t=2*t-1/16 := by
  rw [realScore_return,WitnessMeasurement.measured_trace]
  calc
    (Matrix.trace (WitnessModel.witness*TangentEnergy.processPath t)).re =
        t*(WitnessModel.readout WitnessModel.classical).re+
          (1-t)*(WitnessModel.readout WitnessModel.coherent).re := by
      simp [TangentEnergy.processPath,WitnessModel.readout,Matrix.mul_add,
        Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,Complex.real_smul]
    _ = _ := by
      rw [WitnessModel.classical_value,WitnessModel.coherent_value]
      norm_num <;> ring

theorem actual_score_endpoints : realScore 0=-(1/16 : ℝ) ∧ realScore 1=31/16 := by
  constructor <;> rw [realScore_affine] <;> norm_num
theorem mass_positive : 0 < M := by
  apply Randomization.mass_pos_of_score_ne_zero weight (base 0) selected
  change realScore 0 ≠ 0
  rw [actual_score_endpoints.1]
  norm_num

/-- Full finite atomic law: actual setting choice, actual tomography report,
and independent TWO fair bits. No selected branch is conditioned/renormalized. -/
theorem actual_joint_law (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ (r : Settings) (o : Outcome) (c : Randomization.Coins),
      0 ≤ Randomization.joint weight (base t) r o c) ∧
    (∑ r : Settings, ∑ o : Outcome, ∑ c : Randomization.Coins,
      Randomization.joint weight (base t) r o c)=1 := by
  exact ⟨Randomization.joint_nonneg weight (base t) (fun r o => (base_law t ht0 ht1 r o).1),
    Randomization.joint_sum weight mass_positive (base t) (base_normalized t ht0 ht1)⟩

theorem probability_interior (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p t ∈ Bernoulli.ParameterDomain := by
  exact Randomization.success_bounds weight mass_positive (base t) selected
    (fun r o => (base_law t ht0 ht1 r o).1) (base_normalized t ht0 ht1)
theorem actual_failure_probability (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Randomization.failure weight (base t) selected=1-p t := by
  have h := Randomization.success_failure_sum weight mass_positive (base t) selected
    (base_normalized t ht0 ht1)
  change p t+Randomization.failure weight (base t) selected=1 at h
  linarith
theorem probability_score (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p t=1/2+(realScore t-(∑ r : Settings, weight r)/2)/(2*M) :=
  Randomization.success_score weight mass_positive (base t) selected (base_normalized t ht0 ht1)
theorem probability_slope (t s : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : p t-p s=(t-s)/M := by
  rw [probability_score t ht0 ht1,probability_score s hs0 hs1,realScore_affine,realScore_affine]
  field_simp [mass_positive.ne']
  ring
theorem probability_strictly_nonconstant : p 1-p 0=1/M ∧ p 1 ≠ p 0 := by
  have h := probability_slope 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn : 1/M ≠ 0 := div_ne_zero one_ne_zero mass_positive.ne'
  constructor
  · simpa using h
  · intro he
    apply hn
    simpa [he] using h.symm

/-- Literal finite population expected log likelihood of the actual reported
Y. The model probability θ is the candidate, not the physical path parameter. -/
def populationLogLikelihood (t θ : ℝ) : ℝ := Randomization.reportExpectation
  weight (base t) selected (Real.log θ) (Real.log (1-θ))
theorem population_likelihood_return (t θ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    populationLogLikelihood t θ=Bernoulli.logL (p t) θ := by
  rw [populationLogLikelihood,Randomization.reportExpectation_return,
    actual_failure_probability t ht0 ht1]
  change p t*Real.log θ+(1-p t)*Real.log (1-θ)=_
  rfl
theorem population_fit_global (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p t ∈ Bernoulli.ParameterDomain ∧ ∀ θ ∈ Bernoulli.ParameterDomain,
      populationLogLikelihood t θ ≤ populationLogLikelihood t (p t) := by
  refine ⟨probability_interior t ht0 ht1,?_⟩
  intro θ hθ
  rw [population_likelihood_return t θ ht0 ht1,population_likelihood_return t (p t) ht0 ht1]
  exact Bernoulli.global_max _ _ (Bernoulli.domain_interior (probability_interior t ht0 ht1))
    (Bernoulli.domain_interior hθ)

def stageProbability (n : ℕ) : ℝ := p (Bernoulli.dyadic n)
def stageLogLikelihood (n : ℕ) (θ : ℝ) : ℝ := Bernoulli.logL (stageProbability n) θ
def fit (n : ℕ) : ℝ := stageProbability n
/-- Delta_(n+1|n): likelihood of TEST n+1 at TRAIN n fit, per eq:dchi_def. -/
def forwardLoss (n : ℕ) : ℝ := -2*(stageLogLikelihood (n+1) (fit n)-stageLogLikelihood (n+1) (fit (n+1)))
def reverseLoss (n : ℕ) : ℝ := -2*(stageLogLikelihood n (fit (n+1))-stageLogLikelihood n (fit n))

theorem stage_likelihood_population (n : ℕ) (θ : ℝ) :
    stageLogLikelihood n θ=populationLogLikelihood (Bernoulli.dyadic n) θ := by
  have hn := Bernoulli.dyadic_bounds n
  exact (population_likelihood_return _ θ hn.1 hn.2).symm

theorem stage_fit_global (n : ℕ) :
    fit n ∈ Bernoulli.ParameterDomain ∧
      ∀ θ ∈ Bernoulli.ParameterDomain, stageLogLikelihood n θ ≤ stageLogLikelihood n (fit n) := by
  have hn := Bernoulli.dyadic_bounds n
  exact Bernoulli.fitted_global_max _ (probability_interior _ hn.1 hn.2)

theorem directional_return (n : ℕ) :
    forwardLoss n=2*Bernoulli.kl (stageProbability (n+1)) (stageProbability n) ∧
    reverseLoss n=2*Bernoulli.kl (stageProbability n) (stageProbability (n+1)) := by
  have hn := Bernoulli.domain_interior (stage_fit_global n).1
  have hn1 := Bernoulli.domain_interior (stage_fit_global (n+1)).1
  exact ⟨Bernoulli.delta_eq_two_kl _ _ hn1 hn,Bernoulli.delta_eq_two_kl _ _ hn hn1⟩

theorem actual_adjacent_bounds (n : ℕ) :
    (0 ≤ forwardLoss n ∧ forwardLoss n ≤ Bernoulli.majorant M n) ∧
    (0 ≤ reverseLoss n ∧ reverseLoss n ≤ Bernoulli.majorant M n) :=
  Bernoulli.adjacent_bounds p M mass_positive probability_interior probability_slope n
theorem independent_majorant_summable : Summable (Bernoulli.majorant M) :=
  Bernoulli.majorant_summable M
theorem both_directional_losses_summable : Summable forwardLoss ∧ Summable reverseLoss := by
  exact ⟨Summable.of_nonneg_of_le (fun n => (actual_adjacent_bounds n).1.1)
      (fun n => (actual_adjacent_bounds n).1.2) independent_majorant_summable,
    Summable.of_nonneg_of_le (fun n => (actual_adjacent_bounds n).2.1)
      (fun n => (actual_adjacent_bounds n).2.2) independent_majorant_summable⟩

end SixBirdsQGGR.Process.D4Likelihood

/- P1170 REQUEST TEXT ONLY. All 89 explicit candidates, then ALL public
generated exports/imports/full types/axioms must be audited under Root control.
No #check/#print request below is an execution receipt or runtime authority. -/
set_option pp.all true
set_option pp.proofs true
set_option pp.universes true
open SixBirdsQGGR.Process.D4Likelihood
#print prefix SixBirdsQGGR.Process.D4Likelihood

#check Randomization.Coins
#print axioms Randomization.Coins
#check Randomization.coinMass
#print axioms Randomization.coinMass
#check Randomization.accepts
#print axioms Randomization.accepts
#check Randomization.acceptsDecidable
#print axioms Randomization.acceptsDecidable
#check Randomization.kernel
#print axioms Randomization.kernel
#check Randomization.coin_product
#print axioms Randomization.coin_product
#check Randomization.coin_sum
#print axioms Randomization.coin_sum
#check Randomization.kernel_low
#print axioms Randomization.kernel_low
#check Randomization.kernel_high
#print axioms Randomization.kernel_high
#check Randomization.mass
#print axioms Randomization.mass
#check Randomization.choice
#print axioms Randomization.choice
#check Randomization.high
#print axioms Randomization.high
#check Randomization.conditional
#print axioms Randomization.conditional
#check Randomization.score
#print axioms Randomization.score
#check Randomization.joint
#print axioms Randomization.joint
#check Randomization.success
#print axioms Randomization.success
#check Randomization.failure
#print axioms Randomization.failure
#check Randomization.reportExpectation
#print axioms Randomization.reportExpectation
#check Randomization.mass_nonneg
#print axioms Randomization.mass_nonneg
#check Randomization.mass_pos_of_score_ne_zero
#print axioms Randomization.mass_pos_of_score_ne_zero
#check Randomization.choice_nonneg
#print axioms Randomization.choice_nonneg
#check Randomization.choice_sum
#print axioms Randomization.choice_sum
#check Randomization.kernel_affine
#print axioms Randomization.kernel_affine
#check Randomization.conditional_formula
#print axioms Randomization.conditional_formula
#check Randomization.conditional_bounds
#print axioms Randomization.conditional_bounds
#check Randomization.joint_nonneg
#print axioms Randomization.joint_nonneg
#check Randomization.joint_sum
#print axioms Randomization.joint_sum
#check Randomization.success_failure_sum
#print axioms Randomization.success_failure_sum
#check Randomization.reportExpectation_return
#print axioms Randomization.reportExpectation_return
#check Randomization.coin_return
#print axioms Randomization.coin_return
#check Randomization.success_mixture
#print axioms Randomization.success_mixture
#check Randomization.success_bounds
#print axioms Randomization.success_bounds
#check Randomization.weighted_conditional
#print axioms Randomization.weighted_conditional
#check Randomization.success_score
#print axioms Randomization.success_score

#check Bernoulli.logL
#print axioms Bernoulli.logL
#check Bernoulli.kl
#print axioms Bernoulli.kl
#check Bernoulli.delta
#print axioms Bernoulli.delta
#check Bernoulli.Interior
#print axioms Bernoulli.Interior
#check Bernoulli.ParameterDomain
#print axioms Bernoulli.ParameterDomain
#check Bernoulli.logL_difference
#print axioms Bernoulli.logL_difference
#check Bernoulli.global_max
#print axioms Bernoulli.global_max
#check Bernoulli.domain_interior
#print axioms Bernoulli.domain_interior
#check Bernoulli.fitted_global_max
#print axioms Bernoulli.fitted_global_max
#check Bernoulli.delta_eq_two_kl
#print axioms Bernoulli.delta_eq_two_kl
#check Bernoulli.delta_nonneg
#print axioms Bernoulli.delta_nonneg
#check Bernoulli.kl_quadratic_bound
#print axioms Bernoulli.kl_quadratic_bound
#check Bernoulli.denominator_lower
#print axioms Bernoulli.denominator_lower
#check Bernoulli.delta_quadratic_bound
#print axioms Bernoulli.delta_quadratic_bound
#check Bernoulli.dyadic
#print axioms Bernoulli.dyadic
#check Bernoulli.majorant
#print axioms Bernoulli.majorant
#check Bernoulli.dyadic_bounds
#print axioms Bernoulli.dyadic_bounds
#check Bernoulli.dyadic_step
#print axioms Bernoulli.dyadic_step
#check Bernoulli.dyadic_step_square
#print axioms Bernoulli.dyadic_step_square
#check Bernoulli.majorant_nonneg
#print axioms Bernoulli.majorant_nonneg
#check Bernoulli.majorant_summable
#print axioms Bernoulli.majorant_summable
#check Bernoulli.adjacent_bounds
#print axioms Bernoulli.adjacent_bounds

#check Outcome
#print axioms Outcome
#check weight
#print axioms weight
#check selected
#print axioms selected
#check base
#print axioms base
#check realScore
#print axioms realScore
#check M
#print axioms M
#check p
#print axioms p
#check base_law
#print axioms base_law
#check base_normalized
#print axioms base_normalized
#check realScore_return
#print axioms realScore_return
#check realScore_affine
#print axioms realScore_affine
#check actual_score_endpoints
#print axioms actual_score_endpoints
#check mass_positive
#print axioms mass_positive
#check actual_joint_law
#print axioms actual_joint_law
#check probability_interior
#print axioms probability_interior
#check actual_failure_probability
#print axioms actual_failure_probability
#check probability_score
#print axioms probability_score
#check probability_slope
#print axioms probability_slope
#check probability_strictly_nonconstant
#print axioms probability_strictly_nonconstant
#check populationLogLikelihood
#print axioms populationLogLikelihood
#check population_likelihood_return
#print axioms population_likelihood_return
#check population_fit_global
#print axioms population_fit_global
#check stageProbability
#print axioms stageProbability
#check stageLogLikelihood
#print axioms stageLogLikelihood
#check fit
#print axioms fit
#check forwardLoss
#print axioms forwardLoss
#check reverseLoss
#print axioms reverseLoss
#check stage_likelihood_population
#print axioms stage_likelihood_population
#check stage_fit_global
#print axioms stage_fit_global
#check directional_return
#print axioms directional_return
#check actual_adjacent_bounds
#print axioms actual_adjacent_bounds
#check independent_majorant_summable
#print axioms independent_majorant_summable
#check both_directional_losses_summable
#print axioms both_directional_losses_summable
set_option maxRecDepth 16384
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs false
set_option pp.proofs.withType true
set_option pp.proofs.threshold 0
set_option pp.instances true

namespace SixBirdsQGGR.Review.StarReducibilityTypeEncoding
open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str p s => node "str" #[nameJson p, toJson s]
  | .num p n => node "num" #[nameJson p, toJson n]

private def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def substringJson (s : Substring.Raw) : Json :=
  node "substring" #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceInfoJson : SourceInfo → Json
  | .none => node "none"
  | .original leading pos trailing endPos =>
      node "original" #[substringJson leading, toJson pos.byteIdx,
        substringJson trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical =>
      node "synthetic" #[toJson pos.byteIdx, toJson endPos.byteIdx, toJson canonical]

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace n => node "namespace" #[nameJson n]
  | .decl n fields => node "decl" #[nameJson n, toJson fields]

-- Array children make this an instrumentation recursion, not a proof claim.
private partial def syntaxJson : Syntax → Json
  | .missing => node "missing"
  | .node info kind args =>
      node "node" #[sourceInfoJson info, nameJson kind, Json.arr (args.map syntaxJson)]
  | .atom info val => node "atom" #[sourceInfoJson info, toJson val]
  | .ident info raw val resolved =>
      node "ident" #[sourceInfoJson info, substringJson raw, nameJson val,
        Json.arr (resolved.toArray.map preresolvedJson)]

private def dataJson : DataValue → Json
  | .ofString v => node "ofString" #[toJson v]
  | .ofBool v => node "ofBool" #[toJson v]
  | .ofName v => node "ofName" #[nameJson v]
  | .ofNat v => node "ofNat" #[toJson v]
  | .ofInt v => node "ofInt" #[toJson v]
  | .ofSyntax v => node "ofSyntax" #[syntaxJson v]

private def metadataJson (m : MData) : Json :=
  Json.arr (m.entries.toArray.map fun (k, v) => Json.arr #[nameJson k, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private structure RawState where
  -- Expr's ordinary BEq ignores binder names/annotations. ExprStructEq instead
  -- uses Expr.equal, which includes them; hash collisions still check equality.
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

-- Node IDs refer only to earlier nodes. No term/proof/metadata child is skipped.
private partial def internExpr (e : Expr) : StateM RawState Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).ids[key]? then
    return id
  let value ← match e with
    | .bvar i => pure (node "bvar" #[toJson i])
    | .fvar i => pure (node "fvar" #[nameJson i.name])
    | .mvar i => pure (node "mvar" #[nameJson i.name])
    | .sort u => pure (node "sort" #[levelJson u])
    | .const n us => pure (node "const" #[nameJson n, Json.arr (us.toArray.map levelJson)])
    | .app f a => do
        let fi ← internExpr f
        let ai ← internExpr a
        pure (node "app" #[toJson fi, toJson ai])
    | .lam n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "lam" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .forallE n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "forallE" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .letE n t v b nondep => do
        let ti ← internExpr t
        let vi ← internExpr v
        let bid ← internExpr b
        pure (node "letE" #[nameJson n, toJson ti, toJson vi, toJson bid, toJson nondep])
    | .lit (.natVal n) => pure (node "litNat" #[toJson n])
    | .lit (.strVal s) => pure (node "litString" #[toJson s])
    | .mdata m b => do
        let bid ← internExpr b
        pure (node "mdata" #[metadataJson m, toJson bid])
    | .proj n i b => do
        let bid ← internExpr b
        pure (node "proj" #[nameJson n, toJson i, toJson bid])
  let s ← get
  let id := s.nodes.size
  set ({ ids := s.ids.insert key id, nodes := s.nodes.push value } : RawState)
  return id

private def rawType (e : Expr) : Json :=
  let (root, s) := (internExpr e).run {}
  Json.mkObj [("schema", toJson "P1108_ExprDAG_v1"), ("root", toJson root),
    ("nodes", Json.arr s.nodes), ("node_count", toJson s.nodes.size)]

end SixBirdsQGGR.Review.StarReducibilityTypeEncoding

-- Instrumentation only. All 491 P1170 scientific lines and 191 audit lines
-- are accounted for literally except enumerated leading import relocation.
-- Exact typed P1122 encoding/options slice precedes this command.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.D4LawfulLikelihoodPath do
    throwError "P1180 unexpected main module {env.mainModule}"
  let scientificPrefix := "SixBirdsQGGR.Process.D4Likelihood."
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.Coins, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.coinMass, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.accepts, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.acceptsDecidable, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.kernel, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.coin_product, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.coin_sum, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.kernel_low, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.kernel_high, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.mass, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.choice, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.high, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.conditional, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.score, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.joint, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.success, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.failure, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.reportExpectation, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.mass_nonneg, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.mass_pos_of_score_ne_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.choice_nonneg, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.choice_sum, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.kernel_affine, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.conditional_formula, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.conditional_bounds, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.joint_nonneg, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.joint_sum, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.success_failure_sum, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.reportExpectation_return, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.coin_return, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.success_mixture, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.success_bounds, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.weighted_conditional, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Randomization.success_score, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.logL, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.kl, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.delta, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.Interior, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.ParameterDomain, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.logL_difference, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.global_max, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.domain_interior, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.fitted_global_max, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.delta_eq_two_kl, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.delta_nonneg, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.kl_quadratic_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.denominator_lower, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.delta_quadratic_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.dyadic, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.majorant, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.dyadic_bounds, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.dyadic_step, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.dyadic_step_square, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.majorant_nonneg, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.majorant_summable, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Bernoulli.adjacent_bounds, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.Outcome, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.weight, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.selected, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.base, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.realScore, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.M, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.p, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.base_law, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.base_normalized, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.realScore_return, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.realScore_affine, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.actual_score_endpoints, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.mass_positive, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.actual_joint_law, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.probability_interior, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.actual_failure_probability, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.probability_score, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.probability_slope, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.probability_strictly_nonconstant, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.populationLogLikelihood, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.population_likelihood_return, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.population_fit_global, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.stageProbability, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.stageLogLikelihood, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.fit, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.forwardLoss, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.reverseLoss, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4Likelihood.stage_likelihood_population, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.stage_fit_global, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.directional_return, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.actual_adjacent_bounds, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.independent_majorant_summable, "THEOREM"),
    (`SixBirdsQGGR.Process.D4Likelihood.both_directional_losses_summable, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM"
    | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE"
    | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR"
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .quotInfo _ => "QUOTIENT"
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P1180 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1180 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1180 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  let mut privateScientificHelpers : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      unless (privateToUserName n).toString.startsWith scientificPrefix do
        throwError "P1180 unexpected non-instrumentation local declaration {n}"
      if isPrivateName n then
        privateScientificHelpers := privateScientificHelpers.push n
    -- Check private helpers' user namespace first; exclude them only from the
    -- public census. Public-root dependency traversal still reaches helpers.
    if (env.getModuleIdxFor? n).isNone && !(isPrivateName n) &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      let some info := env.checked.get.find? n | throwError "P1180 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1180 unsafe/partial export {n}"
      if info.type.hasFVar || info.type.hasMVar || info.type.hasLooseBVars then
        throwError "P1180 open or metavariable-containing type {n}"
      let render (explicit : Bool) := Lean.Elab.Command.liftTermElabM do
        withOptions (fun opts => opts.setBool `pp.explicit explicit) do
          let rendered ← Lean.PrettyPrinter.ppExprWithInfos info.type
          let mut proofs : Array String := #[]
          for (_, entry) in rendered.infos.toList do
            if let .ofDelabTermInfo item := entry then
              if !item.explicit then
                if let some reason := item.docString? then
                  unless reason == "Proof omitted (see option `pp.proofs`)." do
                    throwError "P1180 non-proof printer omission in {n}: {reason}"
                  proofs := proofs.push reason
          pure (rendered.fmt.pretty, proofs)
      let (fullType, fullProofOmissions) ← render true
      let (compactType, compactProofOmissions) ← render false
      let typeIsProp ← Lean.Elab.Command.liftTermElabM do
        Lean.Meta.isProp info.type
      roots := roots.push n
      logInfo m!"P1180_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("compact_type",toJson compactType),
        ("full_view_proof_omissions",toJson fullProofOmissions),
        ("compact_view_proof_omissions",toJson compactProofOmissions),
        ("raw_type",rawType info.type),
        ("origin_module",toJson env.mainModule.toString),("module_idx_none",toJson true),
        ("type_is_prop",toJson typeIsProp),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1180 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1180 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1180 unexpected axiom {n}"
  logInfo m!"P1180_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1180_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1180_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_prefix",toJson scientificPrefix),
    ("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),
    ("private_scientific_helpers",toJson (privateScientificHelpers.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),
    ("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
