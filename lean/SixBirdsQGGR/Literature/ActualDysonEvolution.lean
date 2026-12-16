import SixBirdsQGGR.Literature.ActualQuadraticCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Literal scalar-word Dyson construction on the SAME occupation core.
SOURCE ONLY. ROOT alone compiles. No implementing U or analytic/CCR output
is an input. The final full-Hilbert unitary is defined from the earned Dyson
isometry and the earned reverse-adjoint inverse, including active pairs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open MeasureTheory Set

namespace SixBirdsQGGR.Literature.ActualDysonEvolution
open ActualGaussianCore ActualQuadraticCore

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- No integral in the incomplete algebraic occupation core. -/
def wordCoefficient (c : ℝ → Alphabet ι → ℂ) : List (Alphabet ι) → ℝ → ℂ :=
  List.rec (fun _ => 1) (fun e _ previous t =>
    ∫ u in (0 : ℝ)..t, c u e * previous u)

/-- Fixed canonical monomial composition, independent of all scalar data. -/
def wordAction : List (Alphabet ι) → (JointCore ι →ₗ[ℂ] JointCore ι) :=
  List.rec LinearMap.id (fun e _ previous => (monomial ι e).comp previous)

def growth (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((n + 2*j + 2 : ℕ) : ℝ)

theorem growth_nonneg (n k : ℕ) : 0 ≤ growth n k := by
  exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem growth_zero (n : ℕ) : growth n 0 = 1 := by simp (config := {congrConsts := false}) [growth]

theorem growth_succ (n k : ℕ) :
    growth n (k+1) = growth n k * ((n+2*k+2 : ℕ) : ℝ) := by
  simp (config := {congrConsts := false}) only [growth,Finset.prod_range_succ]

theorem wordAction_degree {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (w : List (Alphabet ι)) : DegreeLE ι (n+2*w.length) (wordAction ι w x) := by
  induction w with
  | nil => simpa (config := {congrConsts := false}) only [wordAction,List.length_nil,mul_zero,add_zero,LinearMap.id_apply] using hx
  | cons e w ih =>
    have hd := monomial_degree ι ih e
    simpa (config := {congrConsts := false}) only [wordAction,LinearMap.comp_apply,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.add_assoc] using hd

theorem wordAction_norm {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (w : List (Alphabet ι)) :
    ‖inclusion ι (wordAction ι w x)‖ ≤ growth n w.length * ‖inclusion ι x‖ := by
  induction w with
  | nil => simp (config := {congrConsts := false}) only [wordAction,List.length_nil,LinearMap.id_apply,growth_zero,one_mul,le_refl]
  | cons e w ih =>
    have hd := wordAction_degree ι hx w
    change ‖inclusion ι (monomial ι e (wordAction ι w x))‖ ≤ _
    calc
      _ ≤ ((n+2*w.length+2 : ℕ) : ℝ) * ‖inclusion ι (wordAction ι w x)‖ :=
        monomial_norm ι hd e
      _ ≤ ((n+2*w.length+2 : ℕ) : ℝ) *
            (growth n w.length * ‖inclusion ι x‖) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = _ := by rw [List.length_cons,growth_succ]; ring

theorem wordCoefficient_continuous (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (w : List (Alphabet ι)) :
    Continuous (wordCoefficient ι c w) := by
  induction w with
  | nil => exact continuous_const
  | cons e w ih =>
    change Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, c u e * wordCoefficient ι c w u)
    rw [continuous_iff_continuousAt]
    intro t
    exact (((hc e).mul ih).integral_hasStrictDerivAt 0 t).continuousAt

theorem wordCoefficient_cons_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (e : Alphabet ι)
    (w : List (Alphabet ι)) (t : ℝ) :
    HasDerivAt (wordCoefficient ι c (e::w))
      (c t e * wordCoefficient ι c w t) t := by
  exact (((hc e).mul (wordCoefficient_continuous ι c hc w)).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Genuine ordered-simplex factorial from scalar integration, not an
occupation-dependent cap bound and not a supplied Dyson estimate. -/
theorem wordCoefficient_bound (c : ℝ → Alphabet ι → ℂ) {H T : ℝ}
    (hH : 0 ≤ H) (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (w : List (Alphabet ι)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖wordCoefficient ι c w t‖ ≤ H^w.length * t^w.length / (w.length.factorial : ℝ) := by
  induction w generalizing t with
  | nil => simp (config := {congrConsts := false}) [wordCoefficient]
  | cons e w ih =>
    let k := w.length
    have hpoint : ∀ u, u ∈ Ioc 0 t →
        ‖c u e * wordCoefficient ι c w u‖ ≤
          (H^(k+1) / (k.factorial : ℝ)) * u^k := by
      intro u hu
      have huT : u ∈ Icc 0 T := ⟨le_of_lt hu.1,hu.2.trans ht.2⟩
      rw [norm_mul]
      calc
        _ ≤ H * (H^k * u^k / (k.factorial : ℝ)) :=
          mul_le_mul (hc e u huT) (ih huT) (norm_nonneg _) hH
        _ = _ := by rw [pow_succ]; ring
    have hint : IntervalIntegrable
        (fun u : ℝ => (H^(k+1) / (k.factorial : ℝ)) * u^k) volume 0 t :=
      (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
    change ‖∫ u in (0 : ℝ)..t, c u e * wordCoefficient ι c w u‖ ≤ _
    calc
      _ ≤ ∫ u in (0 : ℝ)..t, (H^(k+1) / (k.factorial : ℝ)) * u^k :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Filter.Eventually.of_forall hpoint) hint
      _ = H^(k+1) * t^(k+1) / ((k+1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul,integral_pow]
        simp (config := {congrConsts := false}) only [zero_pow (Nat.succ_ne_zero k),sub_zero]
        rw [Nat.factorial_succ,Nat.cast_mul]
        simp (config := {congrConsts := false}) only [Nat.cast_add,Nat.cast_one]
        have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        field_simp [hk,hf] <;> ring
      _ = _ := rfl

def rate (g hbar : ℝ) : ℂ := (((-g/hbar : ℝ) : ℂ) * Complex.I)

/-- Each order is an actual FINITE scalar-weighted word sum on literal
Finsupp. No completed-core integral and no propagator field occurs here. -/
def dysonTerm (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (k : ℕ) (t : ℝ) :
    JointCore ι →ₗ[ℂ] JointCore ι :=
  ∑ w : Fin k → Alphabet ι,
    (rate g hbar ^ k * wordCoefficient ι c (List.ofFn w) t) • wordAction ι (List.ofFn w)

/-- Literal source coefficient dictionary; includes general A/B mixing,
the active C term AND its conjugate, and the real vacuum scalar. -/
def sourceCoefficient (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ) : ℝ → Alphabet ι → ℂ :=
  fun t => coefficient ι (A t) (B t) (C t) (nu t)

def sourceDysonTerm (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (g hbar : ℝ) (k : ℕ) (t : ℝ) : JointCore ι →ₗ[ℂ] JointCore ι :=
  dysonTerm ι (sourceCoefficient ι A B C nu) g hbar k t

theorem dysonTerm_degree (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (k : ℕ) (t : ℝ)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x) :
    DegreeLE ι (n+2*k) (dysonTerm ι c g hbar k t x) := by
  intro q hq
  simp (config := {congrConsts := false}) only [dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro w _
  have hd := wordAction_degree ι hx (List.ofFn w)
  have hz : wordAction ι (List.ofFn w) x q = 0 := by
    apply hd q
    simpa (config := {congrConsts := false}) only [List.length_ofFn] using hq
  rw [hz,mul_zero]

/-- Actual finite-order Hilbert majorant, with a finite alphabet-card factor
independent of occupation degree. The 1/k! is earned above. -/
theorem dysonTerm_norm (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (k : ℕ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x) :
    ‖inclusion ι (dysonTerm ι c g hbar k t x)‖ ≤
      ((Fintype.card (Fin k → Alphabet ι) : ℕ) : ℝ) *
        (‖rate g hbar‖^k * (H^k * t^k / (k.factorial : ℝ)) *
          (growth n k * ‖inclusion ι x‖)) := by
  have ht0 : 0 ≤ t := ht.1
  simp (config := {congrConsts := false}) only [dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  calc
    ‖∑ w : Fin k → Alphabet ι,
        (rate g hbar ^ k * wordCoefficient ι c (List.ofFn w) t) •
          inclusion ι (wordAction ι (List.ofFn w) x)‖
        ≤ ∑ w : Fin k → Alphabet ι,
          ‖(rate g hbar ^ k * wordCoefficient ι c (List.ofFn w) t) •
            inclusion ι (wordAction ι (List.ofFn w) x)‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin k → Alphabet ι,
          ‖rate g hbar‖^k * (H^k * t^k / (k.factorial : ℝ)) *
            (growth n k * ‖inclusion ι x‖) := by
      apply Finset.sum_le_sum
      intro w _
      simp (config := {congrConsts := false}) only [norm_smul,norm_mul,norm_pow]
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa (config := {congrConsts := false}) only [List.length_ofFn] using wordCoefficient_bound ι c hH hc (List.ofFn w) ht
      · simpa (config := {congrConsts := false}) only [List.length_ofFn] using wordAction_norm ι hx (List.ofFn w)
      · exact norm_nonneg _
      · positivity
    _ = _ := by simp (config := {congrConsts := false}) only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem growth_choose_bound (n k : ℕ) :
    growth n k ≤ (2 : ℝ)^k * (k.factorial : ℝ) * ((n+k+1).choose (n+1) : ℝ) := by
  induction k with
  | zero => simp (config := {congrConsts := false}) [growth_zero]
  | succ k ih =>
    have hchoose : ((n+k+1).choose (n+1) : ℝ) * ((n+k+2 : ℕ) : ℝ) =
        ((n+k+2).choose (n+1) : ℝ) * ((k+1 : ℕ) : ℝ) := by
      have hs1 : (n+k+1).choose (n+1) = (n+k+1).choose k :=
        Nat.choose_symm_of_eq_add (by omega)
      have hs2 : (n+k+1+1).choose (n+1) = (n+k+1+1).choose (k+1) :=
        Nat.choose_symm_of_eq_add (by omega)
      have hh := Nat.add_one_mul_choose_eq (n+k+1) k
      rw [← hs1,← hs2] at hh
      have hh' : (n+k+1).choose (n+1) * (n+k+2) =
          (n+k+2).choose (n+1) * (k+1) := by
        simpa (config := {congrConsts := false}) only [Nat.add_assoc,Nat.reduceAdd,Nat.mul_comm] using hh
      exact_mod_cast hh'
    rw [growth_succ]
    calc
      growth n k * ((n+2*k+2 : ℕ) : ℝ)
          ≤ ((2 : ℝ)^k * (k.factorial : ℝ) * ((n+k+1).choose (n+1) : ℝ)) *
              ((n+2*k+2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)
      _ ≤ ((2 : ℝ)^k * (k.factorial : ℝ) * ((n+k+1).choose (n+1) : ℝ)) *
              (2 * ((n+k+2 : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast (show n+2*k+2 ≤ 2*(n+k+2) by omega)
      _ = (2 : ℝ)^(k+1) * (k.factorial : ℝ) *
            (((n+k+1).choose (n+1) : ℝ) * ((n+k+2 : ℕ) : ℝ)) := by
              rw [pow_succ]
              ring
      _ = (2 : ℝ)^(k+1) * (k.factorial : ℝ) *
            (((n+k+2).choose (n+1) : ℝ) * ((k+1 : ℕ) : ℝ)) := by rw [hchoose]
      _ = _ := by
        simp (config := {congrConsts := false}) only [Nat.factorial_succ,Nat.cast_mul,Nat.add_assoc,Nat.reduceAdd]
        ring

def radiusParameter (g hbar H T : ℝ) : ℝ :=
  2 * (Fintype.card (Alphabet ι) : ℝ) * ‖rate g hbar‖ * H * T

theorem dysonTerm_binomial_bound (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (k : ℕ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x) :
    ‖inclusion ι (dysonTerm ι c g hbar k t x)‖ ≤
      ((n+k+1).choose (n+1) : ℝ) * (radiusParameter ι g hbar H T)^k *
        ‖inclusion ι x‖ := by
  have ht0 : 0 ≤ t := ht.1
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  calc
    _ ≤ ((Fintype.card (Fin k → Alphabet ι) : ℕ) : ℝ) *
          (‖rate g hbar‖^k * (H^k * t^k / (k.factorial : ℝ)) *
            (growth n k * ‖inclusion ι x‖)) :=
      dysonTerm_norm ι c g hbar k hH hc ht hx
    _ ≤ (Fintype.card (Alphabet ι) : ℝ)^k *
          (‖rate g hbar‖^k * (H^k * T^k / (k.factorial : ℝ)) *
            (((2 : ℝ)^k * (k.factorial : ℝ) *
              ((n+k+1).choose (n+1) : ℝ)) * ‖inclusion ι x‖)) := by
      simp (config := {congrConsts := false}) only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht.2 k) (pow_nonneg hH k))
          (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_right (growth_choose_bound n k) (norm_nonneg _)
      · exact mul_nonneg (growth_nonneg n k) (norm_nonneg _)
      · positivity
    _ = _ := by
      have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      simp (config := {congrConsts := false}) only [radiusParameter,mul_pow]
      field_simp [hf] <;> ring

theorem every_core_has_degree (x : JointCore ι) : ∃ n, DegreeLE ι n x := by
  refine ⟨x.support.sup (degree ι),?_⟩
  intro q hq
  by_contra hx
  have hm : q ∈ x.support := Finsupp.mem_support_iff.mpr hx
  have hd : degree ι q ≤ x.support.sup (degree ι) := Finset.le_sup hm
  omega

/-- This is a derived actual summability theorem, not a constructor input. -/
theorem dyson_terms_summable (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    Summable (fun k => inclusion ι (dysonTerm ι c g hbar k t x)) := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  have hs := (summable_choose_mul_geometric_of_norm_lt_one (n+1) hqn).mul_right
    ‖inclusion ι x‖
  apply Summable.of_norm_bounded hs
  intro k
  simpa (config := {congrConsts := false}) only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    dysonTerm_binomial_bound ι c g hbar k hH hc ht hx

/-- Actual convergent finite-alphabet Dyson map on EVERY finite core input.
This has not yet been proved isometric/surjective and is NOT called U. -/
def dysonCore (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) : JointCore ι →ₗ[ℂ] Hilbert ι where
  toFun x := ∑' k, inclusion ι (dysonTerm ι c g hbar k t x)
  map_add' x y := by
    simp (config := {congrConsts := false}) only [map_add]
    exact (Summable.tsum_add
      (dyson_terms_summable ι c g hbar hH hc ht hq x)
      (dyson_terms_summable ι c g hbar hH hc ht hq y))
  map_smul' z x := by
    simp (config := {congrConsts := false}) only [map_smul]
    exact Summable.tsum_const_smul z (dyson_terms_summable ι c g hbar hH hc ht hq x)

theorem inclusion_single (p : JointOcc ι) (z : ℂ) :
    inclusion ι (Finsupp.single p z) = lp.single 2 p z := by
  apply lp.ext
  funext q
  simp (config := {congrConsts := false}) [inclusion_apply,lp.single_apply,Pi.single_apply,Finsupp.single_apply,eq_comm]

@[simp] theorem conjugate_root (n : ℕ) : star (root n) = root n := by
  change star (Real.sqrt (n : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ)
  simp (config := {congrConsts := false})

/-- Genuine canonical adjointness on arbitrary joint finite-support inputs. -/
theorem raising_lowering_inner (a : Bool) (i : ι) (x y : JointCore ι) :
    inner ℂ (inclusion ι (raising ι a i x)) (inclusion ι y) =
      inner ℂ (inclusion ι x) (inclusion ι (lowering ι a i y)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x z hx hz => simp (config := {congrConsts := false}) only [map_add,inner_add_left,hx,hz]
  | single p z =>
    have he : raising ι a i (Finsupp.single p z) =
        z • (root (entry ι a i p + 1) • Finsupp.single (up ι a i p) 1) := by
      simp (config := {congrConsts := false}) only [raising,Finsupp.linearCombination_single]
    rw [he,map_smul,map_smul,inclusion_single,inclusion_single,
      inner_smul_left,inner_smul_left,lp.inner_single_left,lp.inner_single_left]
    simp (config := {congrConsts := false}) only [inclusion_apply,lowering_coordinate]
    simp (config := {congrConsts := false}) only [RCLike.inner_apply',starRingEnd_apply,conjugate_root,star_one,one_mul]

theorem lowering_raising_inner (a : Bool) (i : ι) (x y : JointCore ι) :
    inner ℂ (inclusion ι (lowering ι a i x)) (inclusion ι y) =
      inner ℂ (inclusion ι x) (inclusion ι (raising ι a i y)) := by
  have h := congrArg (starRingEnd ℂ) (raising_lowering_inner ι a i y x)
  simpa (config := {congrConsts := false}) only [inner_conj_symm] using h.symm

def adjointLetter : Alphabet ι → Alphabet ι
  | none => none
  | some (.numberA,i,j) => some (.numberA,j,i)
  | some (.numberB,i,j) => some (.numberB,j,i)
  | some (.pairCreate,i,j) => some (.pairAnnihilate,i,j)
  | some (.pairAnnihilate,i,j) => some (.pairCreate,i,j)

theorem adjointLetter_involutive : Function.Involutive (adjointLetter ι) := by
  intro e
  cases e with
  | none => rfl
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k <;> rfl

def adjointPermutation : Equiv.Perm (Alphabet ι) where
  toFun := adjointLetter ι
  invFun := adjointLetter ι
  left_inv := adjointLetter_involutive ι
  right_inv := adjointLetter_involutive ι

theorem monomial_adjoint (e : Alphabet ι) (x y : JointCore ι) :
    inner ℂ (inclusion ι (monomial ι e x)) (inclusion ι y) =
      inner ℂ (inclusion ι x) (inclusion ι (monomial ι (adjointLetter ι e) y)) := by
  cases e with
  | none => rfl
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k with
    | numberA =>
      change inner ℂ (inclusion ι (raising ι true i (lowering ι true j x))) _ =
        inner ℂ _ (inclusion ι (raising ι true j (lowering ι true i y)))
      rw [raising_lowering_inner,lowering_raising_inner]
    | numberB =>
      change inner ℂ (inclusion ι (raising ι false i (lowering ι false j x))) _ =
        inner ℂ _ (inclusion ι (raising ι false j (lowering ι false i y)))
      rw [raising_lowering_inner,lowering_raising_inner]
    | pairCreate =>
      change inner ℂ (inclusion ι (raising ι true i (raising ι false j x))) _ =
        inner ℂ _ (inclusion ι (lowering ι false j (lowering ι true i y)))
      rw [raising_lowering_inner,raising_lowering_inner]
    | pairAnnihilate =>
      change inner ℂ (inclusion ι (lowering ι false j (lowering ι true i x))) _ =
        inner ℂ _ (inclusion ι (raising ι true i (raising ι false j y)))
      rw [lowering_raising_inner,lowering_raising_inner]

def alphabetHamiltonian (c : Alphabet ι → ℂ) : JointCore ι →ₗ[ℂ] JointCore ι :=
  ∑ e, c e • monomial ι e

theorem sourceHamiltonian_eq (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ) (t : ℝ) :
    alphabetHamiltonian ι (sourceCoefficient ι A B C nu t) =
      Hcore ι (A t) (B t) (C t) (nu t) := rfl

theorem alphabetHamiltonian_symmetric (c : Alphabet ι → ℂ)
    (hc : ∀ e, star (c e) = c (adjointLetter ι e)) (x y : JointCore ι) :
    inner ℂ (inclusion ι (alphabetHamiltonian ι c x)) (inclusion ι y) =
      inner ℂ (inclusion ι x) (inclusion ι (alphabetHamiltonian ι c y)) := by
  simp (config := {congrConsts := false}) only [alphabetHamiltonian,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  calc
    (∑ e : Alphabet ι, star (c e) *
        inner ℂ (inclusion ι (monomial ι e x)) (inclusion ι y))
        = ∑ e : Alphabet ι, c (adjointLetter ι e) *
          inner ℂ (inclusion ι x) (inclusion ι (monomial ι (adjointLetter ι e) y)) := by
            apply Finset.sum_congr rfl
            intro e _
            rw [hc,monomial_adjoint]
    _ = _ := Fintype.sum_equiv (adjointPermutation ι) _ _ (fun _ => rfl)

theorem sourceCoefficient_adjoint (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hA : ∀ t i j, star (A t i j) = A t j i)
    (hB : ∀ t i j, star (B t i j) = B t j i) (t : ℝ) (e : Alphabet ι) :
    star (sourceCoefficient ι A B C nu t e) =
      sourceCoefficient ι A B C nu t (adjointLetter ι e) := by
  cases e with
  | none =>
    change star (nu t : ℂ) = (nu t : ℂ)
    simp (config := {congrConsts := false}) only [Complex.star_def,Complex.conj_ofReal]
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k with
    | numberA => exact hA t i j
    | numberB => exact hB t i j
    | pairCreate => rfl
    | pairAnnihilate => exact star_star (C t i j)

theorem sourceHamiltonian_symmetric (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hA : ∀ t i j, star (A t i j) = A t j i)
    (hB : ∀ t i j, star (B t i j) = B t j i) (t : ℝ) (x y : JointCore ι) :
    inner ℂ (inclusion ι (Hcore ι (A t) (B t) (C t) (nu t) x)) (inclusion ι y) =
      inner ℂ (inclusion ι x) (inclusion ι (Hcore ι (A t) (B t) (C t) (nu t) y)) := by
  exact alphabetHamiltonian_symmetric ι (sourceCoefficient ι A B C nu t)
    (sourceCoefficient_adjoint ι A B C nu hA hB t) x y

theorem sum_function_succ {E : Type*} [AddCommMonoid E] (k : ℕ)
    (f : (Fin (k+1) → Alphabet ι) → E) :
    ∑ w, f w = ∑ e : Alphabet ι, ∑ v : Fin k → Alphabet ι, f (Fin.cons e v) := by
  calc
    _ = ∑ p : Alphabet ι × (Fin k → Alphabet ι), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Alphabet ι)).symm
        _ _ (fun w => by simp)
    _ = _ := Fintype.sum_prod_type _

theorem dysonTerm_zero (c : ℝ → Alphabet ι → ℂ) (g hbar t : ℝ) :
    dysonTerm ι c g hbar 0 t = LinearMap.id := by
  ext x q
  simp (config := {congrConsts := false}) [dysonTerm,wordCoefficient,wordAction]

theorem dysonTerm_succ_at_zero (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (k : ℕ) :
    dysonTerm ι c g hbar (k+1) 0 = 0 := by
  ext x q
  simp (config := {congrConsts := false}) [dysonTerm,List.ofFn_succ,wordCoefficient]

private theorem derivative_word_sum_eq (c : ℝ → Alphabet ι → ℂ) (g hbar t : ℝ)
    (k : ℕ) (x : JointCore ι) :
    (∑ w : Fin (k+1) → Alphabet ι,
      (rate g hbar ^ (k+1) *
        (c t (w 0) * wordCoefficient ι c (List.ofFn (fun i => w i.succ)) t)) •
        inclusion ι (wordAction ι (List.ofFn w) x)) =
      rate g hbar • inclusion ι
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x)) := by
  rw [sum_function_succ]
  simp (config := {congrConsts := false}) only [Fin.cons_zero,Fin.cons_succ,List.ofFn_cons,wordAction,LinearMap.comp_apply,
    alphabetHamiltonian,dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [pow_succ]
  ring

theorem dysonTerm_succ_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (g hbar : ℝ) (k : ℕ)
    (x : JointCore ι) (t : ℝ) :
    HasDerivAt (fun u => inclusion ι (dysonTerm ι c g hbar (k+1) u x))
      (rate g hbar • inclusion ι
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))) t := by
  have hword : ∀ w : Fin (k+1) → Alphabet ι,
      HasDerivAt
        (fun u => (rate g hbar ^ (k+1) * wordCoefficient ι c (List.ofFn w) u) •
          inclusion ι (wordAction ι (List.ofFn w) x))
        ((rate g hbar ^ (k+1) *
          (c t (w 0) * wordCoefficient ι c (List.ofFn (fun i => w i.succ)) t)) •
          inclusion ι (wordAction ι (List.ofFn w) x)) t := by
    intro w
    have hs := (wordCoefficient_cons_hasDerivAt ι c hc (w 0)
      (List.ofFn (fun i => w i.succ)) t).const_mul (rate g hbar ^ (k+1))
    have hl : List.ofFn w = w 0 :: List.ofFn (fun i => w i.succ) := List.ofFn_succ
    rw [← hl] at hs
    exact hs.smul_const _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hword w)
  rw [derivative_word_sum_eq ι c g hbar t k x] at hsum
  simpa (config := {congrConsts := false}) only [dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul] using hsum

/-- A literal finite core vector, not an occupation cap Hamiltonian. -/
def partialCore (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (m : ℕ) (t : ℝ)
    (x : JointCore ι) : JointCore ι :=
  ∑ k ∈ Finset.range m, dysonTerm ι c g hbar k t x

theorem partialCore_succ (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (m : ℕ) (t : ℝ) (x : JointCore ι) :
    partialCore ι c g hbar (m+1) t x = partialCore ι c g hbar m t x +
      dysonTerm ι c g hbar m t x := by
  exact Finset.sum_range_succ _ _

theorem partialCore_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (m : ℕ) (x : JointCore ι) : partialCore ι c g hbar (m+1) 0 x = x := by
  induction m with
  | zero => simp (config := {congrConsts := false}) [partialCore,dysonTerm_zero]
  | succ m ih => rw [partialCore_succ,dysonTerm_succ_at_zero,LinearMap.zero_apply,add_zero,ih]

theorem partialCore_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (g hbar : ℝ)
    (m : ℕ) (x : JointCore ι) (t : ℝ) :
    HasDerivAt (fun u => inclusion ι (partialCore ι c g hbar (m+1) u x))
      (rate g hbar • inclusion ι (alphabetHamiltonian ι (c t)
        (partialCore ι c g hbar m t x))) t := by
  induction m with
  | zero =>
    simpa (config := {congrConsts := false}) [partialCore,dysonTerm_zero] using hasDerivAt_const t (inclusion ι x)
  | succ m ih =>
    have hs := ih.add (dysonTerm_succ_hasDerivAt ι c hc g hbar m x t)
    simpa (config := {congrConsts := false}) only [partialCore_succ,map_add,smul_add] using hs

theorem norm_sq_hasDerivAt {f : ℝ → Hilbert ι} {v : Hilbert ι} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun u => ‖f u‖^2) (2 * (inner ℂ (f t) v).re) t := by
  letI : InnerProductSpace ℝ (Hilbert ι) := InnerProductSpace.complexToReal
  have h := hf.norm_sq
  change HasDerivAt (fun u => ‖f u‖^2) (2 * (inner ℂ (f t) v).re) t at h
  exact h

theorem real_inner_rate_generator_zero (c : Alphabet ι → ℂ)
    (hc : ∀ e, star (c e) = c (adjointLetter ι e)) (g hbar : ℝ) (v : JointCore ι) :
    (inner ℂ (inclusion ι v)
      (rate g hbar • inclusion ι (alphabetHamiltonian ι c v))).re = 0 := by
  have hs := alphabetHamiltonian_symmetric ι c hc v v
  have hi := congrArg Complex.im hs
  have hn := inner_im_symm (𝕜 := ℂ) (inclusion ι v)
    (inclusion ι (alphabetHamiltonian ι c v))
  have hz : (inner ℂ (inclusion ι v)
      (inclusion ι (alphabetHamiltonian ι c v))).im = 0 := by
    change (inner ℂ (inclusion ι v) (inclusion ι (alphabetHamiltonian ι c v))).im =
      -(inner ℂ (inclusion ι (alphabetHamiltonian ι c v)) (inclusion ι v)).im at hn
    linarith
  rw [inner_smul_right]
  simp (config := {congrConsts := false}) only [rate,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,hz]
  ring

/-- Exact finite partial-sum energy defect. This is derived from the literal
Hamiltonian symmetry; norm preservation of an evolution is NOT an input. -/
theorem partialCore_norm_sq_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    (g hbar : ℝ) (m : ℕ) (x : JointCore ι) (t : ℝ) :
    HasDerivAt (fun u => ‖inclusion ι (partialCore ι c g hbar (m+1) u x)‖^2)
      (-2 * (inner ℂ (inclusion ι (partialCore ι c g hbar (m+1) t x))
        (rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t x)))).re) t := by
  have hd := norm_sq_hasDerivAt ι (partialCore_hasDerivAt ι c hc g hbar m x t)
  have hz := real_inner_rate_generator_zero ι (c t) (hsym t) g hbar
    (partialCore ι c g hbar (m+1) t x)
  have hsplit : inclusion ι
      (alphabetHamiltonian ι (c t) (partialCore ι c g hbar (m+1) t x)) =
      inclusion ι (alphabetHamiltonian ι (c t) (partialCore ι c g hbar m t x)) +
        inclusion ι (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t x)) := by
    rw [partialCore_succ,map_add,map_add]
  rw [hsplit,smul_add,inner_add_right,Complex.add_re] at hz
  have he : 2 * (inner ℂ (inclusion ι (partialCore ι c g hbar (m+1) t x))
      (rate g hbar • inclusion ι
        (alphabetHamiltonian ι (c t) (partialCore ι c g hbar m t x)))).re =
      -2 * (inner ℂ (inclusion ι (partialCore ι c g hbar (m+1) t x))
        (rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t x)))).re := by linarith
  rw [he] at hd
  exact hd

/-- Scalar majorant earned by the literal word construction. -/
def orderMajorant (n : ℕ) (q a : ℝ) (k : ℕ) : ℝ :=
  ((n+k+1).choose (n+1) : ℝ) * q^k * a

theorem orderMajorant_nonneg (n : ℕ) {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (k : ℕ) : 0 ≤ orderMajorant n q a k := by unfold orderMajorant; positivity

theorem orderMajorant_summable (n : ℕ) {q a : ℝ} (hq : ‖q‖ < 1) :
    Summable (orderMajorant n q a) := by
  simpa (config := {congrConsts := false}) only [orderMajorant,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    (summable_choose_mul_geometric_of_norm_lt_one (n+1) hq).mul_right a

/-- One generator costs only one polynomial factor in the order, so its
series has the SAME common weak-coupling radius for every core degree. -/
theorem weighted_orderMajorant_summable (n : ℕ) {q a : ℝ}
    (hq0 : 0 ≤ q) (ha : 0 ≤ a) (hq : ‖q‖ < 1) :
    Summable (fun k => ((n+2*k+2 : ℕ) : ℝ) * orderMajorant n q a k) := by
  have hs := (summable_choose_mul_geometric_of_norm_lt_one (n+2) hq).mul_left
    (2*((n+2 : ℕ) : ℝ)*a)
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Nat.cast_nonneg _) (orderMajorant_nonneg n hq0 ha k))
    (fun k => ?_) hs
  have hc : ((n+k+2 : ℕ) : ℝ) * ((n+k+1).choose (n+1) : ℝ) =
      ((n+k+2).choose (n+2) : ℝ) * ((n+2 : ℕ) : ℝ) := by
    have hh := Nat.add_one_mul_choose_eq (n+k+1) (n+1)
    exact_mod_cast (show (n+k+2) * (n+k+1).choose (n+1) =
      (n+k+2).choose (n+2) * (n+2) by simpa (config := {congrConsts := false}) [Nat.add_assoc] using hh)
  have hn : ((n+2*k+2 : ℕ) : ℝ) ≤ 2*((n+k+2 : ℕ) : ℝ) := by
    exact_mod_cast (show n+2*k+2 ≤ 2*(n+k+2) by omega)
  calc
    _ ≤ (2*((n+k+2 : ℕ) : ℝ)) * orderMajorant n q a k :=
      mul_le_mul_of_nonneg_right hn (orderMajorant_nonneg n hq0 ha k)
    _ = _ := by
      simp (config := {congrConsts := false}) only [orderMajorant]
      rw [show 2 * ((n+k+2 : ℕ) : ℝ) *
        (((n+k+1).choose (n+1) : ℝ) * q^k * a) =
        2 * (((n+k+2 : ℕ) : ℝ) * ((n+k+1).choose (n+1) : ℝ)) * q^k * a by ring,hc]
      simp (config := {congrConsts := false}) only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      ring

theorem alphabetHamiltonian_norm {c : Alphabet ι → ℂ} {H : ℝ}
    (hH : 0 ≤ H) (hc : ∀ e, ‖c e‖ ≤ H) {n : ℕ} {x : JointCore ι}
    (hx : DegreeLE ι n x) :
    ‖inclusion ι (alphabetHamiltonian ι c x)‖ ≤
      (Fintype.card (Alphabet ι) : ℝ) * H * ((n+2 : ℕ) : ℝ) * ‖inclusion ι x‖ := by
  simp (config := {congrConsts := false}) only [alphabetHamiltonian,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  calc
    _ ≤ ∑ e : Alphabet ι, ‖c e • inclusion ι (monomial ι e x)‖ := norm_sum_le _ _
    _ ≤ ∑ _e : Alphabet ι, H * (((n+2 : ℕ) : ℝ) * ‖inclusion ι x‖) := by
      apply Finset.sum_le_sum
      intro e _
      rw [norm_smul]
      exact mul_le_mul (hc e) (monomial_norm ι hx e) (norm_nonneg _) hH
    _ = _ := by simp (config := {congrConsts := false}) only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem partialCore_norm_bound (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) {n : ℕ} {x : JointCore ι}
    (hx : DegreeLE ι n x) (m : ℕ) :
    ‖inclusion ι (partialCore ι c g hbar m t x)‖ ≤
      ∑' k, orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k := by
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  have hs := orderMajorant_summable n (a := ‖inclusion ι x‖) hqn
  calc
    _ ≤ ∑ k ∈ Finset.range m, ‖inclusion ι (dysonTerm ι c g hbar k t x)‖ := by
      simp (config := {congrConsts := false}) only [partialCore,map_sum]
      exact norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m,
        orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k := by
      apply Finset.sum_le_sum
      intro k _
      exact dysonTerm_binomial_bound ι c g hbar k hH hc ht hx
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => orderMajorant_nonneg n hq0 (norm_nonneg _) k)

/-- An explicit, actual scalar residual; its vanishing will earn isometry. -/
def normResidual (n : ℕ) (q a K : ℝ) (m : ℕ) : ℝ :=
  2 * (∑' k, orderMajorant n q a k) * K *
    (((n+2*m+2 : ℕ) : ℝ) * orderMajorant n q a m)

theorem normResidual_tendsto_zero (n : ℕ) {q a K : ℝ}
    (hq0 : 0 ≤ q) (ha : 0 ≤ a) (hq : ‖q‖ < 1) :
    Filter.Tendsto (normResidual n q a K) Filter.atTop (𝓝 0) := by
  have h := (weighted_orderMajorant_summable n hq0 ha hq).tendsto_atTop_zero
  simpa (config := {congrConsts := false}) only [normResidual,mul_zero] using
    h.const_mul (2 * (∑' k, orderMajorant n q a k) * K)

theorem partialCore_norm_sq_derivative_bound (c : ℝ → Alphabet ι → ℂ)
    {H T : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖-2 * (inner ℂ (inclusion ι (partialCore ι c g hbar (m+1) t x))
      (rate g hbar • inclusion ι
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t x)))).re‖ ≤
      normResidual n (radiusParameter ι g hbar H T) ‖inclusion ι x‖
        (‖rate g hbar‖ * (Fintype.card (Alphabet ι) : ℝ) * H) m := by
  have hp := partialCore_norm_bound ι c g hbar hH hbound ht hq hx (m+1)
  have hd := dysonTerm_binomial_bound ι c g hbar m hH hbound ht hx
  have hh := alphabetHamiltonian_norm ι hH (fun e => hbound e t ht)
    (dysonTerm_degree ι c g hbar m t hx)
  have hM0 : 0 ≤ ∑' k, orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k :=
    (norm_nonneg _).trans hp
  calc
    _ = 2 * |(inner ℂ (inclusion ι (partialCore ι c g hbar (m+1) t x))
        (rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t x)))).re| := by
            rw [Real.norm_eq_abs,abs_mul]; norm_num
    _ ≤ 2 * ‖inner ℂ (inclusion ι (partialCore ι c g hbar (m+1) t x))
        (rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t x)))‖ := by
            gcongr; exact Complex.abs_re_le_norm _
    _ ≤ 2 * (‖inclusion ι (partialCore ι c g hbar (m+1) t x)‖ *
        ‖rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t x))‖) := by
            gcongr; exact norm_inner_le_norm _ _
    _ ≤ _ := by
      rw [norm_smul]
      unfold normResidual
      have hh' : ‖inclusion ι (alphabetHamiltonian ι (c t)
          (dysonTerm ι c g hbar m t x))‖ ≤
          (Fintype.card (Alphabet ι) : ℝ) * H * ((n+2*m+2 : ℕ) : ℝ) *
            orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ m := by
        exact hh.trans (mul_le_mul_of_nonneg_left hd (by positivity))
      calc
        _ ≤ 2 * ((∑' k, orderMajorant n (radiusParameter ι g hbar H T)
            ‖inclusion ι x‖ k) * (‖rate g hbar‖ *
              ((Fintype.card (Alphabet ι) : ℝ) * H * ((n+2*m+2 : ℕ) : ℝ) *
                orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ m))) := by
                  gcongr
        _ = _ := by ring

/-- The actual finite partial sums are asymptotically norm preserving,
uniformly in time over the fixed weak-coupling interval. -/
theorem partialCore_norm_sq_error (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x) (m : ℕ) :
    ‖‖inclusion ι (partialCore ι c g hbar (m+1) t x)‖^2 - ‖inclusion ι x‖^2‖ ≤
      normResidual n (radiusParameter ι g hbar H T) ‖inclusion ι x‖
        (‖rate g hbar‖ * (Fintype.card (Alphabet ι) : ℝ) * H) m * t := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := T)
    (fun u _ => (partialCore_norm_sq_hasDerivAt ι c hc hsym g hbar m x u).hasDerivWithinAt)
    (fun u hu => partialCore_norm_sq_derivative_bound ι c hH hbound g hbar hq hx m
      (Ico_subset_Icc_self hu)) t ht
  simpa (config := {congrConsts := false}) only [partialCore_initial,sub_zero] using h

theorem partialCore_tendsto (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    Filter.Tendsto (fun m => inclusion ι (partialCore ι c g hbar (m+1) t x))
      Filter.atTop (𝓝 (dysonCore ι c g hbar hH hc ht hq x)) := by
  have hs := dyson_terms_summable ι c g hbar hH hc ht hq x
  have hp := hs.hasSum.tendsto_sum_nat
  have hz := hs.tendsto_atTop_zero
  have ha := hp.add hz
  simpa (config := {congrConsts := false}) only [partialCore_succ,partialCore,map_sum,map_add,Finset.sum_range_succ,
    add_zero,dysonCore,LinearMap.coe_mk,AddHom.coe_mk] using ha

/-- FIRST actual evolution endpoint: the convergent literal core Dyson map
preserves the Hilbert norm. No norm-preservation/CCR/implementer hypothesis. -/
theorem dysonCore_norm (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    ‖dysonCore ι c g hbar hH hbound ht hq x‖ = ‖inclusion ι x‖ := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  have hr := (normResidual_tendsto_zero n hq0 (norm_nonneg (inclusion ι x)) hqn
    (K := ‖rate g hbar‖ * (Fintype.card (Alphabet ι) : ℝ) * H)).mul_const t
  have he : Filter.Tendsto
      (fun m => ‖‖inclusion ι (partialCore ι c g hbar (m+1) t x)‖^2 - ‖inclusion ι x‖^2‖)
      Filter.atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa (config := {congrConsts := false}) only [zero_mul] using hr)
    exact partialCore_norm_sq_error ι c hc hsym hH hbound ht g hbar hq hx m
  have hv := (partialCore_tendsto ι c g hbar hH hbound ht hq x).norm.pow 2
  have hsub := hv.sub_const (‖inclusion ι x‖^2)
  have heq := tendsto_nhds_unique hsub.norm he
  have heq' : ‖dysonCore ι c g hbar hH hbound ht hq x‖^2 = ‖inclusion ι x‖^2 :=
    sub_eq_zero.mp (norm_eq_zero.mp heq)
  nlinarith [norm_nonneg (dysonCore ι c g hbar hH hbound ht hq x),norm_nonneg (inclusion ι x)]

/-- Density is earned from the actual lp occupation expansion, including
all occupation levels. It is not a supplied core-density premise. -/
theorem inclusion_dense : DenseRange (inclusion ι) := by
  intro v
  have hs := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) v
  apply mem_closure_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  refine ⟨∑ p ∈ s, Finsupp.single p (v p),?_⟩
  simp (config := {congrConsts := false}) only [map_sum,inclusion_single]

/-- Actual bounded extension of the constructed core map; this definition
contains no supplied operator and no assumed evolution property. -/
def dysonExtension (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) : Hilbert ι →L[ℂ] Hilbert ι :=
  (dysonCore ι c g hbar hH hbound ht hq).extendOfNorm (inclusion ι)

theorem dysonExtension_on_core (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    dysonExtension ι c g hbar hH hbound ht hq (inclusion ι x) =
      dysonCore ι c g hbar hH hbound ht hq x := by
  apply LinearMap.extendOfNorm_eq (inclusion_dense ι)
  refine ⟨1,fun y => ?_⟩
  rw [one_mul,dysonCore_norm ι c hc hsym hH hbound ht g hbar hq]

theorem dysonExtension_norm (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (v : Hilbert ι) :
    ‖dysonExtension ι c g hbar hH hbound ht hq v‖ = ‖v‖ := by
  refine (inclusion_dense ι).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [dysonExtension_on_core ι c hc hsym hH hbound ht g hbar hq,
    dysonCore_norm ι c hc hsym hH hbound ht g hbar hq]

/-- An actual full-occupation Hilbert isometry, with the literal weak-g
Dyson series as its core action. Surjectivity is deliberately NOT asserted. -/
def dysonIsometry (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    Hilbert ι →ₗᵢ[ℂ] Hilbert ι where
  toLinearMap := (dysonExtension ι c g hbar hH hbound ht hq).toLinearMap
  norm_map' := dysonExtension_norm ι c hc hsym hH hbound ht g hbar hq

/-- The literal Hilbert series without proof arguments, useful for time
differentiation. Under the earned radius it equals the constructed map. -/
def dysonCurve (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (x : JointCore ι)
    (t : ℝ) : Hilbert ι := ∑' k, inclusion ι (dysonTerm ι c g hbar k t x)

theorem dysonCurve_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (x : JointCore ι) :
    dysonCurve ι c g hbar x 0 = inclusion ι x := by
  unfold dysonCurve
  rw [tsum_eq_single 0]
  · rw [dysonTerm_zero,LinearMap.id_apply]
  · intro k hk
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ k => rw [dysonTerm_succ_at_zero,LinearMap.zero_apply,map_zero]

def generatorSeries (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (x : JointCore ι) (t : ℝ) : Hilbert ι :=
  ∑' k, inclusion ι (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))

theorem generatorTerm_bound (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x) (k : ℕ) :
    ‖inclusion ι (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))‖ ≤
      ((Fintype.card (Alphabet ι) : ℝ) * H) *
        (((n+2*k+2 : ℕ) : ℝ) *
          orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k) := by
  have hh := alphabetHamiltonian_norm ι hH (fun e => hc e t ht)
    (dysonTerm_degree ι c g hbar k t hx)
  have hd := dysonTerm_binomial_bound ι c g hbar k hH hc ht hx
  calc
    _ ≤ (Fintype.card (Alphabet ι) : ℝ) * H * ((n+2*k+2 : ℕ) : ℝ) *
        orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k :=
      hh.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by ring

theorem generator_terms_summable (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    Summable (fun k => inclusion ι
      (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))) := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  have hs := (weighted_orderMajorant_summable n hq0 (norm_nonneg (inclusion ι x)) hqn).mul_left
    ((Fintype.card (Alphabet ι) : ℝ) * H)
  exact Summable.of_norm_bounded hs (fun k => generatorTerm_bound ι c g hbar hH hc ht hx k)

/-- The actual graph closure of the literal core Hamiltonian, independent
of every Dyson object. No domain membership is included as an input. -/
def hamiltonianGraph (c : Alphabet ι → ℂ) : Set (Hilbert ι × Hilbert ι) :=
  closure (Set.range (fun x : JointCore ι =>
    (inclusion ι x,inclusion ι (alphabetHamiltonian ι c x))))

theorem dysonCurve_mem_hamiltonianGraph (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    (dysonCurve ι c g hbar x t,generatorSeries ι c g hbar x t) ∈
      hamiltonianGraph ι (c t) := by
  have hxsum := (dyson_terms_summable ι c g hbar hH hc ht hq x).hasSum.tendsto_sum_nat
  have hhsum := (generator_terms_summable ι c g hbar hH hc ht hq x).hasSum.tendsto_sum_nat
  apply mem_closure_of_tendsto (hxsum.prodMk_nhds hhsum)
  apply Filter.Eventually.of_forall
  intro m
  refine ⟨partialCore ι c g hbar m t x,?_⟩
  simp (config := {congrConsts := false}) only [partialCore,map_sum]

theorem hamiltonianGraph_symmetric (c : Alphabet ι → ℂ)
    (hc : ∀ e, star (c e) = c (adjointLetter ι e))
    {v w v' w' : Hilbert ι} (hv : (v,w) ∈ hamiltonianGraph ι c)
    (hv' : (v',w') ∈ hamiltonianGraph ι c) :
    inner ℂ w v' = inner ℂ v w' := by
  have hclosed : IsClosed {p : (Hilbert ι × Hilbert ι) × (Hilbert ι × Hilbert ι) |
      inner ℂ p.1.2 p.2.1 = inner ℂ p.1.1 p.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : closure (Set.range (fun x : JointCore ι =>
      (inclusion ι x,inclusion ι (alphabetHamiltonian ι c x)))) ×ˢ
      closure (Set.range (fun x : JointCore ι =>
      (inclusion ι x,inclusion ι (alphabetHamiltonian ι c x)))) ⊆
      {p : (Hilbert ι × Hilbert ι) × (Hilbert ι × Hilbert ι) |
        inner ℂ p.1.2 p.2.1 = inner ℂ p.1.1 p.2.2} := by
    rw [← closure_prod_eq]
    apply closure_minimal _ hclosed
    rintro ⟨p,q⟩ ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    rcases hx with rfl
    rcases hy with rfl
    exact alphabetHamiltonian_symmetric ι c hc x y
  exact hsub (a := ((v,w),(v',w'))) ⟨hv,hv'⟩

/-- The earned graph closure is an actual single-valued operator graph;
symmetry against the dense literal core rules out vertical ambiguity. -/
theorem hamiltonianGraph_singlevalued (c : Alphabet ι → ℂ)
    (hc : ∀ e, star (c e) = c (adjointLetter ι e))
    {v w w' : Hilbert ι} (hv : (v,w) ∈ hamiltonianGraph ι c)
    (hv' : (v,w') ∈ hamiltonianGraph ι c) : w = w' := by
  apply ext_inner_left ℂ
  intro z
  refine (inclusion_dense ι).induction_on z
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  have hx : (inclusion ι x,inclusion ι (alphabetHamiltonian ι c x)) ∈
      hamiltonianGraph ι c := subset_closure ⟨x,rfl⟩
  exact (hamiltonianGraph_symmetric ι c hc hx hv).symm.trans
    (hamiltonianGraph_symmetric ι c hc hx hv')

def termDerivative (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (x : JointCore ι) : ℕ → ℝ → Hilbert ι
  | 0, _ => 0
  | k+1,t => rate g hbar • inclusion ι
      (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))

theorem dysonTerm_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (g hbar : ℝ) (x : JointCore ι)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u => inclusion ι (dysonTerm ι c g hbar k u x))
      (termDerivative ι c g hbar x k t) t := by
  cases k with
  | zero => simpa (config := {congrConsts := false}) only [dysonTerm_zero,LinearMap.id_apply,termDerivative] using
      hasDerivAt_const t (inclusion ι x)
  | succ k => exact dysonTerm_succ_hasDerivAt ι c hc g hbar k x t

/-- Strong literal Schrödinger derivative on the canonical core. The
generator vector is the actual convergent Hcore-image series, whose graph
membership is separately proved above. -/
theorem dysonCurve_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (ht : t ∈ Ioo 0 T) (g hbar : ℝ)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    HasDerivAt (dysonCurve ι c g hbar x)
      (rate g hbar • generatorSeries ι c g hbar x t) t := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := le_of_lt (ht.1.trans ht.2)
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  let b : ℕ → ℝ := fun k =>
    (‖rate g hbar‖ * (Fintype.card (Alphabet ι) : ℝ) * H) *
      (((n+2*k+2 : ℕ) : ℝ) *
        orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k)
  let u : ℕ → ℝ := fun k => match k with | 0 => 0 | j+1 => b j
  have hb : Summable b := (weighted_orderMajorant_summable n hq0 (norm_nonneg (inclusion ι x)) hqn).mul_left _
  have hu : Summable u := (summable_nat_add_iff 1).mp (by simpa (config := {congrConsts := false}) only [u] using hb)
  have hder : ∀ k s, s ∈ Ioo 0 T →
      ‖termDerivative ι c g hbar x k s‖ ≤ u k := by
    intro k s hs
    cases k with
    | zero => simp (config := {congrConsts := false}) [termDerivative,u]
    | succ k =>
      change ‖rate g hbar • inclusion ι
        (alphabetHamiltonian ι (c s) (dysonTerm ι c g hbar k s x))‖ ≤ b k
      rw [norm_smul]
      have he := generatorTerm_bound ι c g hbar hH hbound
        ⟨le_of_lt hs.1,le_of_lt hs.2⟩ hx k
      calc
        _ ≤ ‖rate g hbar‖ *
          (((Fintype.card (Alphabet ι) : ℝ) * H) *
            (((n+2*k+2 : ℕ) : ℝ) * orderMajorant n
              (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k)) :=
          mul_le_mul_of_nonneg_left he (norm_nonneg _)
        _ = _ := by dsimp [b]; ring
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo 0 T).isPreconnected
    (fun k s _ => dysonTerm_hasDerivAt ι c hc g hbar x k s) hder ht
    (dyson_terms_summable ι c g hbar hH hbound
      ⟨le_of_lt ht.1,le_of_lt ht.2⟩ hq x) ht
  have hs : Summable (termDerivative ι c g hbar x · t) :=
    Summable.of_norm_bounded hu (fun k => hder k t ht)
  have heq : (∑' k, termDerivative ι c g hbar x k t) =
      rate g hbar • generatorSeries ι c g hbar x t := by
    rw [hs.tsum_eq_zero_add]
    simp (config := {congrConsts := false}) only [termDerivative,zero_add]
    exact Summable.tsum_const_smul _
      (generator_terms_summable ι c g hbar hH hbound
        ⟨le_of_lt ht.1,le_of_lt ht.2⟩ hq x)
  rw [heq] at h
  exact h

def reversedCoefficient (c : ℝ → Alphabet ι → ℂ) (T : ℝ) : ℝ → Alphabet ι → ℂ :=
  fun s e => c (T-s) e

theorem reversedCoefficient_continuous (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (T : ℝ) (e : Alphabet ι) :
    Continuous (fun s => reversedCoefficient ι c T s e) :=
  (hc e).comp (continuous_const.sub continuous_id)

theorem reversedCoefficient_bound (c : ℝ → Alphabet ι → ℂ) {H T : ℝ}
    (hc : ∀ e s, s ∈ Icc 0 T → ‖c s e‖ ≤ H) :
    ∀ e s, s ∈ Icc 0 T → ‖reversedCoefficient ι c T s e‖ ≤ H := by
  intro e s hs
  exact hc e (T-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

@[simp] theorem rate_neg (g hbar : ℝ) : rate (-g) hbar = -rate g hbar := by
  simp (config := {congrConsts := false}) [rate,neg_div,neg_mul]

@[simp] theorem star_rate (g hbar : ℝ) : star (rate g hbar) = -rate g hbar := by
  simp (config := {congrConsts := false}) [rate,map_mul]

@[simp] theorem radiusParameter_neg (g hbar H T : ℝ) :
    radiusParameter ι (-g) hbar H T = radiusParameter ι g hbar H T := by
  simp (config := {congrConsts := false}) only [radiusParameter,rate_neg,norm_neg]

theorem reversedPartial_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (g hbar T : ℝ)
    (m : ℕ) (x : JointCore ι) (t : ℝ) :
    HasDerivAt (fun u => inclusion ι
      (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) (T-u) x))
      (rate g hbar • inclusion ι (alphabetHamiltonian ι (c t)
        (partialCore ι (reversedCoefficient ι c T) (-g) hbar m (T-t) x))) t := by
  have hp := partialCore_hasDerivAt ι (reversedCoefficient ι c T)
    (reversedCoefficient_continuous ι c hc T) (-g) hbar m x (T-t)
  have hs : HasDerivAt (fun u : ℝ => T-u) (-1) t := by
    simpa (config := {congrConsts := false}) using (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have he : reversedCoefficient ι c T (T-t) = c t := by
    funext e
    simp (config := {congrConsts := false}) only [reversedCoefficient,sub_sub_cancel]
  rw [he] at hp
  have h := hp.scomp t hs
  simpa (config := {congrConsts := false}) only [Function.comp_def,rate_neg,neg_smul,neg_neg,
    neg_one_smul,one_smul] using h

theorem mixed_generator_zero (c : Alphabet ι → ℂ)
    (hc : ∀ e, star (c e) = c (adjointLetter ι e))
    (g hbar : ℝ) (x y : JointCore ι) :
    inner ℂ (inclusion ι x)
        (rate g hbar • inclusion ι (alphabetHamiltonian ι c y)) +
      inner ℂ (rate g hbar • inclusion ι (alphabetHamiltonian ι c x))
        (inclusion ι y) = 0 := by
  rw [inner_smul_right,inner_smul_left,alphabetHamiltonian_symmetric ι c hc x y]
  have hr : (starRingEnd ℂ) (rate g hbar) = -rate g hbar := star_rate g hbar
  rw [hr]
  ring

def pairingPartial (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ)
    (x y : JointCore ι) (m : ℕ) (t : ℝ) : ℂ :=
  inner ℂ (inclusion ι
    (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) (T-t) x))
    (inclusion ι (partialCore ι c g hbar (m+1) t y))

def pairingResidual (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ)
    (x y : JointCore ι) (m : ℕ) (t : ℝ) : ℂ :=
  -(inner ℂ (inclusion ι
      (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) (T-t) x))
      (rate g hbar • inclusion ι
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t y))) +
    inner ℂ (rate g hbar • inclusion ι
      (alphabetHamiltonian ι (c t)
        (dysonTerm ι (reversedCoefficient ι c T) (-g) hbar m (T-t) x)))
      (inclusion ι (partialCore ι c g hbar (m+1) t y)))

/-- Finite mixed-time adjoint pairing: all bulk terms cancel, leaving
exactly the TWO actual Dyson edge terms, including every active pair. -/
theorem pairingPartial_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    (g hbar T : ℝ) (x y : JointCore ι) (m : ℕ) (t : ℝ) :
    HasDerivAt (pairingPartial ι c g hbar T x y m)
      (pairingResidual ι c g hbar T x y m t) t := by
  have h := (reversedPartial_hasDerivAt ι c hc g hbar T m x t).inner ℂ
    (partialCore_hasDerivAt ι c hc g hbar m y t)
  have hb := mixed_generator_zero ι (c t) (hsym t) g hbar
    (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) (T-t) x)
    (partialCore ι c g hbar (m+1) t y)
  simp (config := {congrConsts := false}) only [partialCore_succ,map_add,smul_add,inner_add_left,inner_add_right] at hb
  have heq :
      inner ℂ (inclusion ι
        (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) (T-t) x))
        (rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (partialCore ι c g hbar m t y))) +
      inner ℂ (rate g hbar • inclusion ι (alphabetHamiltonian ι (c t)
        (partialCore ι (reversedCoefficient ι c T) (-g) hbar m (T-t) x)))
        (inclusion ι (partialCore ι c g hbar (m+1) t y)) =
      pairingResidual ι c g hbar T x y m t := by
    simp (config := {congrConsts := false}) only [pairingResidual,partialCore_succ,map_add,smul_add,
      inner_add_left,inner_add_right]
    linear_combination hb
  rw [heq] at h
  exact h

def pairedMajorant (n : ℕ) (q a b K : ℝ) (m : ℕ) : ℝ :=
  (∑' k, orderMajorant n q a k) * K *
      (((n+2*m+2 : ℕ) : ℝ) * orderMajorant n q b m) +
    (∑' k, orderMajorant n q b k) * K *
      (((n+2*m+2 : ℕ) : ℝ) * orderMajorant n q a m)

theorem pairedMajorant_tendsto_zero (n : ℕ) {q a b K : ℝ}
    (hq0 : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : ‖q‖ < 1) :
    Filter.Tendsto (pairedMajorant n q a b K) Filter.atTop (𝓝 0) := by
  have h1 := (weighted_orderMajorant_summable n hq0 hb hq).tendsto_atTop_zero.const_mul
    ((∑' k, orderMajorant n q a k) * K)
  have h2 := (weighted_orderMajorant_summable n hq0 ha hq).tendsto_atTop_zero.const_mul
    ((∑' k, orderMajorant n q b k) * K)
  simpa (config := {congrConsts := false}) only [pairedMajorant,mul_zero,zero_add] using h1.add h2

theorem pairingResidual_bound (c : ℝ → Alphabet ι → ℂ)
    {H T : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    {n : ℕ} {x y : JointCore ι} (hx : DegreeLE ι n x) (hy : DegreeLE ι n y)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖pairingResidual ι c g hbar T x y m t‖ ≤
      pairedMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ ‖inclusion ι y‖
        (‖rate g hbar‖ * (Fintype.card (Alphabet ι) : ℝ) * H) m := by
  have hrbound := reversedCoefficient_bound ι c hc
  have hrt : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hrq : radiusParameter ι (-g) hbar H T < 1 := by simpa (config := {congrConsts := false}) using hq
  have hpx := partialCore_norm_bound ι (reversedCoefficient ι c T) (-g) hbar
    hH hrbound hrt hrq hx (m+1)
  simp (config := {congrConsts := false}) only [radiusParameter_neg] at hpx
  have hpy := partialCore_norm_bound ι c g hbar hH hc ht hq hy (m+1)
  have hgy := generatorTerm_bound ι c g hbar hH hc ht hy m
  have hgx := generatorTerm_bound ι (reversedCoefficient ι c T) (-g) hbar
    hH hrbound hrt hx m
  have he : reversedCoefficient ι c T (T-t) = c t := by
    funext e
    simp (config := {congrConsts := false}) only [reversedCoefficient,sub_sub_cancel]
  rw [he] at hgx
  simp (config := {congrConsts := false}) only [radiusParameter_neg] at hgx
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hox : 0 ≤ orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ m :=
    orderMajorant_nonneg n hq0 (norm_nonneg _) m
  have hoy : 0 ≤ orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι y‖ m :=
    orderMajorant_nonneg n hq0 (norm_nonneg _) m
  have hMx : 0 ≤ ∑' k, orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k :=
    (norm_nonneg _).trans hpx
  have hMy : 0 ≤ ∑' k, orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι y‖ k :=
    (norm_nonneg _).trans hpy
  unfold pairingResidual
  rw [norm_neg]
  calc
    _ ≤ ‖inner ℂ (inclusion ι
        (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) (T-t) x))
        (rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t y)))‖ +
      ‖inner ℂ (rate g hbar • inclusion ι
        (alphabetHamiltonian ι (c t)
          (dysonTerm ι (reversedCoefficient ι c T) (-g) hbar m (T-t) x)))
        (inclusion ι (partialCore ι c g hbar (m+1) t y))‖ := norm_add_le _ _
    _ ≤ ‖inclusion ι (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) (T-t) x)‖ *
        ‖rate g hbar • inclusion ι
          (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar m t y))‖ +
      ‖rate g hbar • inclusion ι (alphabetHamiltonian ι (c t)
        (dysonTerm ι (reversedCoefficient ι c T) (-g) hbar m (T-t) x))‖ *
        ‖inclusion ι (partialCore ι c g hbar (m+1) t y)‖ := by
          exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ _ := by
      simp (config := {congrConsts := false}) only [norm_smul]
      unfold pairedMajorant
      calc
        _ ≤ (∑' k, orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k) *
            (‖rate g hbar‖ * (((Fintype.card (Alphabet ι) : ℝ) * H) *
              (((n+2*m+2 : ℕ) : ℝ) * orderMajorant n
                (radiusParameter ι g hbar H T) ‖inclusion ι y‖ m))) +
          (‖rate g hbar‖ * (((Fintype.card (Alphabet ι) : ℝ) * H) *
              (((n+2*m+2 : ℕ) : ℝ) * orderMajorant n
                (radiusParameter ι g hbar H T) ‖inclusion ι x‖ m))) *
            (∑' k, orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι y‖ k) := by
              gcongr
        _ = _ := by ring

theorem pairingPartial_end_error (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    {n : ℕ} {x y : JointCore ι} (hx : DegreeLE ι n x) (hy : DegreeLE ι n y) (m : ℕ) :
    ‖inner ℂ (inclusion ι x) (inclusion ι (partialCore ι c g hbar (m+1) T y)) -
        inner ℂ (inclusion ι
          (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) T x))
          (inclusion ι y)‖ ≤
      pairedMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ ‖inclusion ι y‖
        (‖rate g hbar‖ * (Fintype.card (Alphabet ι) : ℝ) * H) m * T := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := T)
    (fun u _ => (pairingPartial_hasDerivAt ι c hc hsym g hbar T x y m u).hasDerivWithinAt)
    (fun u hu => pairingResidual_bound ι c hH hbound g hbar hq hx hy m
      (Ico_subset_Icc_self hu)) T ⟨hT,le_rfl⟩
  simpa (config := {congrConsts := false}) only [pairingPartial,sub_self,sub_zero,partialCore_initial] using h

/-- Actual reverse-adjoint pairing, earned from the TWO finite-sum tails.
This is the missing surjectivity input and is NOT an assumed inverse. -/
theorem dysonCurve_reverse_pairing (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (x y : JointCore ι) :
    inner ℂ (dysonCurve ι (reversedCoefficient ι c T) (-g) hbar x T) (inclusion ι y) =
      inner ℂ (inclusion ι x) (dysonCurve ι c g hbar y T) := by
  obtain ⟨nx,hx⟩ := every_core_has_degree ι x
  obtain ⟨ny,hy⟩ := every_core_has_degree ι y
  let n := max nx ny
  have hxn : DegreeLE ι n x := fun p hp => hx p (lt_of_le_of_lt (le_max_left _ _) hp)
  have hyn : DegreeLE ι n y := fun p hp => hy p (lt_of_le_of_lt (le_max_right _ _) hp)
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by unfold radiusParameter; positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  have hrq : radiusParameter ι (-g) hbar H T < 1 := by simpa (config := {congrConsts := false}) using hq
  have hp := partialCore_tendsto ι c g hbar hH hbound ⟨hT,le_rfl⟩ hq y
  have hpr := partialCore_tendsto ι (reversedCoefficient ι c T) (-g) hbar hH
    (reversedCoefficient_bound ι c hbound) ⟨hT,le_rfl⟩ hrq x
  have hcx : Filter.Tendsto (fun _ : ℕ => inclusion ι x) Filter.atTop (𝓝 (inclusion ι x)) :=
    tendsto_const_nhds
  have hcy : Filter.Tendsto (fun _ : ℕ => inclusion ι y) Filter.atTop (𝓝 (inclusion ι y)) :=
    tendsto_const_nhds
  have hd := (Filter.Tendsto.inner (𝕜 := ℂ) hcx hp).sub
    (Filter.Tendsto.inner (𝕜 := ℂ) hpr hcy)
  have hr := (pairedMajorant_tendsto_zero n hq0 (norm_nonneg (inclusion ι x)) (norm_nonneg (inclusion ι y)) hqn
    (K := ‖rate g hbar‖ * (Fintype.card (Alphabet ι) : ℝ) * H)).mul_const T
  have hz : Filter.Tendsto
      (fun m => ‖inner ℂ (inclusion ι x) (inclusion ι (partialCore ι c g hbar (m+1) T y)) -
        inner ℂ (inclusion ι
          (partialCore ι (reversedCoefficient ι c T) (-g) hbar (m+1) T x))
          (inclusion ι y)‖) Filter.atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa (config := {congrConsts := false}) only [zero_mul] using hr)
    exact pairingPartial_end_error ι c hc hsym hH hT hbound g hbar hq hxn hyn m
  have he := tendsto_nhds_unique hd.norm hz
  have he' := sub_eq_zero.mp (norm_eq_zero.mp he)
  simpa (config := {congrConsts := false}) only [dysonCore,dysonCurve,LinearMap.coe_mk,AddHom.coe_mk] using he'.symm

theorem dysonExtension_reverse_pairing (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (v w : Hilbert ι) :
    inner ℂ (dysonExtension ι (reversedCoefficient ι c T) (-g) hbar hH
      (reversedCoefficient_bound ι c hbound) ⟨hT,le_rfl⟩
      (by simpa (config := {congrConsts := false}) using hq) v) w =
      inner ℂ v (dysonExtension ι c g hbar hH hbound ⟨hT,le_rfl⟩ hq w) := by
  refine (inclusion_dense ι).induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) v w
  rw [dysonExtension_on_core ι (reversedCoefficient ι c T)
    (reversedCoefficient_continuous ι c hc T) (fun s e => hsym (T-s) e),
    dysonExtension_on_core ι c hc hsym]
  exact dysonCurve_reverse_pairing ι c hc hsym hH hT hbound g hbar hq x y

theorem dysonExtension_reverse_left_inverse (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (v : Hilbert ι) :
    dysonExtension ι (reversedCoefficient ι c T) (-g) hbar hH
      (reversedCoefficient_bound ι c hbound) ⟨hT,le_rfl⟩ (by simpa (config := {congrConsts := false}) using hq)
      (dysonExtension ι c g hbar hH hbound ⟨hT,le_rfl⟩ hq v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [dysonExtension_reverse_pairing ι c hc hsym hH hT hbound g hbar hq]
  exact (dysonIsometry ι c hc hsym hH hbound ⟨hT,le_rfl⟩ g hbar hq).inner_map_map v w

theorem dysonExtension_reverse_right_inverse (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (v : Hilbert ι) :
    dysonExtension ι c g hbar hH hbound ⟨hT,le_rfl⟩ hq
      (dysonExtension ι (reversedCoefficient ι c T) (-g) hbar hH
        (reversedCoefficient_bound ι c hbound) ⟨hT,le_rfl⟩ (by simpa (config := {congrConsts := false}) using hq) v) = v := by
  let V := dysonIsometry ι (reversedCoefficient ι c T)
    (reversedCoefficient_continuous ι c hc T) (fun s e => hsym (T-s) e)
    hH (reversedCoefficient_bound ι c hbound) ⟨hT,le_rfl⟩ (-g) hbar (by simpa (config := {congrConsts := false}) using hq)
  apply V.injective
  exact dysonExtension_reverse_left_inverse ι c hc hsym hH hT hbound g hbar hq (V v)

/-- ACTUAL finite-mode, full-occupation Hilbert unitary. It is constructed
from scalar coefficient data and the literal quadratic monomial alphabet.
Neither U, convergence, isometry, inverse nor CCR is a constructor input. -/
def dysonUnitary (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι :=
  LinearIsometryEquiv.ofSurjective
    (dysonIsometry ι c hc hsym hH hbound ⟨hT,le_rfl⟩ g hbar hq)
    (fun v => ⟨dysonExtension ι (reversedCoefficient ι c T) (-g) hbar hH
      (reversedCoefficient_bound ι c hbound) ⟨hT,le_rfl⟩ (by simpa (config := {congrConsts := false}) using hq) v,
      dysonExtension_reverse_right_inverse ι c hc hsym hH hT hbound g hbar hq v⟩)

theorem dysonUnitary_on_core (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e) = c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    dysonUnitary ι c hc hsym hH hT hbound g hbar hq (inclusion ι x) =
      dysonCurve ι c g hbar x T := by
  exact dysonExtension_on_core ι c hc hsym hH hbound ⟨hT,le_rfl⟩ g hbar hq x

theorem sourceCoefficient_continuous (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hA : ∀ i j, Continuous (fun t => A t i j))
    (hB : ∀ i j, Continuous (fun t => B t i j))
    (hC : ∀ i j, Continuous (fun t => C t i j)) (hnu : Continuous nu) :
    ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e) := by
  intro e
  cases e with
  | none =>
    change Continuous (fun t => (nu t : ℂ))
    exact Complex.continuous_ofReal.comp hnu
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k with
    | numberA => exact hA i j
    | numberB => exact hB i j
    | pairCreate => exact hC i j
    | pairAnnihilate => exact (hC i j).star

/-- Literal source constructor; general number mixing and active pair terms
are retained. The physical use additionally has hbar>0 and g>0; the
mathematical constructor works for either sign satisfying the same radius. -/
def sourceDysonUnitary (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hAc : ∀ i j, Continuous (fun t => A t i j))
    (hBc : ∀ i j, Continuous (fun t => B t i j))
    (hCc : ∀ i j, Continuous (fun t => C t i j)) (hnuc : Continuous nu)
    (hA : ∀ t i j, star (A t i j) = A t j i)
    (hB : ∀ t i j, star (B t i j) = B t j i)
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι :=
  dysonUnitary ι (sourceCoefficient ι A B C nu)
    (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hbound g hbar hq

def intervalTime (T t : ℝ) : ℝ := max 0 (min T t)

theorem intervalTime_continuous (T : ℝ) : Continuous (intervalTime T) := by
  unfold intervalTime
  fun_prop

theorem intervalTime_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : intervalTime T t ∈ Icc 0 T := by
  constructor
  · exact le_max_left _ _
  · exact max_le hT (min_le_left _ _)

theorem intervalTime_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : intervalTime T t = t := by
  rw [intervalTime,min_eq_right ht.2,max_eq_right ht.1]

def intervalCoefficient (c : ℝ → Alphabet ι → ℂ) (T : ℝ) : ℝ → Alphabet ι → ℂ :=
  fun s e => c (intervalTime T s) e

theorem intervalCoefficient_eq (c : ℝ → Alphabet ι → ℂ) {T t : ℝ}
    (ht : t ∈ Icc 0 T) : intervalCoefficient ι c T t = c t := by
  funext e
  simp (config := {congrConsts := false}) only [intervalCoefficient,intervalTime_eq ht]

theorem intervalCoefficient_continuous (c : ℝ → Alphabet ι → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hc : ∀ e, ContinuousOn (fun t => c t e) (Icc 0 T)) (e : Alphabet ι) :
    Continuous (fun s => intervalCoefficient ι c T s e) :=
  (hc e).comp_continuous (intervalTime_continuous T) (intervalTime_mem hT)

theorem intervalDysonCurve_mem_originalGraph (c : ℝ → Alphabet ι → ℂ)
    {H T t : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e s, s ∈ Icc 0 T → ‖c s e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    (dysonCurve ι (intervalCoefficient ι c T) g hbar x t,
      generatorSeries ι (intervalCoefficient ι c T) g hbar x t) ∈
      hamiltonianGraph ι (c t) := by
  have h := dysonCurve_mem_hamiltonianGraph ι (intervalCoefficient ι c T) g hbar hH
    (fun e s _ => hbound e _ (intervalTime_mem hT s)) ht hq x
  rw [intervalCoefficient_eq ι c ht] at h
  exact h

theorem intervalDysonCurve_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    {H T t : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hc : ∀ e, ContinuousOn (fun s => c s e) (Icc 0 T))
    (hbound : ∀ e s, s ∈ Icc 0 T → ‖c s e‖ ≤ H)
    (ht : t ∈ Ioo 0 T) (g hbar : ℝ)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    HasDerivAt (dysonCurve ι (intervalCoefficient ι c T) g hbar x)
      (rate g hbar • generatorSeries ι (intervalCoefficient ι c T) g hbar x t) t :=
  dysonCurve_hasDerivAt ι (intervalCoefficient ι c T)
    (intervalCoefficient_continuous ι c hT hc) hH
    (fun e s _ => hbound e _ (intervalTime_mem hT s)) ht g hbar hq x

/-- The finite-interval constructor uses constant endpoint extension, so
global continuity/Hermiticity is NOT an additional source premise. -/
def dysonUnitaryOnInterval (c : ℝ → Alphabet ι → ℂ) {H T : ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hc : ∀ e, ContinuousOn (fun t => c t e) (Icc 0 T))
    (hsym : ∀ t, t ∈ Icc 0 T → ∀ e, star (c t e) = c t (adjointLetter ι e))
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖c t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι :=
  dysonUnitary ι (intervalCoefficient ι c T)
    (intervalCoefficient_continuous ι c hT hc)
    (fun s e => hsym (intervalTime T s) (intervalTime_mem hT s) e)
    hH hT (fun e s _ => hbound e _ (intervalTime_mem hT s)) g hbar hq

theorem dysonUnitaryOnInterval_on_core (c : ℝ → Alphabet ι → ℂ) {H T : ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hc : ∀ e, ContinuousOn (fun t => c t e) (Icc 0 T))
    (hsym : ∀ t, t ∈ Icc 0 T → ∀ e, star (c t e) = c t (adjointLetter ι e))
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖c t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    dysonUnitaryOnInterval ι c hH hT hc hsym hbound g hbar hq (inclusion ι x) =
      dysonCurve ι (intervalCoefficient ι c T) g hbar x T :=
  dysonUnitary_on_core ι (intervalCoefficient ι c T)
    (intervalCoefficient_continuous ι c hT hc)
    (fun s e => hsym (intervalTime T s) (intervalTime_mem hT s) e)
    hH hT (fun e s _ => hbound e _ (intervalTime_mem hT s)) g hbar hq x

theorem sourceCoefficient_continuousOn (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    {T : ℝ} (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hB : ∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T))
    (hC : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hnu : ContinuousOn nu (Icc 0 T)) (e : Alphabet ι) :
    ContinuousOn (fun t => sourceCoefficient ι A B C nu t e) (Icc 0 T) := by
  cases e with
  | none =>
    change ContinuousOn (fun t => (nu t : ℂ)) (Icc 0 T)
    exact Complex.continuous_ofReal.comp_continuousOn hnu
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k with
    | numberA => exact hA i j
    | numberB => exact hB i j
    | pairCreate => exact hC i j
    | pairAnnihilate => exact (hC i j).star

def sourceDysonUnitaryOnInterval (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hBc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hnuc : ContinuousOn nu (Icc 0 T))
    (hA : ∀ t, t ∈ Icc 0 T → ∀ i j, star (A t i j) = A t j i)
    (hB : ∀ t, t ∈ Icc 0 T → ∀ i j, star (B t i j) = B t j i)
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι := by
  apply dysonUnitaryOnInterval ι (sourceCoefficient ι A B C nu) hH hT
    (sourceCoefficient_continuousOn ι A B C nu hAc hBc hCc hnuc) _ hbound g hbar hq
  intro t ht e
  cases e with
  | none =>
    change star (nu t : ℂ) = (nu t : ℂ)
    simp (config := {congrConsts := false}) only [Complex.star_def,Complex.conj_ofReal]
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k with
    | numberA => exact hA t ht i j
    | numberB => exact hB t ht i j
    | pairCreate => rfl
    | pairAnnihilate => exact star_star (C t i j)

theorem norm_rate_of_nonneg {g hbar : ℝ} (hg : 0 ≤ g) (hhbar : 0 < hbar) :
    ‖rate g hbar‖ = g / hbar := by
  simp (config := {congrConsts := false}) only [rate,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
    Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hg,abs_of_pos hhbar]

def weakRadius (hbar H T : ℝ) : ℝ :=
  hbar / (4 * (Fintype.card (Alphabet ι) : ℝ) * (H+1) * (T+1))

theorem weakRadius_pos {hbar H T : ℝ} (hhbar : 0 < hbar) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    0 < weakRadius ι hbar H T := by
  have hL : 0 < (Fintype.card (Alphabet ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨none⟩
  unfold weakRadius
  positivity

theorem radiusParameter_lt_one_of_lt_weakRadius {g hbar H T : ℝ}
    (hg : 0 ≤ g) (hhbar : 0 < hbar) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hsmall : g < weakRadius ι hbar H T) : radiusParameter ι g hbar H T < 1 := by
  have hL : 0 < (Fintype.card (Alphabet ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨none⟩
  have hden : 0 < 4 * (Fintype.card (Alphabet ι) : ℝ) * (H+1) * (T+1) := by positivity
  have hmul : g * (4 * (Fintype.card (Alphabet ι) : ℝ) * (H+1) * (T+1)) < hbar :=
    (lt_div_iff₀ hden).mp hsmall
  have he : radiusParameter ι g hbar H T =
      (2 * (Fintype.card (Alphabet ι) : ℝ) * g * H * T) / hbar := by
    rw [radiusParameter,norm_rate_of_nonneg hg hhbar]
    field_simp <;> ring
  rw [he]
  apply (div_lt_one hhbar).mpr
  calc
    _ ≤ 4 * (Fintype.card (Alphabet ι) : ℝ) * g * (H+1) * (T+1) := by gcongr <;> linarith
    _ < hbar := by nlinarith [hmul]

end SixBirdsQGGR.Literature.ActualDysonEvolution
end
