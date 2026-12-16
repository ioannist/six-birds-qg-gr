import SixBirdsQGGR.Towers.OriginalD4Paths
import SixBirdsQGGR.Routes.NestedTower.ReachedDomain
import Mathlib.Topology.MetricSpace.Cauchy


/-! P3535 SOURCE ONLY, unexecuted. Fresh proof port of P2289 SHA8471a1dc.
The prospective OriginalD4Paths parent must first be checked and qualified. The micro carrier is the COMPLETE actual
P1170 experiment, before its Boolean report. The kernel and lift are fixed
below, not fields assuming a route return. Repeated identity coarsenings are
lawful reached coarsenings after one genuinely noninjective report lens.

The parameter t is the strength of decohering the fixed control density:
W(t) = t W_classical + (1-t) W_coherent. The chosen schedule is t_n=2^(-n).
This is a finite decoherence-coupling analogue, not an identification of t
with physical Newton G or hbar. The hbar/classical endpoint is not claimed.
Both native parents are the ORIGINAL Parents maps on the original Nominal.
Full payload comparison uses the finite product norm of P1179's Payload.
The stochastic tower compares the actual Boolean report in original row TV;
its full return uses the explicit path-restricted probability decoder.
-/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsQGGR.Towers.OriginalD4ReachedTowers
open Process
open ProductFrame
open SixBirdsQGGR.Imported.RealTower
open SixBirdsQGGR.Routes.NestedTower
open D4Endpoint

def halfParameter (t : Param) : Param :=
  ⟨(t : ℝ)/2, by constructor <;> linarith [t.property.1, t.property.2]⟩

/-- An actual randomized preparation operation on the original two-level
control: retain it with probability 1/2, otherwise reprepare the original
coherent control. Density.mix supplies positivity and normalization. -/
def halfReset (σ : Density Qubit) : Density Qubit :=
  Density.mix (1/2) (by norm_num) (by norm_num) σ WitnessModel.control

theorem halfReset_matrix (t : Param) :
    (halfReset (control t)).matrix = (control (halfParameter t)).matrix := by
  change (1/2 : ℝ) • (control t).matrix + (1-(1/2 : ℝ)) •
    WitnessModel.control.matrix = _
  rw [control_affine, control_affine]
  change (1/2 : ℝ) • (WitnessModel.control.matrix+(t : ℝ) • controlVelocity) +
    (1-(1/2 : ℝ)) • WitnessModel.control.matrix =
      WitnessModel.control.matrix+((t : ℝ)/2) • controlVelocity
  module

theorem original_preparation_step (t : Param) :
    switch WitnessModel.target (halfReset (control t)).matrix =
      (nominal (halfParameter t)).val := by
  rw [halfReset_matrix]
  rfl

abbrev Atom := Settings × D4Likelihood.Outcome × D4Likelihood.Randomization.Coins

/-- Cache exactly the existing product enumeration, without changing the
complete atom alphabet or choosing a new finite ordering. -/
def atomFintype : Fintype Atom :=
  inferInstanceAs (Fintype
    (Settings × D4Likelihood.Outcome × D4Likelihood.Randomization.Coins))
attribute [instance] atomFintype

/-- The original componentwise equality decision, cached under an owned
name so generic tower equations specialize with one shared dictionary. -/
def atomDecidableEq : DecidableEq Atom :=
  inferInstanceAs (DecidableEq
    (Settings × D4Likelihood.Outcome × D4Likelihood.Randomization.Coins))
attribute [instance] atomDecidableEq

theorem true_report_indicator (P : Prop) [Decidable P] (x : ℝ) :
    x * (if true = decide P then 1 else 0) = if P then x else 0 := by
  by_cases h : P <;> simp [h]

theorem false_report_indicator (P : Prop) [Decidable P] (x : ℝ) :
    x * (if false = decide P then 1 else 0) = if P then 0 else x := by
  by_cases h : P <;> simp [h]

/-- No outcomes are selected, conditioned, or removed from this carrier. -/
def micro (t : ℝ) : Row Atom := fun a => atomic t a.1 a.2.1 a.2.2

theorem micro_law (t : Param) : IsProbability (micro t) := by
  constructor
  · intro a
    exact (D4Likelihood.actual_joint_law t t.property.1 t.property.2).1 _ _ _
  · have h : (∑ r, ∑ o, ∑ c, atomic t r o c) = 1 :=
      (D4Likelihood.actual_joint_law t t.property.1 t.property.2).2
    change (∑ a : Atom, atomic t a.1 a.2.1 a.2.2) = 1
    simpa only [Fintype.sum_prod_type] using h

theorem micro_affine (t : ℝ) (a : Atom) :
    micro t a = micro 0 a + t * (micro 1 a - micro 0 a) := by
  have h := congrFun (congrFun (congrFun (atomic_affine t) a.1) a.2.1) a.2.2
  exact h

def report (a : Atom) : Bool := decide (D4Likelihood.Randomization.accepts
  (D4Likelihood.Randomization.high (D4Likelihood.weight a.1) a.2.1
    D4Likelihood.selected) a.2.2)

/-- The two fair-bit extremes report false/true for EITHER high/low branch.
These witnesses concern the declared reached alphabet, not positive mass. -/
def representative (b : Bool) : Atom :=
  ((0,0,0), D4Likelihood.selected, if b then (1,1) else (0,0))

theorem report_representative (b : Bool) : report (representative b) = b := by
  cases b <;>
    cases h : D4Likelihood.Randomization.high
      (D4Likelihood.weight ((0,0,0) : Settings)) D4Likelihood.selected
      D4Likelihood.selected <;>
    simp [report, representative, h, D4Likelihood.Randomization.accepts]

def otherTrueAtom : Atom := ((1,0,0), D4Likelihood.selected, (1,1))

theorem report_genuine_coarsening :
    ∃ a b : Atom, a ≠ b ∧ report a=report b := by
  refine ⟨representative true, otherTrueAtom, ?_, ?_⟩
  · intro h
    have hh := congrArg (fun a : Atom => a.1.1) h
    norm_num [representative, otherTrueAtom] at hh
  · rw [report_representative]
    cases h : D4Likelihood.Randomization.high
      (D4Likelihood.weight ((1,0,0) : Settings)) D4Likelihood.selected
      D4Likelihood.selected <;>
      simp [report, otherTrueAtom, h, D4Likelihood.Randomization.accepts]

def reportLens : ReachedLens Atom Bool where
  map := report
  reached := fun b => ⟨representative b, report_representative b⟩

def reportLaw (t : ℝ) : Row Bool := fun b => if b then D4Likelihood.p t else 1-D4Likelihood.p t

/-- This return uses the actual P1170 success/failure sums on the complete
law; the signed tomography witness itself is not made into a POVM. -/
theorem micro_report (t : Param) :
    rowMul (micro t) reportLens.qKernel = reportLaw t := by
  funext b
  cases b
  · change _ = 1-D4Likelihood.p t
    rw [← D4Likelihood.actual_failure_probability t t.property.1 t.property.2]
    change
      (∑ a : Atom, atomic t a.1 a.2.1 a.2.2 *
        (if false = decide (D4Likelihood.Randomization.accepts
          (D4Likelihood.Randomization.high (D4Likelihood.weight a.1) a.2.1
            D4Likelihood.selected) a.2.2) then 1 else 0)) =
      ∑ r, ∑ o, ∑ c, if D4Likelihood.Randomization.accepts
        (D4Likelihood.Randomization.high (D4Likelihood.weight r) o
          D4Likelihood.selected) c then 0 else atomic t r o c
    simp only [Fintype.sum_prod_type, false_report_indicator]
  · change
      (∑ a : Atom, atomic t a.1 a.2.1 a.2.2 *
        (if true = decide (D4Likelihood.Randomization.accepts
          (D4Likelihood.Randomization.high (D4Likelihood.weight a.1) a.2.1
            D4Likelihood.selected) a.2.2) then 1 else 0)) =
      ∑ r, ∑ o, ∑ c, if D4Likelihood.Randomization.accepts
        (D4Likelihood.Randomization.high (D4Likelihood.weight r) o
          D4Likelihood.selected) c then atomic t r o c else 0
    simp only [Fintype.sum_prod_type, true_report_indicator]

theorem reportLaw_law (t : Param) : IsProbability (reportLaw t) := by
  have ht := D4Likelihood.probability_interior t t.property.1 t.property.2
  constructor
  · intro b
    cases b <;> dsimp [reportLaw] <;> linarith [ht.1, ht.2]
  · simp [rowMass, reportLaw, Fintype.sum_bool] <;> ring

/-- One fixed half-reset on the ORIGINAL complete atom alphabet. -/
def microKernel : StochasticKernel Atom Atom where
  val a c := (if c=a then (1/2 : ℝ) else 0) + micro 0 c/2
  nonnegative := by
    intro a c
    have h : 0 ≤ micro (0 : ℝ) c := (micro_law zero).1 c
    change 0 ≤ (if c=a then (1/2 : ℝ) else 0) + micro 0 c/2
    split_ifs <;> linarith
  row_mass_one := by
    intro a
    change (∑ c : Atom, ((if c=a then (1/2 : ℝ) else 0)+micro 0 c/2))=1
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    have h : (∑ c : Atom, micro 0 c)=1 := (micro_law zero).2
    norm_num [h]

/-- The supported Dirac prototype is explicit. It need not reconstruct the
full micro law. Full payload recovery later is proved by the path decoder. -/
def prototype : StochasticKernel Bool Atom where
  val b := dirac (representative b)
  nonnegative := by
    intro b a
    unfold dirac
    split_ifs <;> norm_num
  row_mass_one := by
    intro b
    simp [rowMass, dirac]

def lift : BlockLift Atom Bool reportLens :=
  blockLift_of_supported reportLens prototype (by
    intro b a ha
    by_cases h : a=representative b
    · subst a
      exact report_representative b
    · exact False.elim (ha (by simp [prototype, dirac, h])))

def coarseKernel : StochasticKernel Bool Bool where
  val b c := (if c=b then (1/2 : ℝ) else 0) + reportLaw 0 c/2
  nonnegative := by
    intro b c
    have h : 0 ≤ reportLaw (0 : ℝ) c := (reportLaw_law zero).1 c
    change 0 ≤ (if c=b then (1/2 : ℝ) else 0) + reportLaw 0 c/2
    split_ifs <;> linarith
  row_mass_one := by
    intro b
    cases b <;> simp [rowMass, reportLaw, Fintype.sum_bool] <;> ring

theorem microKernel_step (t : Param) :
    rowMul (micro t) microKernel.val = micro ((t : ℝ)/2) := by
  funext a
  have hm : (∑ c : Atom, micro t c)=1 := (micro_law t).2
  calc
    _ = micro t a/2 + (∑ c : Atom, micro t c) * micro 0 a/2 := by
      simp [rowMul, microKernel, mul_add, Finset.sum_add_distrib,
        mul_ite, ← Finset.sum_mul, div_eq_mul_inv, mul_assoc]
    _ = micro ((t : ℝ)/2) a := by
      rw [hm, micro_affine t a, micro_affine ((t : ℝ)/2) a]
      ring

/-- Abstract finite sum algebra for a half-retain/half-reset kernel and
its deterministic report. This contains no concrete atom enumeration. -/
theorem half_reset_lumpability {Z X : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] (f : ReachedLens Z X) (r : Row Z) (q : Row X)
    (hr : rowMul r f.qKernel = q) :
    kernelComp (fun a c => (if c = a then (1/2 : ℝ) else 0) + r c / 2) f.qKernel =
      kernelComp f.qKernel
        (fun b c => (if c = b then (1/2 : ℝ) else 0) + q c / 2) := by
  funext a b
  have hd : (∑ c : Z, (if c = a then (1/2 : ℝ) else 0) * f.qKernel c b) =
      (1/2 : ℝ) * f.qKernel a b := by
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro c hc hca
      rw [if_neg hca, zero_mul]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  have hq :
      kernelComp f.qKernel
        (fun x y => (if y = x then (1/2 : ℝ) else 0) + q y / 2) a b =
      (if b = f.map a then (1/2 : ℝ) else 0) + q b / 2 := by
    change (∑ x : X, (if x = f.map a then (1 : ℝ) else 0) *
      ((if b = x then (1/2 : ℝ) else 0) + q b / 2)) = _
    rw [Finset.sum_eq_single (f.map a)]
    · rw [if_pos rfl, one_mul]
    · intro x hx hxa
      rw [if_neg hxa, zero_mul]
    · intro hx
      exact False.elim (hx (Finset.mem_univ (f.map a)))
  calc
    _ = (1/2 : ℝ) * f.qKernel a b + rowMul r f.qKernel b / 2 := by
      change (∑ c : Z, ((if c = a then (1/2 : ℝ) else 0) + r c / 2) *
        f.qKernel c b) = _
      rw [show (∑ c : Z, ((if c = a then (1/2 : ℝ) else 0) + r c / 2) *
          f.qKernel c b) =
        (∑ c : Z, (if c = a then (1/2 : ℝ) else 0) * f.qKernel c b) +
          (∑ c : Z, r c * f.qKernel c b) / 2 by
            simp only [add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div,
              ← Finset.sum_div]]
      rw [hd]
      rfl
    _ = (if b = f.map a then (1/2 : ℝ) else 0) + q b / 2 := by
      rw [congrFun hr b]
      change (1/2 : ℝ) * (if b = f.map a then 1 else 0) + q b / 2 = _
      by_cases hb : b = f.map a <;> simp [hb]
    _ = _ := hq.symm

/-- Strong lumpability for the ACTUAL deterministic report, proved from the
same frozen half-reset and complete baseline law. -/
theorem lumpability :
    kernelComp microKernel.val reportLens.qKernel =
      kernelComp reportLens.qKernel coarseKernel.val := by
  have hp : rowMul (micro (0 : ℝ)) reportLens.qKernel = reportLaw (0 : ℝ) :=
    micro_report zero
  exact half_reset_lumpability reportLens (micro 0) (reportLaw 0) hp

theorem prototype_step :
    kernelComp (kernelComp lift.kernel.val microKernel.val) reportLens.qKernel =
      coarseKernel.val := by
  rw [kernelComp_assoc, lumpability, ← kernelComp_assoc, lift.section,
    identity_kernelComp]

theorem coarseKernel_step (t : Param) :
    rowMul (reportLaw t) coarseKernel.val = reportLaw ((t : ℝ)/2) := by
  have ht := probability_affine t
  have hh : (t : ℝ)/2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [t.property.1, t.property.2]
  have hp := probability_affine (⟨(t : ℝ)/2, hh⟩ : Param)
  have hr : D4Likelihood.p ((t : ℝ)/2) =
      (D4Likelihood.p t+D4Likelihood.p 0)/2 := by
    rw [hp, ht]
    ring
  funext b
  cases b <;> simp [rowMul, coarseKernel, reportLaw, Fintype.sum_bool, hr] <;> ring


section FixedTower
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The original reached start/extension construction, before any concrete
atom dictionaries are substituted. No route return is a constructor field. -/
noncomputable def fixedTower (f : ReachedLens Z Bool) (U : BlockLift Z Bool f)
    (K : StochasticKernel Z Z) : ℕ → Tower Z f
  | 0 => .start f StochasticKernel.identity
  | n+1 => .extend (fixedTower f U K n) (identityLens Bool) U K

theorem fixedTower_count (f : ReachedLens Z Bool) (U : BlockLift Z Bool f)
    (K : StochasticKernel Z Z) (n : ℕ) :
    (fixedTower f U K n).insertionCount = n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    change (fixedTower f U K n).insertionCount + 1 = n + 1
    exact congrArg (fun k : ℕ => k + 1) hn

theorem fixedTower_macro_zero (f : ReachedLens Z Bool) (U : BlockLift Z Bool f)
    (K : StochasticKernel Z Z) :
    (fixedTower f U K 0).macroRoute.val = f.qKernel := by
  change kernelComp identityKernel f.qKernel = f.qKernel
  exact identity_kernelComp f.qKernel

theorem fixedTower_direct_zero (f : ReachedLens Z Bool) (U : BlockLift Z Bool f)
    (K : StochasticKernel Z Z) :
    (fixedTower f U K 0).directStoch.val = identityKernel := rfl

theorem fixedTower_direct_succ (f : ReachedLens Z Bool) (U : BlockLift Z Bool f)
    (K : StochasticKernel Z Z) (n : ℕ) :
    (fixedTower f U K (n+1)).directStoch.val =
      kernelComp (fixedTower f U K n).directStoch.val K.val := rfl

theorem fixedTower_macro_step (f : ReachedLens Z Bool) (U : BlockLift Z Bool f)
    (K : StochasticKernel Z Z) (C : StochasticKernel Bool Bool)
    (hp : kernelComp (kernelComp U.kernel.val K.val) f.qKernel = C.val) (n : ℕ) :
    (fixedTower f U K (n+1)).macroRoute.val =
      kernelComp (fixedTower f U K n).macroRoute.val C.val := by
  change (macroStep (fixedTower f U K n).macroRoute (identityLens Bool) U K).val = _
  simp only [macroStep, StochasticKernel.comp_val, ReachedLens.stochasticKernel]
  have hi : (identityLens Bool).qKernel = (identityKernel : Kernel Bool Bool) := rfl
  rw [hi, kernelComp_identity]
  have h := hp
  simp only [kernelComp_assoc] at h ⊢
  rw [h]

theorem fixedTower_macro_direct (f : ReachedLens Z Bool) (U : BlockLift Z Bool f)
    (K : StochasticKernel Z Z) (C : StochasticKernel Bool Bool)
    (hp : kernelComp (kernelComp U.kernel.val K.val) f.qKernel = C.val)
    (hl : kernelComp K.val f.qKernel = kernelComp f.qKernel C.val) (n : ℕ) :
    (fixedTower f U K n).macroRoute.val =
      kernelComp (fixedTower f U K n).directStoch.val f.qKernel := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [fixedTower_macro_step f U K C hp, hn, fixedTower_direct_succ]
    simp only [kernelComp_assoc, hl]

end FixedTower

/-- At depth zero the segment is the identity; every following physical
segment is the SAME microKernel. This is transparently the original
all-Nat start/extend construction, using cached original atom dictionaries. -/
noncomputable def tower : ℕ → Tower Atom reportLens :=
  fixedTower reportLens lift microKernel

theorem tower_count (n : ℕ) : (tower n).insertionCount=n :=
  fixedTower_count reportLens lift microKernel n

theorem tower_macro_step (n : ℕ) :
    (tower (n+1)).macroRoute.val =
      kernelComp (tower n).macroRoute.val coarseKernel.val :=
  fixedTower_macro_step reportLens lift microKernel coarseKernel prototype_step n

theorem tower_macro_direct (n : ℕ) :
    (tower n).macroRoute.val =
      kernelComp (tower n).directStoch.val reportLens.qKernel :=
  fixedTower_macro_direct reportLens lift microKernel coarseKernel
    prototype_step lumpability n

theorem tower_report (n : ℕ) :
    rowMul (micro 1) (tower n).macroRoute.val =
      reportLaw (D4Likelihood.Bernoulli.dyadic n) := by
  induction n with
  | zero =>
    have hz : (tower 0).macroRoute.val = reportLens.qKernel :=
      fixedTower_macro_zero reportLens lift microKernel
    rw [hz]
    exact micro_report one
  | succ n hn =>
    rw [tower_macro_step, ← rowMul_kernelComp, hn]
    have hs : D4Likelihood.Bernoulli.dyadic (n+1) =
        D4Likelihood.Bernoulli.dyadic n/2 := by
      simp [D4Likelihood.Bernoulli.dyadic, pow_succ, div_eq_mul_inv]
    rw [hs]
    exact coarseKernel_step (dyadicParameter n)

theorem tower_micro_direct (n : ℕ) :
    rowMul (micro 1) (tower n).directStoch.val =
      micro (D4Likelihood.Bernoulli.dyadic n) := by
  induction n with
  | zero =>
    have hz : (tower 0).directStoch.val = identityKernel :=
      fixedTower_direct_zero reportLens lift microKernel
    rw [hz, rowMul_identity]
    rfl
  | succ n hn =>
    have hs : (tower (n+1)).directStoch.val =
        kernelComp (tower n).directStoch.val microKernel.val :=
      fixedTower_direct_succ reportLens lift microKernel n
    have hstep :
        rowMul (micro (D4Likelihood.Bernoulli.dyadic n)) microKernel.val =
          micro (D4Likelihood.Bernoulli.dyadic n / 2) :=
      microKernel_step (dyadicParameter n)
    rw [hs, ← rowMul_kernelComp, hn, hstep]
    congr 1
    simp [D4Likelihood.Bernoulli.dyadic, pow_succ, div_eq_mul_inv]

/-- Exact zero INSERTION mismatch for every starting atom, not a claim that
the physically evolving path, likelihood loss, or full payload is constant. -/
theorem tower_insertion_difference (n : ℕ) :
    (tower n).lower.routeDifference reportLens.qKernel = zeroKernel Atom Bool := by
  unfold MultiRungPrefix.routeDifference MultiRungPrefix.directRoute
  rw [← (tower n).macroRoute_return, (tower n).lower_direct, tower_macro_direct]
  exact subKernel_self _

/-- Original finite Q19a, with actual finite maxima and actual constructed
rungs, followed by the proved report-level zero insertion return. -/
theorem actual_q19 (n : ℕ) :
    kernelListSum ((tower n).lower.localRouteTerms reportLens.qKernel) =
      (tower n).lower.routeDifference reportLens.qKernel ∧
    rowTVNorm ((tower n).lower.routeDifference reportLens.qKernel) ≤
      localProductBudget ((tower n).budgets reportLens.stochasticKernel) ∧
    (tower n).lower.routeDifference reportLens.qKernel = zeroKernel Atom Bool := by
  have h := (tower n).actual_multirung
  exact ⟨h.1, h.2.1, tower_insertion_difference n⟩

theorem actual_rung_inventory (n : ℕ) :
    ((tower n).lower.localRouteTerms reportLens.qKernel).length=n ∧
    ((tower n).budgets reportLens.stochasticKernel).length=n := by
  exact ⟨((tower n).local_terms_count _).trans (tower_count n),
    ((tower n).budgets_count _).trans (tower_count n)⟩

def twoRung : ReachedTower Atom Bool Bool := ⟨reportLens, identityLens Bool⟩

theorem actual_q14a :
    twoRung.sequentialRouteViaMacro microKernel microKernel lift =
      twoRung.sequentialRoute microKernel microKernel lift ∧
    twoRung.routeDifference microKernel microKernel lift =
      twoRung.closedFormDifference microKernel microKernel lift :=
  Q14a_actual_routes twoRung microKernel microKernel lift

theorem actual_q14c :
    mismatch twoRung microKernel microKernel lift ≤
      prototypeMisfit twoRung microKernel lift * relativeExposure twoRung microKernel ∧
    prototypeMisfit twoRung microKernel lift * relativeExposure twoRung microKernel ≤
      prototypeMisfit twoRung microKernel lift * ordinaryExposure twoRung microKernel :=
  Q14c_actual_product twoRung microKernel microKernel lift

theorem actual_shared_lift_isometry :
    rowTVNorm (twoRung.reconstructedRouteDifference microKernel microKernel lift lift) =
      mismatch twoRung microKernel microKernel lift :=
  Q14a_shared_lift_isometry twoRung microKernel microKernel lift lift

/-- Remaining probability and norm clauses of the original two-rung law,
on the same complete actual atom carrier and literal routes. -/
theorem actual_q14a_mass_and_interval (a : Atom) :
    rowMass (twoRung.routeDifference microKernel microKernel lift a) = 0 ∧
      0 ≤ mismatch twoRung microKernel microKernel lift ∧
      mismatch twoRung microKernel microKernel lift ≤ 1 :=
  ⟨route_difference_mass_zero twoRung microKernel microKernel lift a,
    Q14a_mismatch_interval twoRung microKernel microKernel lift⟩

theorem actual_q14a_top_contraction {W : Type*} [Fintype W] [DecidableEq W]
    (r : ReachedLens Bool W) :
    mismatch (twoRung.coarsenTop r) microKernel microKernel lift ≤
      mismatch twoRung microKernel microKernel lift :=
  Q14a_top_contraction twoRung microKernel microKernel lift r

/-- Every actual insertion is retained in both finite budgets. The term
budget, product budget and literal macro return all come from primitive
reached tower data, rather than supplied target inequalities. -/
theorem actual_q19_complete (n : ℕ) :
    (tower n).macroRoute.val =
        (tower n).lower.sequentialRoute reportLens.qKernel ∧
      kernelListSum ((tower n).lower.localRouteTerms reportLens.qKernel) =
        (tower n).lower.routeDifference reportLens.qKernel ∧
      rowTVNorm ((tower n).lower.routeDifference reportLens.qKernel) ≤
        termBudget ((tower n).lower.localRouteTerms reportLens.qKernel) ∧
      termBudget ((tower n).lower.localRouteTerms reportLens.qKernel) ≤
        localProductBudget ((tower n).budgets reportLens.stochasticKernel) ∧
      ((tower n).lower.localRouteTerms reportLens.qKernel).length = n ∧
      ((tower n).budgets reportLens.stochasticKernel).length = n := by
  have h := (tower n).full_accumulation
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1.trans (tower_count n), h.2.2.2.2.2.trans (tower_count n)⟩

/-- Explicit inverse of the observable report ON THIS path. It returns the
complete original payload, including all atomic entries and derivatives. -/
def returned (n : ℕ) : Payload := payloadExtension
  (D4Likelihood.M * (rowMul (micro 1) (tower n).macroRoute.val true-D4Likelihood.p 0))

theorem returned_eq (n : ℕ) : returned n = payload (dyadicParameter n) := by
  rw [returned, tower_report]
  change payloadExtension (D4Likelihood.M *
    (probability (dyadicParameter n)-D4Likelihood.p 0)) = _
  rw [decode_real]
  rfl

theorem returned_original (n : ℕ) :
    fullMatrix (returned n) = TangentEnergy.processPath (D4Likelihood.Bernoulli.dyadic n) ∧
    fullControl (returned n) = (control (dyadicParameter n)).matrix ∧
    fullGeometry (returned n) = Parents.qG (nominal (dyadicParameter n)) ∧
    fullQuantum (returned n) = Parents.qQ (nominal (dyadicParameter n)) ∧
    fullAtomic (returned n) = atomic (D4Likelihood.Bernoulli.dyadic n) ∧
    (returned n).2 = velocity := by
  rw [returned_eq]
  exact ⟨(full_matrix_return _).trans (nominal_matrix _), full_control_return _,
    full_geometry_return _, full_quantum_return _, full_atomic_return _, rfl⟩

theorem returned_endpoint :
    Tendsto returned atTop (𝓝 (payload zero)) ∧
    payload zero ∈ validPayload ∧
    fullMatrix (payload zero) = WitnessModel.coherent ∧
    fullGeometry (payload zero) = Parents.qG (nominal zero) ∧
    fullQuantum (payload zero) = Parents.qQ (nominal zero) := by
  refine ⟨?_, ⟨zero,rfl⟩, ?_, full_geometry_return zero, full_quantum_return zero⟩
  · have he : returned = fun n => payload (dyadicParameter n) :=
      funext returned_eq
    rw [he]
    exact full_payload_tendsto dyadicProcess
  · rw [full_matrix_return, nominal_matrix]
    simp [zero, TangentEnergy.processPath]

/-- The concrete F36 descent inputs/return: genuine limit, surjective endpoint
quotient, explicit full factor, and no same-quotient/different-target pair.
The prospective OriginalD4Paths parent contains the strengthened F36
application and its actual maps. Its checked owning/import qualification is
a prerequisite; no checked parent import or local typing is asserted here. -/
theorem actual_f36_descent :
    Function.Surjective ell ∧
    completedPayload ∘ ell = targetLimit ∧
    (∀ a b : D4Endpoint.Process, ell a = ell b → targetLimit a = targetLimit b) ∧
    (∀ a : D4Endpoint.Process,
      Tendsto (fun n => payload (a.term n)) atTop (𝓝 (targetLimit a))) := by
  refine ⟨ell_surjective, full_factor_return, ?_, full_payload_tendsto⟩
  intro a b hab
  calc
    targetLimit a = completedPayload (ell a) := (congrFun full_factor_return a).symm
    _ = completedPayload (ell b) := congrArg completedPayload hab
    _ = targetLimit b := congrFun full_factor_return b

theorem report_tv (s t : ℝ) :
    tv (subRow (reportLaw s) (reportLaw t)) = |D4Likelihood.p s-D4Likelihood.p t| := by
  have he : (1-D4Likelihood.p s)-(1-D4Likelihood.p t) =
      -(D4Likelihood.p s-D4Likelihood.p t) := by ring
  simp only [tv, l1, subRow, Fintype.sum_bool, reportLaw, Bool.false_eq_true,
    if_false, if_true]
  rw [he, abs_neg]
  ring

theorem actual_lift_tv_return (s t : ℝ) :
    tv (BlockLift.reconstruct lift (subRow (reportLaw s) (reportLaw t))) =
      |D4Likelihood.p s-D4Likelihood.p t| := by
  rw [BlockLift.tv_isometry, report_tv]

/-- A physical route tail estimate, distinct from the insertion telescope. -/
theorem report_endpoint_tv (n : ℕ) :
    tv (subRow (rowMul (micro 1) (tower n).macroRoute.val) (reportLaw 0)) =
      D4Likelihood.Bernoulli.dyadic n/D4Likelihood.M := by
  rw [tower_report, report_tv,
    D4Likelihood.probability_slope _ 0 (D4Likelihood.Bernoulli.dyadic_bounds n).1
      (D4Likelihood.Bernoulli.dyadic_bounds n).2 (by norm_num) (by norm_num), sub_zero]
  exact abs_of_nonneg (div_nonneg (D4Likelihood.Bernoulli.dyadic_bounds n).1
    D4Likelihood.mass_positive.le)

theorem payload_difference (s t : ℝ) :
    payloadExtension s-payloadExtension t = (s-t) • (velocity,(0 : Core)) := by
  apply Prod.ext
  · change (initial+s • velocity)-(initial+t • velocity)=(s-t) • velocity
    rw [sub_smul]
    abel
  · change velocity - velocity = (s-t) • (0 : Core)
    rw [sub_self, smul_zero]

theorem payload_distance (s t : ℝ) :
    dist (payloadExtension s) (payloadExtension t) = |s-t| * ‖(velocity,(0 : Core))‖ := by
  rw [dist_eq_norm, payload_difference, norm_smul, Real.norm_eq_abs]

theorem dyadic_antitone {m n : ℕ} (hmn : m ≤ n) :
    D4Likelihood.Bernoulli.dyadic n ≤ D4Likelihood.Bernoulli.dyadic m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hm := D4Likelihood.Bernoulli.dyadic_bounds m
  have hk := D4Likelihood.Bernoulli.dyadic_bounds k
  change (1/2 : ℝ)^(m+k) ≤ (1/2 : ℝ)^m
  rw [pow_add]
  exact mul_le_of_le_one_right hm.1 hk.2

theorem full_physical_tail {m n : ℕ} (hmn : m ≤ n) :
    dist (returned m) (returned n) ≤
      D4Likelihood.Bernoulli.dyadic m * ‖(velocity,(0 : Core))‖ := by
  rw [returned_eq, returned_eq]
  change dist (payloadExtension (D4Likelihood.Bernoulli.dyadic m))
    (payloadExtension (D4Likelihood.Bernoulli.dyadic n)) ≤ _
  rw [payload_distance, abs_of_nonneg (sub_nonneg.mpr (dyadic_antitone hmn))]
  exact mul_le_mul_of_nonneg_right
    (sub_le_self _ (D4Likelihood.Bernoulli.dyadic_bounds n).1) (norm_nonneg _)

def physicalStepBudget (n : ℕ) : ℝ :=
  (1/2 : ℝ)^(n+1) * ‖(velocity,(0 : Core))‖

theorem physical_step_return (n : ℕ) :
    dist (returned n) (returned (n+1)) = physicalStepBudget n := by
  rw [returned_eq, returned_eq]
  change dist (payloadExtension (D4Likelihood.Bernoulli.dyadic n))
    (payloadExtension (D4Likelihood.Bernoulli.dyadic (n+1))) = _
  rw [payload_distance, D4Likelihood.Bernoulli.dyadic_step,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ)<1/2) _)]
  rfl

theorem physical_budget_summable : Summable physicalStepBudget := by
  have h : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  convert h.mul_right ((1/2 : ℝ)*‖(velocity,(0 : Core))‖) using 1
  funext n
  simp [physicalStepBudget, pow_succ, mul_assoc]

/-- Strictness pays the nonzero-audit control; it is derived from strict
log(x)<x-1 and the actual nonzero probability slope. -/
theorem bernoulli_delta_pos (p q : ℝ)
    (hp : D4Likelihood.Bernoulli.Interior p)
    (hq : D4Likelihood.Bernoulli.Interior q) (hne : p ≠ q) :
    0 < D4Likelihood.Bernoulli.delta p q := by
  have hp1 : 0 < 1-p := sub_pos.mpr hp.2
  have hq1 : 0 < 1-q := sub_pos.mpr hq.2
  have hrat : q/p ≠ 1 := by
    intro h
    have he : q=p := (div_eq_one_iff_eq hp.1.ne').mp h
    exact hne he.symm
  have ha := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hq.1 hp.1) hrat) hp.1
  have hb := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq1 hp1)) hp1.le
  have hz : p*(q/p-1)+(1-p)*((1-q)/(1-p)-1)=0 := by
    field_simp [hp.1.ne', hp1.ne']
    ring
  unfold D4Likelihood.Bernoulli.delta
  rw [D4Likelihood.Bernoulli.logL_difference p q hp hq]
  linarith

theorem stage_probability_ne (n : ℕ) :
    D4Likelihood.stageProbability n ≠ D4Likelihood.stageProbability (n+1) := by
  have hn := D4Likelihood.Bernoulli.dyadic_bounds n
  have hs := D4Likelihood.Bernoulli.dyadic_bounds (n+1)
  have hg := D4Likelihood.probability_slope _ _ hn.1 hn.2 hs.1 hs.2
  rw [D4Likelihood.Bernoulli.dyadic_step] at hg
  have hp : 0 < (1/2 : ℝ)^(n+1)/D4Likelihood.M :=
    div_pos (pow_pos (by norm_num) _) D4Likelihood.mass_positive
  intro he
  change D4Likelihood.p _ = D4Likelihood.p _ at he
  rw [he, sub_self] at hg
  linarith

theorem nonzero_actual_audits (n : ℕ) :
    0 < D4Likelihood.forwardLoss n ∧ 0 < D4Likelihood.reverseLoss n := by
  have hn := D4Likelihood.Bernoulli.domain_interior (D4Likelihood.stage_fit_global n).1
  have hs := D4Likelihood.Bernoulli.domain_interior (D4Likelihood.stage_fit_global (n+1)).1
  exact ⟨bernoulli_delta_pos _ _ hs hn (Ne.symm (stage_probability_ne n)),
    bernoulli_delta_pos _ _ hn hs (stage_probability_ne n)⟩

theorem returned_matrix_varies (n : ℕ) :
    fullMatrix (returned n) ≠ fullMatrix (returned (n+1)) := by
  rw [(returned_original n).1, (returned_original (n+1)).1]
  intro h
  have hs : D4Likelihood.realScore (D4Likelihood.Bernoulli.dyadic n) =
      D4Likelihood.realScore (D4Likelihood.Bernoulli.dyadic (n+1)) := by
    rw [D4Likelihood.realScore_return, D4Likelihood.realScore_return]
    exact congrArg (fun W => (WitnessMeasurement.measured W).re) h
  rw [D4Likelihood.realScore_affine, D4Likelihood.realScore_affine] at hs
  have hg := D4Likelihood.Bernoulli.dyadic_step n
  have hp : 0 < (1/2 : ℝ)^(n+1) := pow_pos (by norm_num) _
  linarith

theorem physical_budget_positive (n : ℕ) : 0 < physicalStepBudget n := by
  have hv : (velocity,(0 : Core)) ≠ (0 : Payload) := by
    intro h
    have hp := congrArg fullProbability h
    change 1/D4Likelihood.M=0 at hp
    exact (div_ne_zero one_ne_zero D4Likelihood.mass_positive.ne') hp
  exact mul_pos (pow_pos (by norm_num) _) (norm_pos_iff.mpr hv)

/-- Q19b's insertion-only extension premise cannot be inferred for these
physically longer routes: adding the next segment changes the actual report.
The full_physical_tail/physical_budget_summable results supply the separate
process-tail return instead. -/
theorem physical_extension_changes_report (n : ℕ) :
    rowMul (micro 1) (tower n).macroRoute.val ≠
      rowMul (micro 1) (tower (n+1)).macroRoute.val := by
  rw [tower_report, tower_report]
  intro h
  apply stage_probability_ne n
  exact congrFun h true

theorem actual_directional_audit_return :
    (∀ n, 0 < D4Likelihood.forwardLoss n ∧ 0 < D4Likelihood.reverseLoss n) ∧
    (∀ n, (0 ≤ D4Likelihood.forwardLoss n ∧ D4Likelihood.forwardLoss n ≤
      D4Likelihood.Bernoulli.majorant D4Likelihood.M n) ∧
      (0 ≤ D4Likelihood.reverseLoss n ∧ D4Likelihood.reverseLoss n ≤
        D4Likelihood.Bernoulli.majorant D4Likelihood.M n)) ∧
    Summable (D4Likelihood.Bernoulli.majorant D4Likelihood.M) ∧
    Summable D4Likelihood.forwardLoss ∧ Summable D4Likelihood.reverseLoss :=
  ⟨nonzero_actual_audits, D4Likelihood.actual_adjacent_bounds,
    D4Likelihood.independent_majorant_summable, D4Likelihood.both_directional_losses_summable⟩

theorem complete_reached_endpoint_return :
    Tendsto returned atTop (𝓝 (targetLimit dyadicProcess)) ∧
    targetLimit dyadicProcess ∈ validPayload ∧
    fullMatrix (targetLimit dyadicProcess) = WitnessModel.coherent ∧
    SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.SingularLimitCompletion.TargetLimitCompleted
      ell targetLimit ∧
    SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.SingularLimitCompletion.RemovableByCompletion
      j ell signatureLimit dyadicProcess := by
  have h := one_path_endpoint_return
  have he : returned = fun n => payload (dyadicParameter n) := funext returned_eq
  exact ⟨by rw [he]; exact h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2⟩

theorem payload_complete : CompleteSpace Payload := by infer_instance

theorem full_physical_cauchy : CauchySeq returned := returned_endpoint.1.cauchySeq


/-! The report decoder above returns every finite analytic coordinate.
These fresh theorems return that SAME output to the complete native parent
payload and original D1 nominal domain. No sequential dispatcher identity is
assumed for the physical preparation kernel. -/

open SixBirdsQGGR.Towers.OriginalD4Paths

/-- The same original half-reset matrix is the matrix of an actual native
nominal preparation at the next path parameter. -/
theorem native_preparation_step (t : Param) :
    switch WitnessModel.target (halfReset (control t)).matrix =
      SixBirdsQGGR.Operational.Experiments.Physical.matrix (nativePoint (halfParameter t)).val := by
  exact (original_preparation_step t).trans
    ((nominal_matrix (halfParameter t)).trans
      (native_point_matrix (halfParameter t)).symm)

/-- Append the actual native parents, already proved constant on this
accepted path. The varying finite payload is the actual decoded report. -/
def returnedNative (n : ℕ) : NativePayload := extendPayload (returned n)

theorem returned_native_eq (n : ℕ) :
    returnedNative n = nativePayload (dyadicParameter n) := by
  change extendPayload (returned n) = nativePayload (dyadicParameter n)
  rw [returned_eq, native_payload_extension]

/-- The explicit original probability decoder returns the same full native
payload as its completed-range implementation. -/
theorem returned_native_completed (n : ℕ) :
    returnedNative n = completedNative (completedValue (dyadicParameter n)) := by
  rw [returned_native_eq]
  change nativePayload (dyadicParameter n) =
    nativePayload (decode (completedValue (dyadicParameter n)))
  rw [decode_completed]

theorem returned_native_valid (n : ℕ) :
    returnedNative n ∈ acceptedNative ∧
      (dyadicParameter n, returnedNative n) ∈ nativeValidity := by
  rw [returned_native_eq]
  exact ⟨⟨dyadicParameter n, rfl⟩, rfl⟩

/-- Every atom, both represented parents, actual derivative and entire native
parent tables are returned on the SAME canonical D1 nominal point. -/
theorem returned_native_full_coordinates (n : ℕ) :
    fullMatrix (returnedNative n).1 =
        SixBirdsQGGR.Operational.Experiments.Physical.matrix (nativePoint (dyadicParameter n)).val ∧
      ProjectorValid (fullMatrix (returnedNative n).1) ∧
      ProbabilityValid (fullMatrix (returnedNative n).1) ∧
      fullControl (returnedNative n).1 = (control (dyadicParameter n)).matrix ∧
      fullGeometry (returnedNative n).1 = Parents.qG (nominal (dyadicParameter n)) ∧
      fullQuantum (returnedNative n).1 = Parents.qQ (nominal (dyadicParameter n)) ∧
      fullAtomic (returnedNative n).1 = atomic (D4Likelihood.Bernoulli.dyadic n) ∧
      (returnedNative n).1.2 = velocity ∧
      (returnedNative n).2 = nativeParents (dyadicParameter n) := by
  rw [returned_native_eq]
  exact native_witness_return (dyadicParameter n)

/-- Retain the full original D1 controller metadata, without identifying the
preparation schedule with an increasing-clock dispatcher trajectory. -/
theorem returned_D1_parent_views (n : ℕ)
    (m : Dynamics.NativeDynamicsApplication.Metadata) :
    Dynamics.NativeDynamicsApplication.quantumView
      (Dynamics.NativeDynamicsApplication.nominalState m
        (native (dyadicParameter n)).val) =
        (m, (returnedNative n).2.1) ∧
      Dynamics.NativeDynamicsApplication.geometryView
      (Dynamics.NativeDynamicsApplication.nominalState m
        (native (dyadicParameter n)).val) =
        (m, (returnedNative n).2.2) := by
  rw [returned_native_eq]
  exact actual_D1_parent_returns (dyadicParameter n) m

theorem returned_native_tendsto :
    Tendsto returnedNative atTop (𝓝 (nativeTarget dyadicProcess)) := by
  have he : returnedNative =
      fun n => nativePayload (dyadicProcess.term n) := by
    funext n
    exact returned_native_eq n
  rw [he]
  exact native_payload_tendsto dyadicProcess

/-- The native table uses its full product topology. Its constancy along the
path and the finite-component return turn the physical finite norm tail into
full native convergence, without assigning a sup norm to arbitrary words. -/
theorem full_native_physical_tail {m n : ℕ} (hmn : m ≤ n) :
    dist (returnedNative m).1 (returnedNative n).1 ≤
      D4Likelihood.Bernoulli.dyadic m * ‖(velocity, (0 : Core))‖ :=
  full_physical_tail hmn

theorem native_physical_step_return (n : ℕ) :
    dist (returnedNative n).1 (returnedNative (n+1)).1 = physicalStepBudget n :=
  physical_step_return n

/-- Endpoint return includes the constructed compact accepted image, the
closed joint validity relation and original coherent process matrix. -/
theorem full_native_endpoint_return :
    Tendsto returnedNative atTop (𝓝 (nativeTarget dyadicProcess)) ∧
      nativeTarget dyadicProcess ∈ acceptedNative ∧
      (dyadicProcess.endpoint, nativeTarget dyadicProcess) ∈ nativeValidity ∧
      fullMatrix (nativeTarget dyadicProcess).1 = WitnessModel.coherent ∧
      (nativeTarget dyadicProcess).2 = nativeParents zero ∧
      IsCompact acceptedNative ∧ IsClosed nativeValidity ∧
      Summable physicalStepBudget := by
  refine ⟨returned_native_tendsto,
    (native_endpoint_accepted dyadicProcess).1,
    (native_endpoint_accepted dyadicProcess).2.1, ?_, rfl,
    accepted_native_compact, native_validity_closed, physical_budget_summable⟩
  change fullMatrix (targetLimit dyadicProcess) = WitnessModel.coherent
  exact dyadic_endpoint_matrix

/-- Original explicit finite Q19 terms plus an independently derived
physical tail/full-native endpoint; no insertion-only Q19b premise is used. -/
theorem reached_tower_full_native_return (n : ℕ) :
    kernelListSum ((tower n).lower.localRouteTerms reportLens.qKernel) =
        (tower n).lower.routeDifference reportLens.qKernel ∧
      rowTVNorm ((tower n).lower.routeDifference reportLens.qKernel) ≤
        localProductBudget ((tower n).budgets reportLens.stochasticKernel) ∧
      returnedNative n = nativePayload (dyadicParameter n) ∧
      Tendsto returnedNative atTop (𝓝 (nativeTarget dyadicProcess)) ∧
      Summable physicalStepBudget :=
  ⟨(actual_q19 n).1, (actual_q19 n).2.1, returned_native_eq n,
    returned_native_tendsto, physical_budget_summable⟩

end SixBirdsQGGR.Towers.OriginalD4ReachedTowers


/-!
Original D4.TOWERS negative controls. Source construction only.
The reset segments below are actual stochastic re-preparations of the original
atom distributions. Their insertion defects vanish; this does not assert the
insertion-only extension hypothesis of Q19b for a changing physical preparation.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace SixBirdsQGGR.Towers.OriginalD4TowerControls

open SixBirdsQGGR.Imported.RealTower
open SixBirdsQGGR.Routes.NestedTower
open SixBirdsQGGR.Process
open SixBirdsQGGR.Process.D4Endpoint
open SixBirdsQGGR.Towers.OriginalD4Paths
open SixBirdsQGGR.Towers.OriginalD4ReachedTowers

/-- Abstract finite-carrier absorption, before specializing the complete
original atom carrier. Constancy is a primitive row law, not a route premise. -/
theorem constant_rows_absorb {Z : Type*} [Fintype Z]
    (K R : StochasticKernel Z Z) (r : Row Z) (hR : ∀ z, R.val z = r) :
    kernelComp K.val R.val = R.val := by
  have he : R.val = fun _ : Z => r := funext hR
  rw [he]
  funext z w
  change (∑ x, K.val z x * r w) = r w
  rw [← Finset.sum_mul]
  have hm : (∑ x, K.val z x) = 1 := K.row_mass_one z
  rw [hm, one_mul]

/-- The route normalization is proved with abstract finite types and primitive
stochastic kernels; the original reset specialization pays the row law by rfl. -/
theorem constant_rows_staged_direct {Z X Y : Type*}
    [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (T : ReachedTower Z X Y) (A R : StochasticKernel Z Z)
    (U : BlockLift Z X T.fine) (r : Row Z) (hR : ∀ z, R.val z = r) :
    T.sequentialRoute A R U = T.directRoute A R := by
  dsimp only [ReachedTower.sequentialRoute, ReachedTower.directRoute]
  have hprojection : reconstructionProjection T.fine U =
      (StochasticKernel.comp T.fine.stochasticKernel U.kernel).val := by rfl
  rw [hprojection]
  have hprefix : kernelComp A.val
      (StochasticKernel.comp T.fine.stochasticKernel U.kernel).val =
      (StochasticKernel.comp A
        (StochasticKernel.comp T.fine.stochasticKernel U.kernel)).val := by rfl
  rw [hprefix]
  rw [constant_rows_absorb
      (StochasticKernel.comp A (StochasticKernel.comp T.fine.stochasticKernel U.kernel)) R r hR,
    constant_rows_absorb A R r hR]

/-- General metric obstruction, established before the large original
finite-product norm is supplied. The two subsequences are exact, all-natural
identities, not a finite collection of samples. -/
theorem separated_even_odd_not_cauchy {E : Type*} [PseudoMetricSpace E]
    (u : ℕ → E) (x y : E) (hd : 0 < dist x y)
    (he : ∀ n, u (2*n) = x) (ho : ∀ n, u (2*n+1) = y) :
    ¬ CauchySeq u := by
  intro hc
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (dist x y) hd
  have h := hN (2*N) (by omega) (2*N+1) (by omega)
  rw [he, ho] at h
  exact lt_irrefl _ h

/-- The last probability coordinate of a complete product is uniformly
continuous for its canonical product uniformity. This is proved abstractly;
the original full normed payload is not replaced by this coordinate. -/
theorem probability_coordinate_uniformContinuous
    {A B C D E F : Type*} [UniformSpace A] [UniformSpace B]
    [UniformSpace C] [UniformSpace D] [UniformSpace E] [UniformSpace F] :
    UniformContinuous
      (fun x : (A × B × C × D × E × ℝ) × F => x.1.2.2.2.2.2) := by
  exact uniformContinuous_snd.comp (uniformContinuous_snd.comp
    (uniformContinuous_snd.comp (uniformContinuous_snd.comp
      (uniformContinuous_snd.comp uniformContinuous_fst))))

abbrev Four := Fin 2 × Fin 2

def firstLens : ReachedLens Four (Fin 2) where
  map := Prod.fst
  reached := fun b => ⟨(b, 0), rfl⟩

def secondLens : ReachedLens Four (Fin 2) where
  map := Prod.snd
  reached := fun b => ⟨(0, b), rfl⟩

theorem second_not_after_first :
    ¬ ∃ g : Fin 2 → Fin 2, secondLens.map = g ∘ firstLens.map := by
  rintro ⟨g, hg⟩
  have h0 := congrFun hg ((0, 0) : Four)
  have h1 := congrFun hg ((0, 1) : Four)
  change (0 : Fin 2) = g 0 at h0
  change (1 : Fin 2) = g 0 at h1
  have he : (0 : Fin 2) = 1 := h0.trans h1.symm
  norm_num at he

theorem first_not_after_second :
    ¬ ∃ g : Fin 2 → Fin 2, firstLens.map = g ∘ secondLens.map := by
  rintro ⟨g, hg⟩
  have h0 := congrFun hg ((0, 0) : Four)
  have h1 := congrFun hg ((1, 0) : Four)
  change (0 : Fin 2) = g 0 at h0
  change (1 : Fin 2) = g 0 at h1
  have he : (0 : Fin 2) = 1 := h0.trans h1.symm
  norm_num at he

/-- Each segment discards the incoming atom and prepares the complete actual
atom law at parameter t. No output or route equality is an input field. -/
def resetKernel (t : Param) : StochasticKernel Atom Atom where
  val := fun _ => micro t
  nonnegative := fun _ z => (micro_law t).1 z
  row_mass_one := fun _ => (micro_law t).2

theorem reset_absorbs (K : StochasticKernel Atom Atom) (t : Param) :
    kernelComp K.val (resetKernel t).val = (resetKernel t).val := by
  funext z w
  change (∑ x, K.val z x * micro t w) = micro t w
  rw [← Finset.sum_mul]
  have hm : (∑ x, K.val z x) = 1 := K.row_mass_one z
  rw [hm, one_mul]

theorem reset_prepares (r : Row Atom) (hr : IsProbability r) (t : Param) :
    rowMul r (resetKernel t).val = micro t := by
  funext w
  change (∑ x, r x * micro t w) = micro t w
  rw [← Finset.sum_mul]
  have hm : (∑ x, r x) = 1 := hr.2
  rw [hm, one_mul]

/-- Literal Q14 routes on the ORIGINAL reached report lens and supported lift.
The incoming stochastic segment A is arbitrary. -/
theorem reset_staged_direct (A : StochasticKernel Atom Atom) (t : Param) :
    twoRung.sequentialRoute A (resetKernel t) lift =
      twoRung.directRoute A (resetKernel t) := by
  exact constant_rows_staged_direct twoRung A (resetKernel t) lift (micro t) (fun _ => rfl)

theorem reset_literal_macro_direct (A : StochasticKernel Atom Atom) (t : Param) :
    twoRung.sequentialRouteViaMacro A (resetKernel t) lift =
      twoRung.directRoute A (resetKernel t) :=
  (twoRung.sequentialRouteViaMacro_eq_sequentialRoute A (resetKernel t) lift).trans
    (reset_staged_direct A t)

theorem reset_route_difference (A : StochasticKernel Atom Atom) (t : Param) :
    twoRung.routeDifference A (resetKernel t) lift = zeroKernel Atom Bool := by
  change subKernel (twoRung.sequentialRoute A (resetKernel t) lift)
    (twoRung.directRoute A (resetKernel t)) = _
  rw [reset_staged_direct]
  exact subKernel_self _

/-- The actual finite within-fiber maximum vanishes, rather than supplying a
zero coefficient as a premise. -/
theorem reset_relative_exposure (t : Param) :
    relativeExposure twoRung (resetKernel t) = 0 := by
  change fiberDiameter reportLens
    (kernelComp (resetKernel t).val twoRung.composite.qKernel) = 0
  apply le_antisymm
  · apply fiberDiameter_le _ _ 0 (by norm_num)
    intro z z' _
    have he : subRow
        (kernelComp (resetKernel t).val twoRung.composite.qKernel z)
        (kernelComp (resetKernel t).val twoRung.composite.qKernel z') =
        zeroRow Bool := by
      funext b
      change (∑ x, micro t x * twoRung.composite.qKernel x b) -
        (∑ x, micro t x * twoRung.composite.qKernel x b) = 0
      exact sub_self _
    simpa only [he, tv_zero] using (le_refl (0 : ℝ))
  · exact fiberDiameter_nonneg _ _

theorem reset_product_budget (A : StochasticKernel Atom Atom) (t : Param) :
    prototypeMisfit twoRung A lift * relativeExposure twoRung (resetKernel t) = 0 := by
  rw [reset_relative_exposure, mul_zero]

theorem reset_mismatch (A : StochasticKernel Atom Atom) (t : Param) :
    mismatch twoRung A (resetKernel t) lift = 0 := by
  have hb := (Q14c_actual_product twoRung A (resetKernel t) lift).1
  rw [reset_product_budget] at hb
  exact le_antisymm hb (rowTVNorm_nonneg _)

def alternatingParameter (n : ℕ) : Param :=
  if n % 2 = 0 then D4Endpoint.zero else D4Endpoint.one

theorem alternating_even (n : ℕ) : alternatingParameter (2*n) = D4Endpoint.zero := by
  have h : (2*n) % 2 = 0 := by omega
  exact if_pos h

theorem alternating_odd (n : ℕ) : alternatingParameter (2*n+1) = D4Endpoint.one := by
  have h : (2*n+1) % 2 ≠ 0 := by omega
  exact if_neg h

def alternatingPayload (n : ℕ) : D4Endpoint.Payload := payload (alternatingParameter n)
def alternatingNative (n : ℕ) : NativePayload := nativePayload (alternatingParameter n)
def alternatingSegment (n : ℕ) : StochasticKernel Atom Atom :=
  resetKernel (alternatingParameter (n+1))

/-- This is an actual sequence of complete probability laws on the fixed Atom
carrier, obtained by the declared lawful stochastic segments. -/
theorem alternating_law_step (n : ℕ) :
    rowMul (micro (alternatingParameter n)) (alternatingSegment n).val =
      micro (alternatingParameter (n+1)) :=
  reset_prepares _ (micro_law _) _

theorem alternating_exact_zero_routes (n : ℕ) :
    twoRung.sequentialRouteViaMacro (resetKernel (alternatingParameter n))
        (alternatingSegment n) lift =
      twoRung.directRoute (resetKernel (alternatingParameter n)) (alternatingSegment n) ∧
    mismatch twoRung (resetKernel (alternatingParameter n)) (alternatingSegment n) lift = 0 :=
  ⟨reset_literal_macro_direct _ _, reset_mismatch _ _⟩

def insertionProductBudget (n : ℕ) : ℝ :=
  prototypeMisfit twoRung (resetKernel (alternatingParameter n)) lift *
    relativeExposure twoRung (alternatingSegment n)

theorem insertion_budget_zero (n : ℕ) : insertionProductBudget n = 0 :=
  reset_product_budget _ _

theorem insertion_budget_summable : Summable insertionProductBudget := by
  have he : insertionProductBudget = fun _ : ℕ => (0 : ℝ) :=
    funext insertion_budget_zero
  rw [he]
  exact summable_zero

theorem alternating_native_parents (n : ℕ) :
    (alternatingNative n).2 = nativeParents D4Endpoint.zero :=
  native_parents_constant _

theorem alternating_native_accepted (n : ℕ) : alternatingNative n ∈ acceptedNative :=
  ⟨alternatingParameter n, rfl⟩

theorem endpoint_payloads_distinct : payload D4Endpoint.zero ≠ payload D4Endpoint.one := by
  intro he
  exact weak_parent_control.2.2.2 (congrArg fullMatrix he)

theorem alternating_not_cauchy : ¬ CauchySeq alternatingPayload := by
  intro hc
  have hprojection : UniformContinuous (fullProbability : D4Endpoint.Payload → ℝ) :=
    probability_coordinate_uniformContinuous
  have himage : CauchySeq (fullProbability ∘ alternatingPayload) :=
    hprojection.comp_cauchySeq hc
  have hne : D4Likelihood.p D4Endpoint.zero ≠ D4Likelihood.p D4Endpoint.one := by
    intro he
    have ht : D4Endpoint.zero = D4Endpoint.one := probability_injective he
    have hv := congrArg Subtype.val ht
    change (0 : ℝ) = 1 at hv
    norm_num at hv
  have hnot : ¬ CauchySeq (fullProbability ∘ alternatingPayload) := by
    apply separated_even_odd_not_cauchy (fullProbability ∘ alternatingPayload)
      (D4Likelihood.p D4Endpoint.zero) (D4Likelihood.p D4Endpoint.one)
      (dist_pos.mpr hne)
    · intro n
      change fullProbability (payload (alternatingParameter (2*n))) = _
      rw [alternating_even, full_probability_return]
    · intro n
      change fullProbability (payload (alternatingParameter (2*n+1))) = _
      rw [alternating_odd, full_probability_return]
  exact hnot himage

theorem alternating_native_has_no_limit (L : NativePayload) :
    ¬ Tendsto alternatingNative atTop (𝓝 L) := by
  intro h
  have hp : Tendsto alternatingPayload atTop (𝓝 L.1) :=
    (continuous_fst.tendsto L).comp h
  exact alternating_not_cauchy hp.cauchySeq

/-- An explicit failure of the Q19b insertion-only tail premise in the FULL
finite comparison space: all local product budgets are zero, yet an adjacent
physical transition has strictly positive distance. -/
theorem insertion_only_tail_fails :
    ¬ ∀ m n : ℕ, m ≤ n → dist (alternatingPayload m) (alternatingPayload n) ≤
      ∑ j ∈ Finset.Ico m n, insertionProductBudget j := by
  intro h
  have h01 := h 0 1 (by omega)
  have he : (∑ j ∈ Finset.Ico 0 1, insertionProductBudget j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact insertion_budget_zero j
  rw [he] at h01
  change dist (payload (alternatingParameter 0)) (payload (alternatingParameter 1)) ≤ 0 at h01
  have h0 : alternatingParameter 0 = D4Endpoint.zero := alternating_even 0
  have h1 : alternatingParameter 1 = D4Endpoint.one := alternating_odd 0
  rw [h0, h1] at h01
  exact (not_le_of_gt (dist_pos.mpr endpoint_payloads_distinct)) h01

/-- Both parts of the can-fail control hold on the SAME original family. This
is not an application of Q19b after omitting its insertion-only hypothesis. -/
theorem zero_route_costs_without_physical_return :
    (∀ n, mismatch twoRung (resetKernel (alternatingParameter n))
      (alternatingSegment n) lift = 0) ∧
    Summable insertionProductBudget ∧
    (∀ n, (alternatingNative n).2 = nativeParents D4Endpoint.zero) ∧
    ¬ CauchySeq alternatingPayload ∧
    (∀ L : NativePayload, ¬ Tendsto alternatingNative atTop (𝓝 L)) :=
  ⟨fun n => (alternating_exact_zero_routes n).2, insertion_budget_summable,
    alternating_native_parents, alternating_not_cauchy, alternating_native_has_no_limit⟩

end SixBirdsQGGR.Towers.OriginalD4TowerControls

#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.second_not_after_first
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.first_not_after_second
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.reset_staged_direct
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.reset_literal_macro_direct
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.reset_route_difference
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.reset_relative_exposure
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.reset_product_budget
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.reset_mismatch
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.alternating_law_step
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.alternating_exact_zero_routes
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.insertion_budget_summable
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.alternating_native_accepted
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.alternating_not_cauchy
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.alternating_native_has_no_limit
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.insertion_only_tail_fails
#print axioms SixBirdsQGGR.Towers.OriginalD4TowerControls.zero_route_costs_without_physical_return

