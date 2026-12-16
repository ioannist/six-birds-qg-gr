import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.D4LawfulLikelihoodPath
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.OrderClosed

/-! P1194 SOURCE ONLY. Strict population fit is derived on the open unit
interval from the actual real logarithm inequality. No optimizer or loss
positivity field is assumed. The imported P1187 sources remain untyped. -/
noncomputable section
namespace SixBirdsQGGR.Process.D4NonSummability
open D4Likelihood

/-- Strict GLOBAL fit for distinct interior Bernoulli probabilities. -/
theorem strict_global_fit (p q : ℝ) (hp : Bernoulli.Interior p)
    (hq : Bernoulli.Interior q) (hne : p ≠ q) :
    Bernoulli.logL p q < Bernoulli.logL p p := by
  have hratio : q / p ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hp.1.ne').mp h).symm
  have h1 := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hq.1 hp.1) hratio) hp.1
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos
      (div_pos (sub_pos.mpr hq.2) (sub_pos.mpr hp.2)))
    (sub_pos.mpr hp.2).le
  have hz : p * (q / p - 1) + (1-p) * ((1-q) / (1-p) - 1) = 0 := by
    field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne'] <;> ring
  have h := add_lt_add_of_lt_of_le h1 h2
  rw [hz, ← Bernoulli.logL_difference p q hp hq] at h
  linarith

theorem delta_positive (p q : ℝ) (hp : Bernoulli.Interior p)
    (hq : Bernoulli.Interior q) (hne : p ≠ q) :
    0 < Bernoulli.delta p q := by
  have h := strict_global_fit p q hp hq hne
  unfold Bernoulli.delta
  linarith

/-- The likelihood is the original complete finite-population expectation.
The candidate q is a model probability, whereas t is the physical parameter. -/
theorem actual_population_fit_strict (t q : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hq : q ∈ Bernoulli.ParameterDomain) (hne : p t ≠ q) :
    populationLogLikelihood t q < populationLogLikelihood t (p t) := by
  rw [population_likelihood_return t q ht0 ht1,
    population_likelihood_return t (p t) ht0 ht1]
  exact strict_global_fit _ _
    (Bernoulli.domain_interior (probability_interior t ht0 ht1))
    (Bernoulli.domain_interior hq) hne

/-- Both constants are actual directed endpoint-transfer likelihood losses. -/
def loss10 : ℝ := Bernoulli.delta (p 1) (p 0)
def loss01 : ℝ := Bernoulli.delta (p 0) (p 1)

theorem endpoint_losses_positive : 0 < loss10 ∧ 0 < loss01 := by
  have h0 := Bernoulli.domain_interior
    (probability_interior 0 (by norm_num) (by norm_num))
  have h1 := Bernoulli.domain_interior
    (probability_interior 1 (by norm_num) (by norm_num))
  have hne := probability_strictly_nonconstant.2
  exact ⟨delta_positive _ _ h1 h0 hne,
    delta_positive _ _ h0 h1 hne.symm⟩

end SixBirdsQGGR.Process.D4NonSummability

/-! P1194 SOURCE ONLY. A lawful but NONCONVERGENT alternating schedule on
the SAME original path disproves summability from nonnegativity ALONE.
This is not a D4Endpoint.Process, a counterexample to the dyadic majorant,
or a claim about every convergent schedule. No Lean commands have been run. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsQGGR.Process.D4NonSummability
open D4Likelihood ProductFrame

def parameter (n : ℕ) : ℝ := if n % 2 = 0 then 0 else 1

theorem parameter_legal (n : ℕ) : 0 ≤ parameter n ∧ parameter n ≤ 1 := by
  unfold parameter
  split_ifs <;> norm_num

theorem parameter_even (n : ℕ) : parameter (2*n) = 0 := by
  simp [parameter, Nat.mul_mod]

theorem parameter_odd (n : ℕ) : parameter (2*n+1) = 1 := by
  simp [parameter, Nat.add_mod, Nat.mul_mod]

theorem parameter_pair (n : ℕ) :
    (parameter n = 0 ∧ parameter (n+1) = 1) ∨
      (parameter n = 1 ∧ parameter (n+1) = 0) := by
  by_cases hn : n % 2 = 0
  · have hs : (n+1) % 2 = 1 := by omega
    exact Or.inl (by simp [parameter, hn, hs])
  · have hs : (n+1) % 2 = 0 := by omega
    exact Or.inr (by simp [parameter, hn, hs])

/-- Every stage retains all settings, outcomes and independent fair bits. -/
theorem stage_joint_law (n : ℕ) :
    (∀ (r : Settings) (o : Outcome) (c : Randomization.Coins),
      0 ≤ Randomization.joint weight (base (parameter n)) r o c) ∧
    (∑ r : Settings, ∑ o : Outcome, ∑ c : Randomization.Coins,
      Randomization.joint weight (base (parameter n)) r o c) = 1 :=
  actual_joint_law _ (parameter_legal n).1 (parameter_legal n).2

def fit (n : ℕ) : ℝ := p (parameter n)
def stageLogLikelihood (n : ℕ) (θ : ℝ) : ℝ :=
  populationLogLikelihood (parameter n) θ

theorem stage_likelihood_return (n : ℕ) (θ : ℝ) :
    stageLogLikelihood n θ = Bernoulli.logL (fit n) θ :=
  population_likelihood_return _ θ (parameter_legal n).1 (parameter_legal n).2

theorem stage_fit_global (n : ℕ) :
    fit n ∈ Bernoulli.ParameterDomain ∧
      ∀ θ ∈ Bernoulli.ParameterDomain,
        stageLogLikelihood n θ ≤ stageLogLikelihood n (fit n) :=
  population_fit_global _ (parameter_legal n).1 (parameter_legal n).2

theorem stage_fit_strict (n : ℕ) (θ : ℝ) (hθ : θ ∈ Bernoulli.ParameterDomain)
    (hne : fit n ≠ θ) :
    stageLogLikelihood n θ < stageLogLikelihood n (fit n) :=
  actual_population_fit_strict _ θ (parameter_legal n).1 (parameter_legal n).2 hθ hne

/-- Original eq:dchi_def: TEST n+1, transferred TRAIN n fit. -/
def forwardLoss (n : ℕ) : ℝ := -2 *
  (stageLogLikelihood (n+1) (fit n) - stageLogLikelihood (n+1) (fit (n+1)))
/-- Original reverse audit: TEST n, transferred TRAIN n+1 fit. -/
def reverseLoss (n : ℕ) : ℝ := -2 *
  (stageLogLikelihood n (fit (n+1)) - stageLogLikelihood n (fit n))

theorem directional_delta_return (n : ℕ) :
    forwardLoss n = Bernoulli.delta (fit (n+1)) (fit n) ∧
      reverseLoss n = Bernoulli.delta (fit n) (fit (n+1)) := by
  constructor
  · rw [forwardLoss, stage_likelihood_return, stage_likelihood_return]
    rfl
  · rw [reverseLoss, stage_likelihood_return, stage_likelihood_return]
    rfl

theorem losses_alternate (n : ℕ) :
    (forwardLoss n = loss10 ∧ reverseLoss n = loss01) ∨
      (forwardLoss n = loss01 ∧ reverseLoss n = loss10) := by
  rcases parameter_pair n with ⟨hn, hs⟩ | ⟨hn, hs⟩
  · exact Or.inl (by
      simpa only [fit, hn, hs, loss10, loss01] using directional_delta_return n)
  · exact Or.inr (by
      simpa only [fit, hn, hs, loss10, loss01] using directional_delta_return n)

theorem losses_even (n : ℕ) :
    forwardLoss (2*n) = loss10 ∧ reverseLoss (2*n) = loss01 := by
  simpa only [fit, parameter_even, parameter_odd, loss10, loss01]
    using directional_delta_return (2*n)

theorem losses_odd (n : ℕ) :
    forwardLoss (2*n+1) = loss01 ∧ reverseLoss (2*n+1) = loss10 := by
  have he : 2*n+1+1 = 2*(n+1) := by omega
  simpa only [fit, he, parameter_even, parameter_odd, loss10, loss01]
    using directional_delta_return (2*n+1)

def positiveFloor : ℝ := min loss10 loss01

theorem positiveFloor_positive : 0 < positiveFloor :=
  lt_min endpoint_losses_positive.1 endpoint_losses_positive.2

theorem uniform_positive_lower (n : ℕ) :
    positiveFloor ≤ forwardLoss n ∧ positiveFloor ≤ reverseLoss n := by
  rcases losses_alternate n with ⟨hf, hr⟩ | ⟨hf, hr⟩
  · rw [hf, hr]
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  · rw [hf, hr]
    exact ⟨min_le_right _ _, min_le_left _ _⟩

theorem audits_positive (n : ℕ) : 0 < forwardLoss n ∧ 0 < reverseLoss n :=
  ⟨positiveFloor_positive.trans_le (uniform_positive_lower n).1,
    positiveFloor_positive.trans_le (uniform_positive_lower n).2⟩

/-- Summability forces the terms to zero; the closed lower half-line then
forces c≤0. This argument does not assume monotonicity of the terms. -/
theorem not_summable_of_positive_lower {a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (ha : ∀ n, c ≤ a n) : ¬ Summable a := by
  intro hs
  have hle : c ≤ 0 := ge_of_tendsto' hs.tendsto_atTop_zero ha
  exact (not_le_of_gt hc) hle

theorem forward_not_summable : ¬ Summable forwardLoss :=
  not_summable_of_positive_lower positiveFloor_positive
    (fun n => (uniform_positive_lower n).1)

theorem reverse_not_summable : ¬ Summable reverseLoss :=
  not_summable_of_positive_lower positiveFloor_positive
    (fun n => (uniform_positive_lower n).2)

theorem nonnegative_audits_not_summable :
    (∀ n, 0 ≤ forwardLoss n ∧ 0 ≤ reverseLoss n) ∧
      ¬ Summable forwardLoss ∧ ¬ Summable reverseLoss :=
  ⟨fun n => ⟨(audits_positive n).1.le, (audits_positive n).2.le⟩,
    forward_not_summable, reverse_not_summable⟩

/-- Explicit scope boundary: this legal endpoint schedule has NO real limit.
It therefore cannot inhabit P1179's convergence-carrying Process structure. -/
theorem parameter_not_tendsto (l : ℝ) :
    ¬ Tendsto parameter atTop (𝓝 l) := by
  intro h
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with n hn
    omega
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with n hn
    omega
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 l) := by
    simpa only [Function.comp_def, parameter_even] using h.comp he
  have hu : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 l) := by
    simpa only [Function.comp_def, parameter_odd] using h.comp ho
  have h0 : (0 : ℝ) = l := tendsto_nhds_unique tendsto_const_nhds hz
  have h1 : (1 : ℝ) = l := tendsto_nhds_unique tendsto_const_nhds hu
  linarith

theorem parameter_nonconvergent : ¬ ∃ l : ℝ, Tendsto parameter atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  exact parameter_not_tendsto l hl

end SixBirdsQGGR.Process.D4NonSummability

/-! FUTURE ordered Root-controlled request, NOT an executed audit receipt.
First authenticate and type the complete P1187 lawful-likelihood parent,
then StrictBernoulli and AlternatingAudit in that order. P1188/Root accepts
the parent only as SOURCE; no checked parent object is inferred here.

The 33 explicit names below are selected-source candidates, not an observed
public-export census. A future independent audit must enumerate ALL actual
public local exports, including any generated exports, and inspect complete
types/definitions, raw dependencies, kind, universes, origin, Prop/safety flags
and complete transitive axiom lists (standard three only, no sorryAx).
Any API repair needs a new source revision and genuine independent review.
Root alone controls execution, grants, accepted objects and runtime policy.
-/
set_option pp.all true
open SixBirdsQGGR.Process.D4NonSummability

#check strict_global_fit
#check delta_positive
#check actual_population_fit_strict
#check loss10
#check loss01
#check endpoint_losses_positive
#check parameter
#check parameter_legal
#check parameter_even
#check parameter_odd
#check parameter_pair
#check stage_joint_law
#check fit
#check stageLogLikelihood
#check stage_likelihood_return
#check stage_fit_global
#check stage_fit_strict
#check forwardLoss
#check reverseLoss
#check directional_delta_return
#check losses_alternate
#check losses_even
#check losses_odd
#check positiveFloor
#check positiveFloor_positive
#check uniform_positive_lower
#check audits_positive
#check not_summable_of_positive_lower
#check forward_not_summable
#check reverse_not_summable
#check nonnegative_audits_not_summable
#check parameter_not_tendsto
#check parameter_nonconvergent

#print strict_global_fit
#print actual_population_fit_strict
#print endpoint_losses_positive
#print stage_joint_law
#print stage_fit_strict
#print directional_delta_return
#print losses_even
#print losses_odd
#print uniform_positive_lower
#print not_summable_of_positive_lower
#print nonnegative_audits_not_summable
#print parameter_nonconvergent

#print axioms strict_global_fit
#print axioms delta_positive
#print axioms actual_population_fit_strict
#print axioms loss10
#print axioms loss01
#print axioms endpoint_losses_positive
#print axioms parameter
#print axioms parameter_legal
#print axioms parameter_even
#print axioms parameter_odd
#print axioms parameter_pair
#print axioms stage_joint_law
#print axioms fit
#print axioms stageLogLikelihood
#print axioms stage_likelihood_return
#print axioms stage_fit_global
#print axioms stage_fit_strict
#print axioms forwardLoss
#print axioms reverseLoss
#print axioms directional_delta_return
#print axioms losses_alternate
#print axioms losses_even
#print axioms losses_odd
#print axioms positiveFloor
#print axioms positiveFloor_positive
#print axioms uniform_positive_lower
#print axioms audits_positive
#print axioms not_summable_of_positive_lower
#print axioms forward_not_summable
#print axioms reverse_not_summable
#print axioms nonnegative_audits_not_summable
#print axioms parameter_not_tendsto
#print axioms parameter_nonconvergent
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

-- Instrumentation only. All 225 P1194 scientific lines and 98 audit lines
-- are accounted for literally except enumerated leading import relocation.
-- Exact typed P1122 encoding/options slice precedes this command.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.D4NonSummabilityControl do
    throwError "P1211 unexpected main module {env.mainModule}"
  let schema := "P1211_LOCAL_SCIENCE_COMPLETE_PUBLIC_V1"
  let scientificPrefix := "SixBirdsQGGR.Process.D4NonSummability."
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.D4NonSummability.strict_global_fit, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.delta_positive, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.actual_population_fit_strict, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.loss10, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.loss01, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.endpoint_losses_positive, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.parameter, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.parameter_legal, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.parameter_even, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.parameter_odd, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.parameter_pair, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.stage_joint_law, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.fit, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.stageLogLikelihood, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.stage_likelihood_return, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.stage_fit_global, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.stage_fit_strict, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.forwardLoss, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.reverseLoss, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.directional_delta_return, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.losses_alternate, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.losses_even, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.losses_odd, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.positiveFloor, "DEFINITION"),
    (`SixBirdsQGGR.Process.D4NonSummability.positiveFloor_positive, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.uniform_positive_lower, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.audits_positive, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.not_summable_of_positive_lower, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.forward_not_summable, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.reverse_not_summable, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.nonnegative_audits_not_summable, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.parameter_not_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.D4NonSummability.parameter_nonconvergent, "THEOREM")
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
    let some info := env.checked.get.find? n | throwError "P1211 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1211 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1211 explicit declaration imported {n}"
  let localNames := env.constants.toList.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let unexpected := localNames.filter fun n =>
    let userName := (privateToUserName n).toString
    !(userName.startsWith instrumentationPrefix || userName.startsWith scientificPrefix)
  logInfo m!"P1211_EXTERNAL_LOCALS:{(toJson (unexpected.map Name.toString)).compress}"
  unless unexpected.isEmpty do
    throwError "P1211 unexpected non-instrumentation local census; no acceptance"
  let mut roots : Array Name := #[]
  let mut privateScientificHelpers : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      unless (privateToUserName n).toString.startsWith scientificPrefix do
        throwError "P1211 unexpected non-instrumentation local declaration {n}"
      if isPrivateName n then
        privateScientificHelpers := privateScientificHelpers.push n
    -- Check private helpers' user namespace first; exclude them only from the
    -- public census. Public-root dependency traversal still reaches helpers.
    if (env.getModuleIdxFor? n).isNone && !(isPrivateName n) &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      let some info := env.checked.get.find? n | throwError "P1211 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1211 unsafe/partial export {n}"
      if info.type.hasFVar || info.type.hasMVar || info.type.hasLooseBVars || info.type.hasLevelMVar then
        throwError "P1211 open or metavariable-containing type {n}"
      let render (explicit : Bool) := Lean.Elab.Command.liftTermElabM do
        withOptions (fun opts => opts.setBool `pp.explicit explicit) do
          let rendered ← Lean.PrettyPrinter.ppExprWithInfos info.type
          let mut proofs : Array String := #[]
          for (_, entry) in rendered.infos.toList do
            if let .ofDelabTermInfo item := entry then
              if !item.explicit then
                if let some reason := item.docString? then
                  unless reason == "Proof omitted (see option `pp.proofs`)." do
                    throwError "P1211 non-proof printer omission in {n}: {reason}"
                  proofs := proofs.push reason
          pure (rendered.fmt.pretty, proofs)
      let (fullType, fullProofOmissions) ← render true
      let (compactType, compactProofOmissions) ← render false
      let typeIsProp ← Lean.Elab.Command.liftTermElabM do
        Lean.Meta.isProp info.type
      roots := roots.push n
      logInfo m!"P1211_EXPORT:{(Json.mkObj [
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
    unless roots.contains n do throwError "P1211 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1211 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1211 unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1211_LATE_LOCALS:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    throwError "P1211 audit changed local census; no acceptance"
  logInfo m!"P1211_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1211_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1211_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("census_stable",toJson true),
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
