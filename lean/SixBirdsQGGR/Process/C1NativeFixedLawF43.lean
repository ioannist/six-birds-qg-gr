import Lean.Util.CollectAxioms
import SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair
import SixBirdsQGGR.Process.C1FiniteCompactCompletion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
F43 Continuum Emergence.

A continuum layer is modeled as a stable completed limit quotient for a tower,
together with uniform target descent or explicitly statused residual control.
-/

namespace SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence

open SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair

/-- Coherence of an abstract same-carrier approximation tower. The comparison
map `compare m n` sends stage `m` data to stage `n` data. -/
def TowerCoherent {Index Approx : Type}
    (compare : Index → Index → Approx → Approx) : Prop :=
  (∀ n x, compare n n x = x) ∧
    ∀ k m n x, compare m n (compare k m x) = compare k n x

/-- A completed limit quotient has projections compatible with the tower
comparisons. -/
def ProjectionCoherent {Index Approx Limit : Type}
    (compare : Index → Index → Approx → Approx)
    (projection : Index → Limit → Approx) : Prop :=
  ∀ m n x, compare m n (projection m x) = projection n x

/-- Stable limit quotient: coherence, completion, presentation invariance, and
statused passage of the declared structures. -/
def StableLimitQuotient {Index Approx Limit : Type}
    (compare : Index → Index → Approx → Approx)
    (projection : Index → Limit → Approx)
    (completionDeclared presentationInvariant structuresPassOrStatused : Prop) :
    Prop :=
  TowerCoherent compare ∧
    ProjectionCoherent compare projection ∧
      completionDeclared ∧ presentationInvariant ∧ structuresPassOrStatused

/-- Every declared finite test is covered at some tower index. -/
def PaperCofinal {Index Test : Type} (covers : Index → Test → Prop) : Prop :=
  ∀ test, ∃ index, covers index test

/-- Coherence of the paper's inverse comparison maps `A_j → A_i` for `i ≤ j`. -/
def PaperTowerCoherent {Index Approx : Type}
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (compare : ∀ i j, le i j → Approx → Approx) : Prop :=
  (∀ i x, compare i i (refl i) x = x) ∧
    ∀ i j k (hij : le i j) (hjk : le j k) x,
      compare i k (trans hij hjk) x =
        compare i j hij (compare j k hjk x)

/-- The compatibility equation `φ_ij ∘ p_j = p_i` used in the F43 proof. -/
def PaperProjectionCoherent {Index Approx Limit : Type}
    (le : Index → Index → Prop)
    (compare : ∀ i j, le i j → Approx → Approx)
    (projection : Index → Limit → Approx) : Prop :=
  ∀ i j (hij : le i j) x,
    compare i j hij (projection j x) = projection i x

/-- A target readout on the candidate limit agrees with every stage readout. -/
def PaperStageReadoutCompatible {Index Approx Limit Recon : Type}
    (projection : Index → Limit → Approx)
    (stageReadout : Index → Approx → Recon)
    (target : Limit → Recon) : Prop :=
  ∀ index x, stageReadout index (projection index x) = target x

/-- Stage readouts agree with the inverse comparison maps. -/
def PaperStageReadoutCoherent {Index Approx Recon : Type}
    (le : Index → Index → Prop)
    (compare : ∀ i j, le i j → Approx → Approx)
    (stageReadout : Index → Approx → Recon) : Prop :=
  ∀ i j (hij : le i j) a,
    stageReadout i (compare i j hij a) = stageReadout j a

/-- The candidate target has no split pair along the limit quotient. -/
def PaperLimitTargetFiberConstant {Limit Q Recon : Type}
    (limitQuotient : Limit → Q) (target : Limit → Recon) : Prop :=
  ∀ x y, limitQuotient x = limitQuotient y → target x = target y

/-- Compatibility of a limit readout with every projection, relative to the
declared stage readouts. -/
def PaperLimitReadoutCompatible {Index Approx Limit Q Recon : Type}
    (projection : Index → Limit → Approx) (limitQuotient : Limit → Q)
    (stageReadout : Index → Approx → Recon) (readout : Q → Recon) : Prop :=
  ∀ index x, readout (limitQuotient x) =
    stageReadout index (projection index x)

/-- The four clauses displayed in paper F43. This predicate records the
criterion; it does not construct an inverse limit from those clauses. -/
def PaperStableLimitQuotient
    {Index Test Approx Limit Q Recon Residual : Type}
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (compare : ∀ i j, le i j → Approx → Approx)
    (covers : Index → Test → Prop)
    (residual : Index → Residual)
    (Vanishes : (Index → Residual) → Prop)
    (projection : Index → Limit → Approx)
    (limitQuotient : Limit → Q)
    (stageReadout : Index → Approx → Recon) : Prop :=
  PaperTowerCoherent le refl trans compare ∧
    PaperCofinal covers ∧ Vanishes residual ∧
    ∃ readout : Q → Recon,
      PaperLimitReadoutCompatible projection limitQuotient stageReadout readout

/-- Uniform target descent is represented by a declared residual family and a
declared convergence predicate. -/
def UniformTargetDescent {Index Residual : Type} (residual : Index → Residual)
    (Vanishes : (Index → Residual) → Prop) : Prop :=
  Vanishes residual

/-- Budgeted continuum descent: residuals stay inside a declared tolerance. -/
def BudgetedContinuum {Index Residual Budget : Type} (residual : Index → Residual)
    (budget : Budget) (WithinBudget : Residual → Budget → Prop) : Prop :=
  ∀ n, WithinBudget (residual n) budget

/-- Pointwise continuum status is weaker than uniform target descent. -/
def PointwiseContinuum {Point Target : Type} (approximants : Point → Target)
    (limit : Point → Target) (PointwiseConverges : (Point → Target) → (Point → Target) → Prop) :
    Prop :=
  PointwiseConverges approximants limit

/-- Weak continuum status is descent only through a declared test/probe family. -/
def WeakContinuum {Probe Result : Type} (readout : Probe → Result)
    (TestFamilyAccepts : (Probe → Result) → Prop) : Prop :=
  TestFamilyAccepts readout

/-- Renormalized continuum: raw targets are first transformed by declared
renormalization maps before residual control is asserted. -/
def RenormalizedContinuum {Index Raw Renormalized Residual : Type}
    (raw : Index → Raw) (renormalize : Index → Raw → Renormalized)
    (residual : Index → Residual) (Vanishes : (Index → Residual) → Prop) :
    Prop :=
  (∀ n, ∃ value, renormalize n (raw n) = value) ∧ Vanishes residual

/-- Probabilistic continuum: finite stochastic/fiber laws converge to a stable
continuum law under a declared convergence predicate. -/
def ProbabilisticContinuum {Index Law : Type} (law : Index → Law)
    (limitLaw : Law) (Converges : (Index → Law) → Law → Prop) : Prop :=
  Converges law limitLaw

/-- A continuum layer for a target family is a stable limit quotient plus
uniform target descent. -/
def ContinuumLayer {Index Approx Limit Residual : Type}
    (compare : Index → Index → Approx → Approx)
    (projection : Index → Limit → Approx)
    (completionDeclared presentationInvariant structuresPassOrStatused : Prop)
    (residual : Index → Residual)
    (Vanishes : (Index → Residual) → Prop) : Prop :=
  StableLimitQuotient compare projection completionDeclared presentationInvariant
      structuresPassOrStatused ∧
    UniformTargetDescent residual Vanishes

/-- Thread/limit target descent: a target assigned to approximating threads is
well-defined on the completed quotient. -/
def ContinuumTargetDescends {Thread Limit Target : Type} (limitMap : Thread → Limit)
    (targetLimit : Thread → Target) : Prop :=
  Descends limitMap (fun thread : Thread => thread) targetLimit

/-- Thread split-pair obstruction for a continuum target. -/
def ContinuumTargetObstruction {Thread Limit Target : Type}
    (limitMap : Thread → Limit) (targetLimit : Thread → Target) :
    (Thread × Thread) → Prop :=
  splitPairObstruction limitMap (fun thread : Thread => thread) targetLimit

/-- No thread split-pair obstruction is present. -/
def ContinuumTargetObstructionEmpty {Thread Limit Target : Type}
    (limitMap : Thread → Limit) (targetLimit : Thread → Target) : Prop :=
  ObstructionEmpty (ContinuumTargetObstruction limitMap targetLimit)

/-- Exact continuum dynamics: the continuum update descends through the limit
quotient of threads. -/
def ContinuumDynamicsDescends {Thread Limit : Type} (limitMap : Thread → Limit)
    (threadUpdate : Thread → Thread) : Prop :=
  Descends limitMap threadUpdate limitMap

/-- Dynamic continuum obstruction. -/
def ContinuumDynamicsObstruction {Thread Limit : Type} (limitMap : Thread → Limit)
    (threadUpdate : Thread → Thread) : (Thread × Thread) → Prop :=
  splitPairObstruction limitMap threadUpdate limitMap

/-- No dynamic continuum obstruction is present. -/
def ContinuumDynamicsObstructionEmpty {Thread Limit : Type}
    (limitMap : Thread → Limit) (threadUpdate : Thread → Thread) : Prop :=
  ObstructionEmpty (ContinuumDynamicsObstruction limitMap threadUpdate)

/-- Static continuum only: target descent is present but dynamics does not
descend. -/
def StaticContinuumOnly {Thread Limit Target : Type} (limitMap : Thread → Limit)
    (targetLimit : Thread → Target) (threadUpdate : Thread → Thread) : Prop :=
  ContinuumTargetDescends limitMap targetLimit ∧
    ¬ ContinuumDynamicsDescends limitMap threadUpdate

/-- Source status vocabulary for continuum claims. -/
inductive ContinuumStatus where
  | exactContinuum
  | continuumObjectTargetFailure
  | pointwiseContinuum
  | weakContinuum
  | renormalizedContinuum
  | probabilisticContinuum
  | budgetedContinuum
  | asymptoticContinuum
  | localContinuum
  | globalContinuumObstructed
  | singularContinuumBoundary
  | pathDependentContinuum
  | presentationDependentContinuum
  | protocolContinuumArtifact
  | continuumModuli
  | towerNoncompletion
  | continuumOverread
  | staticContinuumOnly
  | smoothContinuum
deriving DecidableEq

/-- Meaning assignment for the F43 continuum status vocabulary. -/
def ContinuumStatusHolds (exact targetFailure pointwise weak renormalized probabilistic
    budgeted asymptotic localOnly globalObstructed singularBoundary pathDependent
    presentationDependent protocolArtifact moduli noncompletion overread staticOnly
    smooth : Prop) : ContinuumStatus → Prop
  | ContinuumStatus.exactContinuum => exact
  | ContinuumStatus.continuumObjectTargetFailure => targetFailure
  | ContinuumStatus.pointwiseContinuum => pointwise
  | ContinuumStatus.weakContinuum => weak
  | ContinuumStatus.renormalizedContinuum => renormalized
  | ContinuumStatus.probabilisticContinuum => probabilistic
  | ContinuumStatus.budgetedContinuum => budgeted
  | ContinuumStatus.asymptoticContinuum => asymptotic
  | ContinuumStatus.localContinuum => localOnly
  | ContinuumStatus.globalContinuumObstructed => globalObstructed
  | ContinuumStatus.singularContinuumBoundary => singularBoundary
  | ContinuumStatus.pathDependentContinuum => pathDependent
  | ContinuumStatus.presentationDependentContinuum => presentationDependent
  | ContinuumStatus.protocolContinuumArtifact => protocolArtifact
  | ContinuumStatus.continuumModuli => moduli
  | ContinuumStatus.towerNoncompletion => noncompletion
  | ContinuumStatus.continuumOverread => overread
  | ContinuumStatus.staticContinuumOnly => staticOnly
  | ContinuumStatus.smoothContinuum => smooth

/-- Stable limit quotient is exactly the declared coherence/completion gates. -/
theorem stable_limit_quotient_iff_gates {Index Approx Limit : Type}
    (compare : Index → Index → Approx → Approx)
    (projection : Index → Limit → Approx)
    (completionDeclared presentationInvariant structuresPassOrStatused : Prop) :
    StableLimitQuotient compare projection completionDeclared presentationInvariant
        structuresPassOrStatused ↔
      TowerCoherent compare ∧
        ProjectionCoherent compare projection ∧
          completionDeclared ∧ presentationInvariant ∧ structuresPassOrStatused := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- Uniform target descent is the declared residual convergence predicate. -/
theorem uniform_target_descent_iff_residual_vanishes {Index Residual : Type}
    (residual : Index → Residual) (Vanishes : (Index → Residual) → Prop) :
    UniformTargetDescent residual Vanishes ↔ Vanishes residual := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- A continuum target descends to the completed quotient iff the thread
split-pair obstruction is empty. -/
theorem continuum_target_descends_iff_no_obstruction {Thread Limit Target : Type}
    (limitMap : Thread → Limit) (targetLimit : Thread → Target)
    (hlimitMap : Function.Surjective limitMap) :
    ContinuumTargetDescends limitMap targetLimit ↔
      ContinuumTargetObstructionEmpty limitMap targetLimit :=
  descent_repair_normal_form limitMap (fun thread : Thread => thread)
    targetLimit hlimitMap

/-- Continuum dynamics descends iff the dynamic split-pair obstruction is
empty. -/
theorem continuum_dynamics_descends_iff_no_obstruction {Thread Limit : Type}
    (limitMap : Thread → Limit) (threadUpdate : Thread → Thread)
    (hlimitMap : Function.Surjective limitMap) :
    ContinuumDynamicsDescends limitMap threadUpdate ↔
      ContinuumDynamicsObstructionEmpty limitMap threadUpdate :=
  descent_repair_normal_form limitMap threadUpdate limitMap hlimitMap

/-- Exact continuum emergence is stable limit quotient plus uniform target
descent. -/
theorem continuum_layer_iff_stable_and_uniform {Index Approx Limit Residual : Type}
    (compare : Index → Index → Approx → Approx)
    (projection : Index → Limit → Approx)
    (completionDeclared presentationInvariant structuresPassOrStatused : Prop)
    (residual : Index → Residual)
    (Vanishes : (Index → Residual) → Prop) :
    ContinuumLayer compare projection completionDeclared presentationInvariant
        structuresPassOrStatused residual Vanishes ↔
      StableLimitQuotient compare projection completionDeclared presentationInvariant
          structuresPassOrStatused ∧
        UniformTargetDescent residual Vanishes := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/--
Continuum Emergence Normal Form. A tower forms a continuum layer for the
declared target family exactly when it has a stable completed limit quotient
and the target residuals vanish uniformly; thread targets and dynamics are
well-defined on the limit quotient exactly when their split-pair obstructions
are empty.
-/
theorem continuum_emergence {Index Approx Limit Residual Thread Target : Type}
    (compare : Index → Index → Approx → Approx)
    (projection : Index → Limit → Approx)
    (completionDeclared presentationInvariant structuresPassOrStatused : Prop)
    (residual : Index → Residual)
    (Vanishes : (Index → Residual) → Prop)
    (limitMap : Thread → Limit) (targetLimit : Thread → Target)
    (threadUpdate : Thread → Thread)
    (hlimitMap : Function.Surjective limitMap) :
    (StableLimitQuotient compare projection completionDeclared presentationInvariant
        structuresPassOrStatused ↔
      TowerCoherent compare ∧
        ProjectionCoherent compare projection ∧
          completionDeclared ∧ presentationInvariant ∧ structuresPassOrStatused) ∧
      (UniformTargetDescent residual Vanishes ↔ Vanishes residual) ∧
        (ContinuumLayer compare projection completionDeclared presentationInvariant
            structuresPassOrStatused residual Vanishes ↔
          StableLimitQuotient compare projection completionDeclared presentationInvariant
              structuresPassOrStatused ∧
            UniformTargetDescent residual Vanishes) ∧
          (ContinuumTargetDescends limitMap targetLimit ↔
            ContinuumTargetObstructionEmpty limitMap targetLimit) ∧
            (ContinuumDynamicsDescends limitMap threadUpdate ↔
              ContinuumDynamicsObstructionEmpty limitMap threadUpdate) := by
  exact ⟨stable_limit_quotient_iff_gates compare projection completionDeclared
      presentationInvariant structuresPassOrStatused,
    uniform_target_descent_iff_residual_vanishes residual Vanishes,
    continuum_layer_iff_stable_and_uniform compare projection completionDeclared
      presentationInvariant structuresPassOrStatused residual Vanishes,
    continuum_target_descends_iff_no_obstruction limitMap targetLimit hlimitMap,
    continuum_dynamics_descends_iff_no_obstruction limitMap threadUpdate hlimitMap⟩

/-- Paper F43's displayed equivalence for a directed tower and surjective
candidate limit quotient. The four clauses are represented explicitly; the
implication is definitional until a separate completion theorem is supplied. -/
theorem continuum_emergence_paper_criterion
    {Index Test Approx Limit Q Recon Residual : Type}
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (directed : ∀ i j : Index, ∃ k, le i k ∧ le j k)
    (compare : ∀ i j, le i j → Approx → Approx)
    (projection : Index → Limit → Approx)
    (limitQuotient : Limit → Q)
    (hquotient : Function.Surjective limitQuotient)
    (covers : Index → Test → Prop)
    (residual : Index → Residual) (Vanishes : (Index → Residual) → Prop)
    (stageReadout : Index → Approx → Recon) :
    PaperStableLimitQuotient le refl trans compare covers residual Vanishes
        projection limitQuotient stageReadout ↔
      PaperTowerCoherent le refl trans compare ∧
        PaperCofinal covers ∧ Vanishes residual ∧
        ∃ readout : Q → Recon,
          PaperLimitReadoutCompatible projection limitQuotient
            stageReadout readout := by
  let _ := directed
  let _ := hquotient
  rfl

/-- A nontrivial F43 descent bridge. Projection coherence is an explicit
premise; the new content constructs the quotient readout from fiber
constancy and surjectivity, then proves compatibility at every stage. This
does not construct the completed limit carrier itself. -/
theorem continuum_limit_readout_from_coherent_tower
    {Index Test Approx Limit Q Recon Residual : Type}
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (directed : ∀ i j : Index, ∃ k, le i k ∧ le j k)
    (compare : ∀ i j, le i j → Approx → Approx)
    (projection : Index → Limit → Approx)
    (limitQuotient : Limit → Q) (hquotient : Function.Surjective limitQuotient)
    (covers : Index → Test → Prop)
    (residual : Index → Residual) (Vanishes : (Index → Residual) → Prop)
    (stageReadout : Index → Approx → Recon) (target : Limit → Recon)
    (base : Index)
    (htower : PaperTowerCoherent le refl trans compare)
    (hprojection : PaperProjectionCoherent le compare projection)
    (hcofinal : PaperCofinal covers) (hvanishes : Vanishes residual)
    (hreadout : PaperStageReadoutCoherent le compare stageReadout)
    (hbase : ∀ x, stageReadout base (projection base x) = target x)
    (hfibers : PaperLimitTargetFiberConstant limitQuotient target) :
    PaperProjectionCoherent le compare projection ∧
      PaperStableLimitQuotient le refl trans compare covers residual Vanishes
        projection limitQuotient stageReadout := by
  have hstage : PaperStageReadoutCompatible projection stageReadout target := by
    intro index x
    rcases directed base index with ⟨upper, hbaseUpper, hindexUpper⟩
    calc
      stageReadout index (projection index x) =
          stageReadout index (compare index upper hindexUpper
            (projection upper x)) := by rw [hprojection index upper hindexUpper x]
      _ = stageReadout upper (projection upper x) :=
        hreadout index upper hindexUpper (projection upper x)
      _ = stageReadout base (compare base upper hbaseUpper
            (projection upper x)) :=
        (hreadout base upper hbaseUpper (projection upper x)).symm
      _ = stageReadout base (projection base x) := by
        rw [hprojection base upper hbaseUpper x]
      _ = target x := hbase x
  have hdesc : Descends limitQuotient (fun x : Limit => x) target := by
    apply (descent_repair_normal_form limitQuotient
      (fun x : Limit => x) target hquotient).2
    intro pair hsplit
    exact hsplit.2 (hfibers pair.1 pair.2 hsplit.1)
  rcases hdesc with ⟨readout, hreadout⟩
  refine ⟨hprojection, htower, hcofinal, hvanishes, readout, ?_⟩
  intro index x
  have hx := congrFun hreadout x
  calc
    readout (limitQuotient x) = target x := hx
    _ = stageReadout index (projection index x) := (hstage index x).symm

/-- The paper's stable-limit criterion with genuinely index-dependent stages
and residuals. -/
def PaperStableLimitQuotientDependent
    {Index Test Limit Q Recon : Type}
    {Approx Residual : Index → Type}
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (compare : ∀ i j, le i j → Approx j → Approx i)
    (covers : Index → Test → Prop)
    (residual : ∀ i, Residual i)
    (Vanishes : (∀ i, Residual i) → Prop)
    (projection : ∀ i, Limit → Approx i)
    (limitQuotient : Limit → Q)
    (stageReadout : ∀ i, Approx i → Recon) : Prop :=
  ((∀ i x, compare i i (refl i) x = x) ∧
    ∀ i j k (hij : le i j) (hjk : le j k) x,
      compare i k (trans hij hjk) x =
        compare i j hij (compare j k hjk x)) ∧
  PaperCofinal covers ∧ Vanishes residual ∧
  ∃ readout : Q → Recon,
    ∀ i x, readout (limitQuotient x) =
      stageReadout i (projection i x)

/-- F43 for a tower whose carrier and residual type may change at every index. -/
theorem continuum_limit_readout_dependent_tower
    {Index Test Limit Q Recon : Type}
    {Approx Residual : Index → Type}
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (directed : ∀ i j : Index, ∃ k, le i k ∧ le j k)
    (compare : ∀ i j, le i j → Approx j → Approx i)
    (projection : ∀ i, Limit → Approx i)
    (limitQuotient : Limit → Q) (hquotient : Function.Surjective limitQuotient)
    (covers : Index → Test → Prop)
    (residual : ∀ i, Residual i) (Vanishes : (∀ i, Residual i) → Prop)
    (stageReadout : ∀ i, Approx i → Recon) (target : Limit → Recon)
    (base : Index)
    (htower : (∀ i x, compare i i (refl i) x = x) ∧
      ∀ i j k (hij : le i j) (hjk : le j k) x,
        compare i k (trans hij hjk) x =
          compare i j hij (compare j k hjk x))
    (hcofinal : PaperCofinal covers) (hvanishes : Vanishes residual)
    (hprojection : ∀ i j (hij : le i j) x,
      compare i j hij (projection j x) = projection i x)
    (hreadout : ∀ i j (hij : le i j) a,
      stageReadout i (compare i j hij a) = stageReadout j a)
    (hbase : ∀ x, stageReadout base (projection base x) = target x)
    (hfibers : ∀ x y, limitQuotient x = limitQuotient y → target x = target y) :
    PaperStableLimitQuotientDependent le refl trans compare covers residual
      Vanishes projection limitQuotient stageReadout ∧
    ∃ readout : Q → Recon, ∀ x, readout (limitQuotient x) = target x := by
  have hstage : ∀ i x, stageReadout i (projection i x) = target x := by
    intro i x
    rcases directed base i with ⟨k, hbk, hik⟩
    calc
      stageReadout i (projection i x) =
          stageReadout i (compare i k hik (projection k x)) := by
            rw [hprojection i k hik x]
      _ = stageReadout k (projection k x) :=
        hreadout i k hik (projection k x)
      _ = stageReadout base (compare base k hbk (projection k x)) :=
        (hreadout base k hbk (projection k x)).symm
      _ = stageReadout base (projection base x) := by
        rw [hprojection base k hbk x]
      _ = target x := hbase x
  have hdesc : Descends limitQuotient (fun x : Limit => x) target := by
    apply (descent_repair_normal_form limitQuotient
      (fun x : Limit => x) target hquotient).2
    intro pair hsplit
    exact hsplit.2 (hfibers pair.1 pair.2 hsplit.1)
  rcases hdesc with ⟨readout, hreadoutQ⟩
  refine ⟨⟨htower, hcofinal, hvanishes, readout, ?_⟩, readout, ?_⟩
  · intro i x
    exact (congrFun hreadoutQ x).trans (hstage i x).symm
  · intro x
    exact congrFun hreadoutQ x

/-- The stage readouts agree on the limit; compatibility with the limit
quotient is exactly fiber constancy, and its readout is unique. -/
theorem continuum_limit_readout_dependent_tower_full
    {Index Test Limit Q Recon : Type}
    {Approx Residual : Index → Type}
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (directed : ∀ i j : Index, ∃ k, le i k ∧ le j k)
    (compare : ∀ i j, le i j → Approx j → Approx i)
    (projection : ∀ i, Limit → Approx i)
    (limitQuotient : Limit → Q) (hquotient : Function.Surjective limitQuotient)
    (covers : Index → Test → Prop)
    (residual : ∀ i, Residual i) (Vanishes : (∀ i, Residual i) → Prop)
    (stageReadout : ∀ i, Approx i → Recon) (target : Limit → Recon)
    (base : Index)
    (htower : (∀ i x, compare i i (refl i) x = x) ∧
      ∀ i j k (hij : le i j) (hjk : le j k) x,
        compare i k (trans hij hjk) x =
          compare i j hij (compare j k hjk x))
    (hcofinal : PaperCofinal covers) (hvanishes : Vanishes residual)
    (hprojection : ∀ i j (hij : le i j) x,
      compare i j hij (projection j x) = projection i x)
    (hreadout : ∀ i j (hij : le i j) a,
      stageReadout i (compare i j hij a) = stageReadout j a) :
    (∀ i j x, stageReadout i (projection i x) =
      stageReadout j (projection j x)) ∧
    (∀ b : Index,
      PaperStableLimitQuotientDependent le refl trans compare covers residual
          Vanishes projection limitQuotient stageReadout ↔
        ∀ x y, limitQuotient x = limitQuotient y →
          stageReadout b (projection b x) =
            stageReadout b (projection b y)) ∧
    (∀ readout readout' : Q → Recon,
      (∀ i x, readout (limitQuotient x) =
        stageReadout i (projection i x)) →
      (∀ i x, readout' (limitQuotient x) =
        stageReadout i (projection i x)) → readout = readout') ∧
    ((∀ x, stageReadout base (projection base x) = target x) →
      (∀ x y, limitQuotient x = limitQuotient y → target x = target y) →
      PaperStableLimitQuotientDependent le refl trans compare covers residual
          Vanishes projection limitQuotient stageReadout ∧
        ∃ readout : Q → Recon,
          ∀ x, readout (limitQuotient x) = target x) := by
  have hstage : ∀ i j x, stageReadout i (projection i x) =
      stageReadout j (projection j x) := by
    intro i j x
    obtain ⟨k, hik, hjk⟩ := directed i j
    calc
      stageReadout i (projection i x) =
          stageReadout i (compare i k hik (projection k x)) := by
            rw [hprojection i k hik x]
      _ = stageReadout k (projection k x) :=
        hreadout i k hik (projection k x)
      _ = stageReadout j (compare j k hjk (projection k x)) :=
        (hreadout j k hjk (projection k x)).symm
      _ = stageReadout j (projection j x) := by
        rw [hprojection j k hjk x]
  refine ⟨hstage, ?_, ?_, ?_⟩
  · intro b
    constructor
    · rintro ⟨_, _, _, readout, hcompat⟩ x y hxy
      calc
        stageReadout b (projection b x) = readout (limitQuotient x) :=
          (hcompat b x).symm
        _ = readout (limitQuotient y) := congrArg readout hxy
        _ = stageReadout b (projection b y) := hcompat b y
    · intro hfibers
      exact (continuum_limit_readout_dependent_tower le refl trans directed
        compare projection limitQuotient hquotient covers residual Vanishes
        stageReadout (fun x => stageReadout b (projection b x)) b htower
        hcofinal hvanishes hprojection hreadout (fun _ => rfl) hfibers).1
  · intro readout readout' hcompat hcompat'
    funext z
    obtain ⟨x, rfl⟩ := hquotient z
    exact (hcompat base x).trans (hcompat' base x).symm
  · intro hbase hfibers
    exact continuum_limit_readout_dependent_tower le refl trans directed
      compare projection limitQuotient hquotient covers residual Vanishes
      stageReadout target base htower hcofinal hvanishes hprojection
      hreadout hbase hfibers

/-- General F43: the comparison/projection and stage-readout equations alone
make all stages agree. Compatibility with the limit quotient is equivalent to
fiber constancy and is unique; tower coherence, covering cofinality and residual
vanishing enter only the final stability characterization. -/
theorem continuum_limit_readout_dependent_tower_general
    {Index Test Limit Q Recon : Type}
    {Approx Residual : Index → Type}
    (hIndex : Nonempty Index)
    (le : Index → Index → Prop) (refl : ∀ i, le i i)
    (trans : ∀ {i j k}, le i j → le j k → le i k)
    (directed : ∀ i j : Index, ∃ k, le i k ∧ le j k)
    (compare : ∀ i j, le i j → Approx j → Approx i)
    (projection : ∀ i, Limit → Approx i)
    (limitQuotient : Limit → Q) (hquotient : Function.Surjective limitQuotient)
    (covers : Index → Test → Prop)
    (residual : ∀ i, Residual i) (Vanishes : (∀ i, Residual i) → Prop)
    (stageReadout : ∀ i, Approx i → Recon)
    (hprojection : ∀ i j (hij : le i j) x,
      compare i j hij (projection j x) = projection i x)
    (hreadout : ∀ i j (hij : le i j) a,
      stageReadout i (compare i j hij a) = stageReadout j a) :
    (∀ i j, stageReadout i ∘ projection i = stageReadout j ∘ projection j) ∧
    ((∀ b : Index,
      (∃ readout : Q → Recon, ∀ i x,
        readout (limitQuotient x) = stageReadout i (projection i x)) ↔
      ∀ x y, limitQuotient x = limitQuotient y →
        stageReadout b (projection b x) = stageReadout b (projection b y)) ∧
      (∀ readout readout' : Q → Recon,
        (∀ i x, readout (limitQuotient x) = stageReadout i (projection i x)) →
        (∀ i x, readout' (limitQuotient x) = stageReadout i (projection i x)) →
        readout = readout')) ∧
    (∀ b : Index,
      PaperStableLimitQuotientDependent le refl trans compare covers residual
          Vanishes projection limitQuotient stageReadout ↔
      ((∀ i x, compare i i (refl i) x = x) ∧
        ∀ i j k (hij : le i j) (hjk : le j k) x,
          compare i k (trans hij hjk) x =
            compare i j hij (compare j k hjk x)) ∧
      PaperCofinal covers ∧ Vanishes residual ∧
      ∀ x y, limitQuotient x = limitQuotient y →
        stageReadout b (projection b x) = stageReadout b (projection b y)) := by
  have hstage : ∀ i j x, stageReadout i (projection i x) =
      stageReadout j (projection j x) := by
    intro i j x
    obtain ⟨k, hik, hjk⟩ := directed i j
    calc
      stageReadout i (projection i x) =
          stageReadout i (compare i k hik (projection k x)) := by
            rw [hprojection i k hik x]
      _ = stageReadout k (projection k x) := hreadout i k hik (projection k x)
      _ = stageReadout j (compare j k hjk (projection k x)) :=
        (hreadout j k hjk (projection k x)).symm
      _ = stageReadout j (projection j x) := by rw [hprojection j k hjk x]
  have hexists : ∀ b : Index,
      (∃ readout : Q → Recon, ∀ i x,
        readout (limitQuotient x) = stageReadout i (projection i x)) ↔
      ∀ x y, limitQuotient x = limitQuotient y →
        stageReadout b (projection b x) = stageReadout b (projection b y) := by
    intro b
    constructor
    · rintro ⟨readout, hcompat⟩ x y hxy
      calc
        stageReadout b (projection b x) = readout (limitQuotient x) :=
          (hcompat b x).symm
        _ = readout (limitQuotient y) := congrArg readout hxy
        _ = stageReadout b (projection b y) := hcompat b y
    · intro hfibers
      have hdesc : Descends limitQuotient (fun x : Limit => x)
          (fun x => stageReadout b (projection b x)) := by
        apply (descent_repair_normal_form limitQuotient (fun x : Limit => x)
          (fun x => stageReadout b (projection b x)) hquotient).mpr
        intro pair hsplit
        exact hsplit.2 (hfibers pair.1 pair.2 hsplit.1)
      obtain ⟨readout, hcomm⟩ := hdesc
      refine ⟨readout, ?_⟩
      intro i x
      exact (congrFun hcomm x).trans (hstage b i x)
  refine ⟨?_, ⟨hexists, ?_⟩, ?_⟩
  · intro i j
    funext x
    exact hstage i j x
  · intro readout readout' hcompat hcompat'
    funext z
    obtain ⟨x, rfl⟩ := hquotient z
    let b : Index := Classical.choice hIndex
    exact (hcompat b x).trans (hcompat' b x).symm
  · intro b
    constructor
    · rintro ⟨htower, hcofinal, hvanishes, readout, hcompat⟩
      exact ⟨htower, hcofinal, hvanishes, (hexists b).mp ⟨readout, hcompat⟩⟩
    · rintro ⟨htower, hcofinal, hvanishes, hfibers⟩
      obtain ⟨readout, hcompat⟩ := (hexists b).mpr hfibers
      exact ⟨htower, hcofinal, hvanishes, readout, hcompat⟩

end SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence

/-! P1275 uncompiled mathematical SOURCE. Translation calibration is proved
for arbitrary bases and explicit velocities BEFORE any F43 packaging. No
endpoint, convergence, quotient, validity or target equation is a record field. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsQGGR.Process.AffineCalibration

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def stage (c : ℕ → ℝ) (V : E) (n : ℕ) (a : E) : E := a+c n • V
def compare (c : ℕ → ℝ) (V : E) (i j : ℕ) (z : E) : E :=
  z+(c i-c j) • V
def readout (c : ℕ → ℝ) (V : E) (n : ℕ) (z : E) : E := z-c n • V

theorem compare_self (c : ℕ → ℝ) (V z : E) (i : ℕ) :
    compare c V i i z = z := by simp [compare]
theorem compare_comp (c : ℕ → ℝ) (V z : E) (i j k : ℕ) :
    compare c V i k z = compare c V i j (compare c V j k z) := by
  simp only [compare,sub_smul]
  abel
theorem projection_coherent (c : ℕ → ℝ) (V a : E) (i j : ℕ) :
    compare c V i j (stage c V j a) = stage c V i a := by
  simp only [compare,stage,sub_smul]
  abel
theorem readout_coherent (c : ℕ → ℝ) (V z : E) (i j : ℕ) :
    readout c V i (compare c V i j z) = readout c V j z := by
  simp only [readout,compare,sub_smul]
  abel
theorem calibrated_return (c : ℕ → ℝ) (V a : E) (n : ℕ) :
    readout c V n (stage c V n a) = a := by simp [readout,stage]
theorem raw_residual (c : ℕ → ℝ) (V a : E) (n : ℕ) :
    stage c V n a-a = c n • V := by simp [stage]

/-- For a known affine calibration law the observation plus that calibration
recovers its base; the readout itself does not receive or inspect the base. -/
theorem reconstruct_from_observed_stage (c : ℕ → ℝ) (V a z : E) (n : ℕ)
    (hz : z = a+c n • V) : readout c V n z = a := by
  rw [hz]
  exact calibrated_return c V a n
end Algebra

/-- Natural dyadic clock, including n=0. -/
def coefficient (n : ℕ) : ℝ := (1/2)^n
@[simp] theorem coefficient_zero : coefficient 0 = 1 := by simp [coefficient]
theorem coefficient_pos (n : ℕ) : 0 < coefficient n :=
  pow_pos (by norm_num : (0 : ℝ)<1/2) n
theorem coefficient_tendsto : Tendsto coefficient atTop (𝓝 (0 : ℝ)) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

section Norm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem residual_norm (V a : E) (n : ℕ) :
    ‖stage coefficient V n a-a‖ = coefficient n*‖V‖ := by
  rw [raw_residual,norm_smul,Real.norm_eq_abs,abs_of_pos (coefficient_pos n)]
theorem residual_norm_tendsto (V a : E) :
    Tendsto (fun n => ‖stage coefficient V n a-a‖) atTop (𝓝 (0 : ℝ)) := by
  simp_rw [residual_norm]
  simpa only [zero_mul] using coefficient_tendsto.mul_const ‖V‖
theorem stages_tendsto (V a : E) :
    Tendsto (fun n => stage coefficient V n a) atTop (𝓝 a) := by
  have h : Tendsto (fun n => a+coefficient n • V) atTop (𝓝 (a+(0 : ℝ) • V)) :=
    tendsto_const_nhds.add (coefficient_tendsto.smul tendsto_const_nhds)
  simpa only [stage,zero_smul,add_zero] using h
end Norm

section ExactF43Coherence
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence
variable {E : Type} [AddCommGroup E] [Module ℝ E]
def compareLE (c : ℕ → ℝ) (V : E) (i j : ℕ) (_ : i ≤ j) : E → E :=
  compare c V i j

theorem paper_tower_coherent (c : ℕ → ℝ) (V : E) :
    PaperTowerCoherent (fun i j : ℕ => i ≤ j) (fun _ => le_rfl)
      (fun {_ _ _} hij hjk => le_trans hij hjk) (compareLE c V) := by
  constructor
  · intro i z
    exact compare_self c V z i
  · intro i j k hij hjk z
    exact compare_comp c V z i j k
theorem paper_projection_coherent (c : ℕ → ℝ) (V : E) :
    PaperProjectionCoherent (fun i j : ℕ => i ≤ j) (compareLE c V) (stage c V) := by
  intro i j hij a
  exact projection_coherent c V a i j
theorem paper_readout_coherent (c : ℕ → ℝ) (V : E) :
    PaperStageReadoutCoherent (fun i j : ℕ => i ≤ j) (compareLE c V) (readout c V) := by
  intro i j hij z
  exact readout_coherent c V z i j

/-- The actual first step in F43's proof. It uses neither residual vanishing
nor a quotient and therefore forbids treating changing raw snapshots as a
coherent identity-readout tower merely because those snapshots converge. -/
theorem coherent_readouts_equal {L A R : Type}
    (projection : ℕ → L → A) (stageReadout : ℕ → A → R)
    (comparison : ∀ i j : ℕ, i ≤ j → A → A)
    (hp : PaperProjectionCoherent (fun i j : ℕ => i ≤ j) comparison projection)
    (hr : PaperStageReadoutCoherent (fun i j : ℕ => i ≤ j) comparison stageReadout)
    (i j : ℕ) (x : L) :
    stageReadout i (projection i x) = stageReadout j (projection j x) := by
  let k := max i j
  have hik : i ≤ k := le_max_left i j
  have hjk : j ≤ k := le_max_right i j
  calc
    stageReadout i (projection i x) = stageReadout i (comparison i k hik (projection k x)) :=
      congrArg (stageReadout i) (hp i k hik x).symm
    _ = stageReadout k (projection k x) := hr i k hik (projection k x)
    _ = stageReadout j (comparison j k hjk (projection k x)) := (hr j k hjk (projection k x)).symm
    _ = stageReadout j (projection j x) := congrArg (stageReadout j) (hp j k hjk x)
end ExactF43Coherence

end SixBirdsQGGR.Process.AffineCalibration

/-!
P1296 mathematical SOURCE ONLY: never compiled by its author.

Carrier: ALL matrices in MatrixImage, hence every normalized COMPLEX target
and every PSD trace-one two-dimensional control, including absent sectors.
Law: the one fixed dephasing flow; stages n : Nat include n=0. Region/time
family: every seed and forward time t>=0, with its fixed clock direction.
Readout: (full matrix, recovered control, sectorWeight, conditionalComb).
Norm: finite elementwise matrix sup norms, Pi sup norms, nested product max.
Alphabet: every coordinate of those four records, plus the actual identity
A/B laboratory protocol followed by the final sector POVM. No other protocol,
region/tangent, Stage-2 embedding, D1/D4 schedule or physical norm is asserted.

The only stage membership field is actual generation by the law. In particular
there is no endpoint/return/vanishing/quotient equation supplied as a field.
The physical quotient forgets interflag coherence by dephase; it was defined
independently of native readout. Its readout is the FULL native endpoint
record. It does not return the undephased seed matrix or its off-diagonal
control, which that physical quotient deliberately forgets.

The P1282 source18823/objectf602 retained component remains a distinct boundary
extension. Root has consumed its genuine P1294 actual acceptance. This proposed
import names that EXACT original module; no import, copy, alias or rebuild was
performed here. Its future provider closure remains a separate gate. The
AffineCalibration import is the proposed module name of pinned P1275 source.
-/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower
open SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion
open SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence

def nativeReadout (W : M) : Payload :=
  (W, controlReadout W, sectorWeight W, conditionalComb W)

/-- Algebraic amplitude, not the signed derivative at t=0. The time derivative
is its negative. Both native parent components of either velocity are zero. -/
def velocity (W : M) : Payload := (off W, controlReadout (off W), 0, 0)

lemma sectorBlock_blend (s : ℝ) (W : M) (c : Qubit) :
    sectorBlock (blend s W) c = sectorBlock W c := by
  ext i j
  by_cases hi : i.2.2.2.2.2 = c <;> by_cases hj : j.2.2.2.2.2 = c
  · have hij : i.2.2.2.2.2 = j.2.2.2.2.2 := hi.trans hj.symm
    simp [sectorBlock, blend_entry, hi, hj, hij]
  · simp [sectorBlock, hi, hj]
  · simp [sectorBlock, hi, hj]
  · simp [sectorBlock, hi, hj]

lemma sectorWeight_blend (s : ℝ) (W : M) :
    sectorWeight (blend s W) = sectorWeight W := by
  funext c
  simp only [sectorWeight, sectorBlock_blend]

lemma conditionalComb_blend (s : ℝ) (W : M) :
    conditionalComb (blend s W) = conditionalComb W := by
  funext c
  simp only [conditionalComb, sectorWeight_blend, sectorBlock_blend]

lemma sectorWeight_dephase (W : M) : sectorWeight (dephase W) = sectorWeight W := by
  simpa only [blend_zero] using sectorWeight_blend 0 W

lemma conditionalComb_dephase (W : M) : conditionalComb (dephase W) = conditionalComb W := by
  simpa only [blend_zero] using conditionalComb_blend 0 W

lemma controlReadout_add (W Z : M) :
    controlReadout (W+Z) = controlReadout W + controlReadout Z := by
  ext c d
  simp [controlReadout, Finset.sum_add_distrib]

lemma controlReadout_real_smul (s : ℝ) (W : M) :
    controlReadout (s • W) = s • controlReadout W := by
  ext c d
  simp [controlReadout, Finset.smul_sum]

/-- The native replacement is proved directly, without using continuity of
the retained extension or an assumed affine-generation certificate. -/
theorem native_blend_affine (s : ℝ) (W : M) :
    nativeReadout (blend s W) = nativeReadout (dephase W) + s • velocity W := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change controlReadout (dephase W+s • off W) =
        controlReadout (dephase W)+s • controlReadout (off W)
      rw [controlReadout_add, controlReadout_real_smul]
    · apply Prod.ext
      · change sectorWeight (blend s W) = sectorWeight (dephase W)+s • 0
        rw [smul_zero, add_zero, sectorWeight_blend, sectorWeight_dephase]
      · change conditionalComb (blend s W) = conditionalComb (dephase W)+s • 0
        rw [smul_zero, add_zero, conditionalComb_blend, conditionalComb_dephase]

theorem native_stage_affine (n : ℕ) (W : M) :
    nativeReadout (stage n W) =
      AffineCalibration.stage AffineCalibration.coefficient (velocity W) n (nativeReadout (dephase W)) := by
  exact native_blend_affine ((1/2 : ℝ)^n) W

theorem native_flow_affine (t : ℝ) (W : M) :
    nativeReadout (flow t W) = nativeReadout (dephase W) + Real.exp (-t) • velocity W :=
  native_blend_affine _ W

theorem native_quantum_constant (W : M) (n : ℕ) :
    (nativeReadout (stage n W)).2.2.2 = conditionalComb W := conditionalComb_blend _ W

theorem native_quantum_velocity_zero (W : M) : (velocity W).2.2.2 = 0 := rfl

theorem zero_stratum (W : M) (c : Qubit) (h : sectorWeight W c = 0) (n : ℕ) :
    conditionalComb (stage n W) c = 0 := by
  rw [show conditionalComb (stage n W) = conditionalComb W from conditionalComb_blend _ W]
  exact conditionalComb_zero_weight W c h

theorem present_stratum (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (c : Qubit) (h : ρ.matrix c c ≠ 0) (n : ℕ) :
    conditionalComb (stage n (switch ψ ρ.matrix)) c = branch ψ c := by
  rw [show conditionalComb (stage n (switch ψ ρ.matrix)) = conditionalComb (switch ψ ρ.matrix)
    from conditionalComb_blend _ _]
  exact conditionalComb_switch_nonzero ψ hψ ρ.matrix c h

lemma velocity_switch (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    velocity (switch ψ ρ.matrix) = payloadResidual ψ ρ := by
  simp only [velocity, payloadResidual, controlReadout_off ψ hψ ρ]

theorem velocity_norm_le_one (W : M) (hW : W ∈ MatrixImage) : ‖velocity W‖ ≤ 1 := by
  obtain ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩ := hW
  change ‖velocity (switch ψ (densityOf ρ hρ).matrix)‖ ≤ 1
  rw [velocity_switch ψ hψ (densityOf ρ hρ)]
  exact payloadResidual_norm_le_one ψ hψ (densityOf ρ hρ)

theorem native_tail_exact (W : M) (n : ℕ) :
    ‖nativeReadout (stage n W)-nativeReadout (dephase W)‖ = AffineCalibration.coefficient n * ‖velocity W‖ := by
  rw [native_stage_affine]
  exact AffineCalibration.residual_norm _ _ n

theorem native_tail_bound (W : M) (hW : W ∈ MatrixImage) (n : ℕ) :
    ‖nativeReadout (stage n W)-nativeReadout (dephase W)‖ ≤ (1/2 : ℝ)^n := by
  rw [native_tail_exact]
  simpa only [mul_one, AffineCalibration.coefficient] using
    mul_le_mul_of_nonneg_left (velocity_norm_le_one W hW) (AffineCalibration.coefficient_pos n).le

/-- Pointwise convergence along each law; no continuity as weights vary. -/
theorem native_stages_converge (W : M) :
    Tendsto (fun n => nativeReadout (stage n W)) atTop (𝓝 (nativeReadout (dephase W))) := by
  simp_rw [native_stage_affine]
  exact AffineCalibration.stages_tendsto _ _

/-- Explicit original complex-target/control quantifiers; no lower bound on
either sector mass and no exclusion of n=0. -/
theorem all_density_native_tail (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (n : ℕ) :
    ‖nativeReadout (stage n (switch ψ ρ.matrix))-
      nativeReadout (dephase (switch ψ ρ.matrix))‖ ≤ (1/2 : ℝ)^n :=
  native_tail_bound _ (switch_mem_matrixImage ψ hψ ρ) n

lemma native_flow_eq_affineExp (W : M) :
    (fun t => nativeReadout (flow t W)) = affineExp (nativeReadout (dephase W)) (velocity W) := by
  funext t
  exact native_flow_affine t W

/-- Ambient clock analyticity, for each fixed seed. This does not assert
two-sided physical legality at a PSD boundary or analyticity as weights vary. -/
theorem native_clock_analytic (W : M) (t : ℝ) :
    AnalyticAt ℝ (fun s => nativeReadout (flow s W)) t := by
  rw [native_flow_eq_affineExp]
  exact affineExp_analytic _ _ t

theorem native_clock_iteratedDeriv (W : M) (n : ℕ) :
    iteratedDeriv n (fun t => nativeReadout (flow t W)) =
      affineJet (nativeReadout (dephase W)) (velocity W) n := by
  rw [native_flow_eq_affineExp, affineExp_iteratedDeriv]

theorem native_clock_derivative_bound (W : M) (hW : W ∈ MatrixImage) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv (n+1) (fun s => nativeReadout (flow s W)) t‖ ≤ Real.exp (-t) := by
  rw [native_clock_iteratedDeriv, affineJet_succ_norm]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (velocity_norm_le_one W hW) (Real.exp_pos (-t)).le

abbrev Seed := {W : M // W ∈ MatrixImage}

def seedOf (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) : Seed :=
  ⟨switch ψ ρ.matrix, switch_mem_matrixImage ψ hψ ρ⟩

theorem stage_valid (W : Seed) (n : ℕ) :
    (stage n W.val).PosSemidef ∧ Matrix.trace (stage n W.val) = 4 ∧
      ProjectorValid (stage n W.val) ∧ ProbabilityValid (stage n W.val) :=
  matrixImage_valid _ (stages_legal W.val W.property n)

def target (W : Seed) : Payload := nativeReadout (dephase W.val)

/-- Actual observation/calibration image, independently of any return equation.
Different seeds may coincide; no seed identity or endpoint is stored. -/
def Stage (n : ℕ) := {a : Payload × Payload //
  ∃ W : Seed, a = (nativeReadout (stage n W.val), velocity W.val)}

def projection (n : ℕ) (W : Seed) : Stage n :=
  ⟨(nativeReadout (stage n W.val), velocity W.val), W, rfl⟩

theorem stage_generated (n : ℕ) (a : Stage n) : ∃ W : Seed, a = projection n W := by
  obtain ⟨W,h⟩ := a.property
  exact ⟨W,Subtype.ext h⟩

def compare (i j : ℕ) (_ : i ≤ j) (a : Stage j) : Stage i :=
  ⟨(AffineCalibration.compare AffineCalibration.coefficient a.val.2 i j a.val.1, a.val.2), by
    obtain ⟨W,h⟩ := a.property
    refine ⟨W,?_⟩
    rw [h]
    apply Prod.ext
    · change AffineCalibration.compare AffineCalibration.coefficient (velocity W.val) i j
        (nativeReadout (stage j W.val)) = nativeReadout (stage i W.val)
      rw [native_stage_affine, native_stage_affine]
      exact AffineCalibration.projection_coherent _ _ _ i j
    · rfl⟩

def stageReadout (n : ℕ) (a : Stage n) : Payload :=
  AffineCalibration.readout AffineCalibration.coefficient a.val.2 n a.val.1

theorem compare_self (i : ℕ) (a : Stage i) : compare i i le_rfl a = a := by
  apply Subtype.ext
  exact Prod.ext (AffineCalibration.compare_self _ _ _ i) rfl

theorem compare_comp (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (a : Stage k) :
    compare i k (le_trans hij hjk) a = compare i j hij (compare j k hjk a) := by
  apply Subtype.ext
  exact Prod.ext (AffineCalibration.compare_comp _ _ _ i j k) rfl

theorem projection_coherent (i j : ℕ) (hij : i ≤ j) (W : Seed) :
    compare i j hij (projection j W) = projection i W := by
  apply Subtype.ext
  apply Prod.ext
  · change AffineCalibration.compare AffineCalibration.coefficient (velocity W.val) i j
      (nativeReadout (stage j W.val)) = nativeReadout (stage i W.val)
    rw [native_stage_affine, native_stage_affine]
    exact AffineCalibration.projection_coherent _ _ _ i j
  · rfl

theorem readout_coherent (i j : ℕ) (hij : i ≤ j) (a : Stage j) :
    stageReadout i (compare i j hij a) = stageReadout j a :=
  AffineCalibration.readout_coherent _ _ _ i j

theorem calibrated_return (n : ℕ) (W : Seed) :
    stageReadout n (projection n W) = target W := by
  change AffineCalibration.readout AffineCalibration.coefficient (velocity W.val) n
    (nativeReadout (stage n W.val)) = nativeReadout (dephase W.val)
  rw [native_stage_affine]
  exact AffineCalibration.calibrated_return _ _ _ n

/-- Explicit two distinct boundary sectors witness a non-singleton carrier
at EVERY stage, without retaining a latent seed label in the stage record. -/
theorem stages_nonsingleton (n : ℕ) : ∃ a b : Stage n, a ≠ b := by
  let x := seedOf (Parents.basisTarget 0) (Parents.basisTarget_normalized 0) (sectorDensity 0)
  let y := seedOf (Parents.basisTarget 0) (Parents.basisTarget_normalized 0) (sectorDensity 1)
  refine ⟨projection n x, projection n y, ?_⟩
  intro h
  have he := congrArg (fun a : Stage n => a.val.1.2.2.1 0) h
  change sectorWeight (stage n x.val) 0 = sectorWeight (stage n y.val) 0 at he
  simp only [stage, sectorWeight_blend] at he
  change sectorWeight (switch (Parents.basisTarget 0) (sectorDensity 0).matrix) 0 =
    sectorWeight (switch (Parents.basisTarget 0) (sectorDensity 1).matrix) 0 at he
  rw [sectorWeight_switch _ (Parents.basisTarget_normalized 0),
    sectorWeight_switch _ (Parents.basisTarget_normalized 0)] at he
  norm_num [sectorDensity_entry] at he

/-- Fixed points of the actual physical dephasing map, not a target-defined
equivalence relation, identity quotient or hand-picked singleton endpoint. -/
def Endpoint := {W : M // W ∈ MatrixImage ∧ dephase W = W}

def endpointQuotient (W : Seed) : Endpoint :=
  ⟨dephase W.val, endpoint_mem_image W.val W.property, dephase_idempotent W.val⟩

def endpointReadout (q : Endpoint) : Payload := nativeReadout q.val

theorem endpoint_surjective : Function.Surjective endpointQuotient := by
  intro q
  refine ⟨⟨q.val,q.property.1⟩,?_⟩
  apply Subtype.ext
  exact q.property.2

theorem endpoint_fibers (W Z : Seed) :
    endpointQuotient W = endpointQuotient Z ↔ dephase W.val = dephase Z.val := by
  constructor
  · exact fun h => congrArg Subtype.val h
  · exact fun h => Subtype.ext h

theorem target_fiber_constant (W Z : Seed) (h : endpointQuotient W = endpointQuotient Z) :
    target W = target Z := congrArg nativeReadout ((endpoint_fibers W Z).mp h)

/-- FULL native endpoint return, including full matrix and recovered control,
on every fiber. Native parents additionally equal those of the original seed. -/
theorem original_native_full_return (n : ℕ) (W : Seed) :
    endpointReadout (endpointQuotient W) = stageReadout n (projection n W) ∧
    (endpointReadout (endpointQuotient W)).2.2.1 = sectorWeight W.val ∧
    (endpointReadout (endpointQuotient W)).2.2.2 = conditionalComb W.val :=
  ⟨(calibrated_return n W).symm, sectorWeight_dephase W.val, conditionalComb_dephase W.val⟩

/-- Literal all-strata native endpoint formula. The FULL endpoint matrix
and diagonal recovered control are retained, and absent conditional combs
are exactly zero. This is not the retained branch at an absent flag. -/
theorem native_endpoint_formula (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    target (seedOf ψ hψ ρ) =
      (dephase (switch ψ ρ.matrix), diagonalControl ρ.matrix,
        (fun c => ρ.matrix c c), (fun c => if ρ.matrix c c = 0 then 0 else branch ψ c)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change controlReadout (dephase (switch ψ ρ.matrix)) = diagonalControl ρ.matrix
      rw [dephase_switch, controlReadout_switch ψ hψ]
    · apply Prod.ext
      · change sectorWeight (dephase (switch ψ ρ.matrix)) = fun c => ρ.matrix c c
        rw [sectorWeight_dephase]
        funext c
        exact sectorWeight_switch ψ hψ ρ.matrix c
      · change conditionalComb (dephase (switch ψ ρ.matrix)) = _
        rw [conditionalComb_dephase]
        funext c
        exact conditionalComb_switch ψ hψ ρ.matrix c

/-- Agreement with the original positive-data parent names is a theorem;
the zero-stratum claims above use native conditionalComb directly. -/
theorem nativeReadout_point (d : Parents.Data) :
    nativeReadout d.matrix =
      (d.matrix,d.control.matrix,Parents.qG d.point,Parents.qQ d.point) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact controlReadout_switch d.target d.normalized d.control.matrix
    · apply Prod.ext
      · rfl
      · rfl

/-- Declared finite coordinate tests and one actual physical protocol. The
coordinate probes are algebraic comparison tests, not asserted CPTP devices. -/
inductive Test where
  | matrix (i j : Wire)
  | control (c d : Qubit)
  | geometry (c : Qubit)
  | quantum (c : Qubit) (i j : Wire)
  | identitySector (c : Qubit)
  deriving DecidableEq, Fintype

def evaluate : Test → Payload → ℂ
  | .matrix i j, p => p.1 i j
  | .control c d, p => p.2.1 c d
  | .geometry c, p => p.2.2.1 c
  | .quantum c i j, p => p.2.2.2 c i j
  | .identitySector c, p => bornFinal identityChoi identityChoi (sectorEffect c) p.1

lemma identity_protocol (W : M) (hW : W ∈ MatrixImage) (c : Qubit) :
    bornFinal identityChoi identityChoi (sectorEffect c) W = sectorWeight W c := by
  obtain ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩ := hW
  exact identity_labs_sector_readout ψ hψ (densityOf ρ hρ) c

theorem protocol_exact_on_law (W : Seed) (n : ℕ) (c : Qubit) :
    evaluate (.identitySector c) (nativeReadout (stage n W.val)) =
      evaluate (.geometry c) (target W) := by
  change bornFinal identityChoi identityChoi (sectorEffect c) (stage n W.val) =
    sectorWeight (dephase W.val) c
  rw [identity_protocol _ (stages_legal W.val W.property n), stage,
    sectorWeight_blend, sectorWeight_dephase]

/-- Every stage stores every member of this finite alphabet. All tests have
depth zero; this asserts no exhaustion of an unstated Stage-2 test family. -/
def testDepth (_ : Test) : ℕ := 0
def covers (n : ℕ) (τ : Test) : Prop := testDepth τ ≤ n

theorem finite_test_coverage : PaperCofinal covers := by
  intro τ
  exact ⟨0,le_rfl⟩

def residual (n : ℕ) (W : Seed) : Payload :=
  nativeReadout (stage n W.val) - target W

/-- Uniform vanishing in the declared PRODUCT norm over ALL admitted seeds;
an envelope must bound the actual full residual, not only a supplied scalar. -/
def Vanishes (ξ : ℕ → Seed → Payload) : Prop :=
  ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n W, ‖ξ n W‖ ≤ b n

theorem residual_vanishes : Vanishes residual :=
  ⟨AffineCalibration.coefficient, AffineCalibration.coefficient_tendsto,
    fun n W => native_tail_bound W.val W.property n⟩

/-- Actual owning F43 theorem application at the declared fixed-law scope.
All inputs are constructed above; no F43 premise is a user-supplied proof. -/
theorem fixed_law_F43 :
    PaperStableLimitQuotientDependent (fun i j : ℕ => i ≤ j) (fun _ => le_rfl)
      (fun {_ _ _} hij hjk => le_trans hij hjk) compare covers residual Vanishes
      projection endpointQuotient stageReadout ∧
    ∃ r : Endpoint → Payload, ∀ W, r (endpointQuotient W) = target W := by
  exact continuum_limit_readout_dependent_tower
    (fun i j : ℕ => i ≤ j) (fun _ => le_rfl)
    (fun {_ _ _} hij hjk => le_trans hij hjk)
    (fun i j => ⟨max i j,le_max_left i j,le_max_right i j⟩)
    compare projection endpointQuotient endpoint_surjective covers residual Vanishes
    stageReadout target 0 ⟨compare_self,compare_comp⟩ finite_test_coverage
    residual_vanishes projection_coherent readout_coherent (calibrated_return 0)
    target_fiber_constant

theorem endpoint_readout_unique (r : Endpoint → Payload)
    (h : ∀ n W, r (endpointQuotient W) = stageReadout n (projection n W)) :
    r = endpointReadout := by
  funext q
  obtain ⟨W,rfl⟩ := endpoint_surjective q
  exact (h 0 W).trans (calibrated_return 0 W)

end SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.TowerCoherent
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.TowerCoherent
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ProjectionCoherent
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ProjectionCoherent
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.StableLimitQuotient
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.StableLimitQuotient
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperCofinal
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperCofinal
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperTowerCoherent
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperTowerCoherent
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperProjectionCoherent
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperProjectionCoherent
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStageReadoutCompatible
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStageReadoutCompatible
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStageReadoutCoherent
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStageReadoutCoherent
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperLimitTargetFiberConstant
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperLimitTargetFiberConstant
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperLimitReadoutCompatible
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperLimitReadoutCompatible
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStableLimitQuotient
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStableLimitQuotient
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.UniformTargetDescent
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.UniformTargetDescent
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.BudgetedContinuum
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.BudgetedContinuum
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PointwiseContinuum
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PointwiseContinuum
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.WeakContinuum
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.WeakContinuum
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.RenormalizedContinuum
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.RenormalizedContinuum
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ProbabilisticContinuum
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ProbabilisticContinuum
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumLayer
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumLayer
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetDescends
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetDescends
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetObstruction
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetObstruction
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetObstructionEmpty
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetObstructionEmpty
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsDescends
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsDescends
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsObstruction
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsObstruction
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsObstructionEmpty
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsObstructionEmpty
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.StaticContinuumOnly
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.StaticContinuumOnly
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumStatus
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumStatus
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumStatusHolds
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumStatusHolds
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.stable_limit_quotient_iff_gates
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.stable_limit_quotient_iff_gates
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.uniform_target_descent_iff_residual_vanishes
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.uniform_target_descent_iff_residual_vanishes
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_target_descends_iff_no_obstruction
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_target_descends_iff_no_obstruction
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_dynamics_descends_iff_no_obstruction
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_dynamics_descends_iff_no_obstruction
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_layer_iff_stable_and_uniform
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_layer_iff_stable_and_uniform
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_emergence
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_emergence
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_emergence_paper_criterion
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_emergence_paper_criterion
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_from_coherent_tower
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_from_coherent_tower
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStableLimitQuotientDependent
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStableLimitQuotientDependent
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower_full
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower_full
#check SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower_general
#print axioms SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower_general
#check SixBirdsQGGR.Process.AffineCalibration.stage
#print axioms SixBirdsQGGR.Process.AffineCalibration.stage
#check SixBirdsQGGR.Process.AffineCalibration.compare
#print axioms SixBirdsQGGR.Process.AffineCalibration.compare
#check SixBirdsQGGR.Process.AffineCalibration.readout
#print axioms SixBirdsQGGR.Process.AffineCalibration.readout
#check SixBirdsQGGR.Process.AffineCalibration.compare_self
#print axioms SixBirdsQGGR.Process.AffineCalibration.compare_self
#check SixBirdsQGGR.Process.AffineCalibration.compare_comp
#print axioms SixBirdsQGGR.Process.AffineCalibration.compare_comp
#check SixBirdsQGGR.Process.AffineCalibration.projection_coherent
#print axioms SixBirdsQGGR.Process.AffineCalibration.projection_coherent
#check SixBirdsQGGR.Process.AffineCalibration.readout_coherent
#print axioms SixBirdsQGGR.Process.AffineCalibration.readout_coherent
#check SixBirdsQGGR.Process.AffineCalibration.calibrated_return
#print axioms SixBirdsQGGR.Process.AffineCalibration.calibrated_return
#check SixBirdsQGGR.Process.AffineCalibration.raw_residual
#print axioms SixBirdsQGGR.Process.AffineCalibration.raw_residual
#check SixBirdsQGGR.Process.AffineCalibration.reconstruct_from_observed_stage
#print axioms SixBirdsQGGR.Process.AffineCalibration.reconstruct_from_observed_stage
#check SixBirdsQGGR.Process.AffineCalibration.coefficient
#print axioms SixBirdsQGGR.Process.AffineCalibration.coefficient
#check SixBirdsQGGR.Process.AffineCalibration.coefficient_zero
#print axioms SixBirdsQGGR.Process.AffineCalibration.coefficient_zero
#check SixBirdsQGGR.Process.AffineCalibration.coefficient_pos
#print axioms SixBirdsQGGR.Process.AffineCalibration.coefficient_pos
#check SixBirdsQGGR.Process.AffineCalibration.coefficient_tendsto
#print axioms SixBirdsQGGR.Process.AffineCalibration.coefficient_tendsto
#check SixBirdsQGGR.Process.AffineCalibration.residual_norm
#print axioms SixBirdsQGGR.Process.AffineCalibration.residual_norm
#check SixBirdsQGGR.Process.AffineCalibration.residual_norm_tendsto
#print axioms SixBirdsQGGR.Process.AffineCalibration.residual_norm_tendsto
#check SixBirdsQGGR.Process.AffineCalibration.stages_tendsto
#print axioms SixBirdsQGGR.Process.AffineCalibration.stages_tendsto
#check SixBirdsQGGR.Process.AffineCalibration.compareLE
#print axioms SixBirdsQGGR.Process.AffineCalibration.compareLE
#check SixBirdsQGGR.Process.AffineCalibration.paper_tower_coherent
#print axioms SixBirdsQGGR.Process.AffineCalibration.paper_tower_coherent
#check SixBirdsQGGR.Process.AffineCalibration.paper_projection_coherent
#print axioms SixBirdsQGGR.Process.AffineCalibration.paper_projection_coherent
#check SixBirdsQGGR.Process.AffineCalibration.paper_readout_coherent
#print axioms SixBirdsQGGR.Process.AffineCalibration.paper_readout_coherent
#check SixBirdsQGGR.Process.AffineCalibration.coherent_readouts_equal
#print axioms SixBirdsQGGR.Process.AffineCalibration.coherent_readouts_equal

/-! SOURCE audit requests only. No command below was executed by the author.
Root alone can authorize an independently reviewed, isolated NEW source check.
Never use this file as a reason to rebuild the sealed P1282 component. -/
open SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower

#check nativeReadout
#check velocity
#check sectorBlock_blend
#check sectorWeight_blend
#check conditionalComb_blend
#check sectorWeight_dephase
#check conditionalComb_dephase
#check controlReadout_add
#check controlReadout_real_smul
#check native_blend_affine
#check native_stage_affine
#check native_flow_affine
#check native_quantum_constant
#check native_quantum_velocity_zero
#check zero_stratum
#check present_stratum
#check velocity_switch
#check velocity_norm_le_one
#check native_tail_exact
#check native_tail_bound
#check native_stages_converge
#check all_density_native_tail
#check native_flow_eq_affineExp
#check native_clock_analytic
#check native_clock_iteratedDeriv
#check native_clock_derivative_bound
#check Seed
#check seedOf
#check stage_valid
#check target
#check Stage
#check projection
#check stage_generated
#check compare
#check stageReadout
#check compare_self
#check compare_comp
#check projection_coherent
#check readout_coherent
#check calibrated_return
#check stages_nonsingleton
#check Endpoint
#check endpointQuotient
#check endpointReadout
#check endpoint_surjective
#check endpoint_fibers
#check target_fiber_constant
#check original_native_full_return
#check native_endpoint_formula
#check nativeReadout_point
#check Test
#check evaluate
#check identity_protocol
#check protocol_exact_on_law
#check testDepth
#check covers
#check finite_test_coverage
#check residual
#check Vanishes
#check residual_vanishes
#check fixed_law_F43
#check endpoint_readout_unique

#print axioms nativeReadout
#print axioms velocity
#print axioms sectorBlock_blend
#print axioms sectorWeight_blend
#print axioms conditionalComb_blend
#print axioms sectorWeight_dephase
#print axioms conditionalComb_dephase
#print axioms controlReadout_add
#print axioms controlReadout_real_smul
#print axioms native_blend_affine
#print axioms native_stage_affine
#print axioms native_flow_affine
#print axioms native_quantum_constant
#print axioms native_quantum_velocity_zero
#print axioms zero_stratum
#print axioms present_stratum
#print axioms velocity_switch
#print axioms velocity_norm_le_one
#print axioms native_tail_exact
#print axioms native_tail_bound
#print axioms native_stages_converge
#print axioms all_density_native_tail
#print axioms native_flow_eq_affineExp
#print axioms native_clock_analytic
#print axioms native_clock_iteratedDeriv
#print axioms native_clock_derivative_bound
#print axioms Seed
#print axioms seedOf
#print axioms stage_valid
#print axioms target
#print axioms Stage
#print axioms projection
#print axioms stage_generated
#print axioms compare
#print axioms stageReadout
#print axioms compare_self
#print axioms compare_comp
#print axioms projection_coherent
#print axioms readout_coherent
#print axioms calibrated_return
#print axioms stages_nonsingleton
#print axioms Endpoint
#print axioms endpointQuotient
#print axioms endpointReadout
#print axioms endpoint_surjective
#print axioms endpoint_fibers
#print axioms target_fiber_constant
#print axioms original_native_full_return
#print axioms native_endpoint_formula
#print axioms nativeReadout_point
#print axioms Test
#print axioms evaluate
#print axioms identity_protocol
#print axioms protocol_exact_on_law
#print axioms testDepth
#print axioms covers
#print axioms finite_test_coverage
#print axioms residual
#print axioms Vanishes
#print axioms residual_vanishes
#print axioms fixed_law_F43
#print axioms endpoint_readout_unique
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

-- P1337 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.C1NativeFixedLawF43 do
    throwError "P1337 unexpected main module {env.mainModule}"
  let schema := "P1337_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #[
    "SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.",
    "SixBirdsQGGR.Process.AffineCalibration.",
    "SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.TowerCoherent, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ProjectionCoherent, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.StableLimitQuotient, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperCofinal, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperTowerCoherent, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperProjectionCoherent, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStageReadoutCompatible, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStageReadoutCoherent, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperLimitTargetFiberConstant, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperLimitReadoutCompatible, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStableLimitQuotient, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.UniformTargetDescent, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.BudgetedContinuum, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PointwiseContinuum, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.WeakContinuum, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.RenormalizedContinuum, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ProbabilisticContinuum, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumLayer, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetDescends, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetObstruction, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumTargetObstructionEmpty, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsDescends, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsObstruction, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumDynamicsObstructionEmpty, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.StaticContinuumOnly, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumStatus, "INDUCTIVE"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.ContinuumStatusHolds, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.stable_limit_quotient_iff_gates, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.uniform_target_descent_iff_residual_vanishes, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_target_descends_iff_no_obstruction, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_dynamics_descends_iff_no_obstruction, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_layer_iff_stable_and_uniform, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_emergence, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_emergence_paper_criterion, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_from_coherent_tower, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.PaperStableLimitQuotientDependent, "DEFINITION"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower_full, "THEOREM"),
    (`SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.ContinuumEmergence.continuum_limit_readout_dependent_tower_general, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.stage, "DEFINITION"),
    (`SixBirdsQGGR.Process.AffineCalibration.compare, "DEFINITION"),
    (`SixBirdsQGGR.Process.AffineCalibration.readout, "DEFINITION"),
    (`SixBirdsQGGR.Process.AffineCalibration.compare_self, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.compare_comp, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.projection_coherent, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.readout_coherent, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.calibrated_return, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.raw_residual, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.reconstruct_from_observed_stage, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.coefficient, "DEFINITION"),
    (`SixBirdsQGGR.Process.AffineCalibration.coefficient_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.coefficient_pos, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.coefficient_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.residual_norm, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.residual_norm_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.stages_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.compareLE, "DEFINITION"),
    (`SixBirdsQGGR.Process.AffineCalibration.paper_tower_coherent, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.paper_projection_coherent, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.paper_readout_coherent, "THEOREM"),
    (`SixBirdsQGGR.Process.AffineCalibration.coherent_readouts_equal, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.nativeReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.velocity, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.sectorBlock_blend, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.sectorWeight_blend, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.conditionalComb_blend, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.sectorWeight_dephase, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.conditionalComb_dephase, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.controlReadout_add, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.controlReadout_real_smul, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_blend_affine, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_stage_affine, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_flow_affine, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_quantum_constant, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_quantum_velocity_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.zero_stratum, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.present_stratum, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.velocity_switch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.velocity_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_tail_exact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_tail_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_stages_converge, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.all_density_native_tail, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_flow_eq_affineExp, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_clock_analytic, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_clock_iteratedDeriv, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_clock_derivative_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.Seed, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.seedOf, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.stage_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.target, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.Stage, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.projection, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.stage_generated, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.compare, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.stageReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.compare_self, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.compare_comp, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.projection_coherent, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.readout_coherent, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.calibrated_return, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.stages_nonsingleton, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.Endpoint, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.endpointQuotient, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.endpointReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.endpoint_surjective, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.endpoint_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.target_fiber_constant, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.original_native_full_return, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.native_endpoint_formula, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.nativeReadout_point, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.Test, "INDUCTIVE"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.evaluate, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.identity_protocol, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.protocol_exact_on_law, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.testDepth, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.covers, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.finite_test_coverage, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.residual, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.Vanishes, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.residual_vanishes, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.fixed_law_F43, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower.endpoint_readout_unique, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let render := fun (e : Expr) (explicit : Bool) => Lean.Elab.Command.liftTermElabM do
    withOptions (fun opts => opts.setBool `pp.explicit explicit) do
      let rendered ← Lean.PrettyPrinter.ppExprWithInfos e
      let mut omissions : Array String := #[]
      for (_, entry) in rendered.infos.toList do
        if let .ofDelabTermInfo item := entry then
          if !item.explicit then
            if let some reason := item.docString? then omissions := omissions.push reason
      pure (rendered.fmt.pretty, omissions)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue strictOmissions : Bool) => do
    let (fullType, fullOmissions) ← render info.type true
    let (compactType, compactOmissions) ← render info.type false
    if strictOmissions then
      unless (fullOmissions ++ compactOmissions).all
          (· == "Proof omitted (see option `pp.proofs`).") do
        throwError "substantive printer omission {n}"
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson n.toString),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map Name.toString)),
      ("full_type",toJson fullType),("compact_type",toJson compactType),
      ("full_view_proof_omissions",toJson fullOmissions),
      ("compact_view_proof_omissions",toJson compactOmissions),
      ("raw_type",rawType info.type),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson observedEnv.mainModule.toString),
      ("module_idx_none",toJson (observedEnv.getModuleIdxFor? n).isNone),
      ("checked_declaration",toJson (observedEnv.checked.get.find? n).isSome),
      ("type_is_prop",toJson typeIsProp),
      ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]
  let snapshot := env.constants.toList
  let localNames := snapshot.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let mut scientific : Array Name := #[]
  let mut privateScientific : Array Name := #[]
  let mut external : Array (Name × ConstantInfo) := #[]
  for (n, info) in snapshot do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => (privateToUserName n).toString.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  logInfo m!"P1337_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1337_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1337_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1337_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1337_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1337 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1337_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1337_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  -- Every external name has now received raw/type/value/metadata/dependency attempts.
  for (n, _) in external do
    errors := errors.push s!"unreviewed external local {n}"
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1337 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1337_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false true
    logInfo m!"P1337_PRIVATE:{(Json.mkObj (common ++ [
      ("user_name",toJson (privateToUserName n).toString)])).compress}"
  let action : Lean.CollectAxioms.M Unit := do
    roots.forM Lean.CollectAxioms.collect
    privateScientific.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1337_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1337_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1337_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1337_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1337_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1337_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1337_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1337_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1337_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1337_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

