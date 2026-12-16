import SixBirdsQGGR.Join.Siblings
import SixBirdsQGGR.Join.PackageSemantics
import SixBirdsQGGR.Process.Parents
import SixBirdsQGGR.Verdict.OriginalTOPlusCore
import SixBirdsQGGR.Completion.TransportSource
import SixBirdsQGGR.Completion.OrderPreparationRange

/-! Route R2 (`ROUTE-EXT-CROSSED-APPARATUS`), Module 1:
Generic crossed-rectangle construction from independent sources and opposite
splits, calibrated `2x2` crossed seed grid on the single buffered model
`crossedModel = Gravity.delayed OriginalTOPlusCore.model`, and non-vacuous
intervention-sensitivity falsifiers (generic cross-leakage exclusion of
`JoinPredicate`, concrete leaky `SourcePlan` witnesses in both directions, and
the coherent-only restricted-domain witness `Assay.Capability.fixed crossedModel`). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Completion

/-- A crossed `2x2` grid on `(qA, qB)`: four equalities along rows/columns and
strict separation along both axes. -/
def CrossedGrid {J A B : Type} (qA : J → A) (qB : J → B) (j00 j01 j10 j11 : J) : Prop :=
  qA j00 = qA j01 ∧ qA j10 = qA j11 ∧
  qB j00 = qB j10 ∧ qB j01 = qB j11 ∧
  qA j00 ≠ qA j10 ∧ qB j00 ≠ qB j01

/-- Generic crossed-rectangle construction: independent preparation sources plus
opposite directional splits yield a crossed `2x2` rectangle in the source plan. -/
theorem crossedGrid_of_independent_splits {J A B P Q Z : Type}
    (s : SourcePlan J A B P Q Z) (qA : J → A) (qB : J → B)
    (hind : s.Independent qA qB)
    (hSplitA : SplitPair qA qB) (hSplitB : SplitPair qB qA) :
    ∃ (a0 a1 : P) (b0 b1 : Q) (z : Z),
      CrossedGrid qA qB
        (s.prepare a0 b0 z) (s.prepare a0 b1 z)
        (s.prepare a1 b0 z) (s.prepare a1 b1 z) := by
  rcases hSplitA with ⟨jA, kA, _, hBne⟩
  rcases hSplitB with ⟨jB, kB, _, hAne⟩
  rcases hind.1 jA with ⟨⟨a', b0, z0⟩, hjA⟩
  rcases hind.1 kA with ⟨⟨a'', b1, z1⟩, hkA⟩
  rcases hind.1 jB with ⟨⟨a0, b', z2⟩, hjB⟩
  rcases hind.1 kB with ⟨⟨a1, b'', z3⟩, hkB⟩
  have hreadB : s.readB b0 ≠ s.readB b1 := by
    intro h
    apply hBne
    rw [← hjA, ← hkA, hind.2.2, hind.2.2, h]
  have hreadA : s.readA a0 ≠ s.readA a1 := by
    intro h
    apply hAne
    rw [← hjB, ← hkB, hind.2.1, hind.2.1, h]
  refine ⟨a0, a1, b0, b1, z0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hind.2.1 a0 b0 z0).trans (hind.2.1 a0 b1 z0).symm
  · exact (hind.2.1 a1 b0 z0).trans (hind.2.1 a1 b1 z0).symm
  · exact (hind.2.2 a0 b0 z0).trans (hind.2.2 a1 b0 z0).symm
  · exact (hind.2.2 a0 b1 z0).trans (hind.2.2 a1 b1 z0).symm
  · rw [hind.2.1, hind.2.1]; exact hreadA
  · rw [hind.2.2, hind.2.2]; exact hreadB

/-- Any crossed `2x2` grid directly supplies both opposite directional splits. -/
theorem opposite_splits_of_crossedGrid {J A B : Type} {qA : J → A} {qB : J → B}
    {j00 j01 j10 j11 : J} (hg : CrossedGrid qA qB j00 j01 j10 j11) :
    SplitPair qA qB ∧ SplitPair qB qA :=
  ⟨⟨j00, j01, hg.1, hg.2.2.2.2.2⟩, ⟨j00, j10, hg.2.2.1, hg.2.2.2.2.1⟩⟩

/-- Principal single buffered crossed apparatus `m_* = Gravity.delayed OriginalTOPlusCore.model`. -/
def crossedModel : Model := Gravity.delayed OriginalTOPlusCore.model

/-- Intended fully determined non-direct row `r_* = (+, seqAGBG, +, +, -, gpt)`. -/
def crossedRow : Row := ⟨.pos, .seqAGBG, .pos, .pos, .neg, .gpt⟩

theorem crossedModel_core : crossedModel.core = OriginalTOPlusCore.core := rfl
theorem crossedModel_contextCount : crossedModel.contextCount = 0 := rfl

theorem crossedModel_context_nil (v : List (Fin crossedModel.contextCount)) : v = [] := by
  cases v with
  | nil => rfl
  | cons x _ => exact Fin.elim0 x

theorem crossedModel_quantum (j : State crossedModel) :
    quantum crossedModel j = quantum OriginalTOPlusCore.model j := rfl

theorem crossedModel_geometry (j : State crossedModel) :
    geometry crossedModel j = geometry OriginalTOPlusCore.model j := rfl

theorem crossedModel_comparison (j : State crossedModel) :
    comparison crossedModel j = comparison OriginalTOPlusCore.model j := rfl

theorem crossedModel_source_independence :
    (sourcePlan crossedModel).Independent (quantum crossedModel) (geometry crossedModel) :=
  OriginalTOPlusCore.actual_source_independence

/-- Calibrated quantum seed `a_0`: separable `|++⟩` matter with target `|0⟩`. -/
def seedQ0 : QuantumSeed crossedModel :=
  ⟨⟨Classification.productInput, trivial⟩,
    ⟨⟨Parents.basisTarget 0, Parents.basisTarget_normalized 0⟩, trivial⟩⟩

/-- Calibrated quantum seed `a_1`: separable `|++⟩` matter with target `|1⟩`. -/
def seedQ1 : QuantumSeed crossedModel :=
  ⟨⟨Classification.productInput, trivial⟩,
    ⟨⟨Parents.basisTarget 1, Parents.basisTarget_normalized 1⟩, trivial⟩⟩

private theorem diagonalMix_allowedMediator (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    allowedMediator crossedModel (Parents.diagonalMix p h0.le h1.le) := by
  refine ⟨trivial, trivial, ?_⟩
  intro _ c
  change 0 < ((FrozenCarrier.orderControl OriginalTOPlusCore.core
    {OriginalTOPlusCore.model.point with mediator := Parents.diagonalMix p h0.le h1.le}).matrix c c).re
  rw [OriginalTOPlusCore.control_matrix, Parents.diagonalMix_diag]
  fin_cases c
  · simp [h0]
  · simp
    linarith

/-- Calibrated geometry seed `b_0`: diagonal sector weights `(1/3, 2/3)`. -/
def seedG0 : GeometrySeed crossedModel :=
  ⟨Parents.diagonalMix (1/3) (by norm_num) (by norm_num),
    diagonalMix_allowedMediator (1/3) (by norm_num) (by norm_num)⟩

/-- Calibrated geometry seed `b_1`: diagonal sector weights `(2/3, 1/3)`. -/
def seedG1 : GeometrySeed crossedModel :=
  ⟨Parents.diagonalMix (2/3) (by norm_num) (by norm_num),
    diagonalMix_allowedMediator (2/3) (by norm_num) (by norm_num)⟩

/-- The `2x2` crossed grid points `j_{ij} = sourcePlan(m_*).prepare(a_i, b_j, ())`. -/
def gridPoint (i j : Bool) : State crossedModel :=
  (sourcePlan crossedModel).prepare (if i then seedQ1 else seedQ0) (if j then seedG1 else seedG0) ()

theorem gridPoint_sectorWeight (i j : Bool) (c : Qubit) :
    (geometry crossedModel (gridPoint i j)).2.1 c =
      if c = 0 then (if j then ((2/3 : ℝ) : ℂ) else ((1/3 : ℝ) : ℂ))
      else (if j then (1 - ((2/3 : ℝ) : ℂ)) else (1 - ((1/3 : ℝ) : ℂ))) := by
  have hprep : (gridPoint i j).val.2 =
      switch (if i then Parents.basisTarget 1 else Parents.basisTarget 0)
        (if j then seedG1.val.matrix else seedG0.val.matrix) := by
    change switch _ (FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix = _
    rw [OriginalTOPlusCore.control_matrix]
    cases i <;> cases j <;> rfl
  change sectorWeight (gridPoint i j).val.2 c = _
  rw [hprep]
  have hnorm : Normalized (if i then Parents.basisTarget 1 else Parents.basisTarget 0) := by
    cases i
    · exact Parents.basisTarget_normalized 0
    · exact Parents.basisTarget_normalized 1
  rw [sectorWeight_switch _ hnorm]
  cases j
  · simp [seedG0, Parents.diagonalMix_diag]
  · simp [seedG1, Parents.diagonalMix_diag]

theorem gridPoint_condComb (i j : Bool) (c : Qubit) :
    (quantum crossedModel (gridPoint i j)).2.1 c =
      branch (if i then Parents.basisTarget 1 else Parents.basisTarget 0) c := by
  have hprep : (gridPoint i j).val.2 =
      switch (if i then Parents.basisTarget 1 else Parents.basisTarget 0)
        (if j then seedG1.val.matrix else seedG0.val.matrix) := by
    change switch _ (FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix = _
    rw [OriginalTOPlusCore.control_matrix]
    cases i <;> cases j <;> rfl
  change conditionalComb (gridPoint i j).val.2 c = _
  rw [hprep]
  have hnorm : Normalized (if i then Parents.basisTarget 1 else Parents.basisTarget 0) := by
    cases i
    · exact Parents.basisTarget_normalized 0
    · exact Parents.basisTarget_normalized 1
  have hnz : (if j then seedG1.val.matrix else seedG0.val.matrix) c c ≠ 0 := by
    cases j
    · exact Parents.diagonalMix_nonzero (1/3) (by norm_num) (by norm_num) c
    · exact Parents.diagonalMix_nonzero (2/3) (by norm_num) (by norm_num) c
  exact conditionalComb_switch_nonzero _ hnorm _ c hnz

theorem gridPoint_weight_gap :
    |((geometry crossedModel (gridPoint false false)).2.1 0).re -
      ((geometry crossedModel (gridPoint false true)).2.1 0).re| = (1/3 : ℝ) := by
  rw [gridPoint_sectorWeight, gridPoint_sectorWeight]
  norm_num

theorem gridPoint_target_contrast :
    (quantum crossedModel (gridPoint false false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0) = 1 ∧
    (quantum crossedModel (gridPoint true false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0) = 0 := by
  rw [gridPoint_condComb, gridPoint_condComb]
  simp [branch, switch_entry, sectorDensity, amplitude, gamma, Parents.basisTarget]

/-- Full `2x2` crossed grid theorem on `crossedModel`: all 4 equalities and both
strict differences hold simultaneously on the calibrated `(target, weight)` square. -/
theorem crossedModel_grid :
    CrossedGrid (quantum crossedModel) (geometry crossedModel)
      (gridPoint false false) (gridPoint false true)
      (gridPoint true false) (gridPoint true true) := by
  have hind := crossedModel_source_independence
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hind.2.1 seedQ0 seedG0 ()).trans (hind.2.1 seedQ0 seedG1 ()).symm
  · exact (hind.2.1 seedQ1 seedG0 ()).trans (hind.2.1 seedQ1 seedG1 ()).symm
  · exact (hind.2.2 seedQ0 seedG0 ()).trans (hind.2.2 seedQ1 seedG0 ()).symm
  · exact (hind.2.2 seedQ0 seedG1 ()).trans (hind.2.2 seedQ1 seedG1 ()).symm
  · intro h
    have he := congrArg (fun x : QValue => x.2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)) h
    dsimp only at he
    rw [gridPoint_target_contrast.1, gridPoint_target_contrast.2] at he
    norm_num at he
  · intro h
    have he := congrArg (fun x : GValue crossedModel => x.2.1 0) h
    dsimp only at he
    rw [gridPoint_sectorWeight, gridPoint_sectorWeight] at he
    simp only [ite_true, Bool.false_eq_true, ite_false] at he
    have hr := congrArg Complex.re he
    norm_num at hr

/-- Generic cross-leakage falsifier (for ANY model `m`): any detected violation
of either source-independence equation excludes `SourcePlan.Independent` and
excludes the frozen `JoinPredicate m`. -/
theorem not_joinPredicate_of_cross_leakage (m : Model)
    (hLeak :
      (∃ (a : QuantumSeed m) (b b' : GeometrySeed m) (u u' : Unit),
        quantum m ((sourcePlan m).prepare a b u) ≠ quantum m ((sourcePlan m).prepare a b' u')) ∨
      (∃ (a a' : QuantumSeed m) (b : GeometrySeed m) (u u' : Unit),
        geometry m ((sourcePlan m).prepare a b u) ≠ geometry m ((sourcePlan m).prepare a' b u'))) :
    ¬ (sourcePlan m).Independent (quantum m) (geometry m) ∧ ¬ JoinPredicate m := by
  have hnotInd : ¬ (sourcePlan m).Independent (quantum m) (geometry m) := by
    intro hind
    rcases hLeak with ⟨a, b, b', u, u', hne⟩ | ⟨a, a', b, u, u', hne⟩
    · exact hne ((hind.2.1 a b u).trans (hind.2.1 a b' u').symm)
    · exact hne ((hind.2.2 a b u).trans (hind.2.2 a' b u').symm)
  refine ⟨hnotInd, ?_⟩
  rintro ⟨_, a, d, hmatch, _, _, _, _, hsrc, _, _, _, _, _, _, _, _, hcert⟩
  have hqA : d.package.qA = quantum m := by
    change d.package.laws.observeA ∘ d.package.laws.interpretA = quantum m
    rw [hmatch.1, hmatch.2.2.1]
    rfl
  have hqB : d.package.qB = geometry m := by
    change d.package.laws.observeB ∘ d.package.laws.interpretB = geometry m
    rw [hmatch.2.1, hmatch.2.2.2.1]
    rfl
  have hind : (sourcePlan m).Independent (quantum m) (geometry m) := by
    rw [← hsrc, ← hqA, ← hqB]
    exact hcert.2.2.1
  exact hnotInd hind

/-- Concrete modified `SourcePlan` with `Q -> G` cross-leakage: selecting target
`|1⟩` (where `ψ 0 = 0`) leaks into the geometry seed by overriding `b` to `seedG1`. -/
def leakyGSourcePlan :
    SourcePlan (State crossedModel) QValue (GValue crossedModel)
      (QuantumSeed crossedModel) (GeometrySeed crossedModel) Unit where
  prepare a b u :=
    (sourcePlan crossedModel).prepare a (if a.2.val.val 0 = 0 then seedG1 else b) u
  readA := (sourcePlan crossedModel).readA
  readB := (sourcePlan crossedModel).readB

theorem leakyGSourcePlan_breaks_independence :
    geometry crossedModel (leakyGSourcePlan.prepare seedQ0 seedG0 ()) ≠
      geometry crossedModel (leakyGSourcePlan.prepare seedQ1 seedG0 ()) ∧
    ¬ leakyGSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) ∧
    ¬ ({ OriginalTOPlusCore.JoinReturn.strictData with sources := leakyGSourcePlan } :
        StrictData crossedModel).Certificate := by
  have h0 : leakyGSourcePlan.prepare seedQ0 seedG0 () = gridPoint false false := by
    simp [leakyGSourcePlan, seedQ0, Parents.basisTarget, gridPoint]
  have h1 : leakyGSourcePlan.prepare seedQ1 seedG0 () = gridPoint true true := by
    simp [leakyGSourcePlan, seedQ1, Parents.basisTarget, gridPoint]
  have hne : geometry crossedModel (leakyGSourcePlan.prepare seedQ0 seedG0 ()) ≠
      geometry crossedModel (leakyGSourcePlan.prepare seedQ1 seedG0 ()) := by
    rw [h0, h1]
    intro heq
    exact crossedModel_grid.2.2.2.2.2 (heq.trans crossedModel_grid.2.2.2.1.symm)
  have hnotInd : ¬ leakyGSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) := by
    intro hind
    exact hne ((hind.2.2 seedQ0 seedG0 ()).trans (hind.2.2 seedQ1 seedG0 ()).symm)
  refine ⟨hne, hnotInd, ?_⟩
  exact StrictPackageData.source_failure_not_certificate _ hnotInd

/-- Concrete index `0` in `Fin crossedModel.core.mediatorSize`. -/
def medZero : Fin crossedModel.core.mediatorSize := ⟨0, by change 0 < 2; decide⟩

/-- Concrete modified `SourcePlan` with `G -> Q` cross-leakage: selecting
weight `2/3` leaks into the quantum seed by overriding `a` to `seedQ1`. -/
def leakyQSourcePlan :
    SourcePlan (State crossedModel) QValue (GValue crossedModel)
      (QuantumSeed crossedModel) (GeometrySeed crossedModel) Unit where
  prepare a b u :=
    (sourcePlan crossedModel).prepare
      (if (b.val.matrix medZero medZero).re = (2/3 : ℝ) then seedQ1 else a) b u
  readA := (sourcePlan crossedModel).readA
  readB := (sourcePlan crossedModel).readB

theorem leakyQSourcePlan_breaks_independence :
    quantum crossedModel (leakyQSourcePlan.prepare seedQ0 seedG0 ()) ≠
      quantum crossedModel (leakyQSourcePlan.prepare seedQ0 seedG1 ()) ∧
    ¬ leakyQSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) ∧
    ¬ ({ OriginalTOPlusCore.JoinReturn.strictData with sources := leakyQSourcePlan } :
        StrictData crossedModel).Certificate := by
  have h0 : leakyQSourcePlan.prepare seedQ0 seedG0 () = gridPoint false false := by
    have hneq : (seedG0.val.matrix medZero medZero).re ≠ (2/3 : ℝ) := by
      change ((Parents.diagonalMix (1/3) (by norm_num) (by norm_num)).matrix (0 : Qubit) (0 : Qubit)).re ≠ (2/3 : ℝ)
      rw [Parents.diagonalMix_diag]
      norm_num
    simp [leakyQSourcePlan, hneq, gridPoint]
  have h1 : leakyQSourcePlan.prepare seedQ0 seedG1 () = gridPoint true true := by
    have heq : (seedG1.val.matrix medZero medZero).re = (2/3 : ℝ) := by
      change ((Parents.diagonalMix (2/3) (by norm_num) (by norm_num)).matrix (0 : Qubit) (0 : Qubit)).re = (2/3 : ℝ)
      rw [Parents.diagonalMix_diag]
      norm_num
    simp [leakyQSourcePlan, heq, gridPoint]
  have hne : quantum crossedModel (leakyQSourcePlan.prepare seedQ0 seedG0 ()) ≠
      quantum crossedModel (leakyQSourcePlan.prepare seedQ0 seedG1 ()) := by
    rw [h0, h1]
    intro heq
    exact crossedModel_grid.2.2.2.2.1 (heq.trans crossedModel_grid.2.1.symm)
  have hnotInd : ¬ leakyQSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) := by
    intro hind
    exact hne ((hind.2.1 seedQ0 seedG0 ()).trans (hind.2.1 seedQ0 seedG1 ()).symm)
  refine ⟨hne, hnotInd, ?_⟩
  exact StrictPackageData.source_failure_not_certificate _ hnotInd

/-- Coherence of the observed mediator point on `crossedModel`. -/
theorem crossedModel_coherent : Assay.Capability.Coherent crossedModel := by
  unfold Assay.Capability.Coherent
  change diagonalControl (FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix ≠
    (FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix
  rw [OriginalTOPlusCore.control_matrix]
  intro h
  have hn := congrFun (congrFun h 0) 1
  change Matrix.diagonal (fun i => WitnessModel.control.matrix i i) 0 1 =
    WitnessModel.control.matrix 0 1 at hn
  rw [Matrix.diagonal_apply_ne _ (by decide), WitnessModel.control_entry] at hn
  norm_num at hn

/-- Restricted-domain witness `fixed crossedModel` breaks preparation reachability
(`CanDephase`) and all non-foreclosure semantic certificates. -/
theorem fixed_crossedModel_obstruction :
    ¬ Assay.Capability.CanDephase (Assay.Capability.fixed crossedModel) ∧
    (∀ (q : Row) (ell : Label),
      certificate q ell (Assay.Capability.fixed crossedModel) ↔
        ell = .foreclosure ∧ q.mechanism = .direct) ∧
    ¬ JoinPredicate (Assay.Capability.fixed crossedModel) := by
  have hobs := Assay.Capability.fixed_obstruction crossedModel crossedModel_coherent
  have hadm : admitted OriginalTOPlusCore.row crossedModel := by
    obtain ⟨h1, h2, h3, h4⟩ := OriginalTOPlusCore.actual_admitted
    refine ⟨h1, h2, h3, fun q hq => ?_⟩
    cases q <;> exact h4 _ hq
  have hlab := Assay.Capability.fixed_labels OriginalTOPlusCore.row
  have hlab' : ∀ (q : Row) (ell : Label),
      certificate q ell (Assay.Capability.fixed crossedModel) ↔
        ell = .foreclosure ∧ q.mechanism = .direct :=
    fun q ell => hlab q crossedModel hadm crossedModel_coherent ell
  have hnoJ : ¬ JoinPredicate (Assay.Capability.fixed crossedModel) := by
    intro hj
    have hc := (hlab' crossedRow .join).mp hj
    cases hc.1
  exact ⟨hobs, hlab', hnoJ⟩

end SixBirdsQGGR.Completion.Ext
