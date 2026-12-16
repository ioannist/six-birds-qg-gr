import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.OriginalStrictWitness.FullStrictLanding
import SixBirdsQGGR.Join.Blindness

/-! SOURCE ONLY. Six same-data signed-process SAU fields, derived from the
original positive nominal task and its complete calibrated native assay.
No TangentEnergy import, positivity requirement on the signed answer,
root-composite necessity application, or full L7 completion is asserted. -/
noncomputable section
open scoped BigOperators ComplexOrder

namespace SixBirdsQGGR.Process.SignedSAU
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal

abbrev Carrier := PositiveCarrier
abbrev Lower := QuantumTable × (Qubit → ℝ) × Schedule
abbrev Promoted := CMatrix Wire Wire

def lowerView (n : Carrier) : Lower :=
  (quantumParent n,geometryParent n,Nominal.Join.schedule n)

def task (n : Carrier) : ℝ := Nominal.Join.witness n

def operatorReadout (A : Promoted) (n : Carrier) : ℝ :=
  (Matrix.trace (A * (positiveRepresent n).val)).re

def witnessOperator : Promoted := WitnessModel.witness

/-- This is the actual finite tomography coefficient rule, before a task return
is proved. Arbitrary operators need not satisfy our audited return predicate. -/
def operatorScore (A : Promoted) (r : ProductFrame.Settings) (a b f : Qubit) : ℝ :=
  if (a,b,f) = (0,0,0) then 8 * (ProductFrame.coefficient A r).re else 0

/-- Answer data are finite score/mass tables. No desired equality, acceptance
or audit proof is stored in the data. The carrier parameter is the actual source. -/
structure Answer where
  score : ProductFrame.Settings → Qubit → Qubit → Qubit → ℝ
  mass : Carrier → ProductFrame.Settings → Qubit → Qubit → Qubit → ℝ

def expectation (a : Answer) (n : Carrier) : ℝ :=
  ∑ r : ProductFrame.Settings, ∑ x : Qubit, ∑ y : Qubit, ∑ f : Qubit,
    a.score r x y f * a.mass n r x y f

abbrev Expression := Promoted × Answer

def expression (A : Promoted) : Expression :=
  (A,⟨operatorScore A,OriginalStrictWitness.contextMass⟩)

def actualAnswer : Answer :=
  ⟨WitnessMeasurement.outcomeWeight,OriginalStrictWitness.contextMass⟩

/-- A raw expression return includes the independently proved operator trace
law, in addition to equality with the returned finite assay data. -/
def RawReturn (e : Expression) (a : Answer) : Prop :=
  a = e.2 ∧ ∀ n, expectation a n = operatorReadout e.1 n

structure Profile where
  q : Carrier → Lower
  target : Carrier → ℝ
  tolerance : ℝ

def profile (ε : ℝ) : Profile := ⟨lowerView,task,ε⟩

def candidateDefect (P : Profile) (g : Lower → ℝ) (n : Carrier) : ℝ :=
  |P.target n - g (P.q n)|

def answerDefect (P : Profile) (a : Answer) (n : Carrier) : ℝ :=
  |P.target n - expectation a n|

def Passes (P : Profile) (d : Carrier → ℝ) : Prop := ∀ n, d n ≤ P.tolerance

def CandidatePasses (P : Profile) (g : Lower → ℝ) : Prop :=
  Passes P (candidateDefect P g)

def AnswerPasses (P : Profile) (a : Answer) : Prop := Passes P (answerDefect P a)
def Saturated (P : Profile) : Prop := ∀ g : Lower → ℝ, ¬ CandidatePasses P g

/-- Data-only bridge selecting its promoted operator. Its view, expression,
representability and semantic audit are separately defined, not assumed fields. -/
structure Bridge where
  resource : Promoted

def witnessBridge : Bridge := ⟨witnessOperator⟩
def promotedView (B : Bridge) : Carrier → ℝ := operatorReadout B.resource

def LowerRepresentable (P : Profile) (B : Bridge) : Prop :=
  ∃ g : Lower → ℝ, ∀ n, promotedView B n = g (P.q n)

def Strict (P : Profile) (B : Bridge) : Prop :=
  ∃ n m : Carrier, P.q n = P.q m ∧ promotedView B n ≠ promotedView B m

/-- Scope registers restrict claims. They do not prove source preparation,
normalization, measurement return, or payment: SourceAudit/OperationalAudit do. -/
def madeClaims : Finset String :=
  {"original signed return","original q gap-two predictor bound","complete trusted contexts","compiled call budget"}
def availableClaims : Finset String := madeClaims
def permittedClaims : Finset String := madeClaims
def nonclaims : Finset String :=
  {"arbitrary unknown instruments","empirical validation","physical payment receipt",
    "all boundary tangents","arbitrary energy transport","physical minimum repair","full L7"}
def usedSources : Finset String :=
  {"native source construction","declared calibrated operators","complete native protocol",
    "exact trace theorem","compiled debit ledger","Six Birds six-field definitions"}
def declaredSources : Finset String := usedSources

def ScopeAudit : Prop :=
  madeClaims ⊆ availableClaims ∧ madeClaims ⊆ permittedClaims ∧
    Disjoint permittedClaims nonclaims ∧ usedSources ⊆ declaredSources ∧
    "empirical validation" ∉ usedSources ∧ "physical payment receipt" ∉ usedSources

theorem scope_audit : ScopeAudit := by
  simp [ScopeAudit,madeClaims,availableClaims,permittedClaims,nonclaims,
    usedSources,declaredSources,Finset.disjoint_left]

/-- These are actual source/noninterference obligations, not source flags.
Noninterference here is Cartesian preparation, not a stochastic independence law. -/
structure SourceAudit : Prop where
  coverage : Function.Surjective
    (fun p : Sources.Target × Sources.Control × Unit => Sources.prepare p.1 p.2.1 p.2.2)
  prepared : ∀ (ψ : Sources.Target) (ρ : Sources.Control) (z : Unit),
    (Sources.prepare ψ ρ z).val.val =
      state (initialPublic (OriginalStrictWitness.inputPreparation ψ ρ))
  quantumIndependent : ∀ (ψ : Sources.Target) (ρ σ : Sources.Control) (z w : Unit),
    quantumParent (Sources.prepare ψ ρ z) = quantumParent (Sources.prepare ψ σ w)
  geometryIndependent : ∀ (ψ φ : Sources.Target) (ρ : Sources.Control) (z w : Unit),
    geometryParent (Sources.prepare ψ ρ z) = geometryParent (Sources.prepare φ ρ w)
  settingsIndependent : ∀ (n : Carrier) (r s : ProductFrame.Settings),
    (OriginalStrictWitness.context n r).preparation =
      (OriginalStrictWitness.context n s).preparation
  reset : ∀ (n : Carrier) (r : ProductFrame.Settings),
    state (initialPublic (OriginalStrictWitness.context n r).preparation) = n.val.val
  sectorsPositive : ∀ (ψ : Sources.Target) (ρ : Sources.Control) (z : Unit) (c : Qubit),
    0 < geometry (Sources.prepare ψ ρ z).val c
  lowerSchedule : ∀ n : Carrier, (lowerView n).2.2 = ⟨[],[],.stop⟩

theorem source_audit : SourceAudit where
  coverage := Sources.prepare_surjective
  prepared := OriginalStrictWitness.prepared_input_state
  quantumIndependent := Sources.quantum_noninterference
  geometryIndependent := Sources.geometry_noninterference
  settingsIndependent := OriginalStrictWitness.tested_context_source_independent
  reset := OriginalStrictWitness.context_resets_source
  sectorsPositive := OriginalStrictWitness.source_preparation_positive
  lowerSchedule := Nominal.Join.canonical_schedule

/-- Operational proof obligations for the same finite answer data. All reports,
including zero-mass reports, remain in the normalized native experiment. -/
structure OperationalAudit (a : Answer) : Prop where
  reports : ∀ (n : Carrier) (r : ProductFrame.Settings),
    (∀ x y f : Qubit, 0 ≤ a.mass n r x y f) ∧
      (∑ x : Qubit, ∑ y : Qubit, ∑ f : Qubit, a.mass n r x y f) = 1
  nativeMass : ∀ (n : Carrier) (r : ProductFrame.Settings) (x y f : Qubit),
    a.mass n r x y f =
      (MeasurementReturn.probability r x y f (positiveRepresent n).val).re
  schedule : ∀ (n : Carrier) (r : ProductFrame.Settings),
    (OriginalStrictWitness.context n r).schedule =
      ⟨[.tomography r.1],[.tomography r.2.1],FinalTomography.protocol r.2.2⟩
  localComplete : ∀ r : LocalFrame.Setting,
    ChoiTP (∑ x : Qubit, LocalFrame.instrument r x)
  finalComplete : ∀ r : LocalFrame.Setting,
    (∑ f : Qubit, ∑ k : Fin 3, (FinalTomography.operator r f k).conjTranspose *
      FinalTomography.operator r f k) = 1
  outputsPositive : ∀ (n : Carrier) (r : ProductFrame.Settings) (x y f : Qubit),
    (output (OriginalStrictWitness.context n r) (x,()) (y,())
      (FinalTomography.leaf r.2.2 f)).PosSemidef
  zeroOutput : ∀ (n : Carrier) (r : ProductFrame.Settings) (x y f : Qubit),
    a.mass n r x y f = 0 →
      output (OriginalStrictWitness.context n r) (x,()) (y,())
        (FinalTomography.leaf r.2.2 f) = 0
  fullOutput : ∀ (n : Carrier) (r : ProductFrame.Settings) (x y f : Qubit),
    _root_.SixBirdsQGGR.Operational.History.Output.processOutput (LocalFrame.instrument r.1 x) (LocalFrame.instrument r.2.1 y)
      (InstrumentTrees.branch (FinalTomography.protocol r.2.2) (FinalTomography.leaf r.2.2 f)
        (matrix n.val.val)) =
      output (OriginalStrictWitness.context n r) (x,()) (y,())
        (FinalTomography.leaf r.2.2 f)
  compiledContext : ∀ (n : Carrier) (r : ProductFrame.Settings) (f : Qubit),
    OriginalStrictWitness.compiledContext n r f =
      ⟨OriginalStrictWitness.context n r,FinalTomography.leaf r.2.2 f⟩
  compiledMass : ∀ (n : Carrier) (r : ProductFrame.Settings) (x y f : Qubit),
    Operational.Experiments.mass (OriginalStrictWitness.compiledContext n r f).experiment
      (OriginalStrictWitness.compiledLeftReport n r x f)
      (OriginalStrictWitness.compiledRightReport n r y f)
      (OriginalStrictWitness.compiledContext n r f).report = a.mass n r x y f
  callPayloads : ∀ (n : Carrier) (r : ProductFrame.Settings) (f : Qubit),
    OriginalStrictWitness.actualCalls (OriginalStrictWitness.compiledContext n r f) r.2.2 =
      [.prepare (source n.val),.left (.tomography r.1),.right (.tomography r.2.1),
        .jointFinal r.2.2 (FinalTomography.protocol r.2.2),.readout]
  inventoryAllReports : ∀ (n : Carrier) (r : ProductFrame.Settings) (f g : Qubit),
    OriginalStrictWitness.actualCalls (OriginalStrictWitness.compiledContext n r f) r.2.2 =
      OriginalStrictWitness.actualCalls (OriginalStrictWitness.compiledContext n r g) r.2.2
  inventory : ∀ n : Carrier,
    (OriginalStrictWitness.compiledBatchCalls n).filterMap OriginalStrictWitness.chargeCode =
      OriginalStrictWitness.executedProgram
  noUnbilled : ∀ (n : Carrier) (k : OriginalStrictWitness.ContextCall),
    k ∈ OriginalStrictWitness.compiledBatchCalls n →
      ∃ p : CalibratedWitness.Assay.Primitive, OriginalStrictWitness.chargeCode k = some p
  debitInjective : ∀ n : Carrier,
    Function.Injective (OriginalStrictWitness.compiledCallDebit n)
  paid : ∀ (n : Carrier) (i : Fin (OriginalStrictWitness.compiledBatchCalls n).length),
    OriginalStrictWitness.compiledCallDebit n i ∈ Nominal.Join.Funded.debited
  contexts : CalibratedWitness.Assay.contexts.length = 4096
  count : ∀ n : Carrier, (OriginalStrictWitness.compiledBatchCalls n).length = 20481
  costReturn : ∀ n : Carrier,
    Nominal.Join.Funded.candidate.cost (Nominal.Join.schedule n) =
      (OriginalStrictWitness.compiledBatchCalls n).length
  paidInventory : ∀ n : Carrier,
    (OriginalStrictWitness.compiledBatchCalls n).length = Nominal.Join.Funded.debited.card
  allowance : ∀ n : Carrier,
    Nominal.Join.Funded.candidate.allowance (Nominal.Join.schedule n) = 32768
  budget : ∀ n : Carrier, (OriginalStrictWitness.compiledBatchCalls n).length ≤
    Nominal.Join.Funded.candidate.allowance (Nominal.Join.schedule n)

theorem operational_audit : OperationalAudit actualAnswer where
  reports := OriginalStrictWitness.context_complete_reports
  nativeMass := OriginalStrictWitness.context_mass_native_return
  schedule := OriginalStrictWitness.context_schedule_actual
  localComplete := fun r => (WitnessMeasurement.local_instrument_legal r).2.2
  finalComplete := fun r => (WitnessMeasurement.final_instrument_legal r).2.1
  outputsPositive := OriginalStrictWitness.all_reports_retained_nonnegative
  zeroOutput := OriginalStrictWitness.zero_report_has_zero_output
  fullOutput := OriginalStrictWitness.context_full_output_return
  compiledContext := OriginalStrictWitness.compiled_context_exact
  compiledMass := OriginalStrictWitness.compiled_mass_return
  callPayloads := OriginalStrictWitness.compiled_call_payloads
  inventoryAllReports := OriginalStrictWitness.compiled_inventory_all_reports
  inventory := OriginalStrictWitness.compiled_batch_inventory
  noUnbilled := OriginalStrictWitness.compiled_batch_no_unbilled_call
  debitInjective := OriginalStrictWitness.compiled_call_debit_injective
  paid := OriginalStrictWitness.every_compiled_call_paid
  contexts := OriginalStrictWitness.context_count
  count := OriginalStrictWitness.compiled_batch_cost
  costReturn := OriginalStrictWitness.candidate_cost_is_compiled_batch
  paidInventory := fun n => (OriginalStrictWitness.actual_compiled_inventory_budget n).1
  allowance := fun n => OriginalStrictWitness.allowance_returns (Nominal.Join.schedule n)
  budget := fun n => (OriginalStrictWitness.actual_compiled_inventory_budget n).2

def Visible (a : Answer) : Prop := a.mass = OriginalStrictWitness.contextMass

/-- Acceptance is relative to this signed task; no nonnegativity of the answer
is required. Source, operational and nonclaim policies are retained explicitly. -/
def Accepted (P : Profile) (a : Answer) : Prop :=
  Visible a ∧ AnswerPasses P a ∧ SourceAudit ∧ OperationalAudit a ∧ ScopeAudit

def BridgeAudit (B : Bridge) (a : Answer) : Prop :=
  B.resource.IsHermitian ∧ a.score = operatorScore B.resource ∧ Visible a ∧
  B.resource = ∑ r : ProductFrame.Settings, (a.score r 0 0 0 : ℂ) •
    WitnessMeasurement.selectedTest r ∧
  SourceAudit ∧ OperationalAudit a ∧ ScopeAudit

def AuditedReturn (P : Profile) (B : Bridge) (a : Answer) : Prop :=
  RawReturn (expression B.resource) a ∧ Accepted P a ∧ BridgeAudit B a

/-- The paper's six predicates for the SAME fixed process profile, bridge
operator and finite assay answer. The constructor below proves every field. -/
structure Certificate (P : Profile) (B : Bridge) (a : Answer) : Prop where
  saturation : Saturated P
  strictness : Strict P B
  nonDescent : ¬ LowerRepresentable P B
  auditedReturn : AuditedReturn P B a
  resolution : Accepted P a
  audit : BridgeAudit B a

theorem actual_answer_terminal (n : Carrier) :
    expectation actualAnswer n = OriginalStrictWitness.terminalProbe n := rfl

theorem terminal_task (n : Carrier) : OriginalStrictWitness.terminalProbe n = task n :=
  OriginalStrictWitness.terminal_probe_statistic n

theorem operator_task (n : Carrier) : operatorReadout witnessOperator n = task n :=
  (OriginalStrictWitness.terminal_probe_trace n).symm.trans (terminal_task n)

theorem actual_answer_task (n : Carrier) : expectation actualAnswer n = task n :=
  (actual_answer_terminal n).trans (terminal_task n)

theorem raw_return : RawReturn (expression witnessOperator) actualAnswer :=
  ⟨rfl,fun n => (actual_answer_terminal n).trans (OriginalStrictWitness.terminal_probe_trace n)⟩

theorem lower_pair_equal : lowerView Nominal.Join.coherent = lowerView Nominal.Join.classical := by
  apply Prod.ext
  · exact Nominal.Join.same_quantum
  · exact Prod.ext Nominal.Join.same_geometry Nominal.Join.same_schedule

theorem task_values : task Nominal.Join.coherent = -(1/16 : ℝ) ∧
    task Nominal.Join.classical = 31/16 :=
  ⟨Nominal.Join.coherent_witness,Nominal.Join.classical_witness⟩

theorem all_predictor_error_one (g : Lower → ℝ) :
    1 ≤ max |task Nominal.Join.coherent - g (lowerView Nominal.Join.coherent)|
      |task Nominal.Join.classical - g (lowerView Nominal.Join.classical)| := by
  have h := SixBirdsQGGR.predictor_half_gap lowerView task
    Nominal.Join.coherent Nominal.Join.classical lower_pair_equal g
  have hg : |task Nominal.Join.coherent - task Nominal.Join.classical| / 2 = 1 := by
    rw [task_values.1,task_values.2]
    norm_num
  rw [hg] at h
  exact h

theorem saturation (ε : ℝ) (hε : ε < 1) : Saturated (profile ε) := by
  intro g hg
  have hc : |task Nominal.Join.coherent - g (lowerView Nominal.Join.coherent)| ≤ ε :=
    hg Nominal.Join.coherent
  have hd : |task Nominal.Join.classical - g (lowerView Nominal.Join.classical)| ≤ ε :=
    hg Nominal.Join.classical
  exact (not_le_of_gt hε) ((all_predictor_error_one g).trans (max_le hc hd))

theorem strictness (ε : ℝ) : Strict (profile ε) witnessBridge := by
  refine ⟨Nominal.Join.coherent,Nominal.Join.classical,lower_pair_equal,?_⟩
  change operatorReadout witnessOperator Nominal.Join.coherent ≠
    operatorReadout witnessOperator Nominal.Join.classical
  rw [operator_task,operator_task,task_values.1,task_values.2]
  norm_num

theorem strict_not_representable (P : Profile) (B : Bridge) (h : Strict P B) :
    ¬ LowerRepresentable P B := by
  rintro ⟨g,hg⟩
  obtain ⟨n,m,hq,hne⟩ := h
  exact hne ((hg n).trans ((congrArg g hq).trans (hg m).symm))

theorem nonDescent (ε : ℝ) : ¬ LowerRepresentable (profile ε) witnessBridge :=
  strict_not_representable (profile ε) witnessBridge (strictness ε)

theorem answer_passes (ε : ℝ) (hε : 0 ≤ ε) : AnswerPasses (profile ε) actualAnswer := by
  intro n
  change |task n - expectation actualAnswer n| ≤ ε
  rw [actual_answer_task,sub_self,abs_zero]
  exact hε

theorem resolution (ε : ℝ) (hε : 0 ≤ ε) : Accepted (profile ε) actualAnswer :=
  ⟨rfl,answer_passes ε hε,source_audit,operational_audit,scope_audit⟩

theorem operator_decomposition : witnessOperator =
    ∑ r : ProductFrame.Settings, (actualAnswer.score r 0 0 0 : ℂ) •
      WitnessMeasurement.selectedTest r := by
  simpa [witnessOperator,actualAnswer,WitnessMeasurement.outcomeWeight] using
    WitnessMeasurement.finite_tripartite_decomposition

theorem bridge_audit : BridgeAudit witnessBridge actualAnswer :=
  ⟨MeasurementReturn.witness_hermitian,rfl,rfl,operator_decomposition,
    source_audit,operational_audit,scope_audit⟩

theorem audited_return (ε : ℝ) (hε : 0 ≤ ε) :
    AuditedReturn (profile ε) witnessBridge actualAnswer :=
  ⟨raw_return,resolution ε hε,bridge_audit⟩

/-- All six fields have the same q/task, actual operator, assay and audit data.
The only supplied hypotheses are the declared tolerance interval. -/
theorem certificate (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    Certificate (profile ε) witnessBridge actualAnswer :=
  ⟨saturation ε h1,strictness ε,nonDescent ε,audited_return ε h0,
    resolution ε h0,bridge_audit⟩

/-- This explicit finite answer keeps the same complete mass tables but uses
zero scores. The task test, not merely a source flag, rejects it. -/
def zeroScoreAnswer : Answer := ⟨fun _ _ _ _ => 0,OriginalStrictWitness.contextMass⟩

theorem zero_score_value (n : Carrier) : expectation zeroScoreAnswer n = 0 := by
  simp [expectation,zeroScoreAnswer]

theorem zero_score_fails (ε : ℝ) (hε : ε < 1) : ¬ AnswerPasses (profile ε) zeroScoreAnswer := by
  intro h
  have hc : |task Nominal.Join.classical - expectation zeroScoreAnswer Nominal.Join.classical| ≤ ε :=
    h Nominal.Join.classical
  rw [zero_score_value,task_values.2] at hc
  norm_num at hc
  linarith

theorem negative_endpoint : expectation actualAnswer Nominal.Join.coherent = -(1/16 : ℝ) := by
  rw [actual_answer_task,task_values.1]

/-- The old positivity-style answer requirement is incompatible with this
unchanged signed task, although the new task-relative resolution is proved. -/
theorem positivity_requirement_rejected : ¬ ∀ n : Carrier, 0 ≤ expectation actualAnswer n := by
  intro h
  have hc := h Nominal.Join.coherent
  rw [negative_endpoint] at hc
  norm_num at hc

end SixBirdsQGGR.Process.SignedSAU

#print axioms SixBirdsQGGR.Process.SignedSAU.source_audit
#print axioms SixBirdsQGGR.Process.SignedSAU.operational_audit
#print axioms SixBirdsQGGR.Process.SignedSAU.raw_return
#print axioms SixBirdsQGGR.Process.SignedSAU.all_predictor_error_one
#print axioms SixBirdsQGGR.Process.SignedSAU.saturation
#print axioms SixBirdsQGGR.Process.SignedSAU.strictness
#print axioms SixBirdsQGGR.Process.SignedSAU.nonDescent
#print axioms SixBirdsQGGR.Process.SignedSAU.resolution
#print axioms SixBirdsQGGR.Process.SignedSAU.operator_decomposition
#print axioms SixBirdsQGGR.Process.SignedSAU.bridge_audit
#print axioms SixBirdsQGGR.Process.SignedSAU.audited_return
#print axioms SixBirdsQGGR.Process.SignedSAU.certificate
#print axioms SixBirdsQGGR.Process.SignedSAU.zero_score_fails
#print axioms SixBirdsQGGR.Process.SignedSAU.positivity_requirement_rejected

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.SignedSAU do throwError "P879 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.SignedSAU.Carrier, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Lower, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Promoted, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.lowerView, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.task, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.operatorReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.witnessOperator, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.operatorScore, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Answer, "INDUCTIVE"),
    (`SixBirdsQGGR.Process.SignedSAU.expectation, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Expression, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.expression, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.actualAnswer, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.RawReturn, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Profile, "INDUCTIVE"),
    (`SixBirdsQGGR.Process.SignedSAU.profile, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.candidateDefect, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.answerDefect, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Passes, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.CandidatePasses, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.AnswerPasses, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Saturated, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Bridge, "INDUCTIVE"),
    (`SixBirdsQGGR.Process.SignedSAU.witnessBridge, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.promotedView, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.LowerRepresentable, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Strict, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.madeClaims, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.availableClaims, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.permittedClaims, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.nonclaims, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.usedSources, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.declaredSources, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.ScopeAudit, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.scope_audit, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit, "INDUCTIVE"),
    (`SixBirdsQGGR.Process.SignedSAU.source_audit, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit, "INDUCTIVE"),
    (`SixBirdsQGGR.Process.SignedSAU.operational_audit, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Visible, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Accepted, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.BridgeAudit, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.AuditedReturn, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate, "INDUCTIVE"),
    (`SixBirdsQGGR.Process.SignedSAU.actual_answer_terminal, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.terminal_task, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.operator_task, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.actual_answer_task, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.raw_return, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.lower_pair_equal, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.task_values, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.all_predictor_error_one, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.saturation, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.strictness, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.strict_not_representable, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.nonDescent, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.answer_passes, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.resolution, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.operator_decomposition, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.bridge_audit, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.audited_return, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.certificate, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.zeroScoreAnswer, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.zero_score_value, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.zero_score_fails, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.negative_endpoint, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.positivity_requirement_rejected, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Answer.mk, "CONSTRUCTOR"),
    (`SixBirdsQGGR.Process.SignedSAU.Profile.mk, "CONSTRUCTOR"),
    (`SixBirdsQGGR.Process.SignedSAU.Bridge.mk, "CONSTRUCTOR"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.mk, "CONSTRUCTOR"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.mk, "CONSTRUCTOR"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate.mk, "CONSTRUCTOR"),
    (`SixBirdsQGGR.Process.SignedSAU.Answer.score, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Answer.mass, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Profile.q, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Profile.target, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Profile.tolerance, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.Bridge.resource, "DEFINITION"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.coverage, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.prepared, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.quantumIndependent, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.geometryIndependent, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.settingsIndependent, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.reset, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.sectorsPositive, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.SourceAudit.lowerSchedule, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.reports, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.nativeMass, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.schedule, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.localComplete, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.finalComplete, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.outputsPositive, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.zeroOutput, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.fullOutput, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.compiledContext, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.compiledMass, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.callPayloads, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.inventoryAllReports, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.inventory, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.noUnbilled, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.debitInjective, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.paid, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.contexts, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.count, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.costReturn, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.paidInventory, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.allowance, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.OperationalAudit.budget, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate.saturation, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate.strictness, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate.nonDescent, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate.auditedReturn, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate.resolution, "THEOREM"),
    (`SixBirdsQGGR.Process.SignedSAU.Certificate.audit, "THEOREM")
  ]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P879 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P879 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P879 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P879 unsafe/partial {n}"
    logInfo m!"P879_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P879 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P879 unexpected axiom {n}"
  logInfo m!"P879_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P879_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P879_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

