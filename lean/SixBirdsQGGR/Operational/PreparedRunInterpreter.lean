import SixBirdsQGGR.Operational.FinalProtocolTransport
import SixBirdsQGGR.Operational.NominalPreparation

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.ProtocolTransport
open Process TrustedLab InstrumentTrees Experiments

/-- Actual independently variable declared preparation parameters. -/
structure Source where
  control : Density Qubit
  target : Qubit → ℂ
  normalized : Process.Normalized target

def Source.preparation (s : Source) : Preparation :=
  Preparation.ofDensity s.control s.target s.normalized

def Source.ofPreparation (p : Preparation) : Source := ⟨p.control,p.target,p.normalized⟩

theorem source_preparation_return (p : Preparation) :
    (Source.ofPreparation p).preparation = p := by
  cases p with
  | mk g ψ hψ =>
    have hg : preparedGeometry (History.canonicalGeometryRepresentation g) = g :=
      History.canonical_geometry_injective (prepared_geometry_return _)
    change (⟨preparedGeometry (History.canonicalGeometryRepresentation g),ψ,hψ⟩ : Preparation) = _
    rw [hg]

structure Draft where
  preparation : Preparation
  left : List Symbol
  right : List Symbol

def fresh (s : Source) : Draft := ⟨s.preparation,[],[]⟩
def Draft.experiment (d : Draft) : Experiment := ⟨d.preparation,⟨d.left,d.right,.stop⟩⟩
def closeLabs (d : Draft) : PublicState := ⟨d.experiment,()⟩

theorem fresh_control (s : Source) : (fresh s).preparation.control = s.control :=
  Preparation.of_density_control _ _ _

theorem fresh_target (s : Source) : (fresh s).preparation.target = s.target := rfl

theorem fresh_raw (s : Source) : (closeLabs (fresh s)).raw = switch s.target s.control.matrix := by
  change InstrumentTrees.branch .stop () s.preparation.seed = _
  rw [branch_stop,Preparation.seed]
  change switch s.target (fresh s).preparation.control.matrix = _
  rw [fresh_control]

def sourcePoint (s : Source) : Physical.Nominal.Carrier :=
  Physical.Nominal.realize s.target s.normalized s.control

theorem sourcePoint_matrix (s : Source) :
    Physical.matrix (sourcePoint s).val = (closeLabs (fresh s)).raw := by
  rw [sourcePoint,Physical.Nominal.realize_matrix,fresh_raw]

inductive LocalLetter
  | left (symbol : Symbol)
  | right (symbol : Symbol)

def push (d : Draft) : LocalLetter → Draft
  | .left a => {d with left := d.left++[a]}
  | .right a => {d with right := d.right++[a]}

def localWord (d : Draft) : List LocalLetter → Draft
  | [] => d
  | a::u => localWord (push d a) u

theorem localWord_append (d : Draft) (u v : List LocalLetter) :
    localWord d (u++v) = localWord (localWord d u) v := by
  induction u generalizing d with
  | nil => rfl
  | cons a u ih => exact ih _

theorem localWord_left (d : Draft) (P : List Symbol) :
    localWord d (P.map LocalLetter.left) = {d with left := d.left++P} := by
  induction P generalizing d with
  | nil => cases d; simp [localWord]
  | cons a P ih =>
    change localWord (push d (.left a)) (P.map LocalLetter.left) = _
    rw [ih]
    cases d
    simp [push,List.append_assoc]

theorem localWord_right (d : Draft) (Q : List Symbol) :
    localWord d (Q.map LocalLetter.right) = {d with right := d.right++Q} := by
  induction Q generalizing d with
  | nil => cases d; simp [localWord]
  | cons a Q ih =>
    change localWord (push d (.right a)) (Q.map LocalLetter.right) = _
    rw [ih]
    cases d
    simp [push,List.append_assoc]

theorem localWord_settings (d : Draft) (P Q : List Symbol) :
    localWord d (P.map LocalLetter.left ++ Q.map LocalLetter.right) =
      {d with left := d.left++P, right := d.right++Q} := by
  rw [localWord_append,localWord_left,localWord_right]

theorem push_left_native (d : Draft) (a : Symbol) :
    (push d (.left a)).experiment = Physical.retune d.experiment (d.left++[a]) d.right := rfl

theorem push_right_native (d : Draft) (a : Symbol) :
    (push d (.right a)).experiment = Physical.retune d.experiment d.left (d.right++[a]) := rfl

theorem push_preserves_preparation (d : Draft) (a : LocalLetter) :
    (push d a).preparation = d.preparation := by cases a <;> rfl

/-- The primitive update square for an actual declared local symbol; the emitted
report and hidden environment label are exactly appended, never selected away. -/
theorem push_left_kraus (d : Draft) (a : Symbol) (w : Outcomes d.left) (o : Qubit)
    (h : Hidden d.left) (k : Noise) :
    wordKraus (push d (.left a)).left (appendOutcome w (o,())) (appendHidden h (k,())) =
      kraus a o k * wordKraus d.left w h := by
  change wordKraus (d.left++[a]) (appendOutcome w (o,())) (appendHidden h (k,())) = _
  rw [word_concat]
  simp [wordKraus]

theorem push_right_kraus (d : Draft) (a : Symbol) (v : Outcomes d.right) (o : Qubit)
    (h : Hidden d.right) (k : Noise) :
    wordKraus (push d (.right a)).right (appendOutcome v (o,())) (appendHidden h (k,())) =
      kraus a o k * wordKraus d.right v h := by
  change wordKraus (d.right++[a]) (appendOutcome v (o,())) (appendHidden h (k,())) = _
  rw [word_concat]
  simp [wordKraus]

theorem seal_labelled (d : Draft) : labelled (closeLabs d) =
    (⟨d.left,d.right,.stop⟩,d.preparation.seed) := by
  rw [labelled]
  change (_,InstrumentTrees.branch .stop () d.preparation.seed) = _
  rw [branch_stop]
  rfl

theorem seal_output (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right) :
    output d.experiment w v () =
      History.Output.processOutput (wordChoi d.left w) (wordChoi d.right v) d.preparation.seed := by
  rw [← output_return]
  change History.Output.processOutput _ _ (InstrumentTrees.branch .stop () _) = _
  rw [branch_stop]
  rfl

/-- Exact extraction of every existing native Experiment, preserving its actual
preparation, both local settings, entire final tree and selected public label. -/
theorem every_native_experiment (e : Experiment) (l : FinalReports e) :
    finalTree (closeLabs ⟨e.preparation,e.schedule.left,e.schedule.right⟩) e.schedule.final l =
      (⟨e,l⟩ : PublicState) := by
  cases e with
  | mk p s => cases s; rfl

/-- Source and every local symbol compile to every actual native prepared
experiment, with its entire original adaptive final schedule and selected label. -/
theorem every_native_from_declared_letters (e : Experiment) (l : FinalReports e) :
    finalTree (closeLabs (localWord (fresh (Source.ofPreparation e.preparation))
      (e.schedule.left.map LocalLetter.left ++ e.schedule.right.map LocalLetter.right)))
      e.schedule.final l = (⟨e,l⟩ : PublicState) := by
  rw [localWord_settings]
  simpa only [fresh,source_preparation_return,List.nil_append] using every_native_experiment e l

inductive PhaseState
  | drafting (draft : Draft)
  | final (state : PublicState)

inductive Action
  | prepare (source : Source)
  | lab (letter : LocalLetter)
  | final (letter : InstrumentBranchObservability.Letter)

/-- This is a phase interpreter of actual source/local/final letters. Local
letters compile a setting before slot use; their single committed instrument
is supplied to the device backend once. Actual final CP actions occur afterward. -/
def step : PhaseState → Action → Option PhaseState
  | _,.prepare s => some (.drafting (fresh s))
  | .drafting d,.lab a => some (.drafting (push d a))
  | .final _,.lab _ => none
  | .drafting d,.final a => some (.final (finalStep (closeLabs d) a))
  | .final x,.final a => some (.final (finalStep x a))

def run (x : PhaseState) : List Action → Option PhaseState
  | [] => some x
  | a::u => (step x a).bind (fun y => run y u)

theorem run_append (x : PhaseState) (u v : List Action) :
    run x (u++v) = (run x u).bind (fun y => run y v) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append,run]
    cases h : step x a with
    | none => rfl
    | some y => exact ih y

theorem run_locals (d : Draft) (u : List LocalLetter) :
    run (.drafting d) (u.map Action.lab) = some (.drafting (localWord d u)) := by
  induction u generalizing d with
  | nil => rfl
  | cons a u ih => exact ih (push d a)

theorem run_finals (x : PublicState) (u : List InstrumentBranchObservability.Letter) :
    run (.final x) (u.map Action.final) = some (.final (finalWord x u)) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (finalStep x a)

theorem run_local_final (d : Draft) (u : List LocalLetter)
    (a : InstrumentBranchObservability.Letter) (v : List InstrumentBranchObservability.Letter) :
    run (.drafting d) (u.map Action.lab ++ (a::v).map Action.final) =
      some (.final (finalWord (closeLabs (localWord d u)) (a::v))) := by
  rw [run_append,run_locals]
  exact run_finals (finalStep (closeLabs (localWord d u)) a) v

/-- Preparation is a genuine fresh prepared source in either phase, not an
update pretending that the old raw process remains fixed. -/
theorem prepare_resets (x : PhaseState) (s : Source) :
    step x (.prepare s) = some (.drafting (fresh s)) := by cases x <;> rfl

theorem prepare_restart_composition (x : PhaseState) (s t : Source) :
    run x [.prepare s,.prepare t] = run x [.prepare t] := by cases x <;> rfl

theorem prepare_then_word (x : PhaseState) (s : Source) (u : List Action) :
    run x (.prepare s::u) = run (.drafting (fresh s)) u := by cases x <;> rfl

theorem prepare_new_raw (x : PhaseState) (s : Source) :
    ∃ d : Draft, step x (.prepare s) = some (.drafting d) ∧
      labelled (closeLabs d) = (⟨[],[],.stop⟩,switch s.target s.control.matrix) := by
  refine ⟨fresh s,prepare_resets x s,?_⟩
  change labelled (closeLabs (fresh s)) = _
  rw [labelled,fresh_raw]
  rfl

/-- The phase restriction really excludes a post-F local action in the same
invocation; a new preparation can instead start a fresh invocation. -/
theorem no_local_after_final (x : PublicState) (a : LocalLetter) :
    step (.final x) (.lab a) = none := rfl

end SixBirdsQGGR.Operational.ProtocolTransport
