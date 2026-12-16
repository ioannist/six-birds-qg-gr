import SixBirdsQGGR.Operational.GraphExecution

/-! A finite dependency-ordered experiment on a fixed global quantum frontier.
Its legal schedule and two lab cuts are derived. The source supplies actual
ordinary complete channels, subsystem frames and a final channel, not staged
source/link/final data or any desired output/cone conclusion. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.GraphCut
open LocalOperation Operational.Graph

structure Data (V H E D:Type) [Fintype V] [PartialOrder V]
    [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] where
  a : V
  b : V
  before : a<b
  initial : Density H
  ordinary : V → History H H
  ordinary_complete : ∀ v,(ordinary v).complete
  aFrame : UnitaryPorts.Frame H (Qubit×E)
  bFrame : UnitaryPorts.Frame H (Qubit×D)
  readout : History H Final
  readout_complete : readout.complete

variable {V H E D:Type} [Fintype V] [PartialOrder V]
  [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  (N:Data V H E D)

def cut (T:Schedule V) := extract T N.a N.b N.before

def plug (h k:History Qubit Qubit) (v:V) : History H H := by
  classical
  exact if v=N.a then UnitaryPorts.physicalLift N.aFrame N.aFrame h
    else if v=N.b then UnitaryPorts.physicalLift N.bFrame N.bFrame k else N.ordinary v

theorem plug_a (h k:History Qubit Qubit) :
    plug N h k N.a=UnitaryPorts.physicalLift N.aFrame N.aFrame h := by simp [plug]

theorem plug_b (h k:History Qubit Qubit) :
    plug N h k N.b=UnitaryPorts.physicalLift N.bFrame N.bFrame k := by
  simp [plug,Ne.symm N.before.ne]

theorem plug_ordinary (h k:History Qubit Qubit) (v:V) (ha:v≠N.a) (hb:v≠N.b) :
    plug N h k v=N.ordinary v := by simp [plug,ha,hb]

def prefixChannel (T:Schedule V) := channel N.ordinary (cut N T).pre
def link (T:Schedule V) := channel N.ordinary (cut N T).middle
def last (T:Schedule V) := compose N.readout (channel N.ordinary (cut N T).post)

theorem prefix_complete (T:Schedule V) : (prefixChannel N T).complete :=
  channel_complete N.ordinary N.ordinary_complete _
theorem link_complete (T:Schedule V) : (link N T).complete :=
  channel_complete N.ordinary N.ordinary_complete _
theorem last_complete (T:Schedule V) : (last N T).complete :=
  compose_complete _ _ N.readout_complete (channel_complete N.ordinary N.ordinary_complete _)

def source (T:Schedule V) : Density H where
  matrix := (prefixChannel N T).output N.initial.matrix
  positive := krausMap_positive _ _ N.initial.positive
  trace_one := (trace_krausMap _ (prefix_complete N T) _).trans N.initial.trace_one

def context (T:Schedule V) : Feedback.Context H H H H Final E D where
  aIn := N.aFrame
  aOut := N.aFrame
  bIn := N.bFrame
  bOut := N.bFrame
  finalPort := UnitaryPorts.Frame.refl Final
  source := source N T
  link := fun _ => link N T
  link_complete := fun _ => link_complete N T
  last := fun _ _ => last N T
  last_complete := fun _ _ => last_complete N T

/-- Direct graph execution in a legal topological word, before cut compilation. -/
def output (T:Schedule V) (h k:History Qubit Qubit) (X:CMatrix H H) : CMatrix Final Final :=
  N.readout.output (execute (plug N h k) T.word X)

def evaluate (h k:History Qubit Qubit) (X:CMatrix H H) : CMatrix Final Final :=
  output N canonical h k X

def compiledOutput (T:Schedule V) (h k:History Qubit Qubit) (X:CMatrix H H) : CMatrix Final Final :=
  (last N T).output ((UnitaryPorts.physicalLift N.bFrame N.bFrame k).output
    ((link N T).output ((UnitaryPorts.physicalLift N.aFrame N.aFrame h).output
      ((prefixChannel N T).output X))))

end SixBirdsQGGR.Process.GraphCut
