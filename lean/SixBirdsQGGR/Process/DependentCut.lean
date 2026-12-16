import SixBirdsQGGR.Foundation.DependentSlots

/-! A two-slot experiment with genuinely branch-dependent lab-cut carriers.
The independent data consist only of reported CP histories and completeness
of the actual instruments/channels. No process or output-return field occurs.
Internal public labels survive into a dependent sum; lab outcome feedback is
explicit, while tested settings are absent from the compiler input. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.DependentCut
open LocalOperation

structure Data (I R : Type) (S : R → Type) (E : R → Type)
    (D : (r:R) → S r → Type)
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [∀ r,Fintype (S r)] [∀ r,DecidableEq (S r)]
    [∀ r,Fintype (E r)] [∀ r,DecidableEq (E r)]
    [∀ r s,Fintype (D r s)] [∀ r s,DecidableEq (D r s)] where
  initial : Density I
  prepare : (r:R) → History I (Qubit×E r)
  prepare_complete : (∑ r,(prepare r).effect)=1
  middle : (r:R) → Qubit → (s:S r) → History (Qubit×E r) (Qubit×D r s)
  middle_complete : ∀ r a,(∑ s,(middle r a s).effect)=1
  last : (r:R) → (s:S r) → Qubit → Qubit → History (Qubit×D r s) Final
  last_complete : ∀ r s a b,(last r s a b).complete

variable {I R : Type} {S E : R → Type} {D : (r:R) → S r → Type}
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [∀ r,Fintype (S r)] [∀ r,DecidableEq (S r)]
  [∀ r,Fintype (E r)] [∀ r,DecidableEq (E r)]
  [∀ r s,Fintype (D r s)] [∀ r s,DecidableEq (D r s)]
  (N : Data I R S E D)

abbrev Report := Sigma S
abbrev APort := DependentMemory.port E
abbrev BMemory (p:Report (S:=S)) := D p.1 p.2
abbrev BPort := DependentMemory.port (BMemory (D:=D))
abbrev AFibre (r:R) := Qubit×E r
abbrev BFibre (p:Report (S:=S)) := Qubit×D p.1 p.2

def prefixChannel : History I (APort (E:=E)) := DependentMemory.retain AFibre N.prepare

theorem prefix_complete : (prefixChannel N).complete :=
  DependentMemory.retain_complete _ _ N.prepare_complete

def source : Density (APort (E:=E)) where
  matrix := (prefixChannel N).output N.initial.matrix
  positive := krausMap_positive _ _ N.initial.positive
  trace_one := (trace_krausMap _ (prefix_complete N) _).trans N.initial.trace_one

def middleChannel (r:R) (a:Qubit) : History (AFibre (E:=E) r) (BPort (D:=D)) :=
  forget (fun s:S r => compose (DependentMemory.tagged BFibre ⟨r,s⟩) (N.middle r a s))

theorem middle_complete (r:R) (a:Qubit) : (middleChannel N r a).complete := by
  change (middleChannel N r a).effect=1
  rw [middleChannel,forget_effect]
  calc
    _ = ∑ s,(N.middle r a s).effect := by
      apply Finset.sum_congr rfl
      intro s _
      exact compose_effect _ _ (DependentMemory.tagged_complete BFibre ⟨r,s⟩)
    _ = 1 := N.middle_complete r a

def link (a:Qubit) : History (APort (E:=E)) (BPort (D:=D)) :=
  DependentMemory.controlled AFibre (fun r => middleChannel N r a)

theorem link_complete (a:Qubit) : (link N a).complete :=
  DependentMemory.controlled_complete _ _ (fun r => middle_complete N r a)

def last (a b:Qubit) : History (BPort (D:=D)) Final :=
  DependentMemory.controlled BFibre (fun p => N.last p.1 p.2 a b)

theorem last_complete (a b:Qubit) : (last N a b).complete :=
  DependentMemory.controlled_complete _ _ (fun p => N.last_complete p.1 p.2 a b)

def context : Feedback.Context (APort (E:=E)) (APort (E:=E))
    (BPort (D:=D)) (BPort (D:=D)) Final (Sigma E) (Sigma (BMemory (D:=D))) where
  aIn := DependentMemory.frame E
  aOut := DependentMemory.frame E
  bIn := DependentMemory.frame BMemory
  bOut := DependentMemory.frame BMemory
  finalPort := UnitaryPorts.Frame.refl Final
  source := source N
  link := link N
  link_complete := link_complete N
  last := last N
  last_complete := last_complete N

def branchOutput (r:R) (s:S r) (a b:Qubit)
    (h k:History Qubit Qubit) (X:CMatrix I I) : CMatrix Final Final :=
  (N.last r s a b).output ((AssignedPorts.withMemory (E:=D r s) k).output
    ((N.middle r a s).output ((AssignedPorts.withMemory (E:=E r) h).output
      ((N.prepare r).output X))))

def rawOutput (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) : CMatrix Final Final :=
  ∑ r,∑ s,branchOutput N r s a b h k X

def compiledOutput (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) : CMatrix Final Final :=
  (last N a b).output ((DependentMemory.slot BMemory k).output ((link N a).output
    ((DependentMemory.slot E h).output ((prefixChannel N).output X))))

end SixBirdsQGGR.Process.DependentCut
