import SixBirdsQGGR.Process.OriginalClosedComb
import SixBirdsQGGR.Operational.ControllerUpdates
import SixBirdsQGGR.Operational.HistoryInstrumentTrees
import SixBirdsQGGR.Process.InstrumentBranchObservability

/-! Typed source preparation and the actual laboratory/final protocol maps.
A preparation changes the source point, not the final state of a fixed W.
Every local finite complete CP program and every reported final tree is
interpreted, together with the concrete trusted laboratory word alphabet.
All selected outputs retain their mass and public labels. These returns do not
identify arbitrary raw words with legal single-use invocations by definition. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation
open Operational

variable {P₀ P₁ P₂ P₃ F E D : Type}
  [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
  [Fintype E] [Fintype D]
  [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]
  (C:Data P₀ P₁ P₂ P₃ F E D)

def prepare (ρ:Density P₀) : Data P₀ P₁ P₂ P₃ F E D := { C with initial := ρ }

def sourceChannel (h:History P₀ P₀) (hc:h.complete) : Data P₀ P₁ P₂ P₃ F E D :=
  prepare C {
    matrix := h.output C.initial.matrix
    positive := krausMap_positive _ _ C.initial.positive
    trace_one := (trace_krausMap _ hc _).trans C.initial.trace_one }

theorem source_channel_chronology (h:History P₀ P₀) (hc:h.complete)
    (a b:History Qubit Qubit) :
    chronology (sourceChannel C h hc) a b (sourceChannel C h hc).initial.matrix=
      chronology C a b (h.output C.initial.matrix) := rfl

abbrev SourceLetter (I:Type) [Fintype I] [DecidableEq I] := {h:History I I // h.complete}

def sourceWord : Data P₀ P₁ P₂ P₃ F E D → List (SourceLetter P₀) → Data P₀ P₁ P₂ P₃ F E D
  | C,[] => C
  | C,h::u => sourceWord (sourceChannel C h.val h.property) u

def sourceEvolve : List (SourceLetter P₀) → CMatrix P₀ P₀ → CMatrix P₀ P₀
  | [],X => X
  | h::u,X => sourceEvolve u (h.val.output X)

theorem source_word_matrix (u:List (SourceLetter P₀)) :
    (sourceWord C u).initial.matrix=sourceEvolve u C.initial.matrix := by
  induction u generalizing C with
  | nil => rfl
  | cons h u ih => exact ih (sourceChannel C h.val h.property)

/-- Each source word has its own process, chosen before the tested lab maps. -/
theorem prepared_full_output (ρ:Density P₀) (reverse:Bool) (a b:History Qubit Qubit) :
    output (prepare C ρ) reverse a b=
      Operational.History.Output.processOutput a.signature.val b.signature.val
        (matrix (prepare C ρ) reverse) := full_output_return _ _ _ _

def wordHistory (P:List TrustedLab.Symbol) (w:TrustedLab.Outcomes P) : History Qubit Qubit :=
  ofFamily (TrustedLab.wordKraus P w)

theorem word_signature (P:List TrustedLab.Symbol) (w:TrustedLab.Outcomes P) :
    (wordHistory P w).signature.val=TrustedLab.wordChoi P w := ofFamily_choi _

def nativeWord (reverse:Bool) (P Q:List TrustedLab.Symbol)
    (w:TrustedLab.Outcomes P) (v:TrustedLab.Outcomes Q) : CMatrix Final Final :=
  output C reverse (wordHistory P w) (wordHistory Q v)

theorem laboratory_word_return (reverse:Bool) (P Q:List TrustedLab.Symbol)
    (w:TrustedLab.Outcomes P) (v:TrustedLab.Outcomes Q) :
    nativeWord C reverse P Q w v=Operational.History.Output.processOutput
      (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) (matrix C reverse) := by
  rw [nativeWord,full_output_return,word_signature,word_signature]

/-- Includes selected leaves of every finite adaptive final-party protocol. -/
theorem final_tree_return (reverse:Bool) (a b:History Qubit Qubit)
    (T:InstrumentTrees.Protocol) (l:InstrumentTrees.Leaves T) :
    Operational.History.Output.treeLeaf T l (output C reverse a b)=
      Operational.History.Output.processOutput a.signature.val b.signature.val
        (InstrumentTrees.branch T l (matrix C reverse)) := by
  rw [full_output_return,Operational.History.Output.tree_leaf_return]

theorem final_word_return (reverse:Bool) (a b:History Qubit Qubit)
    (u:List InstrumentBranchObservability.Letter) :
    Operational.History.Output.treeLeaf (InstrumentBranchObservability.wordTree u)
        (InstrumentBranchObservability.wordLeaf u) (output C reverse a b)=
      Operational.History.Output.processOutput a.signature.val b.signature.val
        (InstrumentBranchObservability.run (matrix C reverse) u) := by
  rw [final_tree_return,← InstrumentBranchObservability.tree_word_return,
    InstrumentBranchObservability.word_tree_return]

theorem prepared_word_tree_return (ρ:Density P₀) (reverse:Bool)
    (P Q:List TrustedLab.Symbol) (w:TrustedLab.Outcomes P) (v:TrustedLab.Outcomes Q)
    (T:InstrumentTrees.Protocol) (l:InstrumentTrees.Leaves T) :
    Operational.History.Output.treeLeaf T l (nativeWord (prepare C ρ) reverse P Q w v)=
      Operational.History.Output.processOutput (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
        (InstrumentTrees.branch T l (matrix (prepare C ρ) reverse)) := by
  rw [laboratory_word_return,Operational.History.Output.tree_leaf_return]

def programOutput (reverse:Bool) (A B:Controller.Program Qubit Qubit)
    (a:Controller.Reports A) (b:Controller.Reports B) : CMatrix Final Final :=
  output C reverse (Controller.leaf A a) (Controller.leaf B b)

/-- Arbitrary finite local CP programs extend beyond the fixed named alphabet. -/
theorem program_return (reverse:Bool) (A B:Controller.Program Qubit Qubit)
    (a:Controller.Reports A) (b:Controller.Reports B)
    (T:Controller.Program Final Final) (t:Controller.Reports T) :
    (Controller.leaf T t).output (programOutput C reverse A B a b)=
      (Controller.leaf T t).output (Operational.History.Output.processOutput
        (Controller.leaf A a).signature.val (Controller.leaf B b).signature.val (matrix C reverse)) := by
  rw [programOutput,full_output_return]

end SixBirdsQGGR.Process.OriginalClosedComb
