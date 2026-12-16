import SixBirdsQGGR.Operational.SlotTree

/-! Extract the three controller stages from slot occurrences in the actual
operation tree. No stage heads or continuation programs are inputs. Their
public report translations remain explicit after finite alphabet enumeration. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

structure MiddleCut (I D : Type) [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D] where
  head : Controller.Program I (Qubit×D)
  tail : Controller.Reports head → Qubit → Controller.Program (Qubit×D) Final

structure PrefixCut (I E D : Type) [Fintype I] [Fintype E] [Fintype D]
    [DecidableEq I] [DecidableEq E] [DecidableEq D] where
  head : Controller.Program I (Qubit×E)
  rest : Controller.Reports head → Qubit → MiddleCut (Qubit×E) D

def Compiled (s : Stage) (I : Type) [Fintype I] [DecidableEq I] : Type 1 :=
  match s with
  | .after => Controller.Program I Final
  | .middle => MiddleCut I D
  | .before => PrefixCut I E D

def extract : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    Tree E D s I → Compiled (E:=E) (D:=D) s I
  | _,_,_,_, @Tree.finish _ _ _ _ _ _ _ _ _ h hc => .halt h hc
  | _,_,_,_, .second next =>
      ⟨.halt (Controller.identityHistory _) Controller.identity_complete,fun _ b => extract (next b)⟩
  | _,_,_,_, .first next =>
      ⟨.halt (Controller.identityHistory _) Controller.identity_complete,fun _ a => extract (next a)⟩
  | _,_,_,_, @Tree.step _ _ _ _ _ _ s _ _ _ _ _ _ _ _ h hc next =>
      match s with
      | .after => Controller.enumerated h hc (fun r => extract (next r))
      | .middle =>
          let heads := fun r => (extract (next r)).head
          ⟨Controller.enumerated h hc heads,fun p b =>
            let q := Controller.enumeratedReports h hc heads p
            (extract (next q.1)).tail q.2 b⟩
      | .before =>
          let heads := fun r => (extract (next r)).head
          ⟨Controller.enumerated h hc heads,fun p a =>
            let q := Controller.enumeratedReports h hc heads p
            (extract (next q.1)).rest q.2 a⟩

def finalProgram {I : Type} [Fintype I] [DecidableEq I] (T : Tree E D .after I) :
    Controller.Program I Final := extract T

def middleCut {I : Type} [Fintype I] [DecidableEq I] (T : Tree E D .middle I) :
    MiddleCut I D := extract T

def prefixCut {I : Type} [Fintype I] [DecidableEq I] (T : Tree E D .before I) :
    PrefixCut I E D := extract T

variable {I : Type} [Fintype I] [DecidableEq I]

def toData (T : Tree E D .before I) (ρ : Density I) : StrategyCut.Data I E D where
  initial := ρ
  prepare := (prefixCut T).head
  link := fun p a => ((prefixCut T).rest p a).head
  last := fun p a l b => ((prefixCut T).rest p a).tail l b

end SixBirdsQGGR.Operational.SlotTree
