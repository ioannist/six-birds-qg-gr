import SixBirdsQGGR.Operational.SlotTreePaths

/-! The extracted controller stages return the independently defined original
tree chronology. The bridge holds on every complex input and CP slot history;
no process or desired Born statistic is a premise. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

def middleEvaluate {I : Type} [Fintype I] [DecidableEq I] (C : MiddleCut I D)
    (b : Qubit) (k : History Qubit Qubit) (X : CMatrix I I) : CMatrix Final Final :=
  ∑ p : Controller.Reports C.head,Controller.evaluate (C.tail p b)
    ((AssignedPorts.withMemory (E:=D) k).output ((Controller.leaf C.head p).output X))

def prefixEvaluate {I : Type} [Fintype I] [DecidableEq I] (C : PrefixCut I E D)
    (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) : CMatrix Final Final :=
  ∑ p : Controller.Reports C.head,middleEvaluate (C.rest p a) b k
    ((AssignedPorts.withMemory (E:=E) h).output ((Controller.leaf C.head p).output X))

def compiledEvaluate : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    Compiled (E:=E) (D:=D) s I → Qubit → Qubit → History Qubit Qubit → History Qubit Qubit →
      CMatrix I I → CMatrix Final Final
  | .after,_,_,_,C,_,_,_,_,X => Controller.evaluate C X
  | .middle,_,_,_,C,_,b,_,k,X => middleEvaluate C b k X
  | .before,_,_,_,C,a,b,h,k,X => prefixEvaluate C a b h k X

variable {s : Stage} {I : Type} [Fintype I] [DecidableEq I]

theorem extract_return (T : Tree E D s I) (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) : compiledEvaluate (extract T) a b h k X=evaluate T a b h k X := by
  induction T with
  | finish => rfl
  | first next ih =>
    simp only [extract,compiledEvaluate,prefixEvaluate,Controller.Reports,Controller.leaf,
      Controller.identity_output,Fintype.sum_unique,evaluate]
    exact ih a _
  | second next ih =>
    simp only [extract,compiledEvaluate,middleEvaluate,Controller.Reports,Controller.leaf,
      Controller.identity_output,Fintype.sum_unique,evaluate]
    exact ih b _
  | @step s I J A fi fj fa di dj hs hc next ih =>
    cases s with
    | after =>
      simp only [extract,compiledEvaluate,Controller.enumerated_output,evaluate]
      apply Finset.sum_congr rfl
      intro r _
      exact ih r _
    | middle =>
      simp only [extract,compiledEvaluate,middleEvaluate,Controller.enumerated_leaf,evaluate]
      rw [Controller.enumerated_sum hs hc (fun r => (extract (next r)).head)
        (fun r p => Controller.evaluate ((extract (next r)).tail p b)
          ((AssignedPorts.withMemory (E:=D) k).output ((Controller.leaf (extract (next r)).head p).output
            ((hs r).output X))))]
      apply Finset.sum_congr rfl
      intro r _
      exact ih r _
    | before =>
      simp only [extract,compiledEvaluate,prefixEvaluate,Controller.enumerated_leaf,evaluate]
      rw [Controller.enumerated_sum hs hc (fun r => (extract (next r)).head)
        (fun r p => middleEvaluate ((extract (next r)).rest p a) b k
          ((AssignedPorts.withMemory (E:=E) h).output ((Controller.leaf (extract (next r)).head p).output
            ((hs r).output X))))]
      apply Finset.sum_congr rfl
      intro r _
      exact ih r _

theorem to_data_return (T : Tree E D .before I) (ρ : Density I) (a b : Qubit)
    (h k : History Qubit Qubit) (X : CMatrix I I) :
    StrategyCut.rawOutput (toData T ρ) a b h k X=evaluate T a b h k X :=
  extract_return T a b h k X

theorem compiled_output_return (T : Tree E D .before I) (ρ : Density I) (a b : Qubit)
    (h k : History Qubit Qubit) (X : CMatrix I I) :
    StrategyCut.compiledOutput (toData T ρ) a b h k X=evaluate T a b h k X := by
  rw [StrategyCut.output_return,to_data_return]

end SixBirdsQGGR.Operational.SlotTree
