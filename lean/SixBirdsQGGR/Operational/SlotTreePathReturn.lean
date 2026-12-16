import SixBirdsQGGR.Operational.SlotTreeCodes

/-! Each decoded compiler path has the original selected quantum output.
Consequently every path-dependent readout returns, not only a forgotten sum. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

def compiledPathOutput : (s : Stage) → {I : Type} → [Fintype I] → [DecidableEq I] →
    (C : Compiled (E:=E) (D:=D) s I) → (a b : Qubit) → Codes s C a b →
      History Qubit Qubit → History Qubit Qubit → CMatrix I I → CMatrix Final Final
  | .after,_,_,_,C,_,_,p,_,_,X => (Controller.leaf C p).output X
  | .middle,_,_,_,C,_,b,p,_,k,X => (Controller.leaf (C.tail p.1 b) p.2).output
      ((AssignedPorts.withMemory (E:=D) k).output ((Controller.leaf C.head p.1).output X))
  | .before,_,_,_,C,a,b,p,h,k,X =>
      (Controller.leaf ((C.rest p.1 a).tail p.2.1 b) p.2.2).output
        ((AssignedPorts.withMemory (E:=D) k).output
          ((Controller.leaf (C.rest p.1 a).head p.2.1).output
            ((AssignedPorts.withMemory (E:=E) h).output ((Controller.leaf C.head p.1).output X))))

variable {s : Stage} {I : Type} [Fintype I] [DecidableEq I]

theorem code_path_return (T : Tree E D s I) (a b : Qubit) (p : Codes s (extract T) a b)
    (h k : History Qubit Qubit) (X : CMatrix I I) :
    compiledPathOutput s (extract T) a b p h k X=
      pathOutput T a b (codeEquiv T a b p) h k X := by
  induction T with
  | finish => rfl
  | first next ih =>
    simp only [extract,compiledPathOutput,codeEquiv,Equiv.trans_apply,
      Equiv.sigmaEquivProd_apply,Equiv.uniqueProd_apply,Controller.Reports,Controller.leaf,
      Controller.identity_output,pathOutput]
    exact ih a _ _
  | second next ih =>
    simp only [extract,compiledPathOutput,codeEquiv,Equiv.trans_apply,
      Equiv.sigmaEquivProd_apply,Equiv.uniqueProd_apply,Controller.Reports,Controller.leaf,
      Controller.identity_output,pathOutput]
    exact ih b _ _
  | @step s I J A fi fj fa di dj hs hc next ih =>
    cases s <;>
      simp only [extract,compiledPathOutput,codeEquiv,Controller.enumeratedTails,Equiv.trans_apply,
        Equiv.sigmaCongrRight,Equiv.sigmaCongrLeft,Equiv.sigmaAssoc,Equiv.coe_fn_mk,
        Controller.enumerated_leaf,pathOutput]
    · let q := Controller.enumeratedReports hs hc (fun r => (extract (next r)).head) p.1
      exact ih q.1 ⟨q.2,p.2⟩ ((hs q.1).output X)
    · let q := Controller.enumeratedReports hs hc (fun r => (extract (next r)).head) p.1
      exact ih q.1 ⟨q.2,p.2⟩ ((hs q.1).output X)
    · let q := Controller.enumeratedReports hs hc (fun r => extract (next r)) p
      exact ih q.1 q.2 ((hs q.1).output X)

theorem path_readout_return {V : Type} [AddCommMonoid V] (T : Tree E D s I)
    (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I)
    (F : Paths T a b → CMatrix Final Final → V) :
    (∑ p : Codes s (extract T) a b,F (codeEquiv T a b p) (compiledPathOutput s (extract T) a b p h k X))=
      ∑ q : Paths T a b,F q (pathOutput T a b q h k X) := by
  simp only [code_path_return]
  exact (codeEquiv T a b).sum_comp (fun q => F q (pathOutput T a b q h k X))

end SixBirdsQGGR.Operational.SlotTree
