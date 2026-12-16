import SixBirdsQGGR.Operational.FiniteReports

/-! A typed finite operation tree with two explicit external slots.
The stage index certifies one A visit followed by one B visit on every path.
No source/channel cuts, process, cone or representation conclusion is supplied.
Ordinary nodes accept arbitrary finite public outcome alphabets and changing
finite intermediate carriers. The two lab cut memories E,D are declared. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation

inductive Stage where
  | before | middle | after

set_option autoImplicit false
inductive Tree (E D : Type) [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D] :
    Stage → (I : Type) → [Fintype I] → [DecidableEq I] → Type 1 where
  | finish {I : Type} [Fintype I] [DecidableEq I] (h : History I Final) (hc : h.complete) : Tree E D .after I
  | step {s : Stage} {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
      [DecidableEq I] [DecidableEq J] (h : Reported I J A) (hc : (forget h).complete)
      (next : A → Tree E D s J) : Tree E D s I
  | first (next : Qubit → Tree E D .middle (Qubit×E)) : Tree E D .before (Qubit×E)
  | second (next : Qubit → Tree E D .after (Qubit×D)) : Tree E D .middle (Qubit×D)

set_option autoImplicit true
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

/-- Independent physical chronology, before extraction of controller stages. -/
def evaluate : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    Tree E D s I → Qubit → Qubit → History Qubit Qubit → History Qubit Qubit →
      CMatrix I I → CMatrix Final Final
  | _,_,_,_,@Tree.finish _ _ _ _ _ _ _ _ _ g _,_,_,_,_,X => g.output X
  | _,_,_,_,@Tree.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ next,a,b,h,k,X => ∑ r,evaluate (next r) a b h k ((hs r).output X)
  | _,_,_,_,.first next,a,b,h,k,X => evaluate (next a) a b h k ((AssignedPorts.withMemory (E:=E) h).output X)
  | _,_,_,_,.second next,a,b,h,k,X => evaluate (next b) a b h k ((AssignedPorts.withMemory (E:=D) k).output X)

/-- Public controller paths for fixed external lab reports. Hidden labels do
not select a path. A/B labels remain separate external reports. -/
def Paths : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    Tree E D s I → Qubit → Qubit → Type
  | _,_,_,_,@Tree.finish _ _ _ _ _ _ _ _ _ _ _,_,_ => Unit
  | _,_,_,_,@Tree.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next,a,b => (r : _) × Paths (next r) a b
  | _,_,_,_,.first next,a,b => Paths (next a) a b
  | _,_,_,_,.second next,a,b => Paths (next b) a b

instance pathsFintype {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (T : Tree E D s I) (a b : Qubit) : Fintype (Paths T a b) := by
  induction T with
  | finish => exact inferInstanceAs (Fintype Unit)
  | step hs hc next ih =>
    letI (r : _) : Fintype (Paths (next r) a b) := ih r
    exact inferInstanceAs (Fintype ((r : _) × Paths (next r) a b))
  | first next ih => exact ih a
  | second next ih => exact ih b

instance pathsDecidableEq {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (T : Tree E D s I) (a b : Qubit) : DecidableEq (Paths T a b) := Classical.decEq _

end SixBirdsQGGR.Operational.SlotTree
