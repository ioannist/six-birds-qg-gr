import SixBirdsQGGR.Operational.SlotTreeCuts

/-! Original operation-tree public paths and their independent selected
chronology. A derived path trace checks the exact number/order of lab visits.
All zero paths remain, and no selected output is normalized. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

def pathOutput : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    (T : Tree E D s I) → (a b : Qubit) → Paths T a b →
    History Qubit Qubit → History Qubit Qubit → CMatrix I I → CMatrix Final Final
  | _,_,_,_,@Tree.finish _ _ _ _ _ _ _ _ _ g _,_,_,_,_,_,X => g.output X
  | _,_,_,_,@Tree.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ next,a,b,p,h,k,X =>
      pathOutput (next p.1) a b p.2 h k ((hs p.1).output X)
  | _,_,_,_,.first next,a,b,p,h,k,X =>
      pathOutput (next a) a b p h k ((AssignedPorts.withMemory (E:=E) h).output X)
  | _,_,_,_,.second next,a,b,p,h,k,X =>
      pathOutput (next b) a b p h k ((AssignedPorts.withMemory (E:=D) k).output X)

inductive Slot where
  | a | b
  deriving DecidableEq

def required : Stage → List Slot
  | .before => [.a,.b]
  | .middle => [.b]
  | .after => []

def visits : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    (T : Tree E D s I) → (a b : Qubit) → Paths T a b → List Slot
  | _,_,_,_,@Tree.finish _ _ _ _ _ _ _ _ _ _ _,_,_,_ => []
  | _,_,_,_,@Tree.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next,a,b,p => visits (next p.1) a b p.2
  | _,_,_,_,.first next,a,b,p => .a::visits (next a) a b p
  | _,_,_,_,.second next,a,b,p => .b::visits (next b) a b p

variable {s : Stage} {I : Type} [Fintype I] [DecidableEq I]

theorem visits_return (T : Tree E D s I) (a b : Qubit) (p : Paths T a b) :
    visits T a b p=required s := by
  induction T with
  | finish => rfl
  | step hs hc next ih => exact ih p.1 p.2
  | first next ih => simp only [visits,ih,required]
  | second next ih => simp only [visits,ih,required]

theorem path_forget (T : Tree E D s I) (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) : (∑ p : Paths T a b,pathOutput T a b p h k X)=evaluate T a b h k X := by
  induction T with
  | finish g hc =>
    change (∑ _ : Unit,g.output X)=g.output X
    exact Fintype.sum_unique _
  | step hs hc next ih =>
    simp only [Paths,pathOutput,evaluate,Fintype.sum_sigma,ih]
  | first next ih => exact ih a _
  | second next ih => exact ih b _

theorem path_positive (T : Tree E D s I) (a b : Qubit) (p : Paths T a b)
    (h k : History Qubit Qubit) (X : CMatrix I I) (hX : X.PosSemidef) :
    (pathOutput T a b p h k X).PosSemidef := by
  induction T with
  | finish => exact krausMap_positive _ _ hX
  | step hs hc next ih => exact ih p.1 p.2 _ (krausMap_positive _ _ hX)
  | first next ih => exact ih a _ _ (krausMap_positive _ _ hX)
  | second next ih => exact ih b _ _ (krausMap_positive _ _ hX)

end SixBirdsQGGR.Operational.SlotTree
