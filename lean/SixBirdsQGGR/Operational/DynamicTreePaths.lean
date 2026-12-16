import SixBirdsQGGR.Operational.DynamicTree

/-! Selected native histories retain every original public report, before any
cut extraction or carrier embedding. Stage indexing proves the exact lab trace. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicTree
open Process Process.LocalOperation
open SlotTree (Stage)

def pathOutput : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    (T : Tree s I) → (a b : Qubit) → Paths T a b →
    History Qubit Qubit → History Qubit Qubit → CMatrix I I → CMatrix Final Final
  | _, _, _, _, @Tree.finish _ _ _ g _, _, _, _, _, _, X => g.output X
  | _, _, _, _, @Tree.step _ _ _ _ _ _ _ _ _ _ hs _ next, a, b, p, h, k, X =>
      pathOutput (next p.1) a b p.2 h k ((hs p.1).output X)
  | _, _, _, _, @Tree.first E _ _ next, a, b, p, h, k, X =>
      pathOutput (next a) a b p h k ((AssignedPorts.withMemory (E := E) h).output X)
  | _, _, _, _, @Tree.second D _ _ next, a, b, p, h, k, X =>
      pathOutput (next b) a b p h k ((AssignedPorts.withMemory (E := D) k).output X)

inductive Slot where
  | a | b
  deriving DecidableEq

def required : Stage → List Slot
  | .before => [.a, .b]
  | .middle => [.b]
  | .after => []

def visits : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    (T : Tree s I) → (a b : Qubit) → Paths T a b → List Slot
  | _, _, _, _, @Tree.finish _ _ _ _ _, _, _, _ => []
  | _, _, _, _, @Tree.step _ _ _ _ _ _ _ _ _ _ _ _ next, a, b, p =>
      visits (next p.1) a b p.2
  | _, _, _, _, @Tree.first _ _ _ next, a, b, p => .a :: visits (next a) a b p
  | _, _, _, _, @Tree.second _ _ _ next, a, b, p => .b :: visits (next b) a b p

variable {s : Stage} {I : Type} [Fintype I] [DecidableEq I]

/-- Every retained original path has exactly the stage-required lab visits. -/
theorem visits_return (T : Tree s I) (a b : Qubit) (p : Paths T a b) :
    visits T a b p = required s := by
  induction T with
  | finish => rfl
  | step R J hs hc next ih => exact ih p.1 p.2
  | first E next ih => simp only [visits, ih, required]
  | second D next ih => simp only [visits, ih, required]

/-- Forgetting the original public path returns the independent native output,
for every complex input and every pair of CP slot histories. -/
theorem path_forget (T : Tree s I) (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) :
    (∑ p : Paths T a b, pathOutput T a b p h k X) = evaluate T a b h k X := by
  induction T with
  | finish g hc =>
    change (∑ _ : Unit, g.output X) = g.output X
    exact Fintype.sum_unique _
  | step R J hs hc next ih =>
    simp only [Paths, pathOutput, evaluate, Fintype.sum_sigma, ih]
  | first E next ih => exact ih a _
  | second D next ih => exact ih b _

/-- Selected histories are unnormalized positive outputs, including zero ones. -/
theorem path_positive (T : Tree s I) (a b : Qubit) (p : Paths T a b)
    (h k : History Qubit Qubit) (X : CMatrix I I) (hX : X.PosSemidef) :
    (pathOutput T a b p h k X).PosSemidef := by
  induction T with
  | finish => exact krausMap_positive _ _ hX
  | step R J hs hc next ih => exact ih p.1 p.2 _ (krausMap_positive _ _ hX)
  | first E next ih => exact ih a _ _ (krausMap_positive _ _ hX)
  | second D next ih => exact ih b _ _ (krausMap_positive _ _ hX)

end SixBirdsQGGR.Operational.DynamicTree
