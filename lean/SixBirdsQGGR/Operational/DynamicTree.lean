import SixBirdsQGGR.Operational.SlotTree

/-! Native finite operation trees with occurrence-local lab memories. Public
reports can change both intermediate carriers and every later slot memory.
No cuts, compiled channels, process or target output are fields of this source. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicTree
open Process Process.LocalOperation
open SlotTree (Stage)

set_option autoImplicit false
inductive Tree : Stage → (I : Type) → [Fintype I] → [DecidableEq I] → Type 1 where
  | finish {I : Type} [Fintype I] [DecidableEq I]
      (h : History I Final) (hc : h.complete) : Tree .after I
  | step {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
      (R : Type) [Fintype R] [DecidableEq R]
      (J : R → Type) [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
      (hs : (r : R) → History I (J r)) (hc : (∑ r, (hs r).effect) = 1)
      (next : (r : R) → Tree s (J r)) : Tree s I
  | first (E : Type) [Fintype E] [DecidableEq E]
      (next : Qubit → Tree .middle (Qubit × E)) : Tree .before (Qubit × E)
  | second (D : Type) [Fintype D] [DecidableEq D]
      (next : Qubit → Tree .after (Qubit × D)) : Tree .middle (Qubit × D)
set_option autoImplicit true

/-- Independent native chronology on every complex input and CP slot history. -/
def evaluate : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    Tree s I → Qubit → Qubit → History Qubit Qubit → History Qubit Qubit →
      CMatrix I I → CMatrix Final Final
  | _, _, _, _, @Tree.finish _ _ _ g _, _, _, _, _, X => g.output X
  | _, _, _, _, @Tree.step _ _ _ _ _ _ _ _ _ _ hs _ next, a, b, h, k, X =>
      ∑ r, evaluate (next r) a b h k ((hs r).output X)
  | _, _, _, _, @Tree.first E _ _ next, a, b, h, k, X =>
      evaluate (next a) a b h k ((AssignedPorts.withMemory (E := E) h).output X)
  | _, _, _, _, @Tree.second D _ _ next, a, b, h, k, X =>
      evaluate (next b) a b h k ((AssignedPorts.withMemory (E := D) k).output X)

/-- All original public paths at fixed external lab reports. Hidden Kraus
labels never select a public path, and zero branches remain in the type. -/
def Paths : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    Tree s I → Qubit → Qubit → Type
  | _, _, _, _, @Tree.finish _ _ _ _ _, _, _ => Unit
  | _, _, _, _, @Tree.step _ _ _ _ _ _ _ _ _ _ _ _ next, a, b => (r : _) × Paths (next r) a b
  | _, _, _, _, @Tree.first _ _ _ next, a, b => Paths (next a) a b
  | _, _, _, _, @Tree.second _ _ _ next, a, b => Paths (next b) a b

instance pathsFintype {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (T : Tree s I) (a b : Qubit) : Fintype (Paths T a b) := by
  induction T with
  | finish => exact inferInstanceAs (Fintype Unit)
  | step R J hs hc next ih =>
    letI (r : R) : Fintype (Paths (next r) a b) := ih r
    exact inferInstanceAs (Fintype ((r : R) × Paths (next r) a b))
  | first E next ih => exact ih a
  | second D next ih => exact ih b

instance pathsDecidableEq {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (T : Tree s I) (a b : Qubit) : DecidableEq (Paths T a b) := Classical.decEq _

end SixBirdsQGGR.Operational.DynamicTree
