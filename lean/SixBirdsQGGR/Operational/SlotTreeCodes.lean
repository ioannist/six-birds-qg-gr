import SixBirdsQGGR.Operational.SlotTreeReturn

/-! Exact public-history equivalences between the original operation tree and
the extracted controller stages. Administrative halt units and finite report
enumerations are removed by bijections, not by deleting physical outcomes. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.Controller
open Process Process.LocalOperation
variable {I J O A : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq O]

def enumeratedTails (h : Reported I J A) (hc : (forget h).complete) (next : A → Program J O)
    (Tail : (a : A) → Reports (next a) → Type) :
    ((p : Reports (enumerated h hc next)) ×
      Tail (enumeratedReports h hc next p).1 (enumeratedReports h hc next p).2) ≃
        (a : A) × (q : Reports (next a)) × Tail a q :=
  (Equiv.sigmaCongrLeft (β:=fun q : (a : A) × Reports (next a) => Tail q.1 q.2)
    (enumeratedReports h hc next)).trans (Equiv.sigmaAssoc Tail)

end SixBirdsQGGR.Operational.Controller
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

def Codes : (s : Stage) → {I : Type} → [Fintype I] → [DecidableEq I] →
    Compiled (E:=E) (D:=D) s I → Qubit → Qubit → Type
  | .after,_,_,_,C,_,_ => Controller.Reports C
  | .middle,_,_,_,C,_,b => (p : Controller.Reports C.head) × Controller.Reports (C.tail p b)
  | .before,_,_,_,C,a,b => (p : Controller.Reports C.head) ×
      (l : Controller.Reports (C.rest p a).head) × Controller.Reports ((C.rest p a).tail l b)

instance codesFintype (s : Stage) {I : Type} [Fintype I] [DecidableEq I]
    (C : Compiled (E:=E) (D:=D) s I) (a b : Qubit) : Fintype (Codes s C a b) := by
  cases s <;> dsimp [Codes] <;> infer_instance

instance codesDecidableEq (s : Stage) {I : Type} [Fintype I] [DecidableEq I]
    (C : Compiled (E:=E) (D:=D) s I) (a b : Qubit) : DecidableEq (Codes s C a b) := Classical.decEq _

def codeEquiv : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    (T : Tree E D s I) → (a b : Qubit) → Codes s (extract T) a b ≃ Paths T a b
  | _,_,_,_, @Tree.finish _ _ _ _ _ _ _ _ _ _ _,_,_ => Equiv.refl Unit
  | _,_,_,_, .first next,a,b =>
      ((Equiv.sigmaEquivProd Unit (Codes .middle (extract (next a)) a b)).trans
        (Equiv.uniqueProd _ Unit)).trans (codeEquiv (next a) a b)
  | _,_,_,_, .second next,a,b =>
      ((Equiv.sigmaEquivProd Unit (Codes .after (E:=E) (D:=D) (extract (next b)) a b)).trans
        (Equiv.uniqueProd _ Unit)).trans (codeEquiv (next b) a b)
  | _,_,_,_, @Tree.step _ _ _ _ _ _ s _ _ _ _ _ _ _ _ hs hc next,a,b =>
      match s with
      | .after =>
          (Controller.enumeratedReports hs hc (fun r => extract (next r))).trans
            (Equiv.sigmaCongrRight (fun r => codeEquiv (next r) a b))
      | .middle =>
          (Controller.enumeratedTails hs hc (fun r => (extract (next r)).head)
            (fun r p => Controller.Reports ((extract (next r)).tail p b))).trans
              (Equiv.sigmaCongrRight (fun r => codeEquiv (next r) a b))
      | .before =>
          (Controller.enumeratedTails hs hc (fun r => (extract (next r)).head)
            (fun r p => (l : Controller.Reports ((extract (next r)).rest p a).head) ×
              Controller.Reports (((extract (next r)).rest p a).tail l b))).trans
                (Equiv.sigmaCongrRight (fun r => codeEquiv (next r) a b))

end SixBirdsQGGR.Operational.SlotTree
