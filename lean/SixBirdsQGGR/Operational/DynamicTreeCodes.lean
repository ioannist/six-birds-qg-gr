import SixBirdsQGGR.Operational.DynamicTreeCuts
import SixBirdsQGGR.Operational.DynamicTreePaths

/-! Actual compatible public paths of heterogeneous extracted cuts. Codes
contain original controller reports, plus removable administrative units;
neither hidden Kraus labels nor counterfactual padded cut reports are codes. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicTree
open Process Process.LocalOperation
open SlotTree (Stage)

def Codes : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    Compiled s I → Qubit → Qubit → Type
  | .after,_,_,_,C,_,_ => C.R
  | .middle,_,_,_,C,_,b => (r : C.R) × (C.tail r b).R
  | .before,_,_,_,C,a,b => (r : C.R) ×
      (m : (C.rest r a).R) × ((C.rest r a).tail m b).R

instance codesFintype {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (C : Compiled s I) (a b : Qubit) : Fintype (Codes C a b) := by
  cases s <;> dsimp [Codes] <;> infer_instance

instance codesDecidableEq {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (C : Compiled s I) (a b : Qubit) : DecidableEq (Codes C a b) := Classical.decEq _

def codeOutput : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    (C : Compiled s I) → (a b : Qubit) → Codes C a b →
    History Qubit Qubit → History Qubit Qubit → CMatrix I I → CMatrix Final Final
  | .after,_,_,_,C,_,_,p,_,_,X => (C.leaf p).output X
  | .middle,_,_,_,C,_,b,p,_,k,X => ((C.tail p.1 b).leaf p.2).output
      ((AssignedPorts.withMemory (E := C.E p.1) k).output ((C.head p.1).output X))
  | .before,_,_,_,C,a,b,p,h,k,X =>
      (((C.rest p.1 a).tail p.2.1 b).leaf p.2.2).output
        ((AssignedPorts.withMemory (E := (C.rest p.1 a).E p.2.1) k).output
          (((C.rest p.1 a).head p.2.1).output
            ((AssignedPorts.withMemory (E := C.E p.1) h).output ((C.head p.1).output X))))

/-- Forgetting compatible cut codes returns the compiled evaluation. -/
theorem code_forget {s : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (C : Compiled s I) (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    (∑ p : Codes C a b,codeOutput C a b p h k X) = compiledEvaluate C a b h k X := by
  cases s <;> simp only [Codes,codeOutput,compiledEvaluate,DynamicCut.Tail.evaluate,
    DynamicCut.Middle.evaluate,DynamicCut.Prefix.evaluate,Fintype.sum_sigma]

/-- Exact public-history decoding. Only administrative singleton labels are
removed; original public outcomes, including zero branches, remain bijective. -/
def codeEquiv : {s : Stage} → {I : Type} → [Fintype I] → [DecidableEq I] →
    (T : Tree s I) → (a b : Qubit) → Codes (extract T) a b ≃ Paths T a b
  | _,_,_,_,@Tree.finish _ _ _ _ _,_,_ => Equiv.refl Unit
  | _,_,_,_,@Tree.first E _ _ next,a,b =>
      ((Equiv.sigmaEquivProd Unit (Codes (extract (next a)) a b)).trans
        (Equiv.uniqueProd _ Unit)).trans (codeEquiv (next a) a b)
  | _,_,_,_,@Tree.second D _ _ next,a,b =>
      ((Equiv.sigmaEquivProd Unit (Codes (extract (next b)) a b)).trans
        (Equiv.uniqueProd _ Unit)).trans (codeEquiv (next b) a b)
  | _,_,_,_,@Tree.step s _ _ _ _ _ _ _ _ _ _ _ next,a,b =>
      match s with
      | .after => Equiv.sigmaCongrRight (fun r => codeEquiv (next r) a b)
      | .middle =>
          (Equiv.sigmaAssoc (fun r m => ((extract (next r)).tail m b).R)).trans
            (Equiv.sigmaCongrRight (fun r => codeEquiv (next r) a b))
      | .before =>
          (Equiv.sigmaAssoc (fun r p =>
            (m : ((extract (next r)).rest p a).R) ×
              (((extract (next r)).rest p a).tail m b).R)).trans
            (Equiv.sigmaCongrRight (fun r => codeEquiv (next r) a b))

variable {s : Stage} {I : Type} [Fintype I] [DecidableEq I]

/-- Every decoded code returns its original selected full complex output. -/
theorem code_path_return (T : Tree s I) (a b : Qubit) (p : Codes (extract T) a b)
    (h k : History Qubit Qubit) (X : CMatrix I I) :
    codeOutput (extract T) a b p h k X = pathOutput T a b (codeEquiv T a b p) h k X := by
  induction T with
  | finish => rfl
  | first E next ih =>
    simp only [extract,codeOutput,codeEquiv,Equiv.trans_apply,
      Equiv.uniqueProd_apply,
      DynamicCut.Prefix.slot,Controller.identity_output,pathOutput]
    exact ih a _ _
  | second D next ih =>
    simp only [extract,codeOutput,codeEquiv,Equiv.trans_apply,
      Equiv.uniqueProd_apply,
      DynamicCut.Middle.slot,Controller.identity_output,pathOutput]
    exact ih b _ _
  | @step s I _ _ R _ _ J _ _ hs hc next ih =>
    cases s <;>
      simp only [extract,codeOutput,codeEquiv,DynamicCut.Tail.bind,DynamicCut.Middle.bind,
        DynamicCut.Prefix.bind,Equiv.trans_apply,Equiv.sigmaCongrRight,
        Equiv.sigmaAssoc,Equiv.coe_fn_mk,compose_output,pathOutput]
    · exact ih p.1.1 ⟨p.1.2,p.2⟩ ((hs p.1.1).output X)
    · exact ih p.1.1 ⟨p.1.2,p.2⟩ ((hs p.1.1).output X)
    · exact ih p.1 p.2 ((hs p.1).output X)

/-- Every path-dependent additive readout returns under the same bijection. -/
theorem path_readout_return {V : Type*} [AddCommMonoid V] (T : Tree s I)
    (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I)
    (F : Paths T a b → CMatrix Final Final → V) :
    (∑ p : Codes (extract T) a b,F (codeEquiv T a b p) (codeOutput (extract T) a b p h k X)) =
      ∑ q : Paths T a b,F q (pathOutput T a b q h k X) := by
  simp only [code_path_return]
  exact (codeEquiv T a b).sum_comp (fun q => F q (pathOutput T a b q h k X))

end SixBirdsQGGR.Operational.DynamicTree
