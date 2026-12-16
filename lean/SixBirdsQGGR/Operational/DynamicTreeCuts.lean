import SixBirdsQGGR.Operational.DynamicTree
import SixBirdsQGGR.Operational.DynamicCuts

/-! Structural extraction of branch-dependent cut alphabets and memories from
the actual source. No desired output or supplied cut is an extractor input. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicTree
open Process Process.LocalOperation
open SlotTree (Stage)

def Compiled (s:Stage) (I:Type) [Fintype I] [DecidableEq I] : Type 1 :=
  match s with
  | .after => DynamicCut.Tail I
  | .middle => DynamicCut.Middle I
  | .before => DynamicCut.Prefix I

def extract : {s:Stage} → {I:Type} → [Fintype I] → [DecidableEq I] →
    Tree s I → Compiled s I
  | _,_,_,_,@Tree.finish _ _ _ h hc => .halt h hc
  | _,_,_,_,@Tree.second D _ _ next => .slot D (fun b => extract (next b))
  | _,_,_,_,@Tree.first E _ _ next => .slot E (fun a => extract (next a))
  | _,_,_,_,@Tree.step s _ _ _ _ _ _ _ _ _ hs hc next =>
      match s with
      | .after => .bind hs hc (fun r => extract (next r))
      | .middle => .bind hs hc (fun r => extract (next r))
      | .before => .bind hs hc (fun r => extract (next r))

def compiledEvaluate {s:Stage} {I:Type} [Fintype I] [DecidableEq I]
    (C:Compiled s I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) : CMatrix Final Final :=
  match s with
  | .after => C.evaluate X
  | .middle => C.evaluate b k X
  | .before => C.evaluate a b h k X

theorem extract_return {s:Stage} {I:Type} [Fintype I] [DecidableEq I]
    (T:Tree s I) (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    compiledEvaluate (extract T) a b h k X=evaluate T a b h k X := by
  induction T with
  | finish g hc => simp [extract,compiledEvaluate,DynamicCut.Tail.halt,
      DynamicCut.Tail.evaluate,evaluate]
  | first E next ih =>
      simpa [extract,compiledEvaluate,DynamicCut.Prefix.slot,DynamicCut.Prefix.evaluate,
        Controller.identity_output,evaluate] using ih a _
  | second D next ih =>
      simpa [extract,compiledEvaluate,DynamicCut.Middle.slot,DynamicCut.Middle.evaluate,
        Controller.identity_output,evaluate] using ih b _
  | @step s I _ _ R _ _ J _ _ hs hc next ih =>
      cases s <;>
        simp only [extract,compiledEvaluate,DynamicCut.Tail.bind_evaluate,
          DynamicCut.Middle.bind_evaluate,DynamicCut.Prefix.bind_evaluate,evaluate] <;>
        apply Finset.sum_congr rfl <;> intro r _ <;> exact ih r _

end SixBirdsQGGR.Operational.DynamicTree
