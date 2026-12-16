import SixBirdsQGGR.Completion.OrderSharedJoin

/-! A calibrated preparation split exists for every intended setting.
The bound already gives an observer the entire probability law. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay.Capability
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Process Mediation Packages Mediation.FixedMediatorWords RowWitnesses RowTransports
open Earned



theorem prepared_split :
    ∀ r : Row, ∃ m : Model, Pair r m ∧ JoinPredicate m ∧ ¬ JoinPredicate (fixed m) ∧
      law m = law (fixed m) ∧
      (∀ f : Measure Data → ℝ, 1/2 ≤ max (1 - f (law m)) (f (law (fixed m)))) := by
  intro r
  obtain ⟨m,he,ht,hs,hg,hc,hj⟩ := sourced_join r
  have hp := make_pair r m he ht hs hg hc hj
  refine ⟨m,hp,hj,?_,(law_bound m).1,(law_bound m).2.1⟩
  intro h
  have heq := ((fixed_labels r r m he.admission hc .join).mp h).1
  cases heq

#print axioms prepared_split

end SixBirdsQGGR.Completion.Assay.Capability
