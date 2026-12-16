import Lean.Util.CollectAxioms
import SixBirdsQGGR.Integration.FiniteTheorem
import SixBirdsQGGR.Integration.Instances

/-! Original V2.S0.GATE, Stage 0 only.

The mathematical payload is constructed below from the accepted integration
proofs. The generic conditional theorem keeps its four universe parameters;
the instance remains the particular finite Type-0 construction. Neither the
record nor Lean asserts that a historical compiler, axiom audit or review ran.
Those duties are checked by the separately source-bound evidence intake.
No Stage-1, continuum, common-universal-model or physical settlement follows.
-/

set_option maxHeartbeats 200000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Integration.StagedGates

open QuantumObservability

universe u v w z

/-- Exact mathematical payload for original Stage-0 delivery. The first field
retains every raw hypothesis inside the transparent universal components;
the second and third refer to the actual constructed finite inputs/outputs.
No audit-history proposition is inserted as an axiom or an assumed field. -/
structure Stage0Delivery : Prop where
  conditionalTheorem :
    FiniteTheorem.CodeComponent.{u,v} ∧
      FiniteTheorem.ModularReplicaComponent.{u,v,w,z} ∧
      FiniteTheorem.MediationRoutesComponent.{u,v,w}
  constructedInstance : Instances.ConstructedOutputs
  nonemptyInputs :
    ∃ (ρ8 : Density (Fin 8)) (ρ16 : Density (Fin 16))
      (ρtensor : Density (TensorGraph.A × TensorGraph.B)),
      ρ8 = Instances.code8GraphInput ∧ ρ16 = Instances.code16Input ∧
        ρtensor = Instances.graphState ∧ Instances.ConstructedOutputs

/-- Populated delivery, with no target, desired output or delivery certificate
as an input. Its proof consumes the established generic law and the separately
constructed native finite instance, rather than record nonemptiness alone. -/
theorem stage0_delivery : Stage0Delivery.{u,v,w,z} :=
  ⟨FiniteTheorem.finite_integration.{u,v,w,z},
    Instances.actual_instantiated_integration.2,
    Instances.concrete_nonempty_endpoint⟩

/-- Exact mathematical return to the original theorem-and-instance clause.
The exported proof is closed; the metatheoretic audit remains separate. -/
theorem stage0_delivery_return :
    (FiniteTheorem.CodeComponent.{u,v} ∧
      FiniteTheorem.ModularReplicaComponent.{u,v,w,z} ∧
      FiniteTheorem.MediationRoutesComponent.{u,v,w}) ∧
      Instances.ConstructedOutputs :=
  ⟨(stage0_delivery.{u,v,w,z}).conditionalTheorem,
    (stage0_delivery.{u,v,w,z}).constructedInstance⟩

end SixBirdsQGGR.Integration.StagedGates
