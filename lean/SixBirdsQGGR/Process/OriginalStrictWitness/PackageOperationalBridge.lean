import SixBirdsQGGR.Process.OriginalStrictWitness.NativeTerminalProbe
import SixBirdsQGGR.Process.OriginalFutureLanding

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalStrictWitness
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal

/-- The common source domain is the entire positive nominal regime. -/
theorem independent_source_coverage : Sources.plan.Independent Nominal.Join.package.qA Nominal.Join.package.qB :=
 Sources.independent

theorem every_carried_state_prepared (n:PositiveCarrier) :
 ∃(ψ:Sources.Target)(ρ:Sources.Control)(z:Unit),
 state (initialPublic (inputPreparation ψ ρ))=n.val.val := by
 obtain ⟨p,hp⟩:=Sources.prepare_surjective n
 exact ⟨p.1,p.2.1,p.2.2,(prepared_input_state p.1 p.2.1 p.2.2).symm.trans (congrArg (fun k=>k.val.val) hp)⟩

theorem native_parent_observation_squares (n:PositiveCarrier) :
 Nominal.Join.package.laws.πA (Nominal.Join.package.L n)=quantumParent n ∧
 Nominal.Join.package.laws.πB (Nominal.Join.package.L n)=geometryParent n :=
 ⟨Nominal.Join.quantum_projection n,Nominal.Join.geometry_projection n⟩

theorem quantum_claim_native (n:PositiveCarrier) (q:Nominal.Join.QuantumQuestion) :
 Nominal.Join.laws.statusU (Nominal.Join.laws.claimA q) n =
 event (advance n.val.val flagTree (flagLeaf q.sector)) q.leftWord q.rightWord
  q.leftReport q.rightReport q.finalSetting q.finalReport / geometry n.val q.sector := rfl

theorem quantum_claim_conditional_comb (n:PositiveCarrier) (q:Nominal.Join.QuantumQuestion) :
 Nominal.Join.laws.statusU (Nominal.Join.laws.claimA q) n =
 (bornFinal (TrustedLab.wordChoi q.leftWord q.leftReport)
  (TrustedLab.wordChoi q.rightWord q.rightReport) (LocalFrame.finalEffect q.finalSetting q.finalReport)
  (conditionalComb (matrix n.val.val) q.sector)).re :=
 quantum_return _ _ _ _ _ _ _ _

theorem geometry_claim_native (n:PositiveCarrier) (c:Qubit) :
 Nominal.Join.laws.statusU (Nominal.Join.laws.claimB c) n=
 protocol n.val [] [] () () .discard 0 .sector c := rfl

theorem all_claim_status_squares : Nominal.Join.laws.Statuses := Nominal.Join.laws_exact.2.2.2.1

theorem all_claim_roles : Nominal.Join.laws.rolePreserved := Nominal.Join.laws_exact.2.2.2.2.1

theorem actual_route_word (n:PositiveCarrier) :
 runWord Nominal.Join.package.action Nominal.Join.package.routeWordA n=Nominal.Join.dephased n ∧
 runWord Nominal.Join.package.action Nominal.Join.package.routeWordB n=Nominal.Join.dephased n := ⟨rfl,rfl⟩

theorem actual_route_native (n:PositiveCarrier) :
 (runWord Nominal.Join.package.action Nominal.Join.package.routeWordA n).val.val=dephasePhysical n.val.val ∧
 (runWord Nominal.Join.package.action Nominal.Join.package.routeWordB n).val.val=dephasePhysical n.val.val :=
 ⟨Nominal.Join.dephased_native n,Nominal.Join.dephased_native n⟩

theorem actual_route_intertwining : Nominal.Join.package.ProtocolRoutes := Nominal.Join.package_join.2.2.2.1

theorem all_cross_residuals (n:PositiveCarrier) : Nominal.Join.laws.residualPasses n :=
 Nominal.Join.laws_exact.2.2.2.2.2 n

theorem common_formed_exact : Nominal.Join.package.formedR=Set.univ := Sources.formed_exact

theorem all_composites_fixed (n:PositiveCarrier) : Nominal.Join.package.ER n=n := Nominal.Join.package_reconstruction n

theorem all_reconstructions_idempotent (n:PositiveCarrier) :
 Nominal.Join.package.EA (Nominal.Join.package.EA n)=Nominal.Join.package.EA n ∧
 Nominal.Join.package.EB (Nominal.Join.package.EB n)=Nominal.Join.package.EB n ∧
 Nominal.Join.package.ER (Nominal.Join.package.ER n)=Nominal.Join.package.ER n :=
 Nominal.Join.package.reconstructions_idempotent Nominal.Join.package_join.1 n

theorem all_parent_formed_fixed : Nominal.Join.package.Formed := Nominal.Join.package_join.2.1

theorem actual_parent_retention (n:PositiveCarrier) :
 quantumParent (Nominal.Join.package.ER n)=quantumParent n ∧
 geometryParent (Nominal.Join.package.ER n)=geometryParent n := Nominal.Join.package_retention n

theorem actual_reconstruction_retention (n:PositiveCarrier) :
 Nominal.Join.package.EA (Nominal.Join.package.ER n)=Nominal.Join.package.EA n ∧
 Nominal.Join.package.EB (Nominal.Join.package.ER n)=Nominal.Join.package.EB n :=
 Nominal.Join.package_reconstruction_retention n

theorem named_q_native (n:PositiveCarrier) :
 matrix (dephasePhysical n.val.val)=Nominal.Join.Funded.candidate.namedRefinement n :=
 (OriginalFutureLanding.named_nominal_refinement n).1

theorem named_schedule_native (n:PositiveCarrier) :
 Nominal.Join.Funded.candidate.schedule n=(initial (source n.val)).schedule := rfl

theorem full_f51_return : Nominal.Join.laws.Exact := Nominal.Join.laws_exact

theorem full_package_return : Nominal.Join.package.PackageJoin := Nominal.Join.package_join

/-- Continuations are interpreted on the actual Physical continuation carrier,
including subnormalized selected outcomes, not by asserting nominal closure. -/
theorem future_probe_return (s:State) (T:InstrumentTrees.Protocol) (l:InstrumentTrees.Leaves T) :
 CalibratedWitness.statistic (advance s T l)=
 (WitnessModel.readout (InstrumentTrees.branch T l (matrix s))).re :=
 CalibratedWitness.statistic_tree_return s T l

end SixBirdsQGGR.Process.OriginalStrictWitness
