import Lean.Util.CollectAxioms
import SixBirdsQGGR.Integration.StagedGates
import SixBirdsQGGR.Substrate.SiblingCensus
import SixBirdsQGGR.Substrate.OriginalAutonomyCensus
import SixBirdsQGGR.Substrate.CanonicalPackages
import SixBirdsQGGR.Operational.Represent
import SixBirdsQGGR.Operational.SectorMarginal
import SixBirdsQGGR.Process.ProbabilityValidity
import SixBirdsQGGR.Process.OriginalStrictWitness.FullStrictLanding
import SixBirdsQGGR.Process.OriginalFutureLanding
import SixBirdsQGGR.Process.OriginalCombRetainedSelectors
import SixBirdsQGGR.Process.RetainedEscapes
import SixBirdsQGGR.Process.Chronological.ExternalMemory
import SixBirdsQGGR.Process.Chronological.ContinuationFactor
import SixBirdsQGGR.Process.Subsystems
import SixBirdsQGGR.Process.Shadows
import SixBirdsQGGR.Process.SAU
import SixBirdsQGGR.Join.F51Bridge
import SixBirdsQGGR.Join.Foreclosure
import SixBirdsQGGR.Join.Status

/-! Original V2.S1.GATE, source-only candidate.

Every delivery below is a closed proof-valued definition. Its proposition is
inferred from ordinary And.intro applied to the fully quantified accepted
theorem values, with @ retaining their complete argument telescopes. This
preserves the actual theorem statements and independent universe parameters
instead of copying an abbreviated version into a target-bearing input record.
These definitions have Prop-valued TYPES and require the same full exported
type/value/axiom inspection as theorem declarations. They are not data counts,
existential proof labels, assumed gate fields or historical compiler claims.

The independent L0/full-boundary package, positive nominal strict package,
larger continuation/event domain and changed-alphabet escapes retain their
different domains. The explicit same-system theorems below connect the
positive instance, L7 task, measured witness, parents, q and schedule.
Stage0Delivery is provisional until ROOT checks/adopts the S0 module.
-/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Integration.Stage1Gate

open Process Operational.Experiments.Physical.Nominal

/-- Original complete Track-A static census and all-natural-power autonomy,
on every actual retained selector and the entire real preparation simplex. -/
def track_a_delivery :=
  And.intro (@Substrate.SiblingCensus.original_L1_CENSUS_static_return)
  (And.intro (@Substrate.OriginalAutonomyContext.all_original_matrix_inputs)
  (And.intro (@Substrate.OriginalAutonomyContext.all_original_census_return)
  (And.intro (@Substrate.OriginalAutonomyContext.all_original_quantum_positive)
  (And.intro (@Substrate.OriginalAutonomyContext.original_zero_power_controls)
  (And.intro (@Substrate.OriginalAutonomyContext.original_metric_only_control)
    (@Substrate.CanonicalPackages.package_join))))))

/-- Independent rules, derived cone, all-point preparation/recognition,
nominal and needed continuation representations, and the actual controls. -/
def independent_operational_delivery :=
  And.intro (@Operational.History.OriginalL0Endpoint.rules_endpoint)
  (And.intro (@Operational.History.OriginalL0Endpoint.cone_endpoint)
  (And.intro (@Operational.History.OriginalL0Endpoint.recognize_endpoint)
  (And.intro (@Operational.History.OriginalL0Endpoint.represent_endpoint)
  (And.intro (@Operational.History.OriginalL0Endpoint.declared_family_endpoint)
  (And.intro (@Operational.History.OriginalL0Endpoint.original_controls_endpoint)
  (And.intro (@Operational.History.OriginalL0Assembly.nominal_reached_parent_row_return)
  (And.intro (@Operational.History.OriginalL0Assembly.linear_inversion_row_return)
  (And.intro (@Operational.History.OriginalL0Assembly.continuation_readout_row_return)
    (@Operational.History.OriginalL0Assembly.continuation_update_row_return)))))))))

/-- Generic bridge and frozen-family implications retain their real hypotheses;
the actual positive package is supplied separately below. -/
def bridge_and_foreclosure_delivery :=
  And.intro (@Packages.pairing_injective_iff_boolean_factor)
  (And.intro (@Packages.pairing_injective_iff_descending_boolean_factor)
  (And.intro (@Packages.semantic_join_has_observation_squares)
  (And.intro (@Packages.RefinementFamily.noLawful_implies_noStrict)
  (And.intro (@Packages.RefinementFamily.anti_obstruction_implies_noStrict)
    (@Packages.RefinementFamily.strict_witness_refutes_obstruction)))))

/-- All-ancilla nominal validity and the fully populated actual strict package,
including independent source coverage and the actual compiled-call ledger. -/
def strict_package_delivery :=
  And.intro (@Process.represented_switch_validity)
  (And.intro (@OriginalStrictWitness.full_original_strict_package_native_landing)
  (And.intro (@OriginalStrictWitness.original_L3_witness_endpoint)
  (And.intro (@OriginalStrictWitness.original_can_fail_control_packet)
  (And.intro (@OriginalStrictWitness.underpaid_control)
  (And.intro (@OriginalStrictWitness.fixed_target_fails_full_source_coverage)
    (@OriginalStrictWitness.fixed_control_fails_full_source_coverage))))))

/-- Actual native future laws, distinct total/event types, least closure,
specified strict pair, restricted-alphabet controls and protocol return. -/
def future_delivery :=
  And.intro (@OriginalFutureLanding.universal_native_seeds)
  (And.intro (@OriginalFutureLanding.normalized_total_closure)
  (And.intro (@OriginalFutureLanding.native_reported_closure)
  (And.intro (@OriginalFutureLanding.native_q_landing)
  (And.intro (@OriginalFutureLanding.native_q_faithful)
  (And.intro (@OriginalFutureLanding.adaptive_future_native_iff)
  (And.intro (@OriginalFutureLanding.least_strict_future_closure)
  (And.intro (@OriginalFutureLanding.finite_future_stabilization)
  (And.intro (@OriginalFutureLanding.canonical_native_gap)
  (And.intro (@OriginalFutureLanding.selected_event_control)
  (And.intro (@OriginalFutureLanding.full_nominal_nonclosure)
  (And.intro (@OriginalFutureLanding.block_channel_invariant)
  (And.intro (@OriginalFutureLanding.block_adaptive_invariant)
    (@OriginalFutureLanding.original_native_protocol_landing)))))))))))))

/-- qG lawfulness is the actual scalar marginal with fixed preparations,
complete nonselective instruments/words/programs and boundary-safe returns. -/
def geometry_lawfulness_delivery :=
  And.intro (@Operational.History.SectorMarginal.cptp_operational_law)
  (And.intro (@Operational.History.SectorMarginal.prepared_fixed_settings)
  (And.intro (@Operational.History.SectorMarginal.declared_word_marginal)
  (And.intro (@Operational.History.SectorMarginal.compiled_program_marginal)
  (And.intro (@Operational.History.SectorMarginal.compiled_live_conditional_total)
    (@Operational.History.SectorMarginal.compiled_absent_conditional)))))

/-- L4 construction: the same quantified process returns all finite retained
outputs; actual calibrated native exclusion and all three escapes follow
at their distinct declared trust/reference/alphabet scopes. -/
def trilemma_and_escape_delivery :=
  And.intro (@OriginalClosedComb.Selector.original_fo_ll_complete)
  (And.intro (@OriginalClosedComb.Selector.f45_calibrated_no_reference_table)
  (And.intro (@WitnessMeasurement.decomposition_mod_annihilator)
  (And.intro (@WitnessMeasurement.measured_trace)
  (And.intro (@CausalCompletion.EscapeAssembly.dropFO_constructed_process)
  (And.intro (@CausalCompletion.EscapeAssembly.dropRS_primitive_native)
  (And.intro (@CausalCompletion.EscapeAssembly.dropRS_constructed_facts)
  (And.intro (@CausalCompletion.EscapeAssembly.dropRS_exact_failures)
  (And.intro (@CausalCompletion.EscapeAssembly.dropTrust_constructed_facts)
  (And.intro (@CausalCompletion.EscapeAssembly.reference_calibration_failure)
    (@CausalCompletion.EscapeAssembly.actual_alphabet_coverage))))))))))

/-- Actual time-delocalized subsystem map and fixed chronological q-prime
return, including every original word, named readout, raw future leaf and
external-memory block. This is the explicitly changed subsystem alphabet. -/
def subsystem_delivery :=
  And.intro (@TimeDelocalized.fragment_controlled_swap)
  (And.intro (@TimeDelocalized.lift_full_block)
  (And.intro (@TimeDelocalized.reports_complete)
  (And.intro (@TimeDelocalized.trusted_iff_f45_calibrated)
  (And.intro (@Chronological.Fixed.all_original_words_return)
  (And.intro (@Chronological.Fixed.named_fS_factor)
  (And.intro (@Chronological.Fixed.named_fS_future_factor)
  (And.intro (@Chronological.Fixed.named_fS_tree_factor)
  (And.intro (@Chronological.Fixed.retained_public_register_return)
  (And.intro (@Chronological.Fixed.all_word_circuits_complete)
  (And.intro (@Chronological.Fixed.zero_report_return)
    (@Chronological.Fixed.external_memory_return)))))))))))

/-- Both-track actual package/F51/formedness and reconstruction retention;
full-domain descent criterion plus both original physical continuations. -/
def retention_delivery :=
  And.intro (@Shadows.both_track_packages)
  (And.intro (@Shadows.both_track_f51)
  (And.intro (@Shadows.track_a_parent_return)
  (And.intro (@Shadows.track_b_parent_return)
  (And.intro (@Shadows.track_a_reconstruction_return)
  (And.intro (@Shadows.track_b_reconstruction_return)
  (And.intro (@Shadows.original_descent_continuation_endpoint)
  (And.intro (@Shadows.positive_branch_conditioning)
    (@Shadows.zero_branch_control))))))))

/-- All six SAME-profile SAU fields, inherited energy/isometry and actual
minimum linear repair; every tolerance keeps its 0 <= eps < 1 premises. -/
def sau_delivery :=
  And.intro (@SAU.inherited_hs_isometry)
  (And.intro (@SAU.exact_direction_span)
  (And.intro (@SAU.energy_is_identity)
  (And.intro (@SAU.all_probes_null_legal)
  (And.intro (@SAU.original_lower_fibers)
  (And.intro (@SAU.same_task_certificate)
  (And.intro (@SAU.same_hidden_rank_one)
  (And.intro (@SAU.attained_one_output)
  (And.intro (@SAU.zero_energy_null_legal_control)
    (@SAU.zero_energy_rejects_actual_target)))))))))

/-- All ten Boolean semantic meanings, priority guards and exact selected
family distributions; the restricted-observation branch stays obstructed. -/
def semantic_audit_delivery :=
  And.intro (@Packages.L8Assessments.TrackA.every_field_semantics)
  (And.intro (@Packages.L8Assessments.TrackA.priority_guards)
  (And.intro (@Packages.L8Assessments.TrackB.every_field_semantics)
  (And.intro (@Packages.L8Assessments.TrackB.priority_guards)
  (And.intro (@Packages.L8Assessments.track_a_distribution)
  (And.intro (@Packages.L8Assessments.track_b_distribution)
  (And.intro (@Packages.L8WithoutRecombination.every_field_semantics)
  (And.intro (@Packages.L8WithoutRecombination.priority_guards)
    (@Packages.L8WithoutRecombination.strict_eligible_false))))))))

/-- Explicit applicability identities: L7 is on the actual positive native
carrier and the SAME parents/q/signed measured task as the strict package. -/
theorem same_system_return (n : PositiveCarrier) :
    Join.Funded.candidate.package.qA = quantumParent ∧
    Join.Funded.candidate.package.qB = geometryParent ∧
    Join.Funded.candidate.namedRefinement = Join.refinement ∧
    Join.Funded.candidate.schedule = Join.schedule ∧
    SignedSAU.lowerView n = (quantumParent n, geometryParent n, Join.schedule n) ∧
    SignedSAU.task n = OriginalStrictWitness.terminalProbe n ∧
    OriginalStrictWitness.terminalProbe n =
      (WitnessModel.readout (positiveRepresent n).val).re :=
  ⟨rfl, rfl, rfl, rfl, rfl, (SignedSAU.terminal_task n).symm,
    OriginalStrictWitness.terminal_probe_trace n⟩

/-- Actual positive witness pair and funded strict certificate, together with
the actual L8 strict verdict and all six SAU fields at one allowed tolerance.
Neither a positive instance nor its required certificates are assumed. -/
theorem positive_landmark_instance :
    ∃ n m : PositiveCarrier,
      quantumParent n = quantumParent m ∧ geometryParent n = geometryParent m ∧
      Join.refinement n = Join.refinement m ∧ Join.schedule n = Join.schedule m ∧
      OriginalStrictWitness.terminalProbe m - OriginalStrictWitness.terminalProbe n = 2 ∧
      Join.Funded.candidate.Certificate ∧
      Packages.JoinClassification.JoinAssessment.classify
        Packages.L8Assessments.TrackB.assessment = Packages.JoinClassification.JoinStatus.strictJoin ∧
      SignedSAU.Certificate (SignedSAU.profile (1/2)) SignedSAU.witnessBridge SignedSAU.actualAnswer := by
  refine ⟨Join.coherent, Join.classical, Join.same_quantum, Join.same_geometry,
    Join.same_refinement, Join.same_schedule, ?_,
    OriginalStrictWitness.original_strict_certificate,
    Packages.L8Assessments.TrackB.classifies, ?_⟩
  · exact OriginalStrictWitness.actual_canonical_values.2.2
  · exact (SAU.same_task_certificate (1/2) (by norm_num) (by norm_num)).1

/-- Closed original positive-landmark mathematical delivery. The inferred
exported type is the exact conjunction of the complete actual endpoint types,
not a record requiring the desired landmark as an input. Receipt/source/axiom
identity and original milestone acceptance remain metatheoretic ROOT duties. -/
def stage1_delivery :=
  And.intro (@StagedGates.stage0_delivery)
  (And.intro (@track_a_delivery)
  (And.intro (@independent_operational_delivery)
  (And.intro (@bridge_and_foreclosure_delivery)
  (And.intro (@strict_package_delivery)
  (And.intro (@future_delivery)
  (And.intro (@geometry_lawfulness_delivery)
  (And.intro (@trilemma_and_escape_delivery)
  (And.intro (@subsystem_delivery)
  (And.intro (@retention_delivery)
  (And.intro (@sau_delivery)
  (And.intro (@semantic_audit_delivery)
  (And.intro (@same_system_return)
    (@positive_landmark_instance)))))))))))))

end SixBirdsQGGR.Integration.Stage1Gate

end
