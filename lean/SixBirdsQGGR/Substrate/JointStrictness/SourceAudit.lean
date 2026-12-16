import SixBirdsQGGR.Substrate.JointStrictness
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
 let env ← getEnv
 let roots : Array Name := #[`SixBirdsQGGR.Substrate.JointStrictness.quad_sum,
  `SixBirdsQGGR.Substrate.JointStrictness.quad_nonnegative,
  `SixBirdsQGGR.Substrate.JointStrictness.quad_weighted,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_square_encoding,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor_lambda_sum,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor_lambda_weighted,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor_lambda_nonzero,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor_scale_positive,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor_amplitude_positive,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor_amplitude_sum,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor_amplitude_nonconstant,
  `SixBirdsQGGR.Substrate.JointStrictness.amplitude_weighted_return,
  `SixBirdsQGGR.Substrate.JointStrictness.retained_anchor_weight,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_quantum_amplitude_pair,
  `SixBirdsQGGR.Substrate.JointStrictness.quad_anchor,
  `SixBirdsQGGR.Substrate.JointStrictness.quad_square_sum,
  `SixBirdsQGGR.Substrate.JointStrictness.square_anchor_coordinate,
  `SixBirdsQGGR.Substrate.JointStrictness.uniform_preparation_coordinate,
  `SixBirdsQGGR.Substrate.JointStrictness.perturbed_preparation_ne,
  `SixBirdsQGGR.Substrate.JointStrictness.quad_off_fibre_zero,
  `SixBirdsQGGR.Substrate.JointStrictness.square_quad_off_fibre_zero,
  `SixBirdsQGGR.Substrate.JointStrictness.supported_measure_delta,
  `SixBirdsQGGR.Substrate.JointStrictness.square_quad_measure_delta,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_geometry_amplitude_pair,
  `SixBirdsQGGR.Substrate.JointStrictness.law_recovers_macro_measure,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_borel_amplitude_pair,
  `SixBirdsQGGR.Substrate.JointStrictness.complete_window_row_return,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_causal_injective,
  `SixBirdsQGGR.Substrate.JointStrictness.all_original_joint_parent_split,
  `SixBirdsQGGR.Substrate.JointStrictness.pair_split_obstructs_factor,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_join_not_through_paired_parent,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_causal_not_through_paired_parent,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_join_not_through_paired_borel_parent,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_causal_not_through_paired_borel_parent,
  `SixBirdsQGGR.Substrate.JointStrictness.actual_metric_borel_domain]
 for n in roots do
  match env.checked.get.find? n with
  | some (.thmInfo info) => logInfo m!"CHECKED {n} : {info.type}"
  | _ => throwError "Missing exact checked theorem {n}"
 let definitions : Array Name := #[`SixBirdsQGGR.Substrate.JointStrictness.quad,
  `SixBirdsQGGR.Substrate.JointStrictness.quadAmplitude,
  `SixBirdsQGGR.Substrate.JointStrictness.anchorLambda,
  `SixBirdsQGGR.Substrate.JointStrictness.anchorScale,
  `SixBirdsQGGR.Substrate.JointStrictness.anchorAmplitude,
  `SixBirdsQGGR.Substrate.JointStrictness.normalizedAnchors,
  `SixBirdsQGGR.Substrate.JointStrictness.uniformAnchors,
  `SixBirdsQGGR.Substrate.JointStrictness.perturbedPreparation,
  `SixBirdsQGGR.Substrate.JointStrictness.uniformPreparation,
  `SixBirdsQGGR.Substrate.JointStrictness.retainedAnchors,
  `SixBirdsQGGR.Substrate.JointStrictness.anchor,
  `SixBirdsQGGR.Substrate.JointStrictness.metricMeasureReadout,
  `SixBirdsQGGR.Substrate.JointStrictness.pairedParent,
  `SixBirdsQGGR.Substrate.JointStrictness.pairedBorelParent]
 for n in definitions do
  match env.checked.get.find? n with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing actual definition {n}"
 let action : Lean.CollectAxioms.M Unit := (roots++definitions).forM Lean.CollectAxioms.collect
 let (_, state) := (action.run env).run {}
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for n in state.axioms do
  unless allowed.contains n do throwError "Unexpected axiom {n}"
 logInfo m!"P162_JOINT_STRICTNESS_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("root_count",toJson roots.size),("definition_count",toJson definitions.size),("visited",toJson state.visited.size),("axioms",toJson (state.axioms.toList.map Name.toString))]).compress}"
 logInfo m!"P162_IMPORTED_MODULES:{toJson (env.header.moduleNames.toList.map Name.toString)}"
