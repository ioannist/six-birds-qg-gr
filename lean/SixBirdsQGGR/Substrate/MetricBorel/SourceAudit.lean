import SixBirdsQGGR.Substrate.MetricBorel.Contracts
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
 let targets : Array Name := #[
  `SixBirdsQGGR.Substrate.MetricBorel.cross_comm,
  `SixBirdsQGGR.Substrate.MetricBorel.certificate_cross,
  `SixBirdsQGGR.Substrate.MetricBorel.row_total_return,
  `SixBirdsQGGR.Substrate.MetricBorel.row_to_return,
  `SixBirdsQGGR.Substrate.MetricBorel.row_total_mass,
  `SixBirdsQGGR.Substrate.MetricBorel.block_return,
  `SixBirdsQGGR.Substrate.MetricBorel.real_block_scaled,
  `SixBirdsQGGR.Substrate.MetricBorel.real_block_mono,
  `SixBirdsQGGR.Substrate.MetricBorel.real_block_mul,
  `SixBirdsQGGR.Substrate.MetricBorel.macro_block_return,
  `SixBirdsQGGR.Substrate.MetricBorel.certified_rows,
  `SixBirdsQGGR.Substrate.MetricBorel.certified_raw_cross,
  `SixBirdsQGGR.Substrate.MetricBorel.certified_raw_star,
  `SixBirdsQGGR.Substrate.MetricBorel.certified_proxy_sandwich,
  `SixBirdsQGGR.Substrate.MetricBorel.certified_macro_half,
  `SixBirdsQGGR.Substrate.MetricBorel.certified_macro_star,
  `SixBirdsQGGR.Substrate.MetricBorel.protocol_gap,
  `SixBirdsQGGR.Substrate.MetricBorel.weighted_edist_gap,
  `SixBirdsQGGR.Substrate.MetricBorel.weighted_edist_separated,
  `SixBirdsQGGR.Substrate.MetricBorel.weighted_edist_finite_star,
  `SixBirdsQGGR.Substrate.MetricBorel.log_two_positive,
  `SixBirdsQGGR.Substrate.MetricBorel.floored_cost_gap,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard0.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard1.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard2.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard3.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard4.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard5.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard6.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard7.checked,
  `SixBirdsQGGR.Substrate.MetricBorel.all_certificates,
  `SixBirdsQGGR.Substrate.MetricBorel.case_certificates,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_half_bound,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_positive_star,
  `SixBirdsQGGR.Substrate.MetricBorel.gap_positive,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_edge_gap,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_protocol_gap,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_distance_gap,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_distance_zero_iff,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_star_edge_finite,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_distance_finite,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_emetric_distance,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_metric_distance,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_real_distance,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_discrete_topology,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_borel_top,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_borel_space,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_borel_set_mass,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_metric_measure_return,
  `SixBirdsQGGR.Substrate.MetricBorel.original_same_simplex_metric_measure,
  `SixBirdsQGGR.Substrate.MetricBorel.original_update_unchanged,
  `SixBirdsQGGR.Substrate.MetricBorel.original_INPUTS_metric_borel_returns,
  `SixBirdsQGGR.Substrate.MetricBorel.zero_cost_collapses,
  `SixBirdsQGGR.Substrate.MetricBorel.no_gap_no_separation,
  `SixBirdsQGGR.Substrate.MetricBorel.disconnected_protocol,
  `SixBirdsQGGR.Substrate.MetricBorel.no_star_no_finiteness,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_zero_cross,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_case_index,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_zero_code,
  `SixBirdsQGGR.Substrate.MetricBorel.actual_absent_macro,
  `SixBirdsQGGR.Substrate.MetricBorel.absent_edge_finite_distance
 ]
 let data : Array Name := #[
  `SixBirdsQGGR.Substrate.MetricBorel.rowTotal,
  `SixBirdsQGGR.Substrate.MetricBorel.rowTo,
  `SixBirdsQGGR.Substrate.MetricBorel.block,
  `SixBirdsQGGR.Substrate.MetricBorel.cross,
  `SixBirdsQGGR.Substrate.MetricBorel.Certificate,
  `SixBirdsQGGR.Substrate.MetricBorel.realBlock,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard0.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard1.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard2.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard3.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard4.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard5.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard6.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.CertShard7.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.exponent,
  `SixBirdsQGGR.Substrate.MetricBorel.caseIndex,
  `SixBirdsQGGR.Substrate.MetricBorel.gap,
  `SixBirdsQGGR.Substrate.MetricBorel.actualEMetric,
  `SixBirdsQGGR.Substrate.MetricBorel.actualMetric,
  `SixBirdsQGGR.Substrate.MetricBorel.disconnectedCost
 ]
 let env ← getEnv
 for n in targets do
  match env.checked.get.find? n with
  | some (.thmInfo ci) => logInfo m!"CHECKED {n} : {ci.type}"
  | _ => throwError "Missing checked theorem {n}"
 for n in data do
  match env.checked.get.find? n with
  | some (.defnInfo _) => logInfo m!"CHECKED_DATA {n}"
  | _ => throwError "Missing checked definition {n}"
 let action : Lean.CollectAxioms.M Unit := (targets ++ data).forM Lean.CollectAxioms.collect
 let (_, result) := (action.run env).run {}
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for n in result.axioms do
  unless allowed.contains n do
   throwError "Unexpected axiom {n}"
 for n in result.axioms.qsort Name.lt do
  logInfo m!"ALLOWED_AXIOM {n}"
 logInfo m!"P143_METRIC_BOREL_AUDIT_PASS {targets.size} DATA {data.size}"
