import SixBirdsQGGR.Substrate.Inputs.FlowProbe

/-! A concrete retained-matrix control: source binary64 row masses are not
silently replaced by the separately declared Markov proxy. -/
noncomputable section
namespace SixBirdsQGGR.Substrate.InputCode

theorem first_actual_integer_row_mass : Flow.rowMass 57 Shard0.literal0 1=144115188075855876 := by
  decide +kernel

theorem first_actual_raw_row_mass : Retained.rows (Flow.rawKernel Shard0.literal0) 1=
    (36028797018963969 : ℝ)/36028797018963968 := by
  rw [Flow.real_rows_scaled 57 Shard0.literal0 FlowProbe.actual_first_balance.1,
    first_actual_integer_row_mass]
  norm_num

theorem original_raw_is_not_exact_markov : ¬ GeoSBT.IsStochastic (Flow.rawKernel Shard0.literal0) := by
  intro h
  have he := (h 1).2
  change Retained.rows (Flow.rawKernel Shard0.literal0) 1=1 at he
  rw [first_actual_raw_row_mass] at he
  norm_num at he

theorem actual_proxy_is_a_distinct_matrix :
    Retained.proxy (Flow.rawKernel Shard0.literal0) ≠ Flow.rawKernel Shard0.literal0 := by
  intro h
  apply original_raw_is_not_exact_markov
  rw [← h]
  exact Retained.proxy_stochastic _
    (fun i j => coefficient_nonnegative _ _) (fun i => row_positive _)

end SixBirdsQGGR.Substrate.InputCode
