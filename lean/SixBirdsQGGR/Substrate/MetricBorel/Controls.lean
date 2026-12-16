import SixBirdsQGGR.Substrate.MetricBorel.MetricLanding

/-! Mechanism controls include loss of the lower gap, loss of a connected
finite star, and the actual absent edge retained inside a finite metric. -/
noncomputable section
open scoped ENNReal BigOperators
namespace SixBirdsQGGR.Substrate.MetricBorel
open InputFamily InputCode InputCode.Flow Retained

theorem zero_cost_collapses : GeoSBT.weightedEdist (fun (_ _ : Fin 2) => (0 : ℝ≥0∞)) 0 1=0 := by
  apply le_antisymm _ (zero_le _)
  simpa [GeoSBT.Protocol.cost] using GeoSBT.weightedEdist_le_cost
    (fun (_ _ : Fin 2) => (0 : ℝ≥0∞)) (GeoSBT.Protocol.cons (GeoSBT.Protocol.nil 1) : GeoSBT.Protocol (Fin 2) 0 1)

theorem no_gap_no_separation : ¬ (∀ x y : Fin 2,
    GeoSBT.weightedEdist (fun (_ _ : Fin 2) => (0 : ℝ≥0∞)) x y=0 → x=y) := by
  intro h
  have hf := h 0 1 zero_cost_collapses
  norm_num at hf

def disconnectedCost (x y : Fin 2) : ℝ≥0∞ := if x=y then 0 else ⊤

theorem disconnected_protocol {a b : Fin 2} (p : GeoSBT.Protocol (Fin 2) a b)
    (hab : a≠b) : p.cost disconnectedCost=⊤ := by
  induction p with
  | nil => exact False.elim (hab rfl)
  | @cons a m b tail ih =>
    by_cases ham : a=m
    · subst m
      simp [GeoSBT.Protocol.cost,disconnectedCost,ih hab]
    · simp [GeoSBT.Protocol.cost,disconnectedCost,ham]

theorem no_star_no_finiteness : GeoSBT.weightedEdist disconnectedCost 0 1=⊤ := by
  apply top_unique
  exact le_iInf (fun p => (disconnected_protocol p (by decide : (0 : Fin 2)≠1)).ge)

/-- Exactly the actual zero pair found by the independent data review. -/
theorem actual_zero_cross : cross 56 Shard2.literal108 0 2=0 := by decide +kernel

private theorem code_from_index (c : Fin 2122) : caseCode c=allCode (caseIndex c) := rfl

theorem actual_case_index : caseIndex (557 : Fin 2122)=(434 : Fin 1304) := by decide +kernel

theorem actual_zero_code : caseCode (557 : Fin 2122)=Shard2.literal108 := by
  rw [code_from_index,actual_case_index]
  rfl

theorem actual_absent_macro : symmetrized retainedK (557 : Fin 2122) 0 2=0 := by
  let F := Shard2.literal108
  have hc := case_certificates (557 : Fin 2122)
  rw [code_from_index,actual_case_index] at hc
  have hF : Certificate 56 F := by exact hc
  have hraw : realBlock (rawKernel F) 0 2+realBlock (rawKernel F) 2 0=0 := by
    rw [real_block_scaled 56 F hF.1,real_block_scaled 56 F hF.1,← add_div]
    have hz : ((block 56 F 0 2 : ℕ) : ℝ)+(block 56 F 2 0 : ℕ)=0 := by
      exact_mod_cast (by simpa only [cross] using actual_zero_cross : block 56 F 0 2+block 56 F 2 0=0)
    rw [hz,zero_div]
  have hbxy := real_block_mono (fun i j => (certified_proxy_sandwich 56 F hF i j).2) 0 2
  have hbyx := real_block_mono (fun i j => (certified_proxy_sandwich 56 F hF i j).2) 2 0
  rw [real_block_mul] at hbxy hbyx
  have he : retainedK (557 : Fin 2122)=rawKernel F :=
    congrArg rawKernel actual_zero_code
  have hn := (symmetrized_bounds retainedK retained_nonnegative retained_rows_positive (557 : Fin 2122) 0 2).1
  unfold symmetrized at hn ⊢
  rw [macro_block_return,macro_block_return,he] at hn ⊢
  linarith

theorem absent_edge_finite_distance :
    edgeCost retainedK (557 : Fin 2122) 0 2=⊤ ∧
    distance retainedK (557 : Fin 2122) 0 2≠⊤ := by
  constructor
  · simp [edgeCost,actual_absent_macro]
  · exact actual_distance_finite _ _ _

end SixBirdsQGGR.Substrate.MetricBorel
