import SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Compact

/-! Unexecuted SOURCE. Actual D3 entropy/selected-area mixed jets on a fixed
interior box. Norm weights are derived from sup norms of the ACTUAL derivatives
on that compact family. No free jet, desired return or tail field is supplied.
This is not original growing C1 completion or a fixed-radius analytic norm. -/
noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace SixBirdsQGGR.Continuum.D3AnalyticJets
open D3CountingMatter

abbrev Parameter := D3CountingMatter.Parameter
abbrev Values := Fin 3 → ℝ

def actual (z : Parameter) : Values :=
  ![areaEntropy z,bulkEntropy z,totalEntropy z]

def formula (z : Parameter) : Values := ![h z.1,h z.2,h z.1+h z.2]

theorem chart_open : IsOpen {z : Parameter | chart z} := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

theorem actual_area_formula {z : Parameter} (hz : chart z) : areaEntropy z = h z.1 := by
  change (Matrix.trace ((logicalState z.2).matrix * areaOperator z.1)).re = h z.1
  rw [area_expectation,safe_eq ⟨hz.1.le,hz.2.1.le⟩]

theorem actual_bulk_formula {z : Parameter} (hz : chart z) : bulkEntropy z = h z.2 := by
  change OAQEC.algebraEntropy (logicalState z.2) = h z.2
  rw [bulk_entropy,safe_eq ⟨hz.2.2.1.le,hz.2.2.2.le⟩]

theorem actual_total_formula {z : Parameter} (hz : chart z) :
    totalEntropy z = h z.1+h z.2 := by
  rw [registered_harlow_return,actual_area_formula hz,actual_bulk_formula hz]

theorem actual_formula {z : Parameter} (hz : chart z) : actual z = formula z := by
  change ![areaEntropy z,bulkEntropy z,totalEntropy z] = ![h z.1,h z.2,h z.1+h z.2]
  rw [actual_area_formula hz,actual_bulk_formula hz,actual_total_formula hz]

/-- The actual binary entropy, with real log and no rational surrogate. -/
theorem binary_analyticAt {x : ℝ} (hx : 0 < x ∧ x < 1) : AnalyticAt ℝ h x := by
  have hi : AnalyticAt ℝ (fun y : ℝ => y) x := analyticAt_id
  have hs : AnalyticAt ℝ (fun y : ℝ => 1-y) x := analyticAt_const.sub analyticAt_id
  have hl : AnalyticAt ℝ Real.log x := analyticAt_log hx.1
  have hls : AnalyticAt ℝ (fun y : ℝ => Real.log (1-y)) x :=
    (analyticAt_log (show 0 < 1-x by linarith)).comp hs
  change AnalyticAt ℝ (fun y : ℝ => -y * Real.log y + -(1-y) * Real.log (1-y)) x
  exact (hi.neg.mul hl).add (hs.neg.mul hls)

theorem formula_analyticAt {z : Parameter} (hz : chart z) : AnalyticAt ℝ formula z := by
  have hp : AnalyticAt ℝ (fun y : Parameter => h y.1) z :=
    (binary_analyticAt ⟨hz.1,hz.2.1⟩).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z)
  have hq : AnalyticAt ℝ (fun y : Parameter => h y.2) z :=
    (binary_analyticAt ⟨hz.2.2.1,hz.2.2.2⟩).comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt z)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact hp
  · exact hq
  · exact hp.add hq

/-- Analyticity belongs to the ORIGINAL total functions on a neighborhood of
each interior point, so the iterated derivatives below are genuine full
Fréchet derivatives, even when the chosen compact box is a singleton. -/
theorem actual_analyticAt {z : Parameter} (hz : chart z) : AnalyticAt ℝ actual z := by
  apply (formula_analyticAt hz).congr
  filter_upwards [chart_open.mem_nhds hz] with y hy
  exact (actual_formula hy).symm

def box (delta : ℝ) : Set Parameter :=
  Set.Icc delta (1-delta) ×ˢ Set.Icc delta (1-delta)

abbrev Point (delta : ℝ) := {z : Parameter // z ∈ box delta}

theorem box_compact (delta : ℝ) : IsCompact (box delta) := isCompact_Icc.prod isCompact_Icc

instance pointCompactSpace (delta : ℝ) : CompactSpace (Point delta) :=
  isCompact_iff_compactSpace.mp (box_compact delta)

theorem box_nonempty (delta : ℝ) (hd : delta ≤ 1/2) : (box delta).Nonempty := by
  refine ⟨(1/2,1/2),?_,?_⟩ <;> constructor <;> linarith

theorem point_chart {delta : ℝ} (hd : 0 < delta) (z : Point delta) : chart z.val := by
  obtain ⟨hp,hq⟩ := z.property
  exact ⟨lt_of_lt_of_le hd hp.1,by linarith [hp.2],
    lt_of_lt_of_le hd hq.1,by linarith [hq.2]⟩

abbrev Jet (k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Parameter) Values

def derivative (k : ℕ) (z : Parameter) : Jet k := iteratedFDeriv ℝ k actual z

/-- All mixed orders, not just one selected affine tangent. -/
theorem derivative_continuousAt (k : ℕ) {z : Parameter} (hz : chart z) :
    ContinuousAt (derivative k) z := by
  have hc : ContDiffAt ℝ (k : WithTop ℕ∞) actual z := (actual_analyticAt hz).contDiffAt
  exact hc.continuousAt_iteratedFDeriv le_rfl

def derivativeMap (delta : ℝ) (hd : 0 < delta) (k : ℕ) : C(Point delta,Jet k) where
  toFun z := derivative k z.val
  continuous_toFun := continuous_iff_continuousAt.mpr fun z =>
    (derivative_continuousAt k (point_chart hd z)).comp continuous_subtype_val.continuousAt

/-- This bound is the genuine compact-family sup norm of the actual mixed
derivative map; it is not an independently supplied/error-equivalent field. -/
def bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) : ℝ := ‖derivativeMap delta hd k‖

theorem bound_nonneg (delta : ℝ) (hd : 0 < delta) (k : ℕ) : 0 ≤ bound delta hd k :=
  norm_nonneg (derivativeMap delta hd k)

theorem derivative_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) (z : Point delta) :
    ‖derivative k z.val‖ ≤ bound delta hd k :=
  (derivativeMap delta hd k).norm_coe_le_norm z

/-- Chosen once for the complete fixed-delta family and every order, before
any sample or execution. No fixed-radius/Taylor norm equivalence is asserted. -/
def weight (delta : ℝ) (hd : 0 < delta) (k : ℕ) : ℝ :=
  (1/2 : ℝ)^k / (1+bound delta hd k)

theorem denominator_pos (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    0 < 1+bound delta hd k := by linarith [bound_nonneg delta hd k]

theorem weight_pos (delta : ℝ) (hd : 0 < delta) (k : ℕ) : 0 < weight delta hd k :=
  div_pos (pow_pos (by norm_num : (0 : ℝ) < 1/2) k) (denominator_pos delta hd k)

instance oneExponent : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
abbrev StrongJets := lp Jet (1 : ENNReal)

def block (delta : ℝ) (hd : 0 < delta) (k : ℕ) (z : Point delta) : StrongJets :=
  lp.single 1 k ((weight delta hd k) • derivative k z.val)

theorem block_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) (z : Point delta) :
    ‖block delta hd k z‖ ≤ (1/2 : ℝ)^k := by
  rw [block,lp.norm_single (by norm_num : (0 : ENNReal) < 1),norm_smul,
    Real.norm_eq_abs,abs_of_pos (weight_pos delta hd k)]
  calc
    weight delta hd k * ‖derivative k z.val‖ ≤
        weight delta hd k * bound delta hd k :=
      mul_le_mul_of_nonneg_left (derivative_bound delta hd k z) (weight_pos delta hd k).le
    _ = ((1/2 : ℝ)^k * bound delta hd k) / (1+bound delta hd k) := by
      dsimp only [weight]
      ring
    _ ≤ (1/2 : ℝ)^k := (div_le_iff₀ (denominator_pos delta hd k)).mpr (by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k])

theorem block_continuous (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    Continuous (block delta hd k) :=
  (lp.isometry_single (E := Jet) (p := (1 : ENNReal)) k).continuous.comp
    (continuous_const.smul (derivativeMap delta hd k).continuous)

theorem geometric_summable : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
  summable_geometric_of_norm_lt_one (by norm_num)

theorem block_summable (delta : ℝ) (hd : 0 < delta) (z : Point delta) :
    Summable (fun k => block delta hd k z) :=
  geometric_summable.of_norm_bounded (fun k => block_bound delta hd k z)

def jets (delta : ℝ) (hd : 0 < delta) (z : Point delta) : StrongJets :=
  ∑' k, block delta hd k z

theorem jets_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (jets delta hd) :=
  continuous_tsum (block_continuous delta hd) geometric_summable (block_bound delta hd)

def coordinate (k : ℕ) : StrongJets →L[ℝ] Jet k where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply k).comp
    (lp.uniformContinuous_coe (p := (1 : ENNReal))).continuous

theorem jets_coordinate (delta : ℝ) (hd : 0 < delta) (z : Point delta) (k : ℕ) :
    jets delta hd z k = weight delta hd k • derivative k z.val := by
  change coordinate k (jets delta hd z) = _
  dsimp only [jets]
  rw [(coordinate k).map_tsum (block_summable delta hd z)]
  rw [tsum_eq_single k]
  · exact lp.single_apply_self (E := Jet) (1 : ENNReal) k
      ((weight delta hd k) • derivative k z.val)
  · intro j hj
    exact lp.single_apply_ne (E := Jet) (1 : ENNReal) j
      ((weight delta hd j) • derivative j z.val) (Ne.symm hj)

theorem recover_every_mixed_derivative (delta : ℝ) (hd : 0 < delta)
    (z : Point delta) (k : ℕ) :
    (weight delta hd k)⁻¹ • jets delta hd z k = iteratedFDeriv ℝ k actual z.val := by
  change (weight delta hd k)⁻¹ • jets delta hd z k = derivative k z.val
  rw [jets_coordinate,smul_smul,inv_mul_cancel₀ (weight_pos delta hd k).ne',one_smul]

def decode (delta : ℝ) (hd : 0 < delta) (x : StrongJets) : Values :=
  continuousMultilinearCurryFin0 ℝ Parameter Values ((weight delta hd 0)⁻¹ • x 0)

theorem decode_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (decode delta hd) :=
  (continuousMultilinearCurryFin0 ℝ Parameter Values).continuous.comp
    (continuous_const.smul (coordinate 0).continuous)

theorem actual_zero_order_return (delta : ℝ) (hd : 0 < delta) (z : Point delta) :
    decode delta hd (jets delta hd z) = actual z.val := by
  have h := congrArg (continuousMultilinearCurryFin0 ℝ Parameter Values)
    (recover_every_mixed_derivative delta hd z 0)
  simpa only [decode,continuousMultilinearCurryFin0_apply,iteratedFDeriv_zero_apply] using h

theorem actual_entropy_targets (delta : ℝ) (hd : 0 < delta) (z : Point delta) :
    decode delta hd (jets delta hd z) =
      ![areaEntropy z.val,bulkEntropy z.val,totalEntropy z.val] :=
  actual_zero_order_return delta hd z

theorem original_harlow_target (delta : ℝ) (hd : 0 < delta) (z : Point delta) :
    decode delta hd (jets delta hd z) =
      ![h z.val.1,h z.val.2,h z.val.1+h z.val.2] :=
  (actual_zero_order_return delta hd z).trans (actual_formula (point_chart hd z))

theorem original_geometric_entropy_target (delta : ℝ) (hd : 0 < delta) (z : Point delta) :
    decode delta hd (jets delta hd z) 0 =
      vonNeumannEntropy (qQGeometric z.val).marginalRight.matrix := by
  calc
    decode delta hd (jets delta hd z) 0 = areaEntropy z.val :=
      congrFun (actual_zero_order_return delta hd z) 0
    _ = _ := registered_area_return z.val

theorem original_full_quantum_entropy_target (delta : ℝ) (hd : 0 < delta) (z : Point delta) :
    decode delta hd (jets delta hd z) 2 =
      vonNeumannEntropy (qQFull z.val).marginalRight.matrix :=
  congrFun (actual_zero_order_return delta hd z) 2

/-- The parameter is retained: entropy alone is not declared injective.
This graph includes all mixed-order analytic coordinates in their strong norm. -/
def graph (delta : ℝ) (hd : 0 < delta) (z : Point delta) : Parameter × StrongJets :=
  (z.val,jets delta hd z)

theorem graph_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (graph delta hd) :=
  continuous_subtype_val.prodMk (jets_continuous delta hd)

theorem graph_compact (delta : ℝ) (hd : 0 < delta) : IsCompact (Set.range (graph delta hd)) :=
  isCompact_range (graph_continuous delta hd)

theorem graph_closed (delta : ℝ) (hd : 0 < delta) : IsClosed (Set.range (graph delta hd)) :=
  (graph_compact delta hd).isClosed

theorem graph_nonempty (delta : ℝ) (hd : 0 < delta) (hhalf : delta ≤ 1/2) :
    (Set.range (graph delta hd)).Nonempty := by
  obtain ⟨z,hz⟩ := box_nonempty delta hhalf
  exact ⟨graph delta hd ⟨z,hz⟩,Set.mem_range_self _⟩

theorem graph_injective (delta : ℝ) (hd : 0 < delta) : Function.Injective (graph delta hd) := by
  intro z y h
  exact Subtype.ext (congrArg Prod.fst h)

/-- Independently derived UNIFORM vanishing order-truncation tails on the
entire actual fixed-delta family. This is a weighted jet tail, not a Taylor
remainder estimate at a displacement or an all-growing-stage spectral bound. -/
theorem uniform_jet_tail (delta : ℝ) (hd : 0 < delta) :
    TendstoUniformly
      (fun N z => ∑ k ∈ Finset.range N, block delta hd k z)
      (jets delta hd) Filter.atTop :=
  tendstoUniformly_tsum_nat geometric_summable (block_bound delta hd)

/-- The original area operator and Harlow entropy return with their actual
matrix/encoding interpretation, not a new fitted scalar theory. -/
theorem selected_area_operator_return (delta : ℝ) (hd : 0 < delta) (z : Point delta) :
    areaOperator z.val.1 = Matrix.diagonal (fun _ => (h z.val.1 : ℂ)) := by
  rw [areaOperator_eq,safe_eq ⟨(point_chart hd z).1.le,(point_chart hd z).2.1.le⟩]

theorem original_cut_return (delta : ℝ) (hd : 0 < delta) (z : Point delta)
    (hn : z.val.1 ≠ 1/2) :
    areaEntropy z.val = CutGraph.minCut Geometry.graph Geometry.terminals Geometry.region
      (Geometry.capacity z.val.1) := registered_cut_area_return (point_chart hd z) hn

/-- Preserve the checked first-order three-term physical law for EVERY affine
tangent on the chart. No stationarity or target-equivalent field is added. -/
theorem original_three_term_return (delta : ℝ) (hd : 0 < delta)
    (z : Point delta) (v : Parameter) :
    deriv (fun t => totalEntropy (curve z.val v t)) 0 =
      (Matrix.trace ((logicalTangent z.val v : CMatrix Logical Logical)*areaOperator z.val.1)).re+
      (Matrix.trace ((logicalState z.val.2).matrix*areaTangent z.val v)).re+slope z.val.2*v.2 ∧
    (Matrix.trace ((logicalTangent z.val v : CMatrix Logical Logical)*areaOperator z.val.1)).re=0 ∧
    (Matrix.trace ((logicalState z.val.2).matrix*areaTangent z.val v)).re=slope z.val.1*v.1 :=
  actual_full_threeTerm_return (point_chart hd z) v

end SixBirdsQGGR.Continuum.D3AnalyticJets

#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.binary_analyticAt
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.actual_analyticAt
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.derivative_continuousAt
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.derivative_bound
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.block_bound
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.recover_every_mixed_derivative
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.decode_continuous
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.original_harlow_target
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.original_geometric_entropy_target
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.original_full_quantum_entropy_target
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.graph_compact
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.graph_nonempty
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.uniform_jet_tail
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.selected_area_operator_return
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.original_cut_return
#print axioms SixBirdsQGGR.Continuum.D3AnalyticJets.original_three_term_return
