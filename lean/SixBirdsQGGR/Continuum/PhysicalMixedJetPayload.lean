import SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Compact

/-! Unexecuted SOURCE. All actual physical mixed jets in a derived weighted
lp1, retaining the independent parameter and entire correlated Witness.
Both order tails and source-refinement amplification are proved in this norm.
No original operational-norm equivalence or original C1 completion is claimed. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology ContDiff
namespace SixBirdsQGGR.Continuum.PhysicalMixedJetPayload
open Filter Set ActualCorrelatedStages GrowingEncodedPhysicalAnalytic

abbrev Family (delta : ℝ) := Box delta × Witness
abbrev Jet (k : ℕ) := PhysicalJet k
abbrev StrongJets := lp Jet (1 : ENNReal)

/- The following owned dictionaries cache the ORIGINAL instance constructions.
They are registered only locally; no norm, topology or scalar action is changed. -/
def physicalStrongNormedGroup : NormedAddCommGroup PhysicalStrong := inferInstance
attribute [local instance] physicalStrongNormedGroup

def physicalStrongRealModule : Module ℝ PhysicalStrong := inferInstance
attribute [local instance] physicalStrongRealModule

def physicalStrongComplexModule : Module ℂ PhysicalStrong := inferInstance
attribute [local instance] physicalStrongComplexModule

def physicalStrongRealSpace : NormedSpace ℝ PhysicalStrong := inferInstance
attribute [local instance] physicalStrongRealSpace

def physicalStrongComplexSpace : NormedSpace ℂ PhysicalStrong := inferInstance
attribute [local instance] physicalStrongComplexSpace

def operatorNormedGroup : NormedAddCommGroup PhysicalOperators := inferInstance
attribute [local instance] operatorNormedGroup

def operatorRealSpace : NormedSpace ℝ PhysicalOperators := inferInstance
attribute [local instance] operatorRealSpace

def jetNormedGroup (k : ℕ) : NormedAddCommGroup (Jet k) :=
  ContinuousMultilinearMap.normedAddCommGroup
    (𝕜 := ℝ) (E := fun _ : Fin k => Parameter) (G := PhysicalStrong)
attribute [local instance] jetNormedGroup

def jetRealModule (k : ℕ) : Module ℝ (Jet k) := inferInstance
attribute [local instance] jetRealModule

def jetComplexModule (k : ℕ) : Module ℂ (Jet k) := inferInstance
attribute [local instance] jetComplexModule

def jetRealSpace (k : ℕ) : NormedSpace ℝ (Jet k) := inferInstance
attribute [local instance] jetRealSpace

def jetComplexSpace (k : ℕ) : NormedSpace ℂ (Jet k) := inferInstance
attribute [local instance] jetComplexSpace

def operatorJetNormedGroup (k : ℕ) : NormedAddCommGroup (OperatorJet k) :=
  ContinuousMultilinearMap.normedAddCommGroup
    (𝕜 := ℝ) (E := fun _ : Fin k => Parameter) (G := PhysicalOperators)
attribute [local instance] operatorJetNormedGroup

def strongJetsNormedGroup : NormedAddCommGroup StrongJets :=
  lp.normedAddCommGroup (E := Jet) (p := (1 : ENNReal))
attribute [local instance] strongJetsNormedGroup

def strongJetsRealModule : Module ℝ StrongJets := inferInstance
attribute [local instance] strongJetsRealModule

def strongJetsComplexModule : Module ℂ StrongJets := by
  let hcomm : SMulCommClass ℝ ℂ PhysicalStrong :=
    ⟨fun a b v => Subtype.ext (funext fun n => funext fun i => funext fun j =>
      smul_comm a b (v n i j))⟩
  letI : SMulCommClass ℝ ℂ PhysicalStrong := hcomm
  letI : ∀ i : ℕ, SMulCommClass ℝ ℂ PhysicalStrong := fun _ => hcomm
  exact inferInstance
attribute [local instance] strongJetsComplexModule

def strongJetsRealSpace : NormedSpace ℝ StrongJets := inferInstance
attribute [local instance] strongJetsRealSpace

def strongJetsComplexSpace : NormedSpace ℂ StrongJets := inferInstance
attribute [local instance] strongJetsComplexSpace

theorem boxCompactSpace (delta : ℝ) : CompactSpace (Box delta) := by
  letI : CompactSpace (GrowingControlAnalytic.ScalarPoint delta) :=
    GrowingControlAnalytic.scalarPointCompactSpace delta
  exact inferInstanceAs (CompactSpace
    (GrowingControlAnalytic.ScalarPoint delta × GrowingControlAnalytic.ScalarPoint delta))
attribute [local instance] boxCompactSpace

def operatorMapNormedGroup (delta : ℝ) (k : ℕ) :
    NormedAddCommGroup C(Box delta,OperatorJet k) := inferInstance
attribute [local instance] operatorMapNormedGroup

/-- The analytic matrix laws hold on the entire independent Witness. The
parent's normalized-density interpretation retains its Centered hypothesis. -/
def actualJet {delta : ℝ} (k : ℕ) (x : Family delta) : Jet k :=
  iteratedFDeriv ℝ k (fun z : Parameter => physicalCurve z x.2) (boxValue x.1)

theorem actualJet_continuous (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    Continuous (actualJet (delta := delta) k) :=
  physicalDerivative_continuous delta hd k

theorem actualJet_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) (x : Family delta) :
    ‖actualJet k x‖ ≤ derivativeBound delta hd k :=
  uniform_actual_derivative_bound delta hd k x.1 x.2

/-- An independently derived compact-family OPERATOR bound, not a free
amplification field. It controls changes of the entire source-strong input. -/
def operatorBound (delta : ℝ) (hd : 0 < delta) (k : ℕ) : ℝ :=
  ‖operatorJetMap delta hd k‖

theorem operatorBound_nonneg (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    0 ≤ operatorBound delta hd k := norm_nonneg (operatorJetMap delta hd k)

theorem operatorDerivative_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (z : Box delta) : ‖operatorDerivative k (boxValue z)‖ ≤ operatorBound delta hd k :=
  (operatorJetMap delta hd k).norm_coe_le_norm z

def linearJet (k : ℕ) (z : Parameter) (u : SourceStrong) : Jet k :=
  (evaluation u).compContinuousMultilinearMap (operatorDerivative k z)

theorem actualJet_eq_linearJet {delta : ℝ} (hd : 0 < delta) (k : ℕ)
    (x : Family delta) : actualJet k x = linearJet k (boxValue x.1) (strong x.2) :=
  physicalCurve_derivative x.2 k (box_interior delta hd x.1)

theorem linearJet_sub (k : ℕ) (z : Parameter) (u v : SourceStrong) :
    linearJet k z (u-v) = linearJet k z u - linearJet k z v := by
  apply ContinuousMultilinearMap.ext
  intro directions
  change (operatorDerivative k z directions) (u-v) =
    (operatorDerivative k z directions) u - (operatorDerivative k z directions) v
  exact map_sub (operatorDerivative k z directions) u v

theorem evaluation_norm_le (u : SourceStrong) : ‖evaluation u‖ ≤ ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (evaluation u) (norm_nonneg u)
  intro T
  change ‖T u‖ ≤ ‖u‖ * ‖T‖
  exact (T.le_opNorm u).trans_eq (mul_comm _ _)

theorem linearJet_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (z : Box delta) (u : SourceStrong) :
    ‖linearJet k (boxValue z) u‖ ≤ operatorBound delta hd k * ‖u‖ := by
  calc
    ‖linearJet k (boxValue z) u‖ ≤
        ‖evaluation u‖ * ‖operatorDerivative k (boxValue z)‖ :=
      (evaluation u).norm_compContinuousMultilinearMap_le _
    _ ≤ ‖u‖ * operatorBound delta hd k :=
      mul_le_mul (evaluation_norm_le u) (operatorDerivative_bound delta hd k z)
        (ContinuousMultilinearMap.opNorm_nonneg (operatorDerivative k (boxValue z)))
        (norm_nonneg u)
    _ = _ := mul_comm _ _

theorem actualJet_difference_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (z : Box delta) (B C : Witness) :
    ‖actualJet k (z,B) - actualJet k (z,C)‖ ≤
      operatorBound delta hd k * ‖strong B - strong C‖ := by
  rw [actualJet_eq_linearJet hd,actualJet_eq_linearJet hd,← linearJet_sub]
  exact linearJet_bound delta hd k z (strong B-strong C)

/-- Weights are fixed for the entire declared family and pay BOTH the
actual-family jet bound and the source-input operator amplification. -/
def weight (delta : ℝ) (hd : 0 < delta) (k : ℕ) : ℝ :=
  (1/2 : ℝ)^k / (1+operatorBound delta hd k+derivativeBound delta hd k)

theorem denominator_pos (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    0 < 1+operatorBound delta hd k+derivativeBound delta hd k := by
  linarith [operatorBound_nonneg delta hd k,derivativeBound_nonneg delta hd k]

theorem weight_pos (delta : ℝ) (hd : 0 < delta) (k : ℕ) : 0 < weight delta hd k :=
  div_pos (pow_pos (by norm_num : (0 : ℝ) < 1/2) k) (denominator_pos delta hd k)

theorem weight_family_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    weight delta hd k * derivativeBound delta hd k ≤ (1/2 : ℝ)^k := by
  rw [weight,div_mul_eq_mul_div]
  apply (div_le_iff₀ (denominator_pos delta hd k)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith [operatorBound_nonneg delta hd k])
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k)

theorem weight_operator_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    weight delta hd k * operatorBound delta hd k ≤ (1/2 : ℝ)^k := by
  rw [weight,div_mul_eq_mul_div]
  apply (div_le_iff₀ (denominator_pos delta hd k)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith [derivativeBound_nonneg delta hd k])
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k)

def block (delta : ℝ) (hd : 0 < delta) (k : ℕ) (x : Family delta) : StrongJets :=
  lp.single 1 k (weight delta hd k • actualJet k x)

theorem block_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) (x : Family delta) :
    ‖block delta hd k x‖ ≤ (1/2 : ℝ)^k := by
  rw [block,lp.norm_single (by norm_num : (0 : ENNReal) < 1),norm_smul,
    Real.norm_eq_abs,abs_of_pos (weight_pos delta hd k)]
  exact (mul_le_mul_of_nonneg_left (actualJet_bound delta hd k x)
    (weight_pos delta hd k).le).trans (weight_family_bound delta hd k)

theorem block_continuous (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    Continuous (block delta hd k) :=
  (lp.isometry_single (E := Jet) (p := (1 : ENNReal)) k).continuous.comp
    (continuous_const.smul (actualJet_continuous delta hd k))

theorem geometric_hasSum : HasSum (fun k : ℕ => (1/2 : ℝ)^k) 2 := by
  convert hasSum_geometric_of_norm_lt_one
    (by norm_num : ‖(1/2 : ℝ)‖ < 1) using 1 <;> norm_num

theorem geometric_tail_hasSum (N : ℕ) :
    HasSum (fun k : ℕ => (1/2 : ℝ)^(k+N)) (2*(1/2 : ℝ)^N) := by
  simpa only [pow_add] using geometric_hasSum.mul_right ((1/2 : ℝ)^N)

theorem block_summable (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    Summable (fun k => block delta hd k x) :=
  geometric_hasSum.summable.of_norm_bounded (fun k => block_bound delta hd k x)

def jets (delta : ℝ) (hd : 0 < delta) (x : Family delta) : StrongJets :=
  ∑' k, block delta hd k x

theorem jets_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (jets delta hd) :=
  continuous_tsum (block_continuous delta hd) geometric_hasSum.summable (block_bound delta hd)

def coordinate (k : ℕ) : StrongJets →L[ℝ] Jet k where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply k).comp
    (lp.uniformContinuous_coe (p := (1 : ENNReal))).continuous

theorem jets_coordinate (delta : ℝ) (hd : 0 < delta) (x : Family delta) (k : ℕ) :
    jets delta hd x k = weight delta hd k • actualJet k x := by
  have hc : coordinate k (jets delta hd x) = jets delta hd x k := rfl
  rw [← hc]
  dsimp only [jets]
  rw [(coordinate k).map_tsum (block_summable delta hd x)]
  rw [tsum_eq_single k]
  · exact lp.single_apply_self (E := Jet) (1 : ENNReal) k
      (weight delta hd k • actualJet k x)
  · intro j hj
    exact lp.single_apply_ne (E := Jet) (1 : ENNReal) j
      (weight delta hd j • actualJet j x) (Ne.symm hj)

theorem actual_weighted_membership (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    Memℓp (fun k => weight delta hd k • actualJet k x) (1 : ENNReal) := by
  have he : (fun k => weight delta hd k • actualJet k x) =
      (fun k => jets delta hd x k) := funext fun k => (jets_coordinate delta hd x k).symm
  rw [he]
  exact lp.memℓp (jets delta hd x)

theorem recover_every_mixed_derivative (delta : ℝ) (hd : 0 < delta)
    (x : Family delta) (k : ℕ) :
    (weight delta hd k)⁻¹ • jets delta hd x k =
      iteratedFDeriv ℝ k (fun z : Parameter => physicalCurve z x.2) (boxValue x.1) := by
  change (weight delta hd k)⁻¹ • jets delta hd x k = actualJet k x
  rw [jets_coordinate,smul_smul,inv_mul_cancel₀ (weight_pos delta hd k).ne',one_smul]

def recoverCoordinate (delta : ℝ) (hd : 0 < delta) (k : ℕ) : StrongJets →L[ℝ] Jet k :=
  (weight delta hd k)⁻¹ • coordinate k

theorem recoverCoordinate_actual (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (x : Family delta) : recoverCoordinate delta hd k (jets delta hd x) = actualJet k x := by
  calc
    _ = (weight delta hd k)⁻¹ • coordinate k (jets delta hd x) :=
      ContinuousLinearMap.smul_apply (weight delta hd k)⁻¹ (coordinate k) (jets delta hd x)
    _ = (weight delta hd k)⁻¹ • jets delta hd x k := rfl
    _ = _ := recover_every_mixed_derivative delta hd x k

theorem every_mixed_direction_return (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (x : Family delta) (directions : Fin k → Parameter) :
    recoverCoordinate delta hd k (jets delta hd x) directions =
      iteratedFDeriv ℝ k (fun z : Parameter => physicalCurve z x.2) (boxValue x.1) directions :=
  congrArg (fun J : Jet k => J directions) (recoverCoordinate_actual delta hd k x)

theorem recoverCoordinate_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ) (u : StrongJets) :
    ‖recoverCoordinate delta hd k u‖ ≤ (weight delta hd k)⁻¹ * ‖u‖ := by
  have he : recoverCoordinate delta hd k u = (weight delta hd k)⁻¹ • u k := by
    calc
      _ = (weight delta hd k)⁻¹ • coordinate k u :=
        ContinuousLinearMap.smul_apply (weight delta hd k)⁻¹ (coordinate k) u
      _ = (weight delta hd k)⁻¹ • u k := rfl
  rw [he]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight_pos delta hd k))]
  exact mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) u k)
    (inv_pos.mpr (weight_pos delta hd k)).le

def decode (delta : ℝ) (hd : 0 < delta) (u : StrongJets) : PhysicalStrong :=
  continuousMultilinearCurryFin0 ℝ Parameter PhysicalStrong (recoverCoordinate delta hd 0 u)

theorem decode_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (decode delta hd) :=
  (continuousMultilinearCurryFin0 ℝ Parameter PhysicalStrong).continuous.comp
    (recoverCoordinate delta hd 0).continuous

theorem actual_zero_order_return (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    decode delta hd (jets delta hd x) = physicalCurve (boxValue x.1) x.2 := by
  dsimp only [decode]
  rw [recoverCoordinate_actual]
  rfl

theorem actual_zero_order_stage_return (delta : ℝ) (hd : 0 < delta)
    (x : Family delta) (n : ℕ) :
    decode delta hd (jets delta hd x) n = ((1/2 : ℝ)^n) •
      encoded n (Stage2.NativeD3Bridge.target (boxValue x.1).1)
        (ControlBalancing.balance (boxValue x.1).2 x.2.val n) := by
  rw [actual_zero_order_return]
  exact physicalCurve_coordinate (boxValue x.1)
    ⟨((box_interior delta hd x.1).1.1).le,((box_interior delta hd x.1).1.2).le⟩ x.2 n

/-- The original parameter and ENTIRE independent Witness are retained. -/
def graph (delta : ℝ) (hd : 0 < delta) (x : Family delta) : Family delta × StrongJets :=
  (x,jets delta hd x)

theorem graph_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (graph delta hd) :=
  continuous_id.prodMk (jets_continuous delta hd)

theorem graph_isEmbedding (delta : ℝ) (hd : 0 < delta) :
    Topology.IsEmbedding (graph delta hd) := isEmbedding_graph (jets_continuous delta hd)

theorem graph_injective (delta : ℝ) (hd : 0 < delta) : Function.Injective (graph delta hd) := by
  intro x y h
  exact congrArg Prod.fst h

theorem graph_compact (delta : ℝ) (hd : 0 < delta) : IsCompact (Set.range (graph delta hd)) :=
  isCompact_range (graph_continuous delta hd)

theorem graph_closed (delta : ℝ) (hd : 0 < delta) : IsClosed (Set.range (graph delta hd)) :=
  (graph_compact delta hd).isClosed

theorem graph_nonempty (delta : ℝ) (hd : 0 < delta) (hu : delta ≤ 1/2) :
    (Set.range (graph delta hd)).Nonempty := by
  obtain ⟨x⟩ := parameter_witness_nonempty delta hu
  exact ⟨graph delta hd x,Set.mem_range_self _⟩

def truncate (delta : ℝ) (hd : 0 < delta) (N : ℕ) (x : Family delta) : StrongJets :=
  ∑ k ∈ Finset.range N, block delta hd k x

theorem order_tail_bound (delta : ℝ) (hd : 0 < delta) (N : ℕ) (x : Family delta) :
    ‖jets delta hd x - truncate delta hd N x‖ ≤ 2*(1/2 : ℝ)^N := by
  have he := Summable.sum_add_tsum_nat_add N (block_summable delta hd x)
  change truncate delta hd N x + (∑' k, block delta hd (k+N) x) = jets delta hd x at he
  rw [← he,add_sub_cancel_left]
  exact tsum_of_norm_bounded (geometric_tail_hasSum N) (fun k => block_bound delta hd (k+N) x)

theorem uniform_order_tail (delta : ℝ) (hd : 0 < delta) :
    TendstoUniformly (truncate delta hd) (jets delta hd) atTop :=
  tendstoUniformly_tsum_nat geometric_hasSum.summable (block_bound delta hd)

theorem order_cauchy_bound (delta : ℝ) (hd : 0 < delta) (N M : ℕ) (x : Family delta) :
    ‖truncate delta hd M x - truncate delta hd N x‖ ≤
      2*(1/2 : ℝ)^M + 2*(1/2 : ℝ)^N := by
  calc
    _ ≤ ‖truncate delta hd M x - jets delta hd x‖ +
        ‖jets delta hd x - truncate delta hd N x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖jets delta hd x - truncate delta hd M x‖ +
        ‖jets delta hd x - truncate delta hd N x‖ := by rw [norm_sub_rev]
    _ ≤ _ := add_le_add (order_tail_bound delta hd M x) (order_tail_bound delta hd N x)

/-- A small owned specialization avoids concrete dependent lp1 elaboration
at the physical-source applications below. -/
theorem lp1_norm_bound {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    (v : lp E (1 : ENNReal)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset ℕ, ∑ k ∈ s, ‖v k‖ ≤ C) : ‖v‖ ≤ C := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (1 : ENNReal).toReal) hC
  intro s
  simpa only [ENNReal.toReal_one,Real.rpow_one] using h s

theorem weighted_difference_coordinate_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (z : Box delta) (B C : Witness) :
    ‖jets delta hd (z,B) k - jets delta hd (z,C) k‖ ≤
      (1/2 : ℝ)^k * ‖strong B - strong C‖ := by
  rw [jets_coordinate,jets_coordinate]
  have hs : weight delta hd k • actualJet k (z,B) -
      weight delta hd k • actualJet k (z,C) =
      weight delta hd k • (actualJet k (z,B) - actualJet k (z,C)) :=
    (smul_sub (weight delta hd k) (actualJet k (z,B)) (actualJet k (z,C))).symm
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos delta hd k)]
  calc
    _ ≤ weight delta hd k * (operatorBound delta hd k * ‖strong B-strong C‖) :=
      mul_le_mul_of_nonneg_left (actualJet_difference_bound delta hd k z B C)
        (weight_pos delta hd k).le
    _ = (weight delta hd k * operatorBound delta hd k) * ‖strong B-strong C‖ :=
      (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_operator_bound delta hd k) (norm_nonneg _)

theorem whole_jet_source_lipschitz (delta : ℝ) (hd : 0 < delta)
    (z : Box delta) (B C : Witness) :
    ‖jets delta hd (z,B) - jets delta hd (z,C)‖ ≤ 2*‖strong B - strong C‖ := by
  apply lp1_norm_bound _ (mul_nonneg (by norm_num) (norm_nonneg _))
  intro s
  calc
    _ ≤ ∑ k ∈ s, (1/2 : ℝ)^k * ‖strong B-strong C‖ :=
      Finset.sum_le_sum (fun k _ => weighted_difference_coordinate_bound delta hd k z B C)
    _ = (∑ k ∈ s, (1/2 : ℝ)^k) * ‖strong B-strong C‖ :=
      (Finset.sum_mul s (fun k => (1/2 : ℝ)^k) ‖strong B-strong C‖).symm
    _ ≤ 2*‖strong B-strong C‖ :=
      mul_le_mul_of_nonneg_right
        ((geometric_hasSum.summable.sum_le_tsum s
          (fun k _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k)).trans_eq
            geometric_hasSum.tsum_eq) (norm_nonneg _)

def sourcePrefix (N : ℕ) (B : Witness) : SourceStrong :=
  ∑ n ∈ Finset.range N, strongBlock n B

theorem source_tail_bound (N : ℕ) (B : Witness) :
    ‖strong B - sourcePrefix N B‖ ≤ 2*(1/2 : ℝ)^N := by
  have he := Summable.sum_add_tsum_nat_add N (strongBlock_summable B)
  change sourcePrefix N B + (∑' k, strongBlock (k+N) B) = strong B at he
  rw [← he,add_sub_cancel_left]
  exact tsum_of_norm_bounded (geometric_tail_hasSum N) (fun k => strongBlock_bound (k+N) B)

theorem same_prefix_source_bound (N : ℕ) (B C : Witness)
    (h : ∀ n, n < N → B.val n = C.val n) :
    ‖strong B-strong C‖ ≤ 4*(1/2 : ℝ)^N := by
  have he : sourcePrefix N B = sourcePrefix N C := by
    apply Finset.sum_congr rfl
    intro n hn
    change lp.single (E := fun j => CMatrix (Source j) (Source j)) (1 : ENNReal) n
        (((1/2 : ℝ)^n) • B.val n) =
      lp.single (E := fun j => CMatrix (Source j) (Source j)) (1 : ENNReal) n
        (((1/2 : ℝ)^n) • C.val n)
    rw [h n (Finset.mem_range.mp hn)]
  calc
    _ = ‖(strong B-sourcePrefix N B) - (strong C-sourcePrefix N C)‖ := by
      rw [← he]
      congr 1
      abel
    _ ≤ ‖strong B-sourcePrefix N B‖ + ‖strong C-sourcePrefix N C‖ := norm_sub_le _ _
    _ ≤ 4*(1/2 : ℝ)^N := by linarith [source_tail_bound N B,source_tail_bound N C]

theorem same_prefix_whole_jet_bound (delta : ℝ) (hd : 0 < delta)
    (z : Box delta) (N : ℕ) (B C : Witness)
    (h : ∀ n, n < N → B.val n = C.val n) :
    ‖jets delta hd (z,B) - jets delta hd (z,C)‖ ≤ 8*(1/2 : ℝ)^N := by
  have hs := same_prefix_source_bound N B C h
  have hj := whole_jet_source_lipschitz delta hd z B C
  linarith

theorem through_stage_whole_jet_bound (delta : ℝ) (hd : 0 < delta)
    (z : Box delta) (N : ℕ) (B C : Witness)
    (h : ∀ n, n ≤ N → B.val n = C.val n) :
    ‖jets delta hd (z,B) - jets delta hd (z,C)‖ ≤ 8*(1/2 : ℝ)^(N+1) :=
  same_prefix_whole_jet_bound delta hd z (N+1) B C (fun n hn => h n (Nat.lt_succ_iff.mp hn))

theorem joint_stage_order_tail (delta : ℝ) (hd : 0 < delta)
    (z : Box delta) (N K : ℕ) (B C : Witness)
    (h : ∀ n, n ≤ N → B.val n = C.val n) :
    ‖jets delta hd (z,B) - truncate delta hd K (z,C)‖ ≤
      8*(1/2 : ℝ)^(N+1) + 2*(1/2 : ℝ)^K :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (through_stage_whole_jet_bound delta hd z N B C h)
      (order_tail_bound delta hd K (z,C)))

theorem scaled_geometric_tendsto_zero (C : ℝ) :
    Tendsto (fun N : ℕ => C*(1/2 : ℝ)^N) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by norm_num : ‖(1/2 : ℝ)‖ < 1)).const_mul C

theorem uniform_order_cauchy (delta : ℝ) (hd : 0 < delta) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ M, N ≤ M → ∀ L, N ≤ L → ∀ x : Family delta,
      ‖truncate delta hd M x - truncate delta hd L x‖ < eps := by
  have hh := (tendsto_order.mp (scaled_geometric_tendsto_zero 2)).2
    (eps/2) (by linarith : (0 : ℝ) < eps/2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨N,?_⟩
  intro M hM L hL x
  exact (order_cauchy_bound delta hd L M x).trans_lt
    (by linarith [hN M hM,hN L hL])

/-- Uniform source-stage refinement of the WHOLE weighted all-order payload,
not just a finite-order or coordinatewise convergence assertion. -/
theorem uniform_source_refinement (delta : ℝ) (hd : 0 < delta) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ L, N ≤ L → ∀ z : Box delta, ∀ B C : Witness,
      (∀ n, n < L → B.val n = C.val n) →
      ‖jets delta hd (z,B) - jets delta hd (z,C)‖ < eps := by
  have hh := (tendsto_order.mp (scaled_geometric_tendsto_zero 8)).2 eps heps
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨N,?_⟩
  intro L hL z B C h
  exact (same_prefix_whole_jet_bound delta hd z L B C h).trans_lt (hN L hL)

end SixBirdsQGGR.Continuum.PhysicalMixedJetPayload

#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.linearJet_bound
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.weight_operator_bound
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.actual_weighted_membership
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.recover_every_mixed_derivative
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.actual_zero_order_stage_return
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.graph_isEmbedding
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.graph_compact
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.graph_nonempty
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.order_tail_bound
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.uniform_order_tail
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.whole_jet_source_lipschitz
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.through_stage_whole_jet_bound
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.joint_stage_order_tail
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.uniform_order_cauchy
#print axioms SixBirdsQGGR.Continuum.PhysicalMixedJetPayload.uniform_source_refinement
