import SixBirdsQGGR.Literature.ActualOccupationEvolutionLimit

/-! P6466 SOURCE CANDIDATE. ROOT owns compiler and integration.
Actual all-order number-graph convergence of the original occupation evolution.
No finite-rank hypothesis, alternate evolution, graph-limit or invariance input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open Set Filter

namespace SixBirdsQGGR.Literature.ActualOccupationGraphLimit
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
open BoundedVolterraEvolution ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit

local instance graphLimitFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance graphLimitFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance graphLimitFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance graphLimitFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance graphLimitFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance graphLimitFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance graphLimitFockModule : Module ℂ Fock := limitFockModule
local instance graphLimitFockReal : NormedSpace ℝ Fock := limitFockReal
local instance graphLimitFockRealModule : Module ℝ Fock := limitFockRealModule
local instance graphLimitPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance graphLimitPairModule : Module ℂ PairTensor := limitPairModule

variable {T : ℝ}

/-- One additional number weight makes the high-occupation tail small.
The sectors retained by the complementary mask may be infinite dimensional. -/
private theorem successor_ratio (q : ℕ) (p : Index) :
    weight q p * inverseWeight (q+1) p = inverseWeight 1 p := by
  simp (config := {congrConsts := false}) only [inverseWeight,weight,pow_succ,pow_one,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp [show (g p : ℂ) ≠ 0 by exact_mod_cast g_ne_zero p]

private theorem tailCoefficient_bound (N : ℕ) (p : Index) :
    ‖(1-mask N p)*inverseWeight 1 p‖ ≤ 1/((N+1:ℕ):ℝ) := by
  unfold mask
  split_ifs with hp
  · simp (config := {congrConsts := false}) only [sub_self,zero_mul,norm_zero]
    positivity
  · simp (config := {congrConsts := false}) only [sub_zero,one_mul,inverseWeight,weight,pow_one,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (occupationWeight_pos p)]
    change (g p)⁻¹ ≤ 1/((N+1:ℕ):ℝ)
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    change ((N+1:ℕ):ℝ) ≤ ((p.1+p.2+1:ℕ):ℝ)
    exact_mod_cast (show N+1 ≤ p.1+p.2+1 by omega)

private theorem complementary_inclusion_bound (q N : ℕ) (z : Graph (q+1)) :
    ‖complementaryCutoff N (graphInclusion q (q+1) z)‖ ≤
      (1/((N+1:ℕ):ℝ))*‖z‖ := by
  let d := diagonal (fun p => (1-mask N p)*inverseWeight 1 p)
  have hd : ‖d‖ ≤ 1/((N+1:ℕ):ℝ) :=
    diagonal_norm_le _ _ (by positivity) (tailCoefficient_bound N)
  have he : complementaryCutoff N (graphInclusion q (q+1) z)=d z := by
    apply component_ext
    intro p
    have hc := component_diagonal (fun i => 1-mask N i) 1 (by norm_num)
      (complementMask_norm_le N) p (graphInclusion q (q+1) z)
    have hi := component_diagonal (fun i => weight q i * inverseWeight (q+1) i)
      1 (by norm_num) (weight_ratio_norm_le q (q+1) (by omega)) p z
    have hd := component_diagonal (fun i => (1-mask N i)*inverseWeight 1 i)
      (1/((N+1:ℕ):ℝ)) (by positivity) (tailCoefficient_bound N) p z
    calc
      _ = (1-mask N p) • component p (graphInclusion q (q+1) z) := hc
      _ = (1-mask N p) • ((weight q p*inverseWeight (q+1) p) • component p z) :=
        congrArg (fun u : Fiber p => (1-mask N p) • u) hi
      _ = ((1-mask N p)*inverseWeight 1 p) • component p z := by
        rw [smul_smul,successor_ratio]
      _ = _ := hd.symm
  rw [he]
  exact (d.le_opNorm z).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg z))

/-- Quantitative head/tail interpolation on the actual occupation sectors.
The low head is controlled by a bounded lift, not a compactness assertion. -/
theorem graph_head_tail (q N : ℕ) (z : Graph (q+1)) :
    ‖graphInclusion q (q+1) z‖ ≤
      ((N+1:ℕ):ℝ)^q * ‖embedGraph (q+1) z‖ +
      (1/((N+1:ℕ):ℝ))*‖z‖ := by
  let x := graphInclusion q (q+1) z
  have hsplit : x = occupationCutoff N x + complementaryCutoff N x := by
    rw [complementaryCutoff_eq]
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply]
    abel
  calc
    ‖x‖ = ‖occupationCutoff N x + complementaryCutoff N x‖ := congrArg norm hsplit
    _ ≤ ‖occupationCutoff N x‖ + ‖complementaryCutoff N x‖ := norm_add_le _ _
    _ ≤ ((N+1:ℕ):ℝ)^q * ‖embedGraph (q+1) z‖ +
        (1/((N+1:ℕ):ℝ))*‖z‖ := by
      apply add_le_add
      · rw [← capLift_embedGraph q N x]
        have hx : embedGraph q x=embedGraph (q+1) z :=
          graphInclusion_physical q (q+1) (by omega) z
        rw [hx]
        exact ((capLift q N).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (capLift_norm_le q N) (norm_nonneg _))
      · exact complementary_inclusion_bound q N z

def graphCutoffCurve (hT : 0 ≤ T) (hbar : ℝ) (q : ℕ)
    (P : Coefficients T) (L : ℕ) : Graph q →L[ℂ] Curves T (Graph q) :=
  solutionMap hT (graphGenerator hbar q L P.nu P.A P.B P.C)

@[simp] theorem graphCutoffCurve_apply (hT : 0 ≤ T) (hbar : ℝ) (q : ℕ)
    (P : Coefficients T) (L : ℕ) (w : Graph q) (t : Window T) :
    graphCutoffCurve hT hbar q P L w t =
      graphEvolution hT hbar q L P.nu P.A P.B P.C t w := rfl

theorem graphCutoffCurve_bound (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (L : ℕ) (w : Graph q) :
    ‖graphCutoffCurve hT hbar q P L w‖ ≤
      Real.exp (momentRate hbar q P.C*T)*‖w‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact graphEvolution_norm_le_exp_T hT hbar hhbar q L P.nu P.A P.B P.C
    P.selfAdjointA P.selfAdjointB w t

private theorem graphCutoffCurve_dist_le (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (L : ℕ) (x y : Graph q) :
    dist (graphCutoffCurve hT hbar q P L x) (graphCutoffCurve hT hbar q P L y) ≤
      Real.exp (momentRate hbar q P.C*T)*dist x y := by
  simpa (config := {congrConsts := false}) only [dist_eq_norm, ← map_sub] using
    graphCutoffCurve_bound hT hbar hhbar q P L (x-y)

/-- Actual finite-cutoff graph evolutions commute with inclusions; this follows
from their earned physical intertwining and injectivity, not an extra ODE input. -/
theorem graphEvolution_inclusion (hT : 0 ≤ T) (hbar : ℝ) (q r L : ℕ)
    (hqr : q ≤ r) (P : Coefficients T) (z : Graph r) (t : Window T) :
    graphInclusion q r (graphEvolution hT hbar r L P.nu P.A P.B P.C t z) =
      graphEvolution hT hbar q L P.nu P.A P.B P.C t (graphInclusion q r z) := by
  apply embedGraph_injective q
  rw [graphInclusion_physical q r hqr,
    graphEvolution_physical hT hbar r L P.nu P.A P.B P.C,
    graphEvolution_physical hT hbar q L P.nu P.A P.B P.C,
    graphInclusion_physical q r hqr]

private theorem graphCutoffCurve_difference_higher (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q N L M : ℕ) (P : Coefficients T) (z : Graph (q+1)) :
    ‖graphCutoffCurve hT hbar q P L (graphInclusion q (q+1) z) -
        graphCutoffCurve hT hbar q P M (graphInclusion q (q+1) z)‖ ≤
      ((N+1:ℕ):ℝ)^q *
        ‖cutoffCurve hT hbar P L (embedGraph (q+1) z) -
          cutoffCurve hT hbar P M (embedGraph (q+1) z)‖ +
      (1/((N+1:ℕ):ℝ))*(2*Real.exp (momentRate hbar (q+1) P.C*T)*‖z‖) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let a := graphEvolution hT hbar (q+1) L P.nu P.A P.B P.C t z
  let b := graphEvolution hT hbar (q+1) M P.nu P.A P.B P.C t z
  have ha := graphEvolution_norm_le_exp_T hT hbar hhbar (q+1) L
    P.nu P.A P.B P.C P.selfAdjointA P.selfAdjointB z t
  have hb := graphEvolution_norm_le_exp_T hT hbar hhbar (q+1) M
    P.nu P.A P.B P.C P.selfAdjointA P.selfAdjointB z t
  have hab : ‖a-b‖ ≤ 2*Real.exp (momentRate hbar (q+1) P.C*T)*‖z‖ := by
    calc
      _ ≤ ‖a‖+‖b‖ := norm_sub_le _ _
      _ ≤ _ := by dsimp [a,b]; linarith
  have he : embedGraph (q+1) (a-b) =
      (cutoffCurve hT hbar P L (embedGraph (q+1) z) -
        cutoffCurve hT hbar P M (embedGraph (q+1) z)) t := by
    exact (map_sub (embedGraph (q+1)) a b).trans
      (congrArg₂ (fun x y : Fock => x-y)
        (graphEvolution_physical hT hbar (q+1) L P.nu P.A P.B P.C z t)
        (graphEvolution_physical hT hbar (q+1) M P.nu P.A P.B P.C z t))
  have hd : (graphCutoffCurve hT hbar q P L (graphInclusion q (q+1) z) -
      graphCutoffCurve hT hbar q P M (graphInclusion q (q+1) z)) t =
      graphInclusion q (q+1) (a-b) :=
    (congrArg₂ (fun x y : Fock => x-y)
      (graphEvolution_inclusion hT hbar q (q+1) L (by omega) P z t).symm
      (graphEvolution_inclusion hT hbar q (q+1) M (by omega) P z t).symm).trans
      ((graphInclusion q (q+1)).map_sub a b).symm
  calc
    _ = ‖graphInclusion q (q+1) (a-b)‖ := congrArg norm hd
    _ ≤ ((N+1:ℕ):ℝ)^q * ‖embedGraph (q+1) (a-b)‖ +
        (1/((N+1:ℕ):ℝ))*‖a-b‖ := graph_head_tail q N (a-b)
    _ ≤ _ := by
      have hl : ‖embedGraph (q+1) (a-b)‖ ≤
          ‖cutoffCurve hT hbar P L (embedGraph (q+1) z) -
            cutoffCurve hT hbar P M (embedGraph (q+1) z)‖ :=
        (congrArg norm he).trans_le (ContinuousMap.norm_coe_le_norm
          (cutoffCurve hT hbar P L (embedGraph (q+1) z) -
            cutoffCurve hT hbar P M (embedGraph (q+1) z)) t)
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_le_mul_of_nonneg_left hab (by positivity))

/-- A head/tail estimate transfers Cauchy without any compactness claim. -/
private theorem cauchy_of_head_tail {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (x : ℕ → E) (y : ℕ → F) (a b : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (hb : Tendsto b atTop (𝓝 0)) (hy : CauchySeq y)
    (h : ∀ N m n, ‖x m-x n‖ ≤ a N * ‖y m-y n‖ + b N) :
    CauchySeq x := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (hb.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  have haN : 0 < a N := ha N
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hy (ε/(2*a N)) (by positivity)
  refine ⟨K,fun m hm n hn => ?_⟩
  have hl : a N * dist (y m) (y n) < ε/2 := by
    have he : a N*(ε/(2*a N))=ε/2 := by field_simp [ne_of_gt (ha N)]
    exact (mul_lt_mul_of_pos_left (hK m hm n hn) (ha N)).trans_eq he
  have h' : dist (x m) (x n) ≤ a N * dist (y m) (y n) + b N := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using h N m n
  exact h'.trans_lt ((add_lt_add hl hN).trans_eq (by ring))

/-- Common Lipschitz control promotes Cauchy on a dense carrier. -/
private theorem cauchy_of_dense_control {D E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (i : D → E) (hi : DenseRange i)
    (f : ℕ → E → F) (K : ℝ) (hK : 0 < K)
    (hf : ∀ n x y, dist (f n x) (f n y) ≤ K*dist x y)
    (hc : ∀ v, CauchySeq (fun n => f n (i v))) (w : E) :
    CauchySeq (fun n => f n w) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨v,hv⟩ := Metric.denseRange_iff.mp hi w (ε/(3*K)) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc v) (ε/3) (by positivity)
  have hs : K*dist (i v) w < ε/3 := by
    have he : K*(ε/(3*K))=ε/3 := by field_simp [ne_of_gt hK]
    rw [dist_comm (i v) w]
    exact (mul_lt_mul_of_pos_left hv hK).trans_eq he
  refine ⟨N,fun m hm n hn => ?_⟩
  have hl : dist (f m w) (f m (i v)) < ε/3 :=
    (hf m w (i v)).trans_lt (by rw [dist_comm w (i v)]; exact hs)
  have hr : dist (f n (i v)) (f n w) < ε/3 := (hf n (i v) w).trans_lt hs
  exact (dist_triangle4 (f m w) (f m (i v)) (f n (i v)) (f n w)).trans_lt
    ((add_lt_add (add_lt_add hl (hN m hm n hn)) hr).trans_eq (by ring))

/-- Strong Fock Cauchy plus a UNIFORM extra number moment gives graph-q
Cauchy in the entire compact-time sup norm. No pointwise-limit exchange. -/
theorem graphCutoffCurve_cauchy_higher (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (z : Graph (q+1)) :
    CauchySeq (fun n : ℕ => graphCutoffCurve hT hbar q P (n+2)
      (graphInclusion q (q+1) z)) := by
  let D := 2*Real.exp (momentRate hbar (q+1) P.C*T)*‖z‖
  have ht : Tendsto (fun N : ℕ => (1/((N+1:ℕ):ℝ))*D) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [zero_mul] using
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_atTop_nhds_zero_nat).mul_const D
  refine cauchy_of_head_tail (E := Curves T (Graph q)) (F := Curves T Fock)
    (fun n : ℕ => graphCutoffCurve hT hbar q P (n+2) (graphInclusion q (q+1) z))
    (fun n : ℕ => cutoffCurve hT hbar P (n+2) (embedGraph (q+1) z))
    (fun N : ℕ => ((N+1:ℕ):ℝ)^q) (fun N : ℕ => (1/((N+1:ℕ):ℝ))*D)
    (fun N => by positivity) ht (cutoffCurve_cauchy hT hbar hhbar P (embedGraph (q+1) z)) ?_
  intro N m n
  exact graphCutoffCurve_difference_higher hT hbar hhbar q N (m+2) (n+2) P z

/-- Actual graph-core density and the common cap-independent graph bound. -/
theorem graphCutoffCurve_cauchy (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph q) :
    CauchySeq (fun n : ℕ => graphCutoffCurve hT hbar q P (n+2) w) := by
  apply cauchy_of_dense_control (weightedEmbedding q) (graph_core_dense q)
    (fun n x => graphCutoffCurve hT hbar q P (n+2) x)
    (Real.exp (momentRate hbar q P.C*T)) (Real.exp_pos _)
    (fun n x y => graphCutoffCurve_dist_le hT hbar hhbar q P (n+2) x y) ?_ w
  intro v
  simpa (config := {congrConsts := false}) only [graphInclusion_core q (q+1) (by omega)] using
    graphCutoffCurve_cauchy_higher hT hbar hhbar q P (weightedEmbedding (q+1) v)

def graphLimitCurveValue (hT : 0 ≤ T) (hbar : ℝ) (q : ℕ)
    (P : Coefficients T) (w : Graph q) : Curves T (Graph q) :=
  limUnder atTop (fun n : ℕ => graphCutoffCurve hT hbar q P (n+2) w)

theorem graphCutoffCurve_tendsto (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph q) :
    Tendsto (fun n : ℕ => graphCutoffCurve hT hbar q P (n+2) w) atTop
      (𝓝 (graphLimitCurveValue hT hbar q P w)) :=
  (graphCutoffCurve_cauchy hT hbar hhbar q P w).tendsto_limUnder

private theorem graphLimitCurveValue_bound (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph q) :
    ‖graphLimitCurveValue hT hbar q P w‖ ≤
      Real.exp (momentRate hbar q P.C*T)*‖w‖ :=
  le_of_tendsto (graphCutoffCurve_tendsto hT hbar hhbar q P w).norm
    (Eventually.of_forall (fun n => graphCutoffCurve_bound hT hbar hhbar q P (n+2) w))

/-- Constructed weighted source curve map: its limit exists by the preceding
head/tail proof and completeness; no graph convergence is supplied as data. -/
def graphSourceSolutionMap (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) : Graph q →L[ℂ] Curves T (Graph q) :=
  ({ toFun := graphLimitCurveValue hT hbar q P
     map_add' := by
       intro x y
       apply tendsto_nhds_unique (graphCutoffCurve_tendsto hT hbar hhbar q P (x+y))
       simpa (config := {congrConsts := false}) only [map_add] using (graphCutoffCurve_tendsto hT hbar hhbar q P x).add
         (graphCutoffCurve_tendsto hT hbar hhbar q P y)
     map_smul' := by
       intro c x
       apply tendsto_nhds_unique (graphCutoffCurve_tendsto hT hbar hhbar q P (c • x))
       simpa (config := {congrConsts := false}) only [map_smul] using
         (graphCutoffCurve_tendsto hT hbar hhbar q P x).const_smul c
    } : Graph q →ₗ[ℂ] Curves T (Graph q)).mkContinuous
      (Real.exp (momentRate hbar q P.C*T))
      (graphLimitCurveValue_bound hT hbar hhbar q P)

/-- Uniform in time convergence along EVERY original occupation cutoff L. -/
theorem graphCutoff_to_source_all_caps (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph q) :
    Tendsto (fun L : ℕ => graphCutoffCurve hT hbar q P L w) atTop
      (𝓝 (graphSourceSolutionMap hT hbar hhbar q P w)) :=
  (tendsto_add_atTop_iff_nat 2).mp (graphCutoffCurve_tendsto hT hbar hhbar q P w)

def graphSourceEvolution (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (t : Window T) : Graph q →L[ℂ] Graph q :=
  (ContinuousMap.evalCLM ℂ t).comp (graphSourceSolutionMap hT hbar hhbar q P)

theorem graphCutoff_to_source_pointwise (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph q) (t : Window T) :
    Tendsto (fun L : ℕ => graphEvolution hT hbar q L P.nu P.A P.B P.C t w) atTop
      (𝓝 (graphSourceEvolution hT hbar hhbar q P t w)) :=
  ((ContinuousMap.evalCLM ℂ t).continuous.tendsto _).comp
    (graphCutoff_to_source_all_caps hT hbar hhbar q P w)

/-- The new graph-source limit returns to the ALREADY accepted actual source U. -/
theorem graphSourceEvolution_physical (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph q) (t : Window T) :
    embedGraph q (graphSourceEvolution hT hbar hhbar q P t w) =
      sourceEvolution hT hbar hhbar P t (embedGraph q w) := by
  have hg := ((embedGraph q).continuous.tendsto _).comp
    (graphCutoff_to_source_pointwise hT hbar hhbar q P w t)
  have hp := ((ContinuousMap.evalCLM ℂ t).continuous.tendsto _).comp
    (cutoff_to_source_all_caps hT hbar hhbar P (embedGraph q w))
  apply tendsto_nhds_unique hg
  have hp' : Tendsto (fun L : ℕ => physicalEvolution hT hbar L P.nu P.A P.B P.C t
      (embedGraph q w)) atTop
      (𝓝 (sourceEvolution hT hbar hhbar P t (embedGraph q w))) := hp
  exact hp'.congr (fun L => (graphEvolution_physical hT hbar q L
    P.nu P.A P.B P.C w t).symm)

theorem graphSourceEvolution_norm_le (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph q) (t : Window T) :
    ‖graphSourceEvolution hT hbar hhbar q P t w‖ ≤
      Real.exp (momentRate hbar q P.C*(t:ℝ))*‖w‖ :=
  le_of_tendsto (graphCutoff_to_source_pointwise hT hbar hhbar q P w t).norm
    (Eventually.of_forall (fun L => graphEvolution_norm_le hT hbar hhbar q L
      P.nu P.A P.B P.C P.selfAdjointA P.selfAdjointB w t))

theorem sourceEvolution_inDomain (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (v : Fock) (hv : InDomain q v) (t : Window T) :
    InDomain q (sourceEvolution hT hbar hhbar P t v) := by
  obtain ⟨w,hw⟩ := (inDomain_iff_range q v).mp hv
  apply (inDomain_iff_range q _).mpr
  refine ⟨graphSourceEvolution hT hbar hhbar q P t w, ?_⟩
  exact (graphSourceEvolution_physical hT hbar hhbar q P w t).trans
    (congrArg (fun x : Fock => sourceEvolution hT hbar hhbar P t x) hw)

/-- Literal restriction of the OLD actual source U to its now-earned number domain. -/
def sourceDomainEvolution (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (t : Window T) : actualDomain q →ₗ[ℂ] actualDomain q where
  toFun v := ⟨sourceEvolution hT hbar hhbar P t v, (actualDomain_mem_iff q _).mpr
    (sourceEvolution_inDomain hT hbar hhbar q P v ((actualDomain_mem_iff q _).mp v.property) t)⟩
  map_add' := by
    intro v w
    apply Subtype.ext
    exact (sourceEvolution hT hbar hhbar P t).map_add (v : Fock) (w : Fock)
  map_smul' := by
    intro c v
    apply Subtype.ext
    exact (sourceEvolution hT hbar hhbar P t).map_smul c (v : Fock)

theorem numberPower_sourceDomainEvolution (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (t : Window T) (v : actualDomain q) :
    numberPower q (sourceDomainEvolution hT hbar hhbar q P t v) =
      graphSourceEvolution hT hbar hhbar q P t (numberPower q v) := by
  apply embedGraph_injective q
  exact (numberPower_physical q (sourceDomainEvolution hT hbar hhbar q P t v)).trans
    ((graphSourceEvolution_physical hT hbar hhbar q P (numberPower q v) t).trans
      (congrArg (fun x : Fock => sourceEvolution hT hbar hhbar P t x)
        (numberPower_physical q v))).symm

theorem sourceEvolution_number_moment (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (t : Window T) (v : actualDomain q) :
    ‖numberPower q (sourceDomainEvolution hT hbar hhbar q P t v)‖ ≤
      Real.exp (momentRate hbar q P.C*(t:ℝ))*‖numberPower q v‖ := by
  rw [numberPower_sourceDomainEvolution]
  exact graphSourceEvolution_norm_le hT hbar hhbar q P (numberPower q v) t

/-- BOTH accepted actual source inverse products restrict to the earned D_q.
Onto is earned from reverse invariance, not inferred from isometric into. -/
def sourceDomainEndpointEquiv (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) : actualDomain q ≃ₗ[ℂ] actualDomain q where
  toLinearMap := sourceDomainEvolution hT hbar hhbar q P (terminalPoint T hT)
  invFun := sourceDomainEvolution hT hbar hhbar q P.reverse (terminalPoint T hT)
  left_inv := by
    intro v
    apply Subtype.ext
    exact source_reverse_forward hT hbar hhbar P v
  right_inv := by
    intro v
    apply Subtype.ext
    exact source_forward_reverse hT hbar hhbar P v

@[simp] theorem sourceDomainEndpointEquiv_physical (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (v : actualDomain q) :
    (sourceDomainEndpointEquiv hT hbar hhbar q P v : Fock) =
      sourceEvolution hT hbar hhbar P (terminalPoint T hT) v := rfl

end SixBirdsQGGR.Literature.ActualOccupationGraphLimit
end
