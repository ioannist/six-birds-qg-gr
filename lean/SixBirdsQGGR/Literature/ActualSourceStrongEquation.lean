import SixBirdsQGGR.Literature.ActualOccupationGraphLimit
import SixBirdsQGGR.Literature.ActualConnectedSourceReturn

/-! Actual uncut strong equation. The literal accepted occupation-limit
source U obeys its uncut Volterra and strong equations on every earned number
graph. ROOT qualification evidence is recorded separately. All graph indices are handled
by ONE proof. No strong equation, cutoff convergence, alternate evolution,
finite-rank property, or free-energy regularity is supplied as a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open Set Filter MeasureTheory

namespace SixBirdsQGGR.Literature.ActualSourceStrongEquation
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
open BoundedVolterraEvolution ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit
open ActualOccupationGraphLimit

local instance strongFockNormed : NormedAddCommGroup Fock := graphLimitFockNormed
local instance strongFockSeminormed : SeminormedAddCommGroup Fock := graphLimitFockSeminormed
local instance strongFockAddGroup : AddCommGroup Fock := graphLimitFockAddGroup
local instance strongFockAddMonoid : AddCommMonoid Fock := graphLimitFockAddMonoid
local instance strongFockInner : InnerProductSpace ℂ Fock := graphLimitFockInner
local instance strongFockComplex : NormedSpace ℂ Fock := graphLimitFockComplex
local instance strongFockModule : Module ℂ Fock := graphLimitFockModule
local instance strongFockReal : NormedSpace ℝ Fock := graphLimitFockReal
local instance strongFockRealModule : Module ℝ Fock := graphLimitFockRealModule
local instance strongPairComplex : NormedSpace ℂ PairTensor := graphLimitPairComplex
local instance strongPairModule : Module ℂ PairTensor := graphLimitPairModule
local instance strongCoreModule : Module ℂ Core := domainCoreModule
local instance strongDecidableNonzero (p : Index) (x : Fiber p) : Decidable (x ≠ 0) :=
  Classical.propDecidable _

variable {T : ℝ}

private theorem occupationCutoff_contracts (L : ℕ) (v : Fock) :
    ‖occupationCutoff L v‖ ≤ ‖v‖ := by
  simpa (config := {congrConsts := false}) only [one_mul] using
    (occupationCutoff L).le_of_opNorm_le (occupationCutoff_norm_le L) v

/-- Every actual finite-sector core vector is eventually fixed. Full sectors
may be infinite dimensional; only the NUMBER of its occupied sectors is finite. -/
private theorem occupationCutoff_eventually_core (v : Core) :
    ∀ᶠ L : ℕ in atTop, occupationCutoff L (finiteEmbedding v)=finiteEmbedding v := by
  have hc : ∀ z : Core, ∀ᶠ L : ℕ in atTop, cutoffFinite L z=z := by
    intro z
    induction z using DFinsupp.induction with
    | h0 => exact Eventually.of_forall (fun L => (cutoffFinite L).map_zero)
    | @ha p x v hp hx ih =>
      filter_upwards [ih, eventually_ge_atTop (p.1+p.2)] with L hL hLp
      have hs : cutoffFinite L (DFinsupp.single p x)=DFinsupp.single p x :=
        (cutoffFinite_single L p x).trans (if_pos hLp)
      exact ((cutoffFinite L).map_add (DFinsupp.single p x) v).trans
        (congrArg₂ (fun u z : Core => u+z) hs hL)
  filter_upwards [hc v] with L hL
  exact (occupationCutoff_core L v).trans (congrArg DimensionIndependentPhysicalSectors.finiteEmbedding hL)

/-- The actual occupation masks converge strongly on the common complete
coordinate carrier. This is a density/contraction proof, not finite rank. -/
theorem occupationCutoff_tendsto (v : Fock) :
    Tendsto (fun L : ℕ => occupationCutoff L v) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w,hw⟩ := Metric.denseRange_iff.mp finiteEmbedding_denseRange v
    (ε/3) (by positivity)
  filter_upwards [occupationCutoff_eventually_core w] with L hL
  have hcontract : dist (occupationCutoff L v) (occupationCutoff L (finiteEmbedding w)) ≤
      dist v (finiteEmbedding w) := by
    simpa (config := {congrConsts := false}) only [dist_eq_norm,← map_sub] using
      occupationCutoff_contracts L (v-finiteEmbedding w)
  have he : dist (occupationCutoff L v) v ≤
      dist v (finiteEmbedding w)+dist (finiteEmbedding w) v := by
    calc
      _ ≤ dist (occupationCutoff L v) (occupationCutoff L (finiteEmbedding w))+
          dist (occupationCutoff L (finiteEmbedding w)) v := dist_triangle _ _ _
      _ ≤ dist v (finiteEmbedding w)+dist (occupationCutoff L (finiteEmbedding w)) v :=
        add_le_add hcontract le_rfl
      _ = _ := by rw [hL]
  rw [dist_comm (finiteEmbedding w) v] at he
  exact he.trans_lt (by linarith)

/-- Cutoff of an entire continuous curve, with the ORIGINAL compact window. -/
def occupationCurve (L : ℕ) : Curves T Fock →L[ℂ] Curves T Fock :=
  ContinuousLinearMap.compLeftContinuous ℂ (Window T) (occupationCutoff L)

private theorem occupationCurve_contracts (L : ℕ) (f : Curves T Fock) :
    ‖occupationCurve L f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro t
  exact (occupationCutoff_contracts L (f t)).trans (f.norm_coe_le_norm t)

private theorem contractive_curve_limit {E : Type*} [NormedAddCommGroup E]
    (F : ℕ → E → E) (f : Curves T E) (g : ℕ → Curves T E)
    (hg : ∀ L t, g L t=F L (f t))
    (hc : ∀ L x y, dist (F L x) (F L y) ≤ dist x y)
    (hp : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 x)) :
    Tendsto g atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs,hfinite,hcover⟩ :=
    (isCompact_range f.continuous).finite_cover_balls (show 0 < ε/3 by positivity)
  have hnet : ∀ᶠ L : ℕ in atTop, ∀ y ∈ s, dist (F L y) y < ε/3 := by
    apply hfinite.eventually_all.mpr
    intro y hy
    exact (hp y).eventually (Metric.ball_mem_nhds y (show 0 < ε/3 by positivity))
  filter_upwards [hnet] with L hL
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_lt_iff _ hε).mpr
  intro t
  have ht := hcover (show f t ∈ Set.range f from ⟨t,rfl⟩)
  simp (config := {congrConsts := false}) only [Set.mem_iUnion] at ht
  obtain ⟨y,hy,hyt⟩ := ht
  have hclose : dist (f t) y < ε/3 := hyt
  change ‖g L t-f t‖ < ε
  rw [hg,← dist_eq_norm]
  calc
    _ ≤ dist (F L (f t)) (F L y)+dist (F L y) y+dist y (f t) := dist_triangle4 _ _ _ _
    _ ≤ dist (f t) y+dist (F L y) y+dist y (f t) := by linarith [hc L (f t) y]
    _ < ε := by rw [dist_comm y (f t)]; linarith [hL y hy]

/-- Uniformity uses a finite net in the compact time-curve RANGE; no
occupation sector is asserted finite dimensional or finite rank. -/
theorem occupationCurve_tendsto (f : Curves T Fock) :
    Tendsto (fun L : ℕ => occupationCurve L f) atTop (𝓝 f) := by
  apply contractive_curve_limit (fun L => occupationCutoff L) f
    (fun L => occupationCurve L f) (fun L t => rfl) ?_ occupationCutoff_tendsto
  intro L x y
  simpa (config := {congrConsts := false}) only [dist_eq_norm,← map_sub] using
    occupationCutoff_contracts L (x-y)

/-- The same strong convergence with a uniformly convergent moving curve. -/
private theorem occupationCurve_moving_tendsto (f : ℕ → Curves T Fock)
    (g : Curves T Fock) (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun L : ℕ => occupationCurve L (f L)) atTop (𝓝 g) := by
  have hz : Tendsto (fun L : ℕ => occupationCurve L (f L-g)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun L => occupationCurve_contracts L (f L-g))
      (by simpa (config := {congrConsts := false}) only [sub_self,norm_zero] using (hf.sub (tendsto_const_nhds (x := g))).norm)
  have hs := hz.add (occupationCurve_tendsto g)
  simpa (config := {congrConsts := false}) only [map_sub,sub_add_cancel,zero_add] using hs

/-- Continuous graph-loss generator K(t)=(-i/hbar)H(t):D_(q+1)->D_q.
Its continuity was earned from the original coefficient primitives. -/
def uncutGenerator (hbar : ℝ) (q : ℕ) (P : Coefficients T) :
    Curves T (Graph (q+1) →L[ℂ] Graph q) :=
  ⟨fun t => phaseRate hbar • hGraph q (P.nu t) (P.A t) (P.B t) (P.C t),
    continuous_const.smul (continuous_hGraph q P.nu P.A P.B P.C
      P.nu.continuous P.A.continuous P.B.continuous P.C.continuous)⟩

/-- Multiplication by a continuous bounded operator path is a bounded map on
compact-time curves. Graph q is the accepted complete number coordinate carrier. -/
def curveAction (K : Curves T (Fock →L[ℂ] Fock)) :
    Curves T Fock →L[ℂ] Curves T Fock :=
  ({ toFun := fun f => ⟨fun t => K t (f t),K.continuous.clm_apply f.continuous⟩
     map_add' := by intro f g; ext t; exact (K t).map_add _ _
     map_smul' := by intro c f; ext t; exact (K t).map_smul c _
    } : Curves T Fock →ₗ[ℂ] Curves T Fock).mkContinuous ‖K‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg K) (norm_nonneg f))).mpr
      intro t
      exact ((K t).le_opNorm (f t)).trans
        (mul_le_mul (K.norm_coe_le_norm t) (f.norm_coe_le_norm t)
          (norm_nonneg (f t)) (norm_nonneg K)))

/-- Literal capped graph integrand R_L K(t)R_L f(t), not a replacement U. -/
def cutoffIntegrand (hbar : ℝ) (q L : ℕ) (P : Coefficients T)
    (f : Curves T (Graph (q+1))) : Curves T (Graph q) :=
  occupationCurve L (curveAction (uncutGenerator hbar q P) (occupationCurve L f))

/-- Both sandwich errors vanish uniformly in original time for moving curves. -/
theorem cutoffIntegrand_tendsto (hbar : ℝ) (q : ℕ) (P : Coefficients T)
    (f : ℕ → Curves T (Graph (q+1))) (g : Curves T (Graph (q+1)))
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun L : ℕ => cutoffIntegrand hbar q L P (f L)) atTop
      (𝓝 (curveAction (uncutGenerator hbar q P) g)) := by
  have hr := occupationCurve_moving_tendsto f g hf
  have ha := ((curveAction (uncutGenerator hbar q P)).continuous.tendsto g).comp hr
  exact occupationCurve_moving_tendsto _ _ ha

private theorem cutoffSameGraph_inclusion (q L : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (z : Graph (q+1)) :
    cutoffSameGraph q L nu A B C (graphInclusion q (q+1) z)=
      cutoffHGraph q L nu A B C z := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [graphInclusion_core q (q+1) (by omega),cutoffSameGraph_core,cutoffHGraph_core]

/-- The sandwich curve above is EXACTLY the integrand of the ORIGINAL
bounded Volterra construction, after its earned graph inclusion identity. -/
private theorem cutoffIntegrand_identification (hT : 0 ≤ T) (hbar : ℝ)
    (q L : ℕ) (P : Coefficients T) (w : Graph (q+1)) :
    integrand hT (graphGenerator hbar q L P.nu P.A P.B P.C)
      (graphCutoffCurve hT hbar q P L (graphInclusion q (q+1) w)) =
      extend hT (cutoffIntegrand hbar q L P
        (graphCutoffCurve hT hbar (q+1) P L w)) := by
  ext s
  let t := clip T hT s
  change phaseRate hbar •
      (cutoffSameGraph q L (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphEvolution hT hbar q L P.nu P.A P.B P.C t
          (graphInclusion q (q+1) w))) =
    occupationCutoff L (phaseRate hbar •
      (hGraph q (P.nu t) (P.A t) (P.B t) (P.C t)
        (occupationCutoff L (graphEvolution hT hbar (q+1) L P.nu P.A P.B P.C t w))))
  rw [← graphEvolution_inclusion hT hbar q (q+1) L (by omega) P w t,
    cutoffSameGraph_inclusion, map_smul]
  rfl

/-- Bounded primitive on the EXISTING continuous-curve Banach space. It is the
old Volterra operator for the constant identity coefficient, used solely to
pass a uniform integrand limit through the original interval integral. -/
def primitive (hT : 0 ≤ T) : Curves T Fock →L[ℂ] Curves T Fock :=
  volterra hT (ContinuousMap.const (Window T) (ContinuousLinearMap.id ℂ Fock))

private theorem primitive_apply (hT : 0 ≤ T) (f : Curves T Fock) (t : Window T) :
    primitive hT f t = ∫ s in (0 : ℝ)..(t : ℝ), extend hT f s := rfl

private theorem volterra_primitive_of_integrand (hT : 0 ≤ T)
    (B : Curves T (Fock →L[ℂ] Fock)) (f g : Curves T Fock)
    (h : integrand hT B f=extend hT g) : volterra hT B f=primitive hT g := by
  apply ContinuousMap.ext
  intro t
  change (∫ s in (0 : ℝ)..(t : ℝ), integrand hT B f s)=
    ∫ s in (0 : ℝ)..(t : ℝ), extend hT g s
  exact congrArg (fun K : C(ℝ,Fock) => ∫ s in (0 : ℝ)..(t : ℝ), K s) h

private theorem graphCutoff_integral_equation (hT : 0 ≤ T) (hbar : ℝ)
    (q L : ℕ) (P : Coefficients T) (w : Graph (q+1)) :
    graphCutoffCurve hT hbar q P L (graphInclusion q (q+1) w) =
      ContinuousMap.const (Window T) (graphInclusion q (q+1) w)+
      primitive hT (cutoffIntegrand hbar q L P
        (graphCutoffCurve hT hbar (q+1) P L w)) := by
  have he := solution_integral_equation hT
    (graphGenerator hbar q L P.nu P.A P.B P.C) (graphInclusion q (q+1) w)
  change graphCutoffCurve hT hbar q P L (graphInclusion q (q+1) w) =
    ContinuousMap.const (Window T) (graphInclusion q (q+1) w)+
    volterra hT (graphGenerator hbar q L P.nu P.A P.B P.C)
      (graphCutoffCurve hT hbar q P L (graphInclusion q (q+1) w)) at he
  have hv := volterra_primitive_of_integrand hT
    (graphGenerator hbar q L P.nu P.A P.B P.C)
    (graphCutoffCurve hT hbar q P L (graphInclusion q (q+1) w))
    (cutoffIntegrand hbar q L P (graphCutoffCurve hT hbar (q+1) P L w))
    (cutoffIntegrand_identification hT hbar q L P w)
  exact he.trans (congrArg
    (fun f : Curves T Fock => ContinuousMap.const (Window T) (graphInclusion q (q+1) w)+f) hv)


/-- ONE universal all-q uncut Volterra equation for the literal graph-source
limit. Input D_(q+1), output D_q, all t in the original compact window.
The only limit passage is uniform in that window, before integration. -/
theorem graphSourceSolutionMap_integral_equation (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph (q+1)) :
    graphSourceSolutionMap hT hbar hhbar q P (graphInclusion q (q+1) w) =
      ContinuousMap.const (Window T) (graphInclusion q (q+1) w)+
      primitive hT (curveAction (uncutGenerator hbar q P)
        (graphSourceSolutionMap hT hbar hhbar (q+1) P w)) := by
  have hl := graphCutoff_to_source_all_caps hT hbar hhbar q P
    (graphInclusion q (q+1) w)
  have hi := cutoffIntegrand_tendsto hbar q P
    (fun L => graphCutoffCurve hT hbar (q+1) P L w)
    (graphSourceSolutionMap hT hbar hhbar (q+1) P w)
    (graphCutoff_to_source_all_caps hT hbar hhbar (q+1) P w)
  have hr := (tendsto_const_nhds (x :=
    ContinuousMap.const (Window T) (graphInclusion q (q+1) w))).add
      (((primitive hT).continuous.tendsto _).comp hi)
  apply tendsto_nhds_unique hl
  exact hr.congr (fun L => (graphCutoff_integral_equation hT hbar q L P w).symm)

/-- Exact pointwise original-time integral equation, with phaseRate=-i/hbar. -/
theorem graphSourceEvolution_volterra (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (w : Graph (q+1)) (t : Window T) :
    graphSourceEvolution hT hbar hhbar q P t (graphInclusion q (q+1) w) =
      graphInclusion q (q+1) w+
        ∫ s in (0 : ℝ)..(t : ℝ),
          extend hT (curveAction (uncutGenerator hbar q P)
            (graphSourceSolutionMap hT hbar hhbar (q+1) P w)) s :=
  congrArg (fun f : Curves T (Graph q) => f t)
    (graphSourceSolutionMap_integral_equation hT hbar hhbar q P w)

/-- Earned derivative of the literal graph-source evolution. At either boundary
this is the one-sided window derivative; no two-sided endpoint claim is made. -/
theorem graphSourceEvolution_hasDerivWithinAt (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph (q+1)) (t : Window T) :
    HasDerivWithinAt
      (extend hT (graphSourceSolutionMap hT hbar hhbar q P (graphInclusion q (q+1) w)))
      (phaseRate hbar • hGraph q (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar (q+1) P t w)) (Window T) (t : ℝ) := by
  let d := curveAction (uncutGenerator hbar q P)
    (graphSourceSolutionMap hT hbar hhbar (q+1) P w)
  have hd := ((extend hT d).continuous.integral_hasStrictDerivAt 0 (t : ℝ)).hasDerivAt.const_add
    (graphInclusion q (q+1) w)
  have he : extend hT d t = phaseRate hbar •
      hGraph q (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar (q+1) P t w) :=
    extend_on_window hT d t
  rw [he] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ t.property
  intro u hu
  exact (extend_on_window hT _ ⟨u,hu⟩).trans
    (graphSourceEvolution_volterra hT hbar hhbar q P w ⟨u,hu⟩)


/-- Literal time-function form of the all-q strong equation. Clipping only
extends this function outside Window T; every declared evaluation is unchanged. -/
theorem graphSourceEvolution_strongEquation (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph (q+1)) (t : Window T) :
    HasDerivWithinAt
      (fun s : ℝ => graphSourceEvolution hT hbar hhbar q P (clip T hT s)
        (graphInclusion q (q+1) w))
      (phaseRate hbar • hGraph q (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar (q+1) P t w)) (Window T) (t : ℝ) :=
  graphSourceEvolution_hasDerivWithinAt hT hbar hhbar q P w t

/-- The all-q velocity is continuous before it is used in any product rule. -/
theorem graphSourceEvolution_velocity_continuous (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph (q+1)) :
    Continuous (fun t : Window T => phaseRate hbar •
      hGraph q (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar (q+1) P t w)) :=
  (curveAction (uncutGenerator hbar q P)
    (graphSourceSolutionMap hT hbar hhbar (q+1) P w)).continuous

/-- Ordinary graph-valued derivative at every strict interior point. -/
theorem graphSourceEvolution_hasDerivAt (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (w : Graph (q+1)) (t : Window T)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < T) :
    HasDerivAt
      (fun s : ℝ => graphSourceEvolution hT hbar hhbar q P (clip T hT s)
        (graphInclusion q (q+1) w))
      (phaseRate hbar • hGraph q (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar (q+1) P t w)) (t : ℝ) :=
  (graphSourceEvolution_strongEquation hT hbar hhbar q P w t).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Literal graph-source inclusion compatibility, using its accepted physical
return and injectivity, not uniqueness of an assumed uncut ODE. -/
theorem graphSourceEvolution_inclusion (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q r : ℕ) (hqr : q ≤ r) (P : Coefficients T)
    (w : Graph r) (t : Window T) :
    graphInclusion q r (graphSourceEvolution hT hbar hhbar r P t w)=
      graphSourceEvolution hT hbar hhbar q P t (graphInclusion q r w) := by
  apply embedGraph_injective q
  rw [graphInclusion_physical q r hqr,
    graphSourceEvolution_physical hT hbar hhbar r P,
    graphSourceEvolution_physical hT hbar hhbar q P,
    graphInclusion_physical q r hqr]

/-- Full compact-time continuity in every earned number norm is exported with
the equation for later graph-valued product rules. -/
theorem graphSourceEvolution_continuous (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (w : Graph q) :
    Continuous (fun t : Window T => graphSourceEvolution hT hbar hhbar q P t w) :=
  (graphSourceSolutionMap hT hbar hhbar q P w).continuous

theorem graphSourceEvolution_initial (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (w : Graph q) :
    graphSourceEvolution hT hbar hhbar q P (initialPoint T hT) w=w := by
  apply embedGraph_injective q
  rw [graphSourceEvolution_physical,sourceEvolution_zero]

/-- Exact physical return as CONTINUOUS CURVES, not just pointwise readouts. -/
theorem graphSourceSolutionMap_physical (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (q : ℕ) (P : Coefficients T) (w : Graph q) :
    ContinuousLinearMap.compLeftContinuous ℂ (Window T) (embedGraph q)
      (graphSourceSolutionMap hT hbar hhbar q P w) =
      sourceSolutionMap hT hbar hhbar P (embedGraph q w) := by
  ext t
  exact graphSourceEvolution_physical hT hbar hhbar q P w t

private theorem graphInclusion_zero (r : ℕ) (w : Graph r) :
    graphInclusion 0 r w=embedGraph r w := by
  simpa (config := {congrConsts := false}) only [embedGraph_zero,ContinuousLinearMap.id_apply] using
    graphInclusion_physical 0 r (Nat.zero_le r) w

private theorem zeroGraph_curve_physical (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (w : Graph 1) :
    graphSourceSolutionMap hT hbar hhbar 0 P (graphInclusion 0 1 w)=
      sourceSolutionMap hT hbar hhbar P (embedGraph 1 w) := by
  ext t
  have h := graphSourceEvolution_physical hT hbar hhbar 0 P
    (graphInclusion 0 1 w) t
  simpa (config := {congrConsts := false}) only [embedGraph_zero,ContinuousLinearMap.id_apply,graphInclusion_zero] using h

/-- The physical Volterra equation of the OLD sourceSolutionMap, with the
uncut physicalH and its earned D1 coordinate curve. This is the actual return. -/
theorem sourceSolutionMap_integral_equation (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (P : Coefficients T) (w : Graph 1) :
    sourceSolutionMap hT hbar hhbar P (embedGraph 1 w)=
      ContinuousMap.const (Window T) (embedGraph 1 w)+
      primitive hT (curveAction (uncutGenerator hbar 0 P)
        (graphSourceSolutionMap hT hbar hhbar 1 P w)) := by
  simpa (config := {congrConsts := false}) only [zeroGraph_curve_physical,graphInclusion_zero] using
    graphSourceSolutionMap_integral_equation hT hbar hhbar 0 P w


/-- The actual old physical U obeys the uncut equation at every original time.
The integrand is written explicitly with the original physicalH, not H_L. -/
theorem sourceEvolution_volterra_graph (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (w : Graph 1) (t : Window T) :
    sourceEvolution hT hbar hhbar P t (embedGraph 1 w)=embedGraph 1 w+
      ∫ s in (0 : ℝ)..(t : ℝ), phaseRate hbar •
        physicalH (P.nu (clip T hT s)) (P.A (clip T hT s))
          (P.B (clip T hT s)) (P.C (clip T hT s))
          (graphSourceEvolution hT hbar hhbar 1 P (clip T hT s) w) :=
  congrArg (fun f : Curves T Fock => f t)
    (sourceSolutionMap_integral_equation hT hbar hhbar P w)

/-- Same original-time uncut Volterra equation on the literal actual domain. -/
theorem sourceEvolution_volterra (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (v : actualDomain 1) (t : Window T) :
    sourceEvolution hT hbar hhbar P t (v : Fock)=(v : Fock)+
      ∫ s in (0 : ℝ)..(t : ℝ), phaseRate hbar •
        physicalH (P.nu (clip T hT s)) (P.A (clip T hT s))
          (P.B (clip T hT s)) (P.C (clip T hT s))
          (numberPower 1 (sourceDomainEvolution hT hbar hhbar 1 P (clip T hT s) v)) := by
  simpa (config := {congrConsts := false}) only [numberPower_physical,numberPower_sourceDomainEvolution] using
    sourceEvolution_volterra_graph hT hbar hhbar P (numberPower 1 v) t

/-- The physical strong equation for the literal sourceEvolution, on D1. -/
theorem sourceEvolution_hasDerivWithinAt_graph (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (P : Coefficients T) (w : Graph 1) (t : Window T) :
    HasDerivWithinAt (extend hT (sourceSolutionMap hT hbar hhbar P (embedGraph 1 w)))
      (phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar 1 P t w)) (Window T) (t : ℝ) := by
  let d := curveAction (uncutGenerator hbar 0 P)
    (graphSourceSolutionMap hT hbar hhbar 1 P w)
  have hd := ((extend hT d).continuous.integral_hasStrictDerivAt 0 (t : ℝ)).hasDerivAt.const_add
    (embedGraph 1 w)
  have he : extend hT d t = phaseRate hbar •
      physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar 1 P t w) := extend_on_window hT d t
  rw [he] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ t.property
  intro u hu
  exact (extend_on_window hT _ ⟨u,hu⟩).trans
    (sourceEvolution_volterra_graph hT hbar hhbar P w ⟨u,hu⟩)

/-- Same equation on the LITERAL earned number domain, with the LITERAL old U
inside sourceDomainEvolution, rather than an independent evolution proxy. -/
theorem sourceEvolution_hasDerivWithinAt (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (v : actualDomain 1) (t : Window T) :
    HasDerivWithinAt (extend hT (sourceSolutionMap hT hbar hhbar P (v : Fock)))
      (phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (numberPower 1 (sourceDomainEvolution hT hbar hhbar 1 P t v)))
      (Window T) (t : ℝ) := by
  simpa (config := {congrConsts := false}) only [numberPower_physical,numberPower_sourceDomainEvolution] using
    sourceEvolution_hasDerivWithinAt_graph hT hbar hhbar P (numberPower 1 v) t


/-- The derivative is stated directly for the literal sourceEvolution function. -/
theorem sourceEvolution_strongEquation (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (v : actualDomain 1) (t : Window T) :
    HasDerivWithinAt (fun s : ℝ => sourceEvolution hT hbar hhbar P (clip T hT s) (v : Fock))
      (phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (numberPower 1 (sourceDomainEvolution hT hbar hhbar 1 P t v)))
      (Window T) (t : ℝ) :=
  sourceEvolution_hasDerivWithinAt hT hbar hhbar P v t

/-- Continuity of the OLD actual source in every earned number graph norm. -/
theorem numberPower_sourceEvolution_continuous (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (q : ℕ) (P : Coefficients T) (v : actualDomain q) :
    Continuous (fun t : Window T =>
      numberPower q (sourceDomainEvolution hT hbar hhbar q P t v)) := by
  simp (config := {congrConsts := false}) only [numberPower_sourceDomainEvolution]
  exact graphSourceEvolution_continuous hT hbar hhbar q P (numberPower q v)

/-- Ordinary derivative on the interior of the SAME window. -/
theorem sourceEvolution_hasDerivAt (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (v : actualDomain 1) (t : Window T)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < T) :
    HasDerivAt (extend hT (sourceSolutionMap hT hbar hhbar P (v : Fock)))
      (phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (numberPower 1 (sourceDomainEvolution hT hbar hhbar 1 P t v))) (t : ℝ) :=
  (sourceEvolution_hasDerivWithinAt hT hbar hhbar P v t).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Physical source coordinate velocity is itself continuous on compact time.
This is the regularity needed by the later quadratic-field product rule. -/
theorem sourceEvolution_velocity_continuous (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (P : Coefficients T) (v : actualDomain 1) :
    Continuous (fun t : Window T => phaseRate hbar •
      physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (numberPower 1 (sourceDomainEvolution hT hbar hhbar 1 P t v))) := by
  simp (config := {congrConsts := false}) only [numberPower_sourceDomainEvolution]
  exact (curveAction (uncutGenerator hbar 0 P)
    (graphSourceSolutionMap hT hbar hhbar 1 P (numberPower 1 v))).continuous

/-- Concrete Bochner/Riesz source applicability for the ORIGINAL uncut
integral equation, with strength g retained in the same coefficient primitives. -/
theorem actualSourceEvolution_volterra {c mu Lambda : ℝ}
    (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1) (hbar : ℝ) (hhbar : 0 < hbar)
    (Phi1 : ActualPhysicalSourceKernel.Space → ℝ) (hPhi : Integrable Phi1)
    (hT : 0 ≤ T) (g : ℝ) (v : actualDomain 1) (t : Window T) :
    let P := ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g
      (ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 hPhi)
    sourceEvolution hT hbar hhbar P t (v : Fock)=(v : Fock)+
      ∫ s in (0 : ℝ)..(t : ℝ), phaseRate hbar •
        physicalH (P.nu (clip T hT s)) (P.A (clip T hT s))
          (P.B (clip T hT s)) (P.C (clip T hT s))
          (numberPower 1 (sourceDomainEvolution hT hbar hhbar 1 P (clip T hT s) v)) := by
  dsimp only
  exact sourceEvolution_volterra hT hbar hhbar _ v t

/-- Concrete applicability to the independently defined Bochner/Riesz physical
source and its real strength g ONCE. No source equation is supplied as data. -/
theorem actualSourceEvolution_hasDerivWithinAt {c mu Lambda : ℝ}
    (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1) (hbar : ℝ) (hhbar : 0 < hbar)
    (Phi1 : ActualPhysicalSourceKernel.Space → ℝ) (hPhi : Integrable Phi1)
    (hT : 0 ≤ T) (g : ℝ) (v : actualDomain 1) (t : Window T) :
    let P := ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g
      (ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 hPhi)
    HasDerivWithinAt (fun s : ℝ => sourceEvolution hT hbar hhbar P (clip T hT s) (v : Fock))
      (phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (numberPower 1 (sourceDomainEvolution hT hbar hhbar 1 P t v)))
      (Window T) (t : ℝ) := by
  dsimp only
  exact sourceEvolution_strongEquation hT hbar hhbar _ v t

end SixBirdsQGGR.Literature.ActualSourceStrongEquation
end
