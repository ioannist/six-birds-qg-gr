import SixBirdsQGGR.Continuum.GeodesicChartDomain
import SixBirdsQGGR.Continuum.LorentzChartConnection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
P5281 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Actual local two-piece timelike affine-geodesic joining for the arbitrary
analytic symmetric nondegenerate metric of P5273. P5273 remains a pending
SOURCE dependency until root qualification. The actual retained Picard family
and its actual endpoint inverse are constructed by accepted P5253/P5257.
Root owns the only compiler lane; this worker invoked no Lean or tests.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2LocalTimelikeGeodesicJoining
open C2AmbientLorentzChartConnection
open SixBirdsQGGR.P5253 SixBirdsQGGR.P5257

/-- An OUTPUT consisting of an actual C2 affine-geodesic segment. The open
real-time domain contains the full closed segment, including both endpoints.
All norms and accelerations use the actual ordinary derivative of curve.
No such certificate is ever an input of the local construction theorem. -/
structure TimelikeAffineSegment (g : E4 → Metric) (U : Set E4)
    (h : ℝ) (x y : E4) where
  curve : ℝ → E4
  timeDomain : Set ℝ
  time_open : IsOpen timeDomain
  closed_subset : Icc 0 h ⊆ timeDomain
  regularity : ContDiffOn ℝ 2 curve timeDomain
  in_domain : ∀ t ∈ timeDomain,curve t ∈ U
  derivative : ∀ t ∈ timeDomain,HasDerivAt curve (deriv curve t) t
  acceleration : ∀ t ∈ timeDomain,
    HasDerivAt (deriv curve)
      (-Gamma g (curve t) (deriv curve t) (deriv curve t)) t
  timelike : ∀ t ∈ timeDomain,g (curve t) (deriv curve t) (deriv curve t) < 0
  initial : curve 0 = x
  endpoint : curve h = y

private theorem energy_zero (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hs : ∀ x ∈ U,∀ v w : E4,g x v w = g x w v)
    (hnd : ∀ x ∈ U,∀ v : E4,(∀ w : E4,g x v w = 0) → v = 0)
    (c v : ℝ → E4) (s : Set ℝ) (t : ℝ) (ht : c t ∈ U)
    (hc : HasDerivWithinAt c (v t) s t)
    (hv : HasDerivWithinAt v (-Gamma g (c t) (v t) (v t)) s t) :
    HasDerivWithinAt (fun τ => g (c τ) (v τ) (v τ)) 0 s t := by
  have hD := ((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hc
  have h := (hD.clm_apply hv).clm_apply hv
  have hz :
      (fderiv ℝ g (c t) (v t) (v t)+
        g (c t) (-Gamma g (c t) (v t) (v t))) (v t)+
        g (c t) (v t) (-Gamma g (c t) (v t) (v t))=0 := by
    rw [ContinuousLinearMap.add_apply,
      show fderiv ℝ g (c t) (v t) (v t) (v t)=
        g (c t) (Gamma g (c t) (v t) (v t)) (v t)+
          g (c t) (v t) (Gamma g (c t) (v t) (v t)) from
        Gamma_metric_compatible g hU hg hs hnd (c t) ht (v t) (v t) (v t)]
    simp (config := {congrConsts := false}) only [map_neg,ContinuousLinearMap.neg_apply]
    ring
  exact h.congr_deriv hz

private theorem constant_closed (f : ℝ → ℝ) (l r : ℝ)
    (hf : ∀ t ∈ Icc l r,HasDerivWithinAt f 0 (Icc l r) t) :
    ∀ t ∈ Icc l r,f t=f l := by
  apply constant_of_has_deriv_right_zero
  · exact fun t ht => (hf t ht).continuousWithinAt
  · intro t ht
    exact (hf t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Actual metric norm conservation for literal affine-spray solutions of
Gamma g. The selected v is constrained to be the actual derivative of c
by HasDerivWithinAt; compatibility is earned from the given metric.
Closed-time endpoint derivatives suffice, with no conservation premise. -/
theorem actual_metric_energy_conserved (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hs : ∀ x ∈ U,∀ v w : E4,g x v w = g x w v)
    (hnd : ∀ x ∈ U,∀ v : E4,(∀ w : E4,g x v w = 0) → v = 0)
    (c v : ℝ → E4) (l r t₀ : ℝ) (ht₀ : t₀ ∈ Icc l r)
    (hdom : ∀ t ∈ Icc l r,c t ∈ U)
    (hc : ∀ t ∈ Icc l r,HasDerivWithinAt c (v t) (Icc l r) t)
    (hv : ∀ t ∈ Icc l r,
      HasDerivWithinAt v (-Gamma g (c t) (v t) (v t)) (Icc l r) t) :
    ∀ t ∈ Icc l r,g (c t) (v t) (v t)=g (c t₀) (v t₀) (v t₀) := by
  have hconst := constant_closed (fun t => g (c t) (v t) (v t)) l r
    (fun t ht => energy_zero g hU hg hs hnd c v (Icc l r) t
      (hdom t ht) (hc t ht) (hv t ht))
  exact fun t ht => (hconst t ht).trans (hconst t₀ ht₀).symm

private theorem project_within (G : E4 → Connection)
    (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4)
    (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt (fun τ => Φ (z,τ)) (spray G (Φ (z,t))) s t) :
    HasDerivWithinAt (fun τ => (Φ (z,τ)).1) (Φ (z,t)).2 s t ∧
    HasDerivWithinAt (fun τ => (Φ (z,τ)).2)
      (-G (Φ (z,t)).1 (Φ (z,t)).2 (Φ (z,t)).2) s t := by
  exact ⟨(ContinuousLinearMap.fst ℝ E4 E4).hasFDerivAt.comp_hasDerivWithinAt t h,
    (ContinuousLinearMap.snd ℝ E4 E4).hasFDerivAt.comp_hasDerivWithinAt t h⟩

private theorem project_at (G : E4 → Connection)
    (Φ : (E4 × E4) × ℝ → E4 × E4) (z : E4 × E4) (t : ℝ)
    (h : HasDerivAt (fun τ => Φ (z,τ)) (spray G (Φ (z,t))) t) :
    HasDerivAt (fun τ => (Φ (z,τ)).1) (Φ (z,t)).2 t ∧
    HasDerivAt (fun τ => (Φ (z,τ)).2)
      (-G (Φ (z,t)).1 (Φ (z,t)).2 (Φ (z,t)).2) t := by
  exact ⟨(ContinuousLinearMap.fst ℝ E4 E4).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ E4 E4).hasFDerivAt.comp_hasDerivAt t h⟩

private theorem solution_C2 (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hnd : ∀ x ∈ U,∀ v : E4,(∀ w : E4,g x v w = 0) → v = 0)
    (c v : ℝ → E4) (J : Set ℝ) (hJ : IsOpen J)
    (hdom : ∀ t ∈ J,c t ∈ U)
    (hc : ∀ t ∈ J,HasDerivAt c (v t) t)
    (hv : ∀ t ∈ J,HasDerivAt v (-Gamma g (c t) (v t) (v t)) t) :
    ContDiffOn ℝ 2 c J := by
  have hA : ContinuousOn (fun t => -Gamma g (c t) (v t) (v t)) J := by
    intro t ht
    have hG := (Gamma_contDiffAt g hU hg hnd (c t) (hdom t ht)).continuousAt.comp
      (hc t ht).continuousAt
    exact ((hG.clm_apply (hv t ht).continuousAt).clm_apply
      (hv t ht).continuousAt).neg.continuousWithinAt
  have hv1 : ContDiffOn ℝ 1 v J := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hJ).2
    refine ⟨fun t ht => (hv t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_zero.mpr hA).congr (fun t ht => (hv t ht).deriv)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hJ).2
  refine ⟨fun t ht => (hc t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact hv1.congr (fun t ht => (hc t ht).deriv)

private theorem segment_of_solution (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hnd : ∀ x ∈ U,∀ v : E4,(∀ w : E4,g x v w = 0) → v = 0)
    (h : ℝ) (x y : E4) (c v : ℝ → E4) (J : Set ℝ) (hJ : IsOpen J)
    (hclosed : Icc 0 h ⊆ J)
    (hdom : ∀ t ∈ J,c t ∈ U)
    (hc : ∀ t ∈ J,HasDerivAt c (v t) t)
    (hv : ∀ t ∈ J,HasDerivAt v (-Gamma g (c t) (v t) (v t)) t)
    (hneg : ∀ t ∈ J,g (c t) (v t) (v t) < 0)
    (hzero : c 0=x) (hend : c h=y) :
    Nonempty (TimelikeAffineSegment g U h x y) := by
  refine ⟨{
    curve := c
    timeDomain := J
    time_open := hJ
    closed_subset := hclosed
    regularity := solution_C2 g hU hg hnd c v J hJ hdom hc hv
    in_domain := hdom
    derivative := ?_
    acceleration := ?_
    timelike := ?_
    initial := hzero
    endpoint := hend }⟩
  · intro t ht
    rw [(hc t ht).deriv]
    exact hc t ht
  · intro t ht
    have he : deriv c=ᶠ[𝓝 t]v := by
      filter_upwards [hJ.mem_nhds ht] with τ hτ
      exact (hc τ hτ).deriv
    rw [(hc t ht).deriv]
    exact (hv t ht).congr_of_eventuallyEq he
  · intro t ht
    rw [(hc t ht).deriv]
    exact hneg t ht

private theorem reverse_segment (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hnd : ∀ x ∈ U,∀ v : E4,(∀ w : E4,g x v w = 0) → v = 0)
    (h : ℝ) (x y : E4) (S : TimelikeAffineSegment g U h x y) :
    Nonempty (TimelikeAffineSegment g U h y x) := by
  let ρ : ℝ → ℝ := fun t => h-t
  have hρ (t : ℝ) : HasDerivAt ρ (-1) t := by
    simpa (config := {congrConsts := false}) only [zero_sub] using (hasDerivAt_const t h).sub (hasDerivAt_id t)
  let J := ρ ⁻¹' S.timeDomain
  have hJ : IsOpen J := S.time_open.preimage (continuous_const.sub continuous_id)
  have hclosed : Icc 0 h ⊆ J := by
    intro t ht
    exact S.closed_subset ⟨by dsimp only [ρ]; linarith [ht.2],
      by dsimp only [ρ]; linarith [ht.1]⟩
  apply segment_of_solution g hU hg hnd h y x
    (S.curve ∘ ρ) (fun t => -deriv S.curve (ρ t)) J hJ hclosed
    (fun t ht => S.in_domain (ρ t) ht)
  · intro t ht
    simpa (config := {congrConsts := false}) only [neg_one_smul] using (S.derivative (ρ t) ht).scomp t (hρ t)
  · intro t ht
    have hv := ((S.acceleration (ρ t) ht).scomp t (hρ t)).neg
    simpa (config := {congrConsts := false}) only [Function.comp_apply,neg_one_smul,map_neg,
      ContinuousLinearMap.neg_apply,neg_neg] using hv
  · intro t ht
    simpa (config := {congrConsts := false}) only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] using S.timelike (ρ t) ht
  · simpa (config := {congrConsts := false}) only [Function.comp_apply,ρ,sub_zero] using S.endpoint
  · simpa (config := {congrConsts := false}) only [Function.comp_apply,ρ,sub_self] using S.initial

private theorem small_negative (g : E4 → Metric) (p : E4)
    (w : E4) (hw : g p w w < 0) (r : ℝ) (hr : 0 < r) :
    ∃ v : E4,(p,v) ∈ ball (p,0) r ∧ g p v v < 0 := by
  let c : ℝ := r/(2*(‖w‖+1))
  have hden : 0 < 2*(‖w‖+1) := by positivity
  have hc : 0 < c := div_pos hr hden
  have hsmall : c*‖w‖ < r := by
    dsimp only [c]
    rw [div_mul_eq_mul_div₀]
    apply (div_lt_iff₀ hden).2
    nlinarith [norm_nonneg w,mul_nonneg hr.le (norm_nonneg w)]
  refine ⟨c • w,?_,?_⟩
  · change dist (p,c • w) (p,0)<r
    simpa (config := {congrConsts := false}) only [Prod.dist_eq,dist_self,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hc,max_lt_iff] using
      (show (0:ℝ)<r ∧ c*‖w‖<r from ⟨hr,hsmall⟩)
  · simp (config := {congrConsts := false}) only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hw)

private theorem negative_states_open (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U) :
    IsOpen {z : E4 × E4 | z.1 ∈ U ∧ g z.1 z.2 z.2 < 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hgAt := (hg.contDiffAt (hU.mem_nhds hz.1)).continuousAt
  have hE : ContinuousAt (fun z : E4 × E4 => g z.1 z.2 z.2) z :=
    ((hgAt.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt).clm_apply
      continuous_snd.continuousAt
  exact inter_mem ((hU.preimage continuous_fst).mem_nhds hz.1)
    (hE.tendsto.eventually (isOpen_Iio.mem_nhds hz.2))

/-- Actual local TWO-PIECE timelike joining, with one fixed positive common
endpoint time and one fixed intermediate point b. The only physical inputs
are an arbitrary analytic symmetric nondegenerate g on open U, p ∈ U, and
an actual negative vector at p. Every pair x,y in the constructed open N
has literal x→b→y C2 affine-geodesic segments retained in U. Their strict
negative metric norms use the actual ordinary coordinate derivatives,
including both segment endpoints. No local-joining, conservation, endpoint
inverse, family or native-geodesic certificate is an input. -/
theorem actual_local_two_piece_timelike_joining (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hs : ∀ x ∈ U,∀ v w : E4,g x v w = g x w v)
    (hnd : ∀ x ∈ U,∀ v : E4,(∀ w : E4,g x v w = 0) → v = 0)
    (p : E4) (hp : p ∈ U) (htimelike : ∃ w : E4,g p w w < 0) :
    ∃ (N : Set E4) (h : ℝ) (b : E4),
      IsOpen N ∧ p ∈ N ∧ N ⊆ U ∧ 0 < h ∧ b ∈ U ∧
      ∀ x ∈ N,∀ y ∈ N,
        Nonempty (TimelikeAffineSegment g U h x b) ∧
        Nonempty (TimelikeAffineSegment g U h b y) := by
  obtain ⟨ε,r,h,Φ,e,hε,hr,hh,hhε,hcont,hinit,hwithin,hat,hcenter,hcap,
    hsource,hforward,hecenter,hetarget,heinverse⟩ :=
    actual_local_geodesic_endpoint_within (Gamma g) p
      ((Gamma_contDiffAt g hU hg hnd p hp).of_le (by simp))
      (U ×ˢ (univ : Set E4)) (hU.prod isOpen_univ) ⟨hp,mem_univ _⟩
  obtain ⟨w,hw⟩ := htimelike
  obtain ⟨v,hvball,hvneg⟩ := small_negative g p w hw r hr
  let W := {z : E4 × E4 | z.1 ∈ U ∧ g z.1 z.2 z.2 < 0}
  have hW : IsOpen W := negative_states_open g hU hg
  let eT := e.restrOpen W hW
  let b := (Φ ((p,v),h)).1
  have hpvsource : (p,v) ∈ eT.source := by
    change (p,v) ∈ e.source ∩ W
    exact ⟨by rw [hsource]; exact hvball,⟨hp,hvneg⟩⟩
  have heforward (z : E4 × E4) : eT z=(z.1,(Φ (z,h)).1) := hforward z
  have hpb : (p,b) ∈ eT.target := by
    have he : eT (p,v)=(p,b) := heforward (p,v)
    exact he ▸ eT.map_source hpvsource
  let N := U ∩ (fun x : E4 => (x,b)) ⁻¹' eT.target
  have hN : IsOpen N := hU.inter
    (eT.open_target.preimage (continuous_id.prodMk continuous_const))
  have hpN : p ∈ N := ⟨hp,hpb⟩
  have hzero : (0:ℝ) ∈ Icc (-ε) ε := ⟨by linarith,le_of_lt hε⟩
  have hhclosed : h ∈ Icc (-ε) ε := ⟨by linarith,hhε.le⟩
  have hbU : b ∈ U := (hcap (p,v) (ball_subset_closedBall hvball) h hhclosed).1
  have hclosed : Icc 0 h ⊆ Ioo (-ε) ε := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have segments : ∀ x ∈ N,Nonempty (TimelikeAffineSegment g U h x b) := by
    intro x hx
    let z := eT.symm (x,b)
    have hzs : z ∈ eT.source := eT.map_target hx.2
    have hzs' : z ∈ e.source ∩ W := hzs
    have hzball : z ∈ closedBall (p,0) r := by
      apply ball_subset_closedBall
      rw [←hsource]
      exact hzs'.1
    have hright : eT z=(x,b) := eT.right_inv hx.2
    have hends : (z.1,(Φ (z,h)).1)=(x,b) := (heforward z).symm.trans hright
    let c : ℝ → E4 := fun t => (Φ (z,t)).1
    let vel : ℝ → E4 := fun t => (Φ (z,t)).2
    have hODE := fun t ht => project_within (Gamma g) Φ z (Icc (-ε) ε) t
      (hwithin z hzball t ht)
    have hODEat := fun t ht => project_at (Gamma g) Φ z t (hat z hzball t ht)
    have henergy := actual_metric_energy_conserved g hU hg hs hnd c vel (-ε) ε 0 hzero
      (fun t ht => (hcap z hzball t ht).1)
      (fun t ht => (hODE t ht).1) (fun t ht => (hODE t ht).2)
    have hneg : ∀ t ∈ Ioo (-ε) ε,g (c t) (vel t) (vel t) < 0 := by
      intro t ht
      rw [henergy t (Ioo_subset_Icc_self ht)]
      have hi := hinit z hzball
      change g (Φ (z,0)).1 (Φ (z,0)).2 (Φ (z,0)).2 < 0
      rw [hi]
      exact hzs'.2.2
    apply segment_of_solution g hU hg hnd h x b c vel (Ioo (-ε) ε) isOpen_Ioo hclosed
      (fun t ht => (hcap z hzball t (Ioo_subset_Icc_self ht)).1)
      (fun t ht => (hODEat t ht).1) (fun t ht => (hODEat t ht).2) hneg
    · change (Φ (z,0)).1=x
      rw [hinit z hzball]
      exact congrArg Prod.fst hends
    · exact congrArg Prod.snd hends
  refine ⟨N,h,b,hN,hpN,inter_subset_left,hh,hbU,?_⟩
  intro x hx y hy
  refine ⟨segments x hx,?_⟩
  obtain ⟨S⟩ := segments y hy
  exact reverse_segment g hU hg hnd h y b S

end SixBirdsQGGR.Continuum.C2LocalTimelikeGeodesicJoining
end
