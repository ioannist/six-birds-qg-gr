import SixBirdsQGGR.Continuum.LocalGeodesicEndpoint
import SixBirdsQGGR.Continuum.KerrGlobalCurvatureTensor
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
P5257 SOURCE ONLY, original milestone V2.C2.FAMILY.
The actual Picard spray family is restricted uniformly to an arbitrary open
state neighborhood, then instantiated with the actual all-point Kerr chart
coefficients and the actual chart target. Root owns compilation and axioms.
No native tangent-bundle chain rule, causal conservation, chart-change flow
law, maximality, or original milestone completion is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section

open Set Metric
open scoped Topology ContDiff

namespace SixBirdsQGGR.P5257

open SixBirdsQGGR.P5253

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual local spray solutions stay in any prescribed open neighborhood
of the zero-velocity center for the whole original common closed interval.
Only the initial-state ball is reduced. The endpoint homeomorphism is the
open-ball restriction of the SAME endpoint homeomorphism, retaining its
literal forward function and its inverse. No family or inverse is a premise. -/
theorem actual_local_geodesic_endpoint_within
    [CompleteSpace E] [Nontrivial E]
    (G : E → E →L[ℝ] E →L[ℝ] E) (p : E)
    (hG : ContDiffAt ℝ 1 G p)
    (U : Set (E × E)) (hU : IsOpen U) (hpU : (p, 0) ∈ U) :
    ∃ (ε r h : ℝ) (Φ : (E × E) × ℝ → E × E)
      (e : OpenPartialHomeomorph (E × E) (E × E)),
      0 < ε ∧ 0 < r ∧ 0 < h ∧ h < ε ∧
      ContinuousOn Φ (closedBall (p, 0) r ×ˢ Icc (-ε) ε) ∧
      (∀ z ∈ closedBall (p, 0) r, Φ (z, 0) = z) ∧
      (∀ z ∈ closedBall (p, 0) r, ∀ t ∈ Icc (-ε) ε,
        HasDerivWithinAt (fun s ↦ Φ (z, s)) (spray G (Φ (z, t)))
          (Icc (-ε) ε) t) ∧
      (∀ z ∈ closedBall (p, 0) r, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s ↦ Φ (z, s)) (spray G (Φ (z, t))) t) ∧
      (∀ t ∈ Icc (-ε) ε, Φ ((p, 0), t) = (p, 0)) ∧
      (∀ z ∈ closedBall (p, 0) r, ∀ t ∈ Icc (-ε) ε, Φ (z, t) ∈ U) ∧
      e.source = ball (p, 0) r ∧
      (∀ z, e z = (z.1, (Φ (z, h)).1)) ∧
      e (p, 0) = (p, p) ∧ (p, p) ∈ e.target ∧ e.symm (p, p) = (p, 0) := by
  classical
  obtain ⟨ε, R, h, Φ, e₀, hε, hR, hh, hhε, hcont, hinit,
    hderiv, hderivAt, hcenter, hsource, hforward, hecenter, _⟩ :=
    actual_local_geodesic_endpoint G p hG
  let B := ↥(closedBall (p, (0 : E)) R)
  let T := ↥(Icc (-ε) ε)
  let c : B := ⟨(p, 0), mem_closedBall_self (le_of_lt hR)⟩
  let F : B × T → E × E := fun z ↦ Φ (z.1.1, z.2.1)
  have hF : Continuous F :=
    hcont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z ↦ ⟨z.1.2, z.2.2⟩)
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcentral : ({c} : Set B) ×ˢ (univ : Set T) ⊆ F ⁻¹' U := by
    rintro ⟨z, t⟩ ⟨hz, _⟩
    have hz' : z = c := mem_singleton_iff.mp hz
    subst z
    change Φ ((p, 0), (t : ℝ)) ∈ U
    rw [hcenter _ t.2]
    exact hpU
  obtain ⟨V, W, hV, _, hcV, hTW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (hU.preimage hF) hcentral
  obtain ⟨A, hA, hAV⟩ :=
    (isOpen_induced_iff (f := (Subtype.val : B → E × E))).mp hV
  have hpA : (p, (0 : E)) ∈ A := by
    have hc : c ∈ V := hcV (mem_singleton c)
    have hc' : c ∈ (Subtype.val : B → E × E) ⁻¹' A := by
      rw [hAV]
      exact hc
    exact hc'
  obtain ⟨r, hr, hrA⟩ : ∃ r : ℝ, 0 < r ∧
      closedBall (p, (0 : E)) r ⊆ A ∩ ball (p, 0) R :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((hA.inter isOpen_ball).mem_nhds ⟨hpA, mem_ball_self hR⟩)
  have hsub : closedBall (p, (0 : E)) r ⊆ closedBall (p, 0) R :=
    fun _ hz ↦ ball_subset_closedBall (hrA hz).2
  have hcap (z : E × E) (hz : z ∈ closedBall (p, 0) r)
      (t : ℝ) (ht : t ∈ Icc (-ε) ε) : Φ (z, t) ∈ U := by
    let zB : B := ⟨z, hsub hz⟩
    let tT : T := ⟨t, ht⟩
    have hzV : zB ∈ V := by
      rw [← hAV]
      exact (hrA hz).1
    exact hVW (show (zB, tT) ∈ V ×ˢ W from ⟨hzV, hTW (mem_univ tT)⟩)
  let e := e₀.restrOpen (ball (p, 0) r) isOpen_ball
  have hesource : e.source = ball (p, 0) r := by
    change (e₀.restrOpen (ball (p, 0) r) isOpen_ball).source = _
    rw [OpenPartialHomeomorph.restrOpen_source, hsource]
    apply inter_eq_right.mpr
    intro z hz
    exact (hrA (ball_subset_closedBall hz)).2
  have heforward (z : E × E) : e z = (z.1, (Φ (z, h)).1) :=
    hforward z
  have hec : e (p, 0) = (p, p) := hecenter
  have hcs : (p, (0 : E)) ∈ e.source := by
    rw [hesource]
    exact mem_ball_self hr
  have hct : (p, p) ∈ e.target := hec ▸ e.map_source hcs
  refine ⟨ε, r, h, Φ, e, hε, hr, hh, hhε,
    hcont.mono (prod_mono hsub Subset.rfl),
    (fun z hz ↦ hinit z (hsub hz)),
    (fun z hz ↦ hderiv z (hsub hz)),
    (fun z hz ↦ hderivAt z (hsub hz)),
    hcenter, hcap, hesource, heforward, hec, hct, ?_⟩
  rw [← hec]
  exact e.left_inv hcs

open SixBirdsQGGR.Continuum
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeMusicalChristoffel C2KerrAllChartLocalConnection
open C2KerrGlobalCurvatureTensor

/-- Actual all-point Kerr applicability: every physical rotating subextremal
parameter, every native EF/corner piece and stereographic sphere chart, and
every point of its actual target. All initial states in a positive CLOSED
ball have coordinate spray solutions whose positions stay in that SAME
actual chart target for the WHOLE common closed interval. The coefficients
are the accepted actual chartGamma, not an arbitrary supplied connection. -/
theorem actual_kerr_chart_geodesic_endpoint_within
    (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere) (u : E4)
    (hu : u ∈ (allChart P a p).target) :
    ∃ (ε r h : ℝ) (Φ : (E4 × E4) × ℝ → E4 × E4)
      (e : OpenPartialHomeomorph (E4 × E4) (E4 × E4)),
      0 < ε ∧ 0 < r ∧ 0 < h ∧ h < ε ∧
      ContinuousOn Φ (closedBall (u, 0) r ×ˢ Icc (-ε) ε) ∧
      (∀ z ∈ closedBall (u, 0) r, Φ (z, 0) = z) ∧
      (∀ z ∈ closedBall (u, 0) r, ∀ t ∈ Icc (-ε) ε,
        HasDerivWithinAt (fun s ↦ Φ (z, s))
          (spray (chartGamma P a p) (Φ (z, t))) (Icc (-ε) ε) t) ∧
      (∀ z ∈ closedBall (u, 0) r, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s ↦ Φ (z, s))
          (spray (chartGamma P a p) (Φ (z, t))) t) ∧
      (∀ t ∈ Icc (-ε) ε, Φ ((u, 0), t) = (u, 0)) ∧
      (∀ z ∈ closedBall (u, 0) r, ∀ t ∈ Icc (-ε) ε,
        (Φ (z, t)).1 ∈ (allChart P a p).target) ∧
      e.source = ball (u, 0) r ∧
      (∀ z, e z = (z.1, (Φ (z, h)).1)) ∧
      e (u, 0) = (u, u) ∧ (u, u) ∈ e.target ∧ e.symm (u, u) = (u, 0) := by
  exact actual_local_geodesic_endpoint_within (chartGamma P a p) u
    ((chartGamma_contDiffAt P a p u hu).of_le le_top)
    {z : E4 × E4 | z.1 ∈ (allChart P a p).target}
    ((allChart P a p).open_target.preimage continuous_fst) hu

end SixBirdsQGGR.P5257

end
