import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic

/-!
P5253, original milestone V2.C2.FAMILY: actual local spray endpoint inversion.

Source-only construction. The root acceptance lane must compile this file and
audit the exported theorem axioms before treating any declaration as checked.
There are no assumed solution families or endpoint inverse hypotheses in the
public theorem. No differentiability with respect to initial data is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section

open Function Set Metric
open scoped Topology NNReal

namespace SixBirdsQGGR.P5253

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual chart geodesic spray, with the continuous bilinear connection
represented by a curried continuous linear map. -/
def spray (G : E → E →L[ℝ] E →L[ℝ] E) (z : E × E) : E × E :=
  (z.2, -(G z.1 z.2 z.2))

private theorem spray_contDiffAt
    {G : E → E →L[ℝ] E →L[ℝ] E} {p : E}
    (hG : ContDiffAt ℝ 1 G p) :
    ContDiffAt ℝ 1 (spray G) (p, 0) := by
  have hΓ : ContDiffAt ℝ 1 (fun z : E × E ↦ G z.1) (p, 0) :=
    hG.comp (p, 0) contDiffAt_fst
  exact contDiffAt_snd.prodMk
    (((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg)

private theorem spray_zero (G : E → E →L[ℝ] E →L[ℝ] E) (p : E) :
    spray G (p, 0) = 0 := by
  simp (config := {congrConsts := false}) [spray]

/- The public Picard family theorem omits the range bound. This is its actual
fixed-point construction, with that bound retained. The estimates are those of
the SAME chosen fixed points, not estimates imported for a different family. -/
private theorem picard_family_with_range
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : ℝ → X → X} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ : X} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ (Φ : X × ℝ → X) (C : ℝ≥0),
      (∀ x ∈ closedBall x₀ r, Φ (x, t₀) = x) ∧
      (∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc tmin tmax,
        HasDerivWithinAt (fun s ↦ Φ (x, s)) (f t (Φ (x, t)))
          (Icc tmin tmax) t) ∧
      (∀ x ∈ closedBall x₀ r, ∀ t : ℝ, Φ (x, t) ∈ closedBall x₀ a) ∧
      (∀ t ∈ Icc tmin tmax,
        LipschitzOnWith C (fun x ↦ Φ (x, t)) (closedBall x₀ r)) ∧
      ContinuousOn Φ (closedBall x₀ r ×ˢ Icc tmin tmax) := by
  classical
  have hfixed (x) (hx : x ∈ closedBall x₀ r) :=
    ODE.FunSpace.exists_isFixedPt_next hf hx
  choose α hα using hfixed
  let Φ : X × ℝ → X := fun xt ↦
    if hx : xt.1 ∈ closedBall x₀ r then (α xt.1 hx).compProj xt.2 else 0
  have hinit (x) (hx : x ∈ closedBall x₀ r) : Φ (x, t₀) = x := by
    dsimp only [Φ]
    rw [dif_pos hx, ODE.FunSpace.compProj_val, ← hα,
      ODE.FunSpace.next_apply₀]
  have hderiv (x) (hx : x ∈ closedBall x₀ r) (t) (ht : t ∈ Icc tmin tmax) :
      HasDerivWithinAt (fun s ↦ Φ (x, s)) (f t (Φ (x, t)))
        (Icc tmin tmax) t := by
    dsimp only [Φ]
    simp (config := {congrConsts := false}) only [dif_pos hx]
    apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx).continuous_compProj.continuousOn
      (fun _ _ ↦ (α x hx).compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hrange (x) (hx : x ∈ closedBall x₀ r) (t : ℝ) :
      Φ (x, t) ∈ closedBall x₀ a := by
    dsimp only [Φ]
    rw [dif_pos hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  obtain ⟨C, hC⟩ := ODE.FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
  have hlip (t) (ht : t ∈ Icc tmin tmax) :
      LipschitzOnWith C (fun x ↦ Φ (x, t)) (closedBall x₀ r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    dsimp only [Φ]
    rw [dif_pos hx, dif_pos hy, ODE.FunSpace.compProj_apply,
      ODE.FunSpace.compProj_apply,
      ← ODE.FunSpace.toContinuousMap_apply_eq_apply,
      ← ODE.FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact hC x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
  refine ⟨Φ, C, hinit, hderiv, hrange, hlip, ?_⟩
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ C _ hlip
  exact fun x hx ↦ HasDerivWithinAt.continuousOn (hderiv x hx)

/- This is the two mean-value estimate. It only uses derivatives in time.
No initial-state derivative, integral interchange or variational equation is
hidden in the estimate. The harmless non-sharp coefficient is 1 rather than 1/2. -/
private theorem endpoint_remainder_bound
    {h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D)
    {f g : ℝ → E × E} {a b : ℝ → E}
    (hf : ∀ t ∈ Icc 0 h, HasDerivWithinAt f ((f t).2, a t) (Icc 0 h) t)
    (hg : ∀ t ∈ Icc 0 h, HasDerivWithinAt g ((g t).2, b t) (Icc 0 h) t)
    (hab : ∀ t ∈ Icc 0 h, ‖a t - b t‖ ≤ D) :
    ‖(f h).1 - (g h).1 - ((f 0).1 - (g 0).1) -
      h • ((f 0).2 - (g 0).2)‖ ≤ D * h ^ 2 := by
  have hv (t) (ht : t ∈ Icc 0 h) :
      HasDerivWithinAt (fun s ↦ (f s).2 - (g s).2) (a t - b t) (Icc 0 h) t := by
    have hf₂ := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (hf t ht)
    have hg₂ := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (hg t ht)
    exact hf₂.sub hg₂
  have hvbound (t) (ht : t ∈ Icc 0 h) :
      ‖((f t).2 - (g t).2) - ((f 0).2 - (g 0).2)‖ ≤ D * t := by
    simpa (config := {congrConsts := false}) only [sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' hv
        (fun s hs ↦ hab s (Ico_subset_Icc_self hs)) t ht
  let u : ℝ → E := fun t ↦ (f t).1 - (g t).1 -
    t • ((f 0).2 - (g 0).2)
  have hu (t) (ht : t ∈ Icc 0 h) :
      HasDerivWithinAt u
        (((f t).2 - (g t).2) - ((f 0).2 - (g 0).2)) (Icc 0 h) t := by
    have hf₁ := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (hf t ht)
    have hg₁ := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (hg t ht)
    simpa (config := {congrConsts := false}) only [u, one_smul] using (hf₁.sub hg₁).sub
      ((hasDerivWithinAt_id t (Icc 0 h)).smul_const ((f 0).2 - (g 0).2))
  have hubound (t) (ht : t ∈ Ico 0 h) :
      ‖((f t).2 - (g t).2) - ((f 0).2 - (g 0).2)‖ ≤ D * h :=
    (hvbound t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left (le_of_lt ht.2) hD)
  have hfinal := norm_image_sub_le_of_norm_deriv_le_segment' hu hubound h ⟨hh, le_rfl⟩
  calc
    ‖(f h).1 - (g h).1 - ((f 0).1 - (g 0).1) -
        h • ((f 0).2 - (g 0).2)‖ = ‖u h - u 0‖ := by
      congr 1
      dsimp [u]
      simp (config := {congrConsts := false}) only [zero_smul, sub_zero]
      abel
    _ ≤ (D * h) * (h - 0) := hfinal
    _ = D * h ^ 2 := by ring

/-- The global change from normalized displacement to the actual endpoint. -/
private def endpoint_change (h : ℝ) (hh : h ≠ 0) : (E × E) ≃ₜ (E × E) where
  toFun z := (z.1, z.1 + h • z.2)
  invFun z := (z.1, h⁻¹ • (z.2 - z.1))
  left_inv z := by
    ext <;> simp (config := {congrConsts := false}) [smul_smul, hh, add_comm]
  right_inv z := by
    ext <;> simp (config := {congrConsts := false}) [smul_smul, hh, add_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A C¹ chart connection earns an actual jointly continuous family of spray
solutions on one common interval, and a local homeomorphism whose literal
forward map sends `(q,v)` to `(q,q(h))` for that SAME family.

The result is local. There is no metric, signature, causal assumption, global
completeness assumption on the connection, flow premise, or inverse premise.
Completeness of the normed model space is the Banach ODE hypothesis. -/
theorem actual_local_geodesic_endpoint
    [CompleteSpace E] [Nontrivial E]
    (G : E → E →L[ℝ] E →L[ℝ] E) (p : E)
    (hG : ContDiffAt ℝ 1 G p) :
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
      e.source = ball (p, 0) r ∧
      (∀ z, e z = (z.1, (Φ (z, h)).1)) ∧
      e (p, 0) = (p, p) ∧ (p, p) ∈ e.target := by
  classical
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (spray_contDiffAt hG) 0
  have hpl' : IsPicardLindelof (fun _ ↦ spray G)
      (tmin := -ε) (tmax := ε) ⟨0, by constructor <;> linarith⟩ (p, 0) a r L K := by
    refine {
      lipschitzOnWith := fun t ht => hpl.lipschitzOnWith t (by
        constructor <;> linarith [ht.1, ht.2])
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun t ht x hx => hpl.norm_le t (by
        constructor <;> linarith [ht.1, ht.2]) x hx
      mul_max_le := by
        simpa (config := {congrConsts := false}) only
          [zero_add, zero_sub, sub_zero, neg_neg] using hpl.mul_max_le
    }
  obtain ⟨Φ, C, hinit, hderiv, hrange, hlip, hcont⟩ := picard_family_with_range hpl'
  let B : ℝ := (K : ℝ) * (C : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let h : ℝ := min (ε / 2) (1 / (2 * (B + 1)))
  have hh : 0 < h := by dsimp [h]; positivity
  have hhε : h < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hhB : h * B ≤ 1 / 2 := by
    have hb := min_le_right (ε / 2) (1 / (2 * (B + 1)))
    have hb' : h * (2 * (B + 1)) ≤ 1 := by
      exact (le_div_iff₀ (by positivity : 0 < 2 * (B + 1))).mp hb
    nlinarith [mul_nonneg (le_of_lt hh) hB]
  have hsub : Icc (0 : ℝ) h ⊆ Icc (-ε) ε := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hinit' (z) (hz : z ∈ closedBall (p, 0) (r : ℝ)) : Φ (z, 0) = z :=
    hinit z hz
  have hderivAt (z) (hz : z ∈ closedBall (p, 0) (r : ℝ)) (t)
      (ht : t ∈ Ioo (-ε) ε) :
      HasDerivAt (fun s ↦ Φ (z, s)) (spray G (Φ (z, t))) t :=
    (hderiv z hz t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hrem (x) (hx : x ∈ closedBall (p, 0) (r : ℝ))
      (y) (hy : y ∈ closedBall (p, 0) (r : ℝ)) :
      ‖(Φ (x, h)).1 - (Φ (y, h)).1 - (x.1 - y.1) - h • (x.2 - y.2)‖ ≤
        (B * ‖x - y‖) * h ^ 2 := by
    have hab (t) (ht : t ∈ Icc 0 h) :
        ‖(spray G (Φ (x, t))).2 - (spray G (Φ (y, t))).2‖ ≤ B * ‖x - y‖ := by
      calc
        _ ≤ ‖spray G (Φ (x, t)) - spray G (Φ (y, t))‖ :=
          norm_snd_le (spray G (Φ (x, t)) - spray G (Φ (y, t)))
        _ ≤ (K : ℝ) * ‖Φ (x, t) - Φ (y, t)‖ := by
          simpa (config := {congrConsts := false}) only [dist_eq_norm] using
            (hpl'.lipschitzOnWith t (hsub ht)).dist_le_mul
              (Φ (x, t)) (hrange x hx t) (Φ (y, t)) (hrange y hy t)
        _ ≤ (K : ℝ) * ((C : ℝ) * ‖x - y‖) := by
          gcongr
          simpa (config := {congrConsts := false}) only [dist_eq_norm] using (hlip t (hsub ht)).dist_le_mul x hx y hy
        _ = B * ‖x - y‖ := by dsimp [B]; ring
    have H := endpoint_remainder_bound
      (f := fun t ↦ Φ (x, t)) (g := fun t ↦ Φ (y, t))
      (a := fun t ↦ (spray G (Φ (x, t))).2)
      (b := fun t ↦ (spray G (Φ (y, t))).2) (le_of_lt hh)
      (mul_nonneg hB (norm_nonneg (x - y)))
      (fun t ht ↦ (hderiv x hx t (hsub ht)).mono hsub)
      (fun t ht ↦ (hderiv y hy t (hsub ht)).mono hsub) hab
    simpa (config := {congrConsts := false}) only [hinit' x hx, hinit' y hy, spray] using H
  let N : E × E → E × E := fun z ↦ (z.1, h⁻¹ • ((Φ (z, h)).1 - z.1))
  have happrox : ApproximatesLinearOn N
      (ContinuousLinearMap.id ℝ (E × E)) (ball (p, 0) (r : ℝ)) (1 / 2) := by
    intro x hx y hy
    let R : E := (Φ (x, h)).1 - (Φ (y, h)).1 -
      (x.1 - y.1) - h • (x.2 - y.2)
    have hid : N x - N y - (ContinuousLinearMap.id ℝ (E × E)) (x - y) =
        ((0 : E), h⁻¹ • R) := by
      ext
      · simp (config := {congrConsts := false}) [N]
      · dsimp [N, R]
        simp (config := {congrConsts := false}) only [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hh), one_smul]
        abel
    rw [hid]
    calc
      ‖((0 : E), h⁻¹ • R)‖ = h⁻¹ * ‖R‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hh))]
      _ ≤ h⁻¹ * ((B * ‖x - y‖) * h ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hrem x (ball_subset_closedBall hx) y (ball_subset_closedBall hy))
          (le_of_lt (inv_pos.mpr hh))
      _ = (h * B) * ‖x - y‖ := by field_simp [ne_of_gt hh] <;> ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hhB (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖ := by norm_num
  let I := ContinuousLinearEquiv.refl ℝ (E × E)
  have hsmall : Subsingleton (E × E) ∨
      (1 / 2 : ℝ≥0) < ‖(I.symm : (E × E) →L[ℝ] E × E)‖₊⁻¹ := by
    right
    norm_num [I, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.nnnorm_id]
  let n : OpenPartialHomeomorph (E × E) (E × E) :=
    happrox.toOpenPartialHomeomorph N (ball (p, 0) (r : ℝ))
      (f' := I) hsmall isOpen_ball
  let e := n.trans (endpoint_change h (ne_of_gt hh)).toOpenPartialHomeomorph
  have hsource : e.source = ball (p, 0) (r : ℝ) := by
    change (n.trans (endpoint_change h (ne_of_gt hh)).toOpenPartialHomeomorph).source = _
    rw [OpenPartialHomeomorph.trans_source]
    change n.source ∩ n ⁻¹' (univ : Set (E × E)) = _
    simp (config := {congrConsts := false}) only [preimage_univ, inter_univ]
    rfl
  have hforward (z : E × E) : e z = (z.1, (Φ (z, h)).1) := by
    change (z.1, z.1 + h • (h⁻¹ • ((Φ (z, h)).1 - z.1))) = _
    simp (config := {congrConsts := false}) [smul_smul, ne_of_gt hh, add_comm]
  have hcenter_mem : (p, (0 : E)) ∈ closedBall (p, 0) (r : ℝ) :=
    mem_closedBall_self r.2
  have hconst : ∀ t ∈ Icc (-ε) ε, Φ ((p, 0), t) = (p, 0) := by
    have hc : ContinuousOn (fun t ↦ Φ ((p, (0 : E)), t)) (Icc (-ε) ε) :=
      HasDerivWithinAt.continuousOn (hderiv (p, 0) hcenter_mem)
    have hz : (p, (0 : E)) ∈ closedBall (p, 0) (a : ℝ) :=
      mem_closedBall_self a.2
    exact ODE_solution_unique_of_mem_Icc
      (v := fun _ ↦ spray G) (s := fun _ ↦ closedBall (p, 0) (a : ℝ))
      (fun t ht ↦ hpl'.lipschitzOnWith t (Ioo_subset_Icc_self ht))
      (t₀ := 0) (by constructor <;> linarith)
      hc (hderivAt (p, 0) hcenter_mem)
      (fun t _ ↦ hrange (p, 0) hcenter_mem t)
      continuousOn_const
      (fun t _ ↦ by simpa (config := {congrConsts := false}) only [spray_zero] using (hasDerivAt_const t (p, (0 : E))))
      (fun _ _ ↦ hz) (hinit' (p, 0) hcenter_mem)
  have hcenter : e (p, 0) = (p, p) := by
    rw [hforward, hconst h (hsub ⟨le_of_lt hh, le_rfl⟩)]
  refine ⟨ε, r, h, Φ, e, hε, hr, hh, hhε, hcont, hinit', hderiv,
    hderivAt, hconst, hsource, hforward, hcenter, ?_⟩
  rw [← hcenter]
  apply e.map_source
  rw [hsource]
  exact mem_ball_self hr

end SixBirdsQGGR.P5253

end
