import SixBirdsQGGR.Continuum.LorentzIsometryConnection
import SixBirdsQGGR.Continuum.KerrNativeCurvatureTensoriality
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
P5286 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.

Full vector-valued Riemann naturality for arbitrary analytic real4 chart
metrics related by the actual analytic metric isometry of P5280.
P5273 arbitrary-metric construction is ACCEPTED; P5280 connection transport
is SOURCE-ONLY/pending qualification. The generic E4 ordinary-calculus
theorem imported from KerrNativeCurvatureTensoriality is ACCEPTED and has
no Kerr-metric hypothesis. Its already qualified object is carried forward.

Actual invertible DT earns an analytic local inverse through Mathlib IFT.
Pushed constant fields earn analytic/C2 regularity. Actual covariant
naturality is proved on a neighborhood, then differentiated. Actual Hessian
symmetry cancels the bracket before the literal iterated-curvature return.
No curvature/scalar transport premise or target-bearing record occurs.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2LorentzRiemannTransport
open C2AmbientLorentzChartConnection
open C2KerrNativeCurvatureTensoriality
  (covariant iteratedCurvature curvatureValue covariant_differentiable iteratedCurvature_eq_value)

-- Reducible caches of the standard existing operator norms, as in the
-- accepted P5273 owner. They do not add or replace a physical metric.
private abbrev covectorNormedGroup : NormedAddCommGroup Covector := inferInstance
attribute [local instance] covectorNormedGroup
private abbrev covectorNormedSpace : NormedSpace ℝ Covector := inferInstance
attribute [local instance] covectorNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace
private abbrev connectionNormedGroup : NormedAddCommGroup Connection := inferInstance
attribute [local instance] connectionNormedGroup
private abbrev connectionNormedSpace : NormedSpace ℝ Connection := inferInstance
attribute [local instance] connectionNormedSpace

/-- Literal iterated curvature of the actual metric-derived connection,
evaluated on constant fields attaining the three arbitrary full vectors. -/
def riemann (g : E4 → Metric) (x u v w : E4) : E4 :=
  iteratedCurvature (Gamma g) (fun _ => u) (fun _ => v) (fun _ => w) x

private theorem exists_analytic_localInverse (T : E4 → E4) (x : E4)
    (hT : ContDiffAt ℝ ω T x) (hD : (fderiv ℝ T x).IsInvertible) :
    ∃ S : E4 → E4, S (T x) = x ∧ ContDiffAt ℝ ω S (T x) ∧
      (∀ᶠ y in 𝓝 x, S (T y) = y) ∧ (∀ᶠ z in 𝓝 (T x), T (S z) = z) := by
  obtain ⟨L, hL⟩ := hD
  have hd : HasFDerivAt T (L : E4 →L[ℝ] E4) x := by
    rw [hL]
    exact (hT.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt T (L : E4 →L[ℝ] E4) x :=
    hT.hasStrictFDerivAt' hd (by simp)
  refine ⟨hT.localInverse hd (by simp), hT.localInverse_apply_image hd (by simp),
    hT.to_localInverse hd (by simp), ?_, ?_⟩
  · exact hs.eventually_left_inverse
  · exact hs.eventually_right_inverse

/-- Differentiate an actual related-field neighborhood identity. The Hessian
is the actual fderiv of the actual derivative, not an independent jet. -/
private theorem related_fderiv (T B Q : E4 → E4) (x u : E4)
    (hT : ContDiffAt ℝ ω T x) (hB : DifferentiableAt ℝ B x)
    (hQ : DifferentiableAt ℝ Q (T x))
    (hr : (fun y => Q (T y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ T y (B y))) :
    fderiv ℝ Q (T x) (fderiv ℝ T x u) =
      fderiv ℝ T x (fderiv ℝ B x u) + fderiv ℝ (fderiv ℝ T) x u (B x) := by
  have hDT : DifferentiableAt ℝ (fderiv ℝ T) x :=
    (hT.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  have hc := hQ.hasFDerivAt.comp x (hT.differentiableAt (by simp)).hasFDerivAt
  have hp := hDT.hasFDerivAt.clm_apply hB.hasFDerivAt
  have he : fderiv ℝ (Q ∘ T) x =
      fderiv ℝ (fun y => fderiv ℝ T y (B y)) x := hr.fderiv_eq
  rw [hc.fderiv, hp.fderiv] at he
  have hu := congrArg (fun L : E4 →L[ℝ] E4 => L u) he
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply] using hu

/-- Ordinary covariant differentiation of genuinely related fields. In the
final application the connection law here is EARNED by P5280 throughout U. -/
private theorem covariant_related (G H : E4 → Connection) (T A B P Q : E4 → E4)
    (x : E4) (hT : ContDiffAt ℝ ω T x) (hB : DifferentiableAt ℝ B x)
    (hQ : DifferentiableAt ℝ Q (T x))
    (hP : P (T x) = fderiv ℝ T x (A x))
    (hr : (fun y => Q (T y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ T y (B y)))
    (hΓ : ∀ a b : E4, fderiv ℝ T x (G x a b) =
      fderiv ℝ (fderiv ℝ T) x a b + H (T x) (fderiv ℝ T x a) (fderiv ℝ T x b)) :
    covariant H P Q (T x) = fderiv ℝ T x (covariant G A B x) := by
  have hd := related_fderiv T B Q x (A x) hT hB hQ hr
  have hQ0 : Q (T x) = fderiv ℝ T x (B x) := hr.self_of_nhds
  dsimp only [covariant]
  rw [hP, hQ0, map_add, hΓ (A x) (B x), hd]
  abel

private theorem curvatureValue_transport_of_connection_germ
    (G H : E4 → Connection) (T : E4 → E4) (x : E4)
    (hG : ContDiffAt ℝ ω G x) (hH : ContDiffAt ℝ ω H (T x))
    (hT : ContDiffAt ℝ ω T x) (hD : (fderiv ℝ T x).IsInvertible)
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ a b : E4, fderiv ℝ T y (G y a b) =
      fderiv ℝ (fderiv ℝ T) y a b + H (T y) (fderiv ℝ T y a) (fderiv ℝ T y b))
    (u v w : E4) :
    fderiv ℝ T x (curvatureValue G x u v w) =
      curvatureValue H (T x) (fderiv ℝ T x u) (fderiv ℝ T x v) (fderiv ℝ T x w) := by
  obtain ⟨S, hS0, hSa, hSl, _hSr⟩ := exists_analytic_localInverse T x hT hD
  let P : E4 → E4 → E4 := fun a z => fderiv ℝ T (S z) a
  have hPa (a : E4) : ContDiffAt ℝ ω (P a) (T x) := by
    have hd : ContDiffAt ℝ ω (fderiv ℝ T) (S (T x)) := by
      rw [hS0]
      exact hT.fderiv_right (m := ω) (by simp)
    exact (hd.comp (T x) hSa).clm_apply contDiffAt_const
  have hr (a : E4) : (fun y => P a (T y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ T y a) := by
    filter_upwards [hSl] with y hy
    simp (config := {congrConsts := false}) only [P, hy]
  have hP0 (a : E4) : P a (T x) = fderiv ℝ T x a := (hr a).self_of_nhds
  have hinner (a b : E4) :
      (fun y => covariant H (P a) (P b) (T y)) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ T y (covariant G (fun _ => a) (fun _ => b) y)) := by
    have hTb := hT.continuousAt.tendsto.eventually ((hPa b).eventually (by simp))
    filter_upwards [hT.eventually (by simp), hΓ, hr a, (hr b).eventuallyEq_nhds, hTb]
      with y hyT hyΓ hya hyb hyPa
    exact covariant_related G H T (fun _ => a) (fun _ => b) (P a) (P b) y
      hyT (differentiableAt_const b) (hyPa.differentiableAt (by simp)) hya hyb hyΓ
  have hGs : DifferentiableAt ℝ G x := hG.differentiableAt (by simp)
  have hHs : DifferentiableAt ℝ H (T x) := hH.differentiableAt (by simp)
  have hsourceInner (a b : E4) :
      DifferentiableAt ℝ (covariant G (fun _ => a) (fun _ => b)) x :=
    covariant_differentiable G (fun _ => a) (fun _ => b) x hGs
      (differentiableAt_const a) contDiffAt_const
  have htargetInner (a b : E4) :
      DifferentiableAt ℝ (covariant H (P a) (P b)) (T x) :=
    covariant_differentiable H (P a) (P b) (T x) hHs
      ((hPa a).differentiableAt (by simp)) ((hPa b).of_le (by simp))
  have houter (a b c : E4) :
      covariant H (P a) (covariant H (P b) (P c)) (T x) =
        fderiv ℝ T x (covariant G (fun _ => a)
          (covariant G (fun _ => b) (fun _ => c)) x) :=
    covariant_related G H T (fun _ => a) (covariant G (fun _ => b) (fun _ => c))
      (P a) (covariant H (P b) (P c)) x hT (hsourceInner b c) (htargetInner b c)
      (hP0 a) (hinner b c) hΓ.self_of_nhds
  have hPder (a b : E4) :
      fderiv ℝ (P b) (T x) (fderiv ℝ T x a) = fderiv ℝ (fderiv ℝ T) x a b := by
    have hd := related_fderiv T (fun _ => b) (P b) x a hT
      (differentiableAt_const b) ((hPa b).differentiableAt (by simp)) (hr b)
    simpa (config := {congrConsts := false}) only [fderiv_const_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] using hd
  have hbr : VectorField.lieBracket ℝ (P u) (P v) (T x) = 0 := by
    change fderiv ℝ (P v) (T x) (P u (T x)) - fderiv ℝ (P u) (T x) (P v (T x)) = 0
    rw [hP0 u, hP0 v, hPder u v, hPder v u,
      hT.isSymmSndFDerivAt_of_omega.eq u v, sub_self]
  have hsourceBracket :
      covariant G (VectorField.lieBracket ℝ (fun _ => u) (fun _ => v)) (fun _ => w) x = 0 := by
    simp (config := {congrConsts := false}) only [covariant, VectorField.lieBracket, fderiv_const_apply,
      ContinuousLinearMap.zero_apply, sub_self, map_zero, zero_add]
  have htargetBracket : covariant H (VectorField.lieBracket ℝ (P u) (P v)) (P w) (T x) = 0 := by
    simp (config := {congrConsts := false}) only [covariant, hbr, map_zero, ContinuousLinearMap.zero_apply, zero_add]
  have hi : fderiv ℝ T x
      (iteratedCurvature G (fun _ => u) (fun _ => v) (fun _ => w) x) =
      iteratedCurvature H (P u) (P v) (P w) (T x) := by
    calc
      fderiv ℝ T x (iteratedCurvature G (fun _ => u) (fun _ => v) (fun _ => w) x) =
          fderiv ℝ T x
            (covariant G (fun _ => u) (covariant G (fun _ => v) (fun _ => w)) x -
              covariant G (fun _ => v) (covariant G (fun _ => u) (fun _ => w)) x) := by
        rw [iteratedCurvature, hsourceBracket, sub_zero]
      _ = covariant H (P u) (covariant H (P v) (P w)) (T x) -
          covariant H (P v) (covariant H (P u) (P w)) (T x) := by
        rw [map_sub, ← houter u v w, ← houter v u w]
      _ = iteratedCurvature H (P u) (P v) (P w) (T x) := by
        rw [iteratedCurvature, htargetBracket, sub_zero]
  rw [iteratedCurvature_eq_value G (fun _ => u) (fun _ => v) (fun _ => w) x hGs
      (differentiableAt_const u) (differentiableAt_const v) contDiffAt_const,
    iteratedCurvature_eq_value H (P u) (P v) (P w) (T x) hHs
      ((hPa u).differentiableAt (by simp)) ((hPa v).differentiableAt (by simp))
      ((hPa w).of_le (by simp)),
    hP0 u, hP0 v, hP0 w] at hi
  exact hi

/-- The literal iterated-connection definition returns the full coordinate
formula of the SAME actual metric-derived coefficient and its actual fderiv. -/
theorem riemann_eq_coordinate (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hndg : ∀ x ∈ U, ∀ a : E4, (∀ b : E4, g x a b = 0) → a = 0)
    (x : E4) (hx : x ∈ U) (u v w : E4) :
    riemann g x u v w =
      fderiv ℝ (Gamma g) x u v w - fderiv ℝ (Gamma g) x v u w +
        Gamma g x u (Gamma g x v w) - Gamma g x v (Gamma g x u w) := by
  change iteratedCurvature (Gamma g) (fun _ => u) (fun _ => v) (fun _ => w) x =
    curvatureValue (Gamma g) x u v w
  exact iteratedCurvature_eq_value (Gamma g) (fun _ => u) (fun _ => v) (fun _ => w) x
    ((Gamma_contDiffAt g hU hg hndg x hx).differentiableAt (by simp))
    (differentiableAt_const u) (differentiableAt_const v) contDiffAt_const

/-- Full actual vector-valued Riemann naturality for the original arbitrary
analytic real4 chart metric isometry, all points and all tangent vectors.
The coefficient law is earned from P5280; no transport endpoint is assumed. -/
theorem riemann_transport (g h : E4 → Metric) (T : E4 → E4)
    {U V : Set E4} (hU : IsOpen U) (hV : IsOpen V)
    (hg : ContDiffOn ℝ ω g U) (hh : ContDiffOn ℝ ω h V)
    (hT : ContDiffOn ℝ ω T U)
    (hsg : ∀ y ∈ U, ∀ a b : E4, g y a b = g y b a)
    (hsh : ∀ z ∈ V, ∀ a b : E4, h z a b = h z b a)
    (hndg : ∀ y ∈ U, ∀ a : E4, (∀ b : E4, g y a b = 0) → a = 0)
    (hndh : ∀ z ∈ V, ∀ a : E4, (∀ b : E4, h z a b = 0) → a = 0)
    (hmap : MapsTo T U V)
    (hiso : ∀ y ∈ U, ∀ a b : E4,
      g y a b = h (T y) (fderiv ℝ T y a) (fderiv ℝ T y b))
    (x : E4) (hx : x ∈ U) (u v w : E4) :
    fderiv ℝ T x (riemann g x u v w) =
      riemann h (T x) (fderiv ℝ T x u) (fderiv ℝ T x v) (fderiv ℝ T x w) := by
  have hD := C2LorentzIsometryConnection.isometry_derivative_isInvertible g h T hndg hiso x hx
  have hΓ : ∀ᶠ y in 𝓝 x, ∀ a b : E4,
      fderiv ℝ T y (Gamma g y a b) = fderiv ℝ (fderiv ℝ T) y a b +
        Gamma h (T y) (fderiv ℝ T y a) (fderiv ℝ T y b) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    intro a b
    exact C2LorentzIsometryConnection.Gamma_transport g h T hU hV hg hh hT
      hsg hsh hndg hndh hmap hiso y hy a b
  have hc := curvatureValue_transport_of_connection_germ (Gamma g) (Gamma h) T x
    (Gamma_contDiffAt g hU hg hndg x hx)
    (Gamma_contDiffAt h hV hh hndh (T x) (hmap hx))
    (hT.contDiffAt (hU.mem_nhds hx)) hD hΓ u v w
  rw [riemann_eq_coordinate g hU hg hndg x hx u v w,
    riemann_eq_coordinate h hV hh hndh (T x) (hmap hx)
      (fderiv ℝ T x u) (fderiv ℝ T x v) (fderiv ℝ T x w)]
  exact hc

end SixBirdsQGGR.Continuum.C2LorentzRiemannTransport
end
