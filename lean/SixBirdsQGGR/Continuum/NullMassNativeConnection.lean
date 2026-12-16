import SixBirdsQGGR.Continuum.NullMassLossRicci
import SixBirdsQGGR.Continuum.LorentzRiemannTransport

/-!
P5578, original V2.C2.FAMILY. UNCOMPILED construction; root owns qualification.
The actual P5572 metric is bundled as nested continuous linear maps. Its
genuine C2 regularity and inverse earn identification with the EXISTING
C2AmbientLorentzChartConnection.Gamma. Actual canonical operator variation,
covariant differentiation, iterated curvature and Ricci then return to P5572.
No analytic-mass premise and no target-bearing connection/curvature field.
This is a canonical chart-operator bridge, not full-sphere native covariance.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped BigOperators Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2NullMassNativeConnection

open C2AmbientLorentzChartConnection
open C2KerrNativeEulerCoordinates (coordinateVector)
open C2KerrNativeFieldMetricCompatibility
  (coordinateVector_sum coordinateD_fderiv component_fderiv linear_coordinates)
open C2KerrNativeCurvatureTensoriality
  (covariant iteratedCurvature curvatureValue iteratedCurvature_eq_value curvatureValue_expand)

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

/-- Constant coefficient bilinear maps on the unchanged real4 model. -/
def metricBasis (i j : Fin 4) : Metric :=
  (ContinuousLinearMap.proj (R := ℝ) i).smulRight (ContinuousLinearMap.proj (R := ℝ) j)

/-- SAME actual P5572 metric, in the carrier of the canonical Gamma owner. -/
def nativeMetric (s : ℝ) (m : ℝ → ℝ) (x : E4) : Metric :=
  ∑ i, ∑ j, C2NullMassLossRicci.metric s m x i j • metricBasis i j

theorem nativeMetric_apply (s : ℝ) (m : ℝ → ℝ) (x u v : E4) :
    nativeMetric s m x u v=∑ i, ∑ j, C2NullMassLossRicci.metric s m x i j*u i*v j := by
  simp (config := {congrConsts := false}) only [nativeMetric,metricBasis,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem nativeMetric_basis (s : ℝ) (m : ℝ → ℝ) (x : E4) (i j : Fin 4) :
    nativeMetric s m x (coordinateVector i) (coordinateVector j)=
      C2NullMassLossRicci.metric s m x i j := by
  simp (config := {congrConsts := false}) [nativeMetric_apply,coordinateVector,mul_ite,ite_mul]

theorem nativeMetric_test_basis (s : ℝ) (m : ℝ → ℝ) (x u : E4) (e : Fin 4) :
    nativeMetric s m x u (coordinateVector e)=
      ∑ b, C2NullMassLossRicci.metric s m x e b*u b := by
  calc
    _=∑ b, C2NullMassLossRicci.metric s m x b e*u b := by
      simp (config := {congrConsts := false}) [nativeMetric_apply,coordinateVector,mul_ite,ite_mul]
    _=_ := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [C2NullMassLossRicci.metric_symmetric s m x b e]

theorem nativeMetric_symmetric (s : ℝ) (m : ℝ → ℝ) (x u v : E4) :
    nativeMetric s m x u v=nativeMetric s m x v u := by
  rw [nativeMetric_apply,nativeMetric_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [C2NullMassLossRicci.metric_symmetric s m x j i]
  ring

/-- The physical chart is genuinely open; no exterior/horizon restriction. -/
theorem domain_open : IsOpen C2NullMassLossRicci.domain := by
  exact (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const)

/-- Coefficient regularity is C2, proved directly for arbitrary C2 mass. -/
theorem metricEntry_C2 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : E4) (hr : x 1≠0) (i j : Fin 4) :
    ContDiffAt ℝ 2 (fun y => C2NullMassLossRicci.metric s m y i j) x := by
  have hp (k : Fin 4) : ContDiffAt ℝ 2 (fun y : E4 => y k) x :=
    (ContinuousLinearMap.proj (R := ℝ) k : E4 →L[ℝ] ℝ).contDiff.contDiffAt
  have hM : ContDiffAt ℝ 2 (fun y : E4 => m (y 0)) x :=
    hm.contDiffAt.comp x (hp 0)
  have h00 : ContDiffAt ℝ 2 (fun y : E4 => 2*m (y 0)/(y 1)-1) x :=
    ((contDiffAt_const.mul hM).div (hp 1) hr).sub contDiffAt_const
  have h22 : ContDiffAt ℝ 2 (fun y : E4 => (y 1)^2) x := (hp 1).pow 2
  have h33 : ContDiffAt ℝ 2 (fun y : E4 => (y 1)^2*(Real.sin (y 2))^2) x :=
    h22.mul ((hp 2).sin.pow 2)
  fin_cases i <;> fin_cases j
  all_goals first | exact h00 | exact h22 | exact h33 | exact contDiffAt_const

theorem nativeMetric_C2 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : E4) (hr : x 1≠0) : ContDiffAt ℝ 2 (nativeMetric s m) x := by
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (metricEntry_C2 s m hm x hr i j).smul_const (metricBasis i j)

/-- Actual P5572 inverse solves the original metric equation. -/
theorem inverse_solve (s : ℝ) (m : ℝ → ℝ) (x : E4)
    (hs : s=1 ∨ s= -1) (hx : x∈C2NullMassLossRicci.domain)
    (u L : E4) (hu : ∀ e, (∑ b, C2NullMassLossRicci.metric s m x e b*u b)=L e)
    (a : Fin 4) :
    u a=∑ e, C2NullMassLossRicci.inverseMetric s m x a e*L e := by
  calc
    u a=∑ b, (1 : C2NullMassLossRicci.Mat) a b*u b := by
      exact (congrFun (Matrix.one_mulVec u) a).symm
    _=∑ b, (C2NullMassLossRicci.inverseMetric s m x *
        C2NullMassLossRicci.metric s m x) a b*u b := by
      rw [C2NullMassLossRicci.inverse_mul_metric s m x hs (ne_of_gt hx.1) hx.2]
    _=∑ e, C2NullMassLossRicci.inverseMetric s m x a e*
        (∑ b, C2NullMassLossRicci.metric s m x e b*u b) := by
      simp (config := {congrConsts := false}) only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _=_ := by simp_rw (config := {congrConsts := false}) [hu]

theorem nativeMetric_nondegenerate (s : ℝ) (m : ℝ → ℝ) (hs : s=1 ∨ s= -1)
    (x : E4) (hx : x∈C2NullMassLossRicci.domain) (u : E4)
    (hu : ∀ w : E4, nativeMetric s m x u w=0) : u=0 := by
  have hh (e : Fin 4) : (∑ b, C2NullMassLossRicci.metric s m x e b*u b)=(0 : E4) e := by
    rw [←nativeMetric_test_basis]
    exact hu (coordinateVector e)
  ext a
  rw [inverse_solve s m x hs hx u 0 hh a]
  simp (config := {congrConsts := false})

/-- The totalized canonical lowering.inverse is the verified coordinate
inverse on EVERY covector, not just on a chosen connection endpoint. -/
theorem lowering_inverse_formula (s : ℝ) (m : ℝ → ℝ) (hs : s=1 ∨ s= -1)
    (x : E4) (hx : x∈C2NullMassLossRicci.domain) (L : Covector) (a : Fin 4) :
    (lowering (nativeMetric s m) x).inverse L a=
      ∑ e, C2NullMassLossRicci.inverseMetric s m x a e*L (coordinateVector e) := by
  have hi := lowering_isInvertible (nativeMetric s m) (nativeMetric_nondegenerate s m hs) x hx
  have hh := hi.self_apply_inverse L
  apply inverse_solve s m x hs hx _ (fun e => L (coordinateVector e)) _ a
  intro e
  rw [←nativeMetric_test_basis]
  exact congrArg (fun Q : Covector => Q (coordinateVector e)) hh

def metricEval (u v : E4) : Metric →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ Covector u)

theorem metric_eval_fderiv (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : E4) (hr : x 1≠0) (h u v : E4) :
    fderiv ℝ (fun y => nativeMetric s m y u v) x h=
      metricDerivative (nativeMetric s m) x h u v := by
  have hg := (nativeMetric_C2 s m hm x hr).differentiableAt (by norm_num)
  change fderiv ℝ ((metricEval u v) ∘ nativeMetric s m) x h=_
  rw [((metricEval u v).hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  rfl

/-- Canonical Frechet metric derivative is the genuine P5572 partial on
each basis direction. This is the actual directional/coordinate bridge. -/
theorem metricDerivative_basis (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : E4) (hr : x 1≠0) (k i j : Fin 4) :
    metricDerivative (nativeMetric s m) x (coordinateVector k)
      (coordinateVector i) (coordinateVector j)=
      C2NullMassLossRicci.coordinateD (fun y => C2NullMassLossRicci.metric s m y i j) x k := by
  rw [←metric_eval_fderiv s m hm x hr]
  have he : (fun y => nativeMetric s m y (coordinateVector i) (coordinateVector j))=
      (fun y => C2NullMassLossRicci.metric s m y i j) :=
    funext (fun y => nativeMetric_basis s m y i j)
  rw [he]
  exact (coordinateD_fderiv _ x
    ((metricEntry_C2 s m hm x hr i j).differentiableAt (by norm_num)) k).symm

def firstKindEntry (s : ℝ) (m : ℝ → ℝ) (x : E4) (e b c : Fin 4) : ℝ :=
  (C2NullMassLossRicci.coordinateD (fun y => C2NullMassLossRicci.metric s m y e c) x b+
   C2NullMassLossRicci.coordinateD (fun y => C2NullMassLossRicci.metric s m y e b) x c-
   C2NullMassLossRicci.coordinateD (fun y => C2NullMassLossRicci.metric s m y b c) x e)/2

theorem canonical_Gamma_pairing_basis (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (e b c : Fin 4) :
    nativeMetric s m x (Gamma (nativeMetric s m) x (coordinateVector b) (coordinateVector c))
      (coordinateVector e)=firstKindEntry s m x e b c := by
  rw [Gamma_pairing (nativeMetric s m) (nativeMetric_nondegenerate s m hs) x hx]
  simp_rw (config := {congrConsts := false}) [metricDerivative_basis s m hm x (ne_of_gt hx.1)]
  have hc : (fun y => C2NullMassLossRicci.metric s m y c e)=
      (fun y => C2NullMassLossRicci.metric s m y e c) :=
    funext (fun y => C2NullMassLossRicci.metric_symmetric s m y c e)
  have hb : (fun y => C2NullMassLossRicci.metric s m y b e)=
      (fun y => C2NullMassLossRicci.metric s m y e b) :=
    funext (fun y => C2NullMassLossRicci.metric_symmetric s m y b e)
  rw [hc,hb]
  rfl

/-- Concrete identification with the EXISTING metric-lowering-inverse Gamma,
using its actual Frechet derivative and the independently verified inverse. -/
theorem canonical_Gamma_coefficient (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (a b c : Fin 4) :
    Gamma (nativeMetric s m) x (coordinateVector b) (coordinateVector c) a=
      C2NullMassLossRicci.christoffel s m x a b c := by
  have hh (e : Fin 4) :
      (∑ d, C2NullMassLossRicci.metric s m x e d*
        Gamma (nativeMetric s m) x (coordinateVector b) (coordinateVector c) d)=
      firstKindEntry s m x e b c := by
    rw [←nativeMetric_test_basis]
    exact canonical_Gamma_pairing_basis s m hm hs x hx e b c
  rw [inverse_solve s m x hs hx _ (fun e => firstKindEntry s m x e b c) hh a]
  delta C2NullMassLossRicci.christoffel
  simp (config := {congrConsts := false}) only [firstKindEntry,div_eq_mul_inv,
    Finset.sum_mul,mul_assoc]

theorem canonical_Gamma_coefficient_swap (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (a b c : Fin 4) :
    Gamma (nativeMetric s m) x (coordinateVector b) (coordinateVector c) a=
      C2NullMassLossRicci.christoffel s m x a c b := by
  rw [canonical_Gamma_coefficient s m hm hs x hx]
  exact C2NullMassLossRicci.christoffel_torsion_free s m hm x hs (ne_of_gt hx.1) hx.2 a b c

/-! Finite-order regularity of the ACTUAL canonical Gamma. The existing
analytic theorem is not used: map inversion is C^n at every invertible CLM,
and a C2 metric has C1 Frechet derivative. -/
private def flipMetric : Metric →L[ℝ] Metric :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
private def flipJet : MetricJet →L[ℝ] MetricJet :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 Covector).toContinuousLinearEquiv.toContinuousLinearMap

theorem canonical_Gamma_C1 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) :
    ContDiffAt ℝ 1 (Gamma (nativeMetric s m)) x := by
  have hg := nativeMetric_C2 s m hm x (ne_of_gt hx.1)
  have hD : ContDiffAt ℝ 1 (metricDerivative (nativeMetric s m)) x :=
    hg.fderiv_right (by norm_num)
  have hF : ContDiffAt ℝ 1 (fun y => (metricDerivative (nativeMetric s m) y).flip) x :=
    flipJet.contDiff.contDiffAt.comp x hD
  have hR : ContDiffAt ℝ 1
      (fun y => flipMetric.comp (metricDerivative (nativeMetric s m) y).flip) x :=
    contDiffAt_const.clm_comp hF
  have hK : ContDiffAt ℝ 1 (firstKind (nativeMetric s m)) x :=
    ((hD.add hF).sub hR).const_smul ((2 : ℝ)⁻¹)
  have hI : ContDiffAt ℝ 1 (fun y => (lowering (nativeMetric s m) y).inverse) x :=
    ((lowering_isInvertible (nativeMetric s m) (nativeMetric_nondegenerate s m hs) x hx).contDiffAt_map_inverse).comp x (hg.of_le (by norm_num))
  have hP : ContDiffAt ℝ 1
      (fun y => ContinuousLinearMap.compL ℝ E4 Covector E4
        (lowering (nativeMetric s m) y).inverse) x := by
    let L : (Covector →L[ℝ] E4) →L[ℝ] (Metric →L[ℝ] (E4 →L[ℝ] E4)) :=
      ContinuousLinearMap.compL ℝ E4 Covector E4
    have hL : ContDiff ℝ 1 L :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1)
        (E := Covector →L[ℝ] E4) (F := Metric →L[ℝ] (E4 →L[ℝ] E4)) (f := L)
    exact hL.contDiffAt.comp x hI
  exact hP.clm_comp hK

def connectionEval (u v : E4) (a : Fin 4) : Connection →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) a).comp
    ((ContinuousLinearMap.apply ℝ E4 v).comp
      (ContinuousLinearMap.apply ℝ (E4 →L[ℝ] E4) u))

/-- Actual dGamma in EACH direction equals the derivative of the earned
P5572 coefficient on a neighborhood, not the derivative of an isolated jet. -/
theorem canonical_Gamma_derivative (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (k a b c : Fin 4) :
    fderiv ℝ (Gamma (nativeMetric s m)) x (coordinateVector k)
      (coordinateVector b) (coordinateVector c) a=
      C2NullMassLossRicci.coordinateD (fun y => C2NullMassLossRicci.christoffel s m y a c b) x k := by
  let F := fun y => Gamma (nativeMetric s m) y (coordinateVector b) (coordinateVector c) a
  let L := connectionEval (coordinateVector b) (coordinateVector c) a
  have hg := (canonical_Gamma_C1 s m hm hs x hx).differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ F x := L.differentiableAt.comp x hg
  have hd : fderiv ℝ F x (coordinateVector k)=
      fderiv ℝ (Gamma (nativeMetric s m)) x (coordinateVector k)
        (coordinateVector b) (coordinateVector c) a := by
    change fderiv ℝ (L ∘ Gamma (nativeMetric s m)) x (coordinateVector k)=_
    rw [(L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
    rfl
  have heq : F=ᶠ[𝓝 x] (fun y => C2NullMassLossRicci.christoffel s m y a c b) := by
    filter_upwards [domain_open.mem_nhds hx] with y hy
    exact canonical_Gamma_coefficient_swap s m hm hs y hy a b c
  have hup : Tendsto (Function.update x k) (𝓝 (x k)) (𝓝 x) := by
    simpa (config := {congrConsts := false}) only [Function.update_eq_self] using
      (hasDerivAt_update x k (x k)).continuousAt.tendsto
  rw [←hd,←coordinateD_fderiv F x hF k]
  exact (heq.comp_tendsto hup).deriv_eq

theorem canonical_Gamma_basis_vector (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain)
    (k a : Fin 4) (v : E4) :
    Gamma (nativeMetric s m) x (coordinateVector k) v a=
      ∑ e, C2NullMassLossRicci.christoffel s m x a e k*v e := by
  conv_lhs => rw [←coordinateVector_sum v]
  simp (config := {congrConsts := false}) only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [canonical_Gamma_coefficient_swap s m hm hs x hx]
  ring

theorem canonical_Gamma_full (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain)
    (u v : E4) (a : Fin 4) :
    Gamma (nativeMetric s m) x u v a=
      ∑ b, ∑ c, C2NullMassLossRicci.christoffel s m x a b c*u b*v c := by
  conv_lhs => rw [←coordinateVector_sum u]
  simp (config := {congrConsts := false}) only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw (config := {congrConsts := false}) [canonical_Gamma_basis_vector s m hm hs x hx]
  simp (config := {congrConsts := false}) only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  rw [C2NullMassLossRicci.christoffel_torsion_free s m hm x hs
    (ne_of_gt hx.1) hx.2 a c b]
  ring

/-- Actual Frechet covariant derivative of arbitrary coordinate fields.
The directional derivative term is also returned to genuine scalar partials. -/
theorem canonical_covariant_coordinates (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain)
    (A B : E4 → E4) (hB : DifferentiableAt ℝ B x) (a : Fin 4) :
    covariant (Gamma (nativeMetric s m)) A B x a=
      (∑ k, A x k*C2NullMassLossRicci.coordinateD (fun y => B y a) x k)+
      ∑ b, ∑ c, C2NullMassLossRicci.christoffel s m x a b c*A x b*B x c := by
  have hBa := (ContinuousLinearMap.proj (R := ℝ) a).differentiableAt.comp x hB
  have hd : fderiv ℝ B x (A x) a=
      ∑ k, A x k*C2NullMassLossRicci.coordinateD (fun y => B y a) x k := by
    rw [←component_fderiv B x hB a (A x),linear_coordinates]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    exact (coordinateD_fderiv (fun y => B y a) x hBa k).symm
  change fderiv ℝ B x (A x) a+Gamma (nativeMetric s m) x (A x) (B x) a=_
  rw [hd,canonical_Gamma_full s m hm hs x hx]

theorem canonical_riemann_value (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (u v w : E4) :
    C2LorentzRiemannTransport.riemann (nativeMetric s m) x u v w=
      curvatureValue (Gamma (nativeMetric s m)) x u v w := by
  exact iteratedCurvature_eq_value _ _ _ _ x
    ((canonical_Gamma_C1 s m hm hs x hx).differentiableAt (by norm_num))
    (differentiableAt_const _) (differentiableAt_const _) contDiffAt_const

/-- Actual canonical iterated Riemann, with the convention R(e_c,e_d)e_b,
returns to ALL P5572 coordinate components, not just a scalar table. -/
theorem canonical_riemann_component (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (a b c d : Fin 4) :
    C2LorentzRiemannTransport.riemann (nativeMetric s m) x
      (coordinateVector c) (coordinateVector d) (coordinateVector b) a=
      C2NullMassLossRicci.riemann s m x a b c d := by
  rw [canonical_riemann_value s m hm hs x hx]
  simp (config := {congrConsts := false}) only [curvatureValue,Pi.add_apply,Pi.sub_apply]
  rw [canonical_Gamma_derivative s m hm hs x hx,
    canonical_Gamma_derivative s m hm hs x hx,
    canonical_Gamma_basis_vector s m hm hs x hx,
    canonical_Gamma_basis_vector s m hm hs x hx]
  simp_rw (config := {congrConsts := false}) [canonical_Gamma_coefficient_swap s m hm hs x hx]
  delta C2NullMassLossRicci.riemann
  rw [Finset.sum_sub_distrib]
  ring

theorem canonical_riemann_full (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain)
    (u v w : E4) (a : Fin 4) :
    C2LorentzRiemannTransport.riemann (nativeMetric s m) x u v w a=
      ∑ c, ∑ d, ∑ b, (u c*v d*w b)*C2NullMassLossRicci.riemann s m x a b c d := by
  rw [canonical_riemann_value s m hm hs x hx,curvatureValue_expand]
  simp (config := {congrConsts := false}) only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hc (c d b : Fin 4) :
      curvatureValue (Gamma (nativeMetric s m)) x
        (coordinateVector c) (coordinateVector d) (coordinateVector b) a=
        C2NullMassLossRicci.riemann s m x a b c d := by
    rw [←canonical_riemann_value s m hm hs x hx]
    exact canonical_riemann_component s m hm hs x hx a b c d
  simp_rw (config := {congrConsts := false}) [hc]

/-- The existing arbitrary-field iterated operator returns to the same tensor,
with precisely C1/C1/C2 field hypotheses; no extra smoothness is inserted. -/
theorem canonical_iterated_curvature (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain)
    (A B C : E4 → E4) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hC : ContDiffAt ℝ 2 C x) (a : Fin 4) :
    iteratedCurvature (Gamma (nativeMetric s m)) A B C x a=
      ∑ c, ∑ d, ∑ b, (A x c*B x d*C x b)*C2NullMassLossRicci.riemann s m x a b c d := by
  rw [iteratedCurvature_eq_value _ _ _ _ x
    ((canonical_Gamma_C1 s m hm hs x hx).differentiableAt (by norm_num)) hA hB hC]
  rw [←canonical_riemann_value s m hm hs x hx]
  exact canonical_riemann_full s m hm hs x hx _ _ _ a

/-- Literal trace of w -> R(w,v)u for the EXISTING canonical Riemann operator.
This definition contains no P5572 Ricci/Einstein answer. -/
def canonicalRicci (s : ℝ) (m : ℝ → ℝ) (x u v : E4) : ℝ :=
  ∑ a, C2LorentzRiemannTransport.riemann (nativeMetric s m) x (coordinateVector a) v u a

theorem canonicalRicci_components (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (b d : Fin 4) :
    canonicalRicci s m x (coordinateVector b) (coordinateVector d)=
      C2NullMassLossRicci.ricci s m x b d := by
  delta C2NullMassLossRicci.ricci
  simp (config := {congrConsts := false}) only [canonicalRicci]
  apply Finset.sum_congr rfl
  intro a ha
  exact canonical_riemann_component s m hm hs x hx a b a d

theorem canonicalRicci_pairing (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (u v : E4) :
    canonicalRicci s m x u v=
      ∑ b, ∑ d, C2NullMassLossRicci.ricci s m x b d*u b*v d := by
  unfold canonicalRicci
  simp_rw (config := {congrConsts := false}) [canonical_riemann_full s m hm hs x hx]
  simp (config := {congrConsts := false}) only [coordinateVector,ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext d
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  delta C2NullMassLossRicci.ricci
  simp (config := {congrConsts := false}) only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- Actual canonical Ricci readout, earned by the complete operator bridge.
The original P5572 formula is now a theorem about the existing Gamma curvature. -/
theorem canonicalRicci_formula (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) (u v : E4) :
    canonicalRicci s m x u v=(2*s*deriv m (x 0)/(x 1)^2)*u 0*v 0 := by
  rw [canonicalRicci_pairing s m hm hs x hx]
  exact C2NullMassLossRicci.ricci_pairing s m hm x hs hx u v

theorem canonical_scalar_zero (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (hs : s=1 ∨ s= -1) (x : E4) (hx : x∈C2NullMassLossRicci.domain) :
    (∑ b, ∑ d, C2NullMassLossRicci.inverseMetric s m x b d*
      canonicalRicci s m x (coordinateVector b) (coordinateVector d))=0 := by
  simp_rw (config := {congrConsts := false}) [canonicalRicci_components s m hm hs x hx]
  exact C2NullMassLossRicci.scalar_zero s m hm x hs (ne_of_gt hx.1) hx.2

end SixBirdsQGGR.Continuum.C2NullMassNativeConnection

end
