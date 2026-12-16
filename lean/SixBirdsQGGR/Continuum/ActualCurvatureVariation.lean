import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualFourierEinstein
import SixBirdsQGGR.Continuum.LorentzChartConnection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic

/-!
P6619. SOURCE IMPLEMENTATION PROPOSAL; ROOT owns compilation and axiom audit.

The universal endpoint covers EVERY smooth symmetric real four-dimensional
perturbation. Its actual connection is the EXISTING lowering-inverse/Koszul
Gamma, pulled through one fixed Option(Fin3)/Fin4 linear equivalence. Curvature
uses actual spatial derivatives of this connection, with the project's
R^a_bcd = d_c Gamma^a_bd - d_d Gamma^a_bc + Gamma*Gamma convention.

The exact Gamma=e*C factorization is differentiated at fixed e. Exact Ricci
is e*A+e^2*B; smooth inversion supplies regularity of A,B near parameter zero.
No field equation, inverse formula, curvature variation, gauge or trace law is
an input. The final consumer uses the SAME qualified P6614 Fourier metric.

Smoothness is used to make this single implementation shorter; the retained
P6618 written theorem establishes the sharper C2 regularity. No C2-only source
or original perturbation has been excluded from the original smooth endpoint.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators ContDiff Topology
open Set Filter

namespace SixBirdsQGGR.Continuum.P6619

open C2AmbientLorentzChartConnection
abbrev Index := P6614.Index
abbrev Coord := P6614.Coord
abbrev Tensor := P6614.Tensor

-- Reuse the ordinary operator norms one level at a time, as in the parent.
-- These private reducible caches add no hypothesis or mathematical law.
private abbrev covectorNormedGroup : NormedAddCommGroup Covector :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedGroup
private abbrev covectorNormedSpace : NormedSpace ℝ Covector :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedSpace
private abbrev metricJetNormedGroup : NormedAddCommGroup MetricJet :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] Metric))
attribute [local instance] metricJetNormedGroup
private abbrev metricJetNormedSpace : NormedSpace ℝ MetricJet :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] Metric))
attribute [local instance] metricJetNormedSpace

def slot : Index → Fin 4
  | none => 0
  | some j => j.succ

@[simp] private theorem slot_inj (a b : Index) : slot a = slot b ↔ a = b := by
  cases a <;> cases b <;> simp [slot, eq_comm]

private def toFour : Coord →L[ℝ] E4 :=
  ContinuousLinearMap.pi (fun k => Fin.cases
    (ContinuousLinearMap.proj none : Coord →L[ℝ] ℝ)
    (fun j => ContinuousLinearMap.proj (some j)) k)

private def fromFour : E4 →L[ℝ] Coord :=
  ContinuousLinearMap.pi (fun a => match a with
    | none => ContinuousLinearMap.proj 0
    | some j => ContinuousLinearMap.proj j.succ)

/-- The fixed actual coordinate adapter: none -> 0, some j -> j+1. -/
def chart : Coord ≃L[ℝ] E4 :=
  ({ toLinearMap := toFour.toLinearMap
     invFun := fromFour
     left_inv := by
       intro x
       funext a
       cases a <;> simp [toFour, fromFour]
     right_inv := by
       intro y
       funext k
       refine Fin.cases ?_ (fun j => ?_) k <;> simp [toFour, fromFour]
   } : Coord ≃ₗ[ℝ] E4).toContinuousLinearEquiv

@[simp] theorem chart_apply_slot (x : Coord) (a : Index) : chart x (slot a) = x a := by
  cases a <;> rfl

@[simp] private theorem chart_apply_zero (x : Coord) : chart x 0 = x none := rfl

@[simp] private theorem chart_apply_succ (x : Coord) (j : Fin 3) :
    chart x j.succ = x (some j) := rfl

@[simp] theorem chart_symm_apply (y : E4) (a : Index) : chart.symm y a = y (slot a) := by
  cases a <;> rfl

def frame (a : Index) : E4 := Pi.single (slot a) 1

@[simp] private theorem frame_slot (a b : Index) :
    frame a (slot b) = if a = b then 1 else 0 := by
  simp [frame, Pi.single_apply, eq_comm]

@[simp] theorem chart_basis (a : Index) : chart (P6614.basis a) = frame a := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k <;>
    cases a <;> simp [P6614.basis, frame, slot, Pi.single_apply, chart_apply_slot]

@[simp] theorem chart_symm_frame (a : Index) : chart.symm (frame a) = P6614.basis a := by
  rw [← chart_basis, ContinuousLinearEquiv.symm_apply_apply]

def eta (a b : Index) : ℝ := if a = b then P6614.sign a else 0

private theorem sign_sq (a : Index) : P6614.sign a * P6614.sign a = 1 := by
  cases a <;> norm_num [P6614.sign]

private theorem sign_ne (a : Index) : P6614.sign a ≠ 0 := by
  cases a <;> norm_num [P6614.sign]

/-- Finite continuous-linear tensor embedding; no inverse or connection data. -/
def tensorEmbed : Tensor →L[ℝ] Metric :=
  ∑ a : Index, ∑ b : Index,
    (((ContinuousLinearMap.proj b : (Index → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a : Tensor →L[ℝ] (Index → ℝ))).smulRight
        ((ContinuousLinearMap.proj (slot a) : E4 →L[ℝ] ℝ).smulRight
          (ContinuousLinearMap.proj (slot b) : E4 →L[ℝ] ℝ)))

private theorem tensorEmbed_apply (t : Tensor) (u v : E4) :
    tensorEmbed t u v = ∑ a, ∑ b, t a b * u (slot a) * v (slot b) := by
  simp only [tensorEmbed, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

@[simp] private theorem tensorEmbed_frame (t : Tensor) (a b : Index) :
    tensorEmbed t (frame a) (frame b) = t a b := by
  simp [tensorEmbed_apply, frame_slot]

def liftMetric (g : Coord → Tensor) (y : E4) : Metric :=
  tensorEmbed (g (chart.symm y))

def flat : Metric := tensorEmbed eta

def family (h : Coord → Tensor) (e : ℝ) (x : Coord) : Tensor := eta + e • h x

@[simp] private theorem liftMetric_chart (g : Coord → Tensor) (x : Coord) :
    liftMetric g (chart x) = tensorEmbed (g x) := by
  simp [liftMetric]

@[simp] private theorem liftMetric_family (h : Coord → Tensor) (e : ℝ) (y : E4) :
    liftMetric (family h e) y = flat + e • liftMetric h y := by
  simp [liftMetric, family, flat, map_add, map_smul]

private theorem flat_pair_frame (v : E4) (a : Index) :
    flat v (frame a) = P6614.sign a * v (slot a) := by
  simp [flat, tensorEmbed_apply, eta, frame_slot]

private theorem flat_invertible : flat.IsInvertible := by
  apply lowering_isInvertible (fun _ : E4 => flat) (U := Set.univ) _ (0 : E4) (by trivial)
  intro x hx v hv
  have hz (a : Index) : v (slot a) = 0 := by
    have h := hv (frame a)
    rw [flat_pair_frame] at h
    exact (mul_eq_zero.mp h).resolve_left (sign_ne a)
  ext k
  exact Fin.cases (hz none) (fun j => hz (some j)) k

private theorem flat_inverse_apply (q : Covector) (a : Index) :
    flat.inverse q (slot a) = P6614.sign a * q (frame a) := by
  have he := congrArg (fun r : Covector => r (frame a))
    (flat_invertible.self_apply_inverse q)
  change flat (flat.inverse q) (frame a) = q (frame a) at he
  rw [flat_pair_frame] at he
  calc
    flat.inverse q (slot a) =
        P6614.sign a * (P6614.sign a * flat.inverse q (slot a)) := by
      rw [← mul_assoc, sign_sq, one_mul]
    _ = _ := by rw [he]

/-- Actual lowering-inverse coefficients, not an independent inverse matrix. -/
def actualInverse (g : Coord → Tensor) (x : Coord) (a b : Index) : ℝ :=
  (lowering (liftMetric g) (chart x)).inverse
    (ContinuousLinearMap.proj (slot b)) (slot a)

/-- Components of the EXISTING actual Koszul connection. -/
def actualGamma (g : Coord → Tensor) (x : Coord) (a b d : Index) : ℝ :=
  Gamma (liftMetric g) (chart x) (frame b) (frame d) (slot a)

def actualRiemann (g : Coord → Tensor) (x : Coord) (a b c d : Index) : ℝ :=
  fderiv ℝ (fun y => actualGamma g y a b d) x (P6614.basis c) -
  fderiv ℝ (fun y => actualGamma g y a b c) x (P6614.basis d) +
  ∑ f, (actualGamma g x a f c * actualGamma g x f b d -
    actualGamma g x a f d * actualGamma g x f b c)

def actualRicci (g : Coord → Tensor) (x : Coord) (b d : Index) : ℝ :=
  ∑ a, actualRiemann g x a b a d

def actualScalar (g : Coord → Tensor) (x : Coord) : ℝ :=
  ∑ a, ∑ b, actualInverse g x a b * actualRicci g x a b

def actualEinstein (g : Coord → Tensor) (x : Coord) (b d : Index) : ℝ :=
  actualRicci g x b d - (1 / 2 : ℝ) * g x b d * actualScalar g x

private theorem liftMetric_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (liftMetric h) :=
  tensorEmbed.contDiff.comp (hh.comp chart.symm.contDiff)

private def flipMetricCLM : Metric →L[ℝ] Metric :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private def flipJetCLM : MetricJet →L[ℝ] MetricJet :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 Covector).toContinuousLinearEquiv.toContinuousLinearMap

private theorem firstKind_eval (g : E4 → Metric) (x u v w : E4) :
    firstKind g x u v w =
      (metricDerivative g x u v w + metricDerivative g x v u w -
        metricDerivative g x w u v) / 2 := by
  change (2 : ℝ)⁻¹ * (metricDerivative g x u v w +
    metricDerivative g x v u w - metricDerivative g x w u v) = _
  ring

private theorem firstKind_smooth (H : E4 → Metric) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (firstKind H) := by
  have hD : ContDiff ℝ ∞ (metricDerivative H) := hH.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ (fun y => (metricDerivative H y).flip) :=
    flipJetCLM.contDiff.comp hD
  have hR : ContDiff ℝ ∞
      (fun y => flipMetricCLM.comp (metricDerivative H y).flip) :=
    contDiff_const.clm_comp hF
  exact ((hD.add hF).sub hR).const_smul ((2 : ℝ)⁻¹)

private theorem metricDerivative_family (h : Coord → Tensor) (e : ℝ) (y : E4) :
    metricDerivative (liftMetric (family h e)) y =
      e • metricDerivative (liftMetric h) y := by
  have hf : liftMetric (family h e) = fun z => flat + e • liftMetric h z :=
    funext (liftMetric_family h e)
  unfold metricDerivative
  rw [hf, fderiv_const_add]
  exact congrFun (fderiv_const_smul_field e) y

private theorem firstKind_family (h : Coord → Tensor) (e : ℝ) (y : E4) :
    firstKind (liftMetric (family h e)) y = e • firstKind (liftMetric h) y := by
  ext u v w
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [firstKind_eval, firstKind_eval]
  simp only [metricDerivative_family, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

def inverseAt (h : Coord → Tensor) (e : ℝ) (x : Coord) : Covector →L[ℝ] E4 :=
  (flat + e • tensorEmbed (h x)).inverse

/-- Retained quotient of the ACTUAL connection; it still has the full inverse. -/
def connectionQuotient (h : Coord → Tensor) (e : ℝ) (x : Coord)
    (a b d : Index) : ℝ :=
  inverseAt h e x (firstKind (liftMetric h) (chart x) (frame b) (frame d)) (slot a)

private theorem actualGamma_family (h : Coord → Tensor) (e : ℝ)
    (x : Coord) (a b d : Index) :
    actualGamma (family h e) x a b d = e * connectionQuotient h e x a b d := by
  unfold actualGamma Gamma
  change (lowering (liftMetric (family h e)) (chart x)).inverse
    (firstKind (liftMetric (family h e)) (chart x) (frame b) (frame d)) (slot a) = _
  rw [firstKind_family]
  delta lowering
  simp [inverseAt, connectionQuotient, family, flat, map_add, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem actualInverse_family (h : Coord → Tensor) (e : ℝ)
    (x : Coord) (a b : Index) :
    actualInverse (family h e) x a b =
      inverseAt h e x (ContinuousLinearMap.proj (slot b)) (slot a) := by
  unfold actualInverse
  delta lowering
  simp [inverseAt, family, flat, map_add, map_smul]

private theorem actualInverse_zero (h : Coord → Tensor) (x : Coord) (a b : Index) :
    actualInverse (family h 0) x a b = eta a b := by
  rw [actualInverse_family]
  simp [inverseAt, flat_inverse_apply, eta, frame_slot, eq_comm]

/-- Smoothness of the genuine inverse on the earned neighborhood of (0,x). -/
private theorem inverseAt_joint_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Coord => inverseAt h z.1 z.2) (0, x) := by
  have hg : ContDiff ℝ ∞
      (fun z : ℝ × Coord => flat + z.1 • tensorEmbed (h z.2)) :=
    contDiff_const.add (contDiff_fst.smul
      (tensorEmbed.contDiff.comp (hh.comp contDiff_snd)))
  have hi : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : Metric → (Covector →L[ℝ] E4))
      (flat + (0 : ℝ) • tensorEmbed (h x)) := by
    simpa only [zero_smul, add_zero] using
      (flat_invertible.contDiffAt_map_inverse (n := ∞))
  exact hi.comp (0, x) hg.contDiffAt

/-- A genuine common parameter/space neighborhood is derived, not supplied. -/
theorem actual_lowering_neighborhood (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) :
    ∃ r : ℝ, 0 < r ∧ ∀ (e : ℝ) (y : Coord), |e| < r → dist y x < r →
      (lowering (liftMetric (family h e)) (chart y)).IsInvertible := by
  have ho : IsOpen {L : E4 →L[ℝ] Covector | L.IsInvertible} := by
    delta ContinuousLinearMap.IsInvertible
    exact ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E4) (F := Covector)
  have hg : Continuous (fun z : ℝ × Coord => flat + z.1 • tensorEmbed (h z.2)) :=
    continuous_const.add (continuous_fst.smul (tensorEmbed.continuous.comp
      (hh.continuous.comp continuous_snd)))
  have he : ∀ᶠ z : ℝ × Coord in 𝓝 (0, x),
      (flat + z.1 • tensorEmbed (h z.2)).IsInvertible :=
    hg.continuousAt.eventually (ho.mem_nhds (by simpa using flat_invertible))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro e y he hy
  have hb : (e, y) ∈ Metric.ball (0, x) r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero] using
      (max_lt he hy)
  have hi := hball hb
  change (liftMetric (family h e) (chart y)).IsInvertible
  simpa [family, flat, map_add, map_smul] using hi

private theorem quotient_joint_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (a b d : Index) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Coord =>
      connectionQuotient h z.1 z.2 a b d) (0, x) := by
  have hk : ContDiff ℝ ∞ (fun z : ℝ × Coord =>
      firstKind (liftMetric h) (chart z.2) (frame b) (frame d)) :=
    (((firstKind_smooth _ (liftMetric_smooth h hh)).comp
      (chart.contDiff.comp contDiff_snd)).clm_apply contDiff_const).clm_apply
        contDiff_const
  have hc := (inverseAt_joint_smooth h hh x).clm_apply hk.contDiffAt
  exact (ContinuousLinearMap.proj (slot a) : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (0, x) hc

def quotientD (h : Coord → Tensor) (e : ℝ) (x : Coord)
    (c a b d : Index) : ℝ :=
  fderiv ℝ (fun y => connectionQuotient h e y a b d) x (P6614.basis c)

private theorem gammaD_family (h : Coord → Tensor) (e : ℝ) (x : Coord)
    (c a b d : Index) :
    fderiv ℝ (fun y => actualGamma (family h e) y a b d) x (P6614.basis c) =
      e * quotientD h e x c a b d := by
  have heq : (fun y => actualGamma (family h e) y a b d) =
      e • (fun y => connectionQuotient h e y a b d) := by
    funext y
    exact actualGamma_family h e y a b d
  rw [heq, congrFun (fderiv_const_smul_field e) x]
  rfl

def ricciLead (h : Coord → Tensor) (e : ℝ) (x : Coord) (b d : Index) : ℝ :=
  ∑ a, (quotientD h e x a a b d - quotientD h e x d a b a)

def ricciQuad (h : Coord → Tensor) (e : ℝ) (x : Coord) (b d : Index) : ℝ :=
  ∑ a, ∑ f,
    (connectionQuotient h e x a f a * connectionQuotient h e x f b d -
     connectionQuotient h e x a f d * connectionQuotient h e x f b a)

private theorem ricci_factorization (h : Coord → Tensor) (e : ℝ)
    (x : Coord) (b d : Index) :
    actualRicci (family h e) x b d =
      e * ricciLead h e x b d + e ^ 2 * ricciQuad h e x b d := by
  unfold actualRicci actualRiemann
  simp_rw [gammaD_family, actualGamma_family]
  have hp (a : Index) :
      (∑ f, (e * connectionQuotient h e x a f a *
          (e * connectionQuotient h e x f b d) -
        e * connectionQuotient h e x a f d *
          (e * connectionQuotient h e x f b a))) =
      e ^ 2 * ∑ f,
        (connectionQuotient h e x a f a * connectionQuotient h e x f b d -
         connectionQuotient h e x a f d * connectionQuotient h e x f b a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    ring
  simp_rw [hp]
  calc
    _ = ∑ a, (e * (quotientD h e x a a b d - quotientD h e x d a b a) +
      e ^ 2 * ∑ f, (connectionQuotient h e x a f a * connectionQuotient h e x f b d -
        connectionQuotient h e x a f d * connectionQuotient h e x f b a)) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl

@[simp] private theorem actualRicci_zero (h : Coord → Tensor) (x : Coord) (a b : Index) :
    actualRicci (family h 0) x a b = 0 := by
  rw [ricci_factorization]
  ring

@[simp] private theorem actualScalar_zero (h : Coord → Tensor) (x : Coord) :
    actualScalar (family h 0) x = 0 := by
  simp [actualScalar]

private theorem quotient_param_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (a b d : Index) :
    ContDiffAt ℝ ∞ (fun e => connectionQuotient h e x a b d) 0 := by
  exact (quotient_joint_smooth h hh x a b d).comp 0
    (contDiffAt_id.prodMk contDiffAt_const)

private theorem quotientD_param_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (c a b d : Index) :
    ContDiffAt ℝ ∞ (fun e => quotientD h e x c a b d) 0 := by
  have hd : ContDiffAt ℝ ∞
      (fun e => fderiv ℝ (fun y => connectionQuotient h e y a b d) x) 0 :=
    (quotient_joint_smooth h hh x a b d).fderiv contDiffAt_const (by simp)
  exact hd.clm_apply contDiffAt_const

private theorem ricciLead_param_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (b d : Index) :
    ContDiffAt ℝ ∞ (fun e => ricciLead h e x b d) 0 := by
  unfold ricciLead
  apply ContDiffAt.sum
  intro a ha
  exact (quotientD_param_smooth h hh x a a b d).sub
    (quotientD_param_smooth h hh x d a b a)

private theorem ricciQuad_param_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (b d : Index) :
    ContDiffAt ℝ ∞ (fun e => ricciQuad h e x b d) 0 := by
  unfold ricciQuad
  apply ContDiffAt.sum
  intro a ha
  apply ContDiffAt.sum
  intro f hf
  exact ((quotient_param_smooth h hh x a f a).mul
    (quotient_param_smooth h hh x f b d)).sub
    ((quotient_param_smooth h hh x a f d).mul
      (quotient_param_smooth h hh x f b a))

private def metricEval (u v : E4) : Metric →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ Covector u)

private theorem metricEval_fderiv (H : E4 → Metric) (y : E4)
    (hH : DifferentiableAt ℝ H y) (u v w : E4) :
    fderiv ℝ (fun z => H z u v) y w = metricDerivative H y w u v := by
  exact congrArg (fun L : E4 →L[ℝ] ℝ => L w)
    ((metricEval u v).hasFDerivAt.comp y hH.hasFDerivAt).fderiv

private theorem scalar_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (a b : Index) : ContDiff ℝ ∞ (fun x => h x a b) :=
  contDiff_pi.mp (contDiff_pi.mp hh a) b

def «partial» (h : Coord → Tensor) (x : Coord) (c a b : Index) : ℝ :=
  fderiv ℝ (fun y => h y a b) x (P6614.basis c)

def hessian (h : Coord → Tensor) (x : Coord) (c d a b : Index) : ℝ :=
  iteratedFDeriv ℝ 2 (fun y => h y a b) x ![P6614.basis c, P6614.basis d]

private theorem liftMetric_deriv (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (c a b : Index) :
    metricDerivative (liftMetric h) (chart x) (frame c) (frame a) (frame b) =
      «partial» h x c a b := by
  rw [← metricEval_fderiv (liftMetric h) (chart x)
    ((liftMetric_smooth h hh).differentiable (by simp) (chart x))]
  have heq : (fun y => liftMetric h y (frame a) (frame b)) =
      (fun y => h (chart.symm y) a b) := by
    funext y
    exact tensorEmbed_frame _ a b
  rw [heq]
  have hd := ((scalar_smooth h hh a b).differentiable (by simp)
    (chart.symm (chart x))).hasFDerivAt.comp (chart x) chart.symm.hasFDerivAt
  change (fderiv ℝ ((fun y : Coord => h y a b) ∘ chart.symm)
    (chart x)) (frame c) = _
  rw [hd.fderiv]
  simp [«partial», ContinuousLinearMap.comp_apply]

private theorem quotient_zero (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ x a b, h x a b = h x b a) (x : Coord) (a b d : Index) :
    connectionQuotient h 0 x a b d = (P6614.sign a / 2) *
      («partial» h x b a d + «partial» h x d a b - «partial» h x a b d) := by
  unfold connectionQuotient
  simp only [inverseAt, zero_smul, add_zero]
  rw [flat_inverse_apply, firstKind_eval]
  simp_rw [liftMetric_deriv h hh]
  have hda : (fun y => h y d a) = (fun y => h y a d) := funext (fun y => hs y d a)
  have hba : (fun y => h y b a) = (fun y => h y a b) := funext (fun y => hs y b a)
  unfold «partial»
  rw [hda, hba]
  ring

private theorem partial_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (c a b : Index) : ContDiff ℝ ∞ (fun x => «partial» h x c a b) :=
  ((scalar_smooth h hh a b).fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_deriv (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (c d a b : Index) :
    fderiv ℝ (fun y => «partial» h y d a b) x (P6614.basis c) =
      hessian h x c d a b := by
  unfold «partial» hessian
  have hF : ContDiff ℝ ∞ (fderiv ℝ (fun y => h y a b)) :=
    (scalar_smooth h hh a b).fderiv_right (by simp)
  have hd := (hF.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (P6614.basis d) x)
  rw [hd.fderiv, iteratedFDeriv_two_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
    zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem quotientD_zero (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ x a b, h x a b = h x b a)
    (x : Coord) (c a b d : Index) :
    quotientD h 0 x c a b d = (P6614.sign a / 2) *
      (hessian h x c b a d + hessian h x c d a b - hessian h x c a b d) := by
  have heq : (fun y => connectionQuotient h 0 y a b d) =
      (P6614.sign a / 2) •
        (fun y => «partial» h y b a d + «partial» h y d a b - «partial» h y a b d) := by
    funext y
    exact quotient_zero h hh hs y a b d
  unfold quotientD
  rw [heq, congrFun (fderiv_const_smul_field (P6614.sign a / 2)) x]
  change (P6614.sign a / 2) *
    (fderiv ℝ (((fun y => «partial» h y b a d) +
      (fun y => «partial» h y d a b)) - (fun y => «partial» h y a b d)) x)
      (P6614.basis c) = _
  rw [fderiv_sub
    (((partial_smooth h hh b a d).differentiable (by simp) x).add
      ((partial_smooth h hh d a b).differentiable (by simp) x))
    ((partial_smooth h hh a b d).differentiable (by simp) x)]
  rw [fderiv_add ((partial_smooth h hh b a d).differentiable (by simp) x)
    ((partial_smooth h hh d a b).differentiable (by simp) x)]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  simp_rw [partial_deriv h hh]

private theorem hessian_metric_symm (h : Coord → Tensor)
    (hs : ∀ x a b, h x a b = h x b a) (x : Coord) (c d a b : Index) :
    hessian h x c d a b = hessian h x c d b a := by
  unfold hessian
  rw [show (fun y => h y a b) = (fun y => h y b a) from funext (fun y => hs y a b)]

private theorem hessian_direction_symm (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (c d a b : Index) :
    hessian h x c d a b = hessian h x d c a b := by
  unfold hessian
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ((scalar_smooth h hh a b).contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq
      (P6614.basis c) (P6614.basis d)

private theorem ricciLead_zero (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ x a b, h x a b = h x b a) (x : Coord) (b d : Index) :
    ricciLead h 0 x b d = P6614.ricciLinear h x b d := by
  unfold ricciLead P6614.ricciLinear
  simp_rw [quotientD_zero h hh hs]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change (P6614.sign a / 2) *
      (hessian h x a b a d + hessian h x a d a b - hessian h x a a b d) -
      (P6614.sign a / 2) *
      (hessian h x d b a a + hessian h x d a a b - hessian h x d a b a) =
    (1 / 2 : ℝ) * (P6614.sign a *
      (hessian h x a b a d + hessian h x a d a b - hessian h x a a b d -
        hessian h x b d a a))
  rw [hessian_metric_symm h hs x d a b a,
    hessian_direction_symm h hh x d b a a]
  ring

private theorem ricci_hasDerivAt (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ x a b, h x a b = h x b a) (x : Coord) (b d : Index) :
    HasDerivAt (fun e => actualRicci (family h e) x b d)
      (P6614.ricciLinear h x b d) 0 := by
  have hA := (ricciLead_param_smooth h hh x b d).differentiableAt (by simp)
  have hB := (ricciQuad_param_smooth h hh x b d).differentiableAt (by simp)
  have hd := ((hasDerivAt_id (0 : ℝ)).mul hA.hasDerivAt).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul hB.hasDerivAt)
  have hf : (fun e => actualRicci (family h e) x b d) =
      (fun e => e * ricciLead h e x b d + e ^ 2 * ricciQuad h e x b d) :=
    funext (fun e => ricci_factorization h e x b d)
  rw [hf]
  simpa [ricciLead_zero h hh hs x b d] using hd

private theorem inverse_param_smooth (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (x : Coord) (a b : Index) :
    ContDiffAt ℝ ∞ (fun e => actualInverse (family h e) x a b) 0 := by
  have hi := (inverseAt_joint_smooth h hh x).comp 0
    (contDiffAt_id.prodMk contDiffAt_const)
  have hp := hi.clm_apply
    (contDiffAt_const (c := (ContinuousLinearMap.proj (slot b) : Covector)))
  have hc := (ContinuousLinearMap.proj (slot a) : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hp
  simpa only [actualInverse_family] using hc

private theorem scalar_hasDerivAt (h : Coord → Tensor) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ x a b, h x a b = h x b a) (x : Coord) :
    HasDerivAt (fun e => actualScalar (family h e) x)
      (∑ a, P6614.sign a * P6614.ricciLinear h x a a) 0 := by
  have ht (a b : Index) :
      HasDerivAt (fun e => actualInverse (family h e) x a b *
        actualRicci (family h e) x a b)
        (eta a b * P6614.ricciLinear h x a b) 0 := by
    have hi := (inverse_param_smooth h hh x a b).differentiableAt (by simp)
    simpa [actualInverse_zero] using hi.hasDerivAt.mul (ricci_hasDerivAt h hh hs x a b)
  have hd := HasDerivAt.sum (fun a (_ : a ∈ (Finset.univ : Finset Index)) =>
    HasDerivAt.sum (fun b (_ : b ∈ (Finset.univ : Finset Index)) => ht a b))
  simpa [actualScalar, eta] using hd

/-- Full arbitrary smooth symmetric real4x4 perturbation law, actual curvature. -/
theorem actual_einstein_hasDerivAt_flat
    (h : Coord → Tensor)
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (fun x => h x a b))
    (hSym : ∀ x a b, h x a b = h x b a)
    (x : Coord) (b d : Index) :
    HasDerivAt (fun e : ℝ => actualEinstein (family h e) x b d)
      (P6614.einsteinLinear h x b d) 0 := by
  have hh : ContDiff ℝ ∞ h := contDiff_pi.mpr (fun a => contDiff_pi.mpr (hSmooth a))
  have hg : HasDerivAt (fun e : ℝ => family h e x b d) (h x b d) 0 := by
    simpa only [family, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (h x b d)).const_add (eta b d))
  have hs := scalar_hasDerivAt h hh hSym x
  have hd := (ricci_hasDerivAt h hh hSym x b d).sub
    (((hg.mul hs).const_mul (1 / 2 : ℝ)))
  unfold P6614.einsteinLinear
  simpa [actualEinstein, family, eta, mul_assoc] using hd

/-- Bilinear readout of the full actual tensor derivative, for arbitrary u,v. -/
theorem actual_einstein_bilinear_hasDerivAt_flat
    (h : Coord → Tensor)
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (fun x => h x a b))
    (hSym : ∀ x a b, h x a b = h x b a) (x u v : Coord) :
    HasDerivAt (fun e : ℝ => Matrix.toBilin' (actualEinstein (family h e) x) u v)
      (Matrix.toBilin' (P6614.einsteinLinear h x) u v) 0 := by
  have hd := HasDerivAt.sum (fun a (_ : a ∈ (Finset.univ : Finset Index)) =>
    HasDerivAt.sum (fun b (_ : b ∈ (Finset.univ : Finset Index)) =>
      ((actual_einstein_hasDerivAt_flat h hSmooth hSym x a b).mul_const (u a)).mul_const
        (v b)))
  simpa [Matrix.toBilin'_apply, mul_comm, mul_left_comm, mul_assoc] using hd

private theorem actual_fourier_metric_symmetric (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (x : Coord) (a b : Index) :
    P6614.metric s hbar GN x a b = P6614.metric s hbar GN x b a := by
  have hq (P : Coord) : P6614.boostedQuadrupole P a b =
      P6614.boostedQuadrupole P b a := by
    unfold P6614.boostedQuadrupole
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have ham (P : Coord) : P6614.metricAmplitude s GN P a b =
      P6614.metricAmplitude s GN P b a := by
    unfold P6614.metricAmplitude P6614.stressAmplitude
    rw [hq P]
  have hf : (fun P => (P6614.metricAmplitude s GN P a b : ℂ)) =
      (fun P => (P6614.metricAmplitude s GN P b a : ℂ)) :=
    funext (fun P => congrArg (fun r : ℝ => (r : ℂ)) (ham P))
  unfold P6614.metric
  rw [hf]

/-- SAME qualified P6515/P6614 field: actual geometric Einstein variation. -/
theorem actual_fourier_geometric_einstein (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (x : Coord) (a b : Index) :
    HasDerivAt (fun e : ℝ =>
      actualEinstein (family (P6614.metric s hbar GN) e) x a b)
      (8 * Real.pi * GN * P6614.stress s hbar x a b) 0 := by
  have hd := actual_einstein_hasDerivAt_flat (P6614.metric s hbar GN)
    (P6614.actual_metric_smooth s hbar GN)
    (actual_fourier_metric_symmetric s hbar GN) x a b
  simpa only [P6614.actual_fourier_einstein] using hd

/-- All real tangent pairs of the SAME actual geometric/source family. -/
theorem actual_fourier_geometric_einstein_bilinear (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (x u v : Coord) :
    HasDerivAt (fun e : ℝ => Matrix.toBilin'
      (actualEinstein (family (P6614.metric s hbar GN) e) x) u v)
      ((8 * Real.pi * GN) * Matrix.toBilin' (P6614.stress s hbar x) u v) 0 := by
  have hd := actual_einstein_bilinear_hasDerivAt_flat (P6614.metric s hbar GN)
    (P6614.actual_metric_smooth s hbar GN)
    (actual_fourier_metric_symmetric s hbar GN) x u v
  simpa [P6614.actual_fourier_einstein_tensor] using hd

end SixBirdsQGGR.Continuum.P6619
end
