import SixBirdsQGGR.Continuum.LorentzRiemannTransport
import SixBirdsQGGR.Continuum.KerrNativeScalarInvariance
import Mathlib.LinearAlgebra.StdBasis

/-!
P5295 SOURCE CONSTRUCTION, original milestone V2.C2.FAMILY.

Actual inverse-metric and full lowered-Riemann contraction naturality for
arbitrary analytic symmetric nondegenerate real4 chart metrics. P5273 and
P5280 are ACCEPTED. P5286 Riemann transport is SOURCE-ONLY/pending owning
qualification. Accepted generic finite-basis resolution/contraction proofs
are imported unchanged; no invariance/readout endpoint is supplied.

Slot convention is exactly the native ring invariant convention:
R_ijkl = g(R(e_k,e_l)e_j,e_i). All eight contraction indices are independent.
No equatorial, positive-definite, scalar-value or restricted-frame surrogate.
Physical native/ambient applicability and full original C2 remain unpaid.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function Module
open scoped BigOperators Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2LorentzScalarTransport
open C2AmbientLorentzChartConnection
open C2KerrNativeCurvatureTensoriality
  (curvatureValue curvatureValue_add_first curvatureValue_add_second curvatureValue_add_third
    curvatureValue_smul_first curvatureValue_smul_second curvatureValue_smul_third)
open C2KerrNativeScalarInvariance
  (contractionInBasis contractionInBasis_eq multilinear_basis_resolution)

-- Only reducible caches of the existing standard operator norm instances.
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

def standardBasis : Basis (Fin 4) ℝ E4 := Pi.basisFun ℝ (Fin 4)

private theorem standardBasis_apply (i : Fin 4) : standardBasis i = Pi.single i (1 : ℝ) :=
  Pi.basisFun_apply (R := ℝ) (η := Fin 4) i

private theorem standardBasis_coord (i : Fin 4) (v : E4) : standardBasis.coord i v = v i := by
  change (Pi.basisFun ℝ (Fin 4)).repr v i = v i
  exact Pi.basisFun_repr (R := ℝ) (η := Fin 4) v i

/-- The SAME actual lowering inverse, acting on the actual algebraic dual
through the earned finite-dimensional continuous/algebraic identification. -/
def sharp (g : E4 → Metric) (x : E4) : Module.Dual ℝ E4 →ₗ[ℝ] E4 :=
  (lowering g x).inverse.toLinearMap.comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ E4 ≃ₗ[ℝ] Covector).toLinearMap

def inverseMetric (g : E4 → Metric) (x : E4) (i j : Fin 4) : ℝ :=
  sharp g x (standardBasis.coord i) j

/-- Actual g-lowered derivative-defined Riemann four-form, in the SAME
slot convention as the accepted native contraction. Every tangent is retained. -/
def loweredTensor (g : E4 → Metric) (x : E4) :
    MultilinearMap ℝ (fun _ : Fin 4 => E4) ℝ :=
  MultilinearMap.mk'
    (fun v => g x (curvatureValue (Gamma g) x (v 2) (v 3) (v 1)) (v 0))
    (by
      intro v i a b
      fin_cases i
      · change g x (curvatureValue (Gamma g) x (v 2) (v 3) (v 1)) (a + b) = _
        exact map_add _ a b
      · change g x (curvatureValue (Gamma g) x (v 2) (v 3) (a + b)) (v 0) =
          g x (curvatureValue (Gamma g) x (v 2) (v 3) a) (v 0) +
          g x (curvatureValue (Gamma g) x (v 2) (v 3) b) (v 0)
        rw [curvatureValue_add_third, map_add, ContinuousLinearMap.add_apply]
      · change g x (curvatureValue (Gamma g) x (a + b) (v 3) (v 1)) (v 0) =
          g x (curvatureValue (Gamma g) x a (v 3) (v 1)) (v 0) +
          g x (curvatureValue (Gamma g) x b (v 3) (v 1)) (v 0)
        rw [curvatureValue_add_first, map_add, ContinuousLinearMap.add_apply]
      · change g x (curvatureValue (Gamma g) x (v 2) (a + b) (v 1)) (v 0) =
          g x (curvatureValue (Gamma g) x (v 2) a (v 1)) (v 0) +
          g x (curvatureValue (Gamma g) x (v 2) b (v 1)) (v 0)
        rw [curvatureValue_add_second, map_add, ContinuousLinearMap.add_apply])
    (by
      intro v i a b
      fin_cases i
      · change g x (curvatureValue (Gamma g) x (v 2) (v 3) (v 1)) (a • b) = _
        exact map_smul _ a b
      · change g x (curvatureValue (Gamma g) x (v 2) (v 3) (a • b)) (v 0) =
          a • g x (curvatureValue (Gamma g) x (v 2) (v 3) b) (v 0)
        rw [curvatureValue_smul_third, map_smul, ContinuousLinearMap.smul_apply]
      · change g x (curvatureValue (Gamma g) x (a • b) (v 3) (v 1)) (v 0) =
          a • g x (curvatureValue (Gamma g) x b (v 3) (v 1)) (v 0)
        rw [curvatureValue_smul_first, map_smul, ContinuousLinearMap.smul_apply]
      · change g x (curvatureValue (Gamma g) x (v 2) (a • b) (v 1)) (v 0) =
          a • g x (curvatureValue (Gamma g) x (v 2) b (v 1)) (v 0)
        rw [curvatureValue_smul_second, map_smul, ContinuousLinearMap.smul_apply])

/-- Actual Kretschmann-type full contraction: two copies of the SAME actual
lowered Riemann tensor and four applications of the SAME actual musical inverse. -/
def scalar (g : E4 → Metric) (x : E4) : ℝ :=
  contractionInBasis (loweredTensor g x) (sharp g x) standardBasis

/-- Two independent Fin4-tuples give all eight independent contraction
indices. Each of the four inverse-metric factors raises its own leg. -/
def fullContraction (g : E4 → Metric) (x : E4) : ℝ :=
  ∑ p : Fin 4 → Fin 4, ∑ q : Fin 4 → Fin 4,
    (∏ k : Fin 4, inverseMetric g x (p k) (q k)) *
      loweredTensor g x (fun k => Pi.single (p k) (1 : ℝ)) *
      loweredTensor g x (fun k => Pi.single (q k) (1 : ℝ))

private theorem sharp_pairing (g : E4 → Metric) {U : Set E4}
    (hnd : ∀ x ∈ U, ∀ a : E4, (∀ b : E4, g x a b = 0) → a = 0)
    (x : E4) (hx : x ∈ U) (omega : Module.Dual ℝ E4) (v : E4) :
    g x (sharp g x omega) v = omega v := by
  have h := (lowering_isInvertible g hnd x hx).self_apply_inverse
    (LinearMap.toContinuousLinearMap omega)
  exact congrArg (fun c : Covector => c v) h

/-- Full inverse-metric naturality on EVERY actual dual covector. This is
earned from the literal metric isometry and nondegeneracy, without an inverse
transport premise or positivity/analyticity narrowing. -/
theorem sharp_transport (g h : E4 → Metric) (T : E4 → E4) {U V : Set E4}
    (hndg : ∀ y ∈ U, ∀ a : E4, (∀ b : E4, g y a b = 0) → a = 0)
    (hndh : ∀ z ∈ V, ∀ a : E4, (∀ b : E4, h z a b = 0) → a = 0)
    (hmap : MapsTo T U V)
    (hiso : ∀ y ∈ U, ∀ a b : E4,
      g y a b = h (T y) (fderiv ℝ T y a) (fderiv ℝ T y b))
    (x : E4) (hx : x ∈ U) (omega : Module.Dual ℝ E4) :
    fderiv ℝ T x (sharp g x (omega.comp (fderiv ℝ T x).toLinearMap)) =
      sharp h (T x) omega := by
  apply (lowering_isInvertible h hndh (T x) (hmap hx)).injective
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ :=
    (C2LorentzIsometryConnection.isometry_derivative_isInvertible g h T hndg hiso x hx).surjective z
  change h (T x)
      (fderiv ℝ T x (sharp g x (omega.comp (fderiv ℝ T x).toLinearMap))) (fderiv ℝ T x v) =
    h (T x) (sharp h (T x) omega) (fderiv ℝ T x v)
  calc
    _ = g x (sharp g x (omega.comp (fderiv ℝ T x).toLinearMap)) v :=
      (hiso x hx _ v).symm
    _ = omega (fderiv ℝ T x v) :=
      sharp_pairing g hndg x hx (omega.comp (fderiv ℝ T x).toLinearMap) v
    _ = h (T x) (sharp h (T x) omega) (fderiv ℝ T x v) :=
      (sharp_pairing h hndh (T x) (hmap hx) omega (fderiv ℝ T x v)).symm

/-- Exact readout of the SAME scalar as the full four-plus-four independent
index contraction. Generic accepted multilinear basis resolution earns it. -/
theorem scalar_eq_full_contraction (g : E4 → Metric) (x : E4) :
    scalar g x = fullContraction g x := by
  unfold scalar contractionInBasis fullContraction
  apply Finset.sum_congr rfl
  intro p hp
  rw [multilinear_basis_resolution (loweredTensor g x) standardBasis
    (fun k => sharp g x (standardBasis.coord (p k))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  dsimp only [inverseMetric]
  simp_rw (config := {congrConsts := false}) [standardBasis_apply, standardBasis_coord]
  ring

private theorem curvature_contDiffAt (G : E4 → Connection) (x : E4)
    (hG : ContDiffAt ℝ ω G x) (A B C : E4 → E4)
    (hA : ContDiffAt ℝ ω A x) (hB : ContDiffAt ℝ ω B x) (hC : ContDiffAt ℝ ω C x) :
    ContDiffAt ℝ ω (fun y => curvatureValue G y (A y) (B y) (C y)) x := by
  have hD := hG.fderiv_right (m := ω) (by simp)
  have h1 := ((hD.clm_apply hA).clm_apply hB).clm_apply hC
  have h2 := ((hD.clm_apply hB).clm_apply hA).clm_apply hC
  have h3 := (hG.clm_apply hA).clm_apply ((hG.clm_apply hB).clm_apply hC)
  have h4 := (hG.clm_apply hB).clm_apply ((hG.clm_apply hA).clm_apply hC)
  exact ((h1.sub h2).add h3).sub h4

private theorem lowered_contDiffAt (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hndg : ∀ y ∈ U, ∀ a : E4, (∀ b : E4, g y a b = 0) → a = 0)
    (x : E4) (hx : x ∈ U) (A : Fin 4 → E4 → E4)
    (hA : ∀ k, ContDiffAt ℝ ω (A k) x) :
    ContDiffAt ℝ ω (fun y => loweredTensor g y (fun k => A k y)) x := by
  have hR := curvature_contDiffAt (Gamma g) x (Gamma_contDiffAt g hU hg hndg x hx)
    (A 2) (A 3) (A 1) (hA 2) (hA 3) (hA 1)
  exact ((hg.contDiffAt (hU.mem_nhds hx)).clm_apply hR).clm_apply (hA 0)

/-- Actual analytic regularity, hence actual continuity, on the arbitrary
open nondegenerate metric domain. The fixed finite basis is never differentiated. -/
theorem scalar_contDiffAt (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hndg : ∀ y ∈ U, ∀ a : E4, (∀ b : E4, g y a b = 0) → a = 0)
    (x : E4) (hx : x ∈ U) : ContDiffAt ℝ ω (scalar g) x := by
  have hS (omega : Module.Dual ℝ E4) : ContDiffAt ℝ ω (fun y => sharp g y omega) x :=
    (inverse_lowering_contDiffAt g hU hg hndg x hx).clm_apply contDiffAt_const
  unfold scalar contractionInBasis
  apply ContDiffAt.sum
  intro p hp
  exact (lowered_contDiffAt g hU hg hndg x hx
    (fun k _ => standardBasis (p k)) (fun _ => contDiffAt_const)).mul
      (lowered_contDiffAt g hU hg hndg x hx
        (fun k y => sharp g y (standardBasis.coord (p k))) (fun k => hS _))

private theorem loweredTensor_riemann (g : E4 → Metric) {U : Set E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ω g U)
    (hndg : ∀ y ∈ U, ∀ a : E4, (∀ b : E4, g y a b = 0) → a = 0)
    (x : E4) (hx : x ∈ U) (v : Fin 4 → E4) :
    loweredTensor g x v = g x (C2LorentzRiemannTransport.riemann g x (v 2) (v 3) (v 1)) (v 0) := by
  change g x (curvatureValue (Gamma g) x (v 2) (v 3) (v 1)) (v 0) = _
  rw [C2LorentzRiemannTransport.riemann_eq_coordinate g hU hg hndg x hx (v 2) (v 3) (v 1)]
  rfl

/-- Full actual scalar contraction transport for the SAME arbitrary real4
analytic chart metric isometry. Actual Riemann transport, actual inverse
transport, transported basis vectors AND transported dual coordinates are
all earned before invoking accepted finite-basis independence. -/
theorem scalar_transport (g h : E4 → Metric) (T : E4 → E4)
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
    (x : E4) (hx : x ∈ U) : scalar g x = scalar h (T x) := by
  have hlower (v : Fin 4 → E4) :
      loweredTensor g x v = loweredTensor h (T x) (fun k => fderiv ℝ T x (v k)) := by
    rw [loweredTensor_riemann g hU hg hndg x hx v,
      loweredTensor_riemann h hV hh hndh (T x) (hmap hx)]
    rw [hiso x hx _ (v 0), C2LorentzRiemannTransport.riemann_transport g h T
      hU hV hg hh hT hsg hsh hndg hndh hmap hiso x hx (v 2) (v 3) (v 1)]
  obtain ⟨e, he⟩ :=
    C2LorentzIsometryConnection.isometry_derivative_isInvertible g h T hndg hiso x hx
  let d : Basis (Fin 4) ℝ E4 := standardBasis.map e.toLinearEquiv
  have hd (i : Fin 4) : d i = fderiv ℝ T x (standardBasis i) := by
    change e (standardBasis i) = fderiv ℝ T x (standardBasis i)
    exact congrArg (fun L : E4 →L[ℝ] E4 => L (standardBasis i)) he
  have hcoord (i : Fin 4) : (d.coord i).comp (fderiv ℝ T x).toLinearMap = standardBasis.coord i := by
    apply LinearMap.ext
    intro a
    change standardBasis.repr (e.symm (fderiv ℝ T x a)) i = standardBasis.repr a i
    have ha : fderiv ℝ T x a = e a :=
      (congrArg (fun L : E4 →L[ℝ] E4 => L a) he).symm
    rw [ha, ContinuousLinearEquiv.symm_apply_apply]
  have hsharp (i : Fin 4) :
      fderiv ℝ T x (sharp g x (standardBasis.coord i)) = sharp h (T x) (d.coord i) := by
    have hi := sharp_transport g h T hndg hndh hmap hiso x hx (d.coord i)
    rw [hcoord i] at hi
    exact hi
  have htarget : scalar h (T x) = contractionInBasis (loweredTensor h (T x)) (sharp h (T x)) d :=
    contractionInBasis_eq (loweredTensor h (T x)) (sharp h (T x)) standardBasis d
  rw [htarget]
  unfold scalar contractionInBasis
  apply Finset.sum_congr rfl
  intro p hp
  have ha : (fun k : Fin 4 => fderiv ℝ T x (standardBasis (p k))) = (fun k => d (p k)) :=
    funext (fun k => (hd (p k)).symm)
  have hb : (fun k : Fin 4 => fderiv ℝ T x (sharp g x (standardBasis.coord (p k)))) =
      (fun k => sharp h (T x) (d.coord (p k))) := funext (fun k => hsharp (p k))
  have hleft := (hlower (fun k => standardBasis (p k))).trans (congrArg (loweredTensor h (T x)) ha)
  have hright := (hlower (fun k => sharp g x (standardBasis.coord (p k)))).trans
    (congrArg (loweredTensor h (T x)) hb)
  rw [hleft, hright]

end SixBirdsQGGR.Continuum.C2LorentzScalarTransport
end
