import SixBirdsQGGR.Continuum.KerrAllChartLocalConnection
import SixBirdsQGGR.Continuum.KerrNativeConnectionVariation
import SixBirdsQGGR.Continuum.KerrNativeKoszulOverlap
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection

/-! P5219 SOURCE ONLY, original V2.C2.FAMILY. Actual all-chart coefficient
and native output variation, followed by actual global native operator
gluing and EF return. P5208 is an UNACCEPTED source dependency until root
qualification; no compiler/checker/generator/review or subagent run here.
No Riemann/naturality/extension/maximality conclusion is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrGlobalConnectionGluing
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrAllChartLocalConnection
variable (P : C2KerrCornerAttachment.Parameters)

noncomputable def lowerVector (a : Piece) (p : Sphere) (u : E4) (b d : Fin 4) : E4 :=
  fun e => firstKind P a p u e b d

noncomputable def coefficientCoordinates (a : Piece) (p : Sphere) (u : E4) (b d : Fin 4) : E4 :=
  (lowering P a p u).inverse (lowerVector P a p u b d)

theorem nativeCoefficient_coordinate_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (b d : Fin 4) :
    nativeCoefficient P a p u hu b d=
      allDerivativeEquiv P a p u hu (coefficientCoordinates P a p u b d) := by
  apply native_pairing_ext P (allParameter P a p u)
  intro Z
  obtain ⟨v,rfl⟩ := (allDerivativeEquiv P a p u hu).surjective Z
  rw [nativeCoefficient_pairing,metric_symmetric P _
    (allDerivativeEquiv P a p u hu (coefficientCoordinates P a p u b d)) _,lowering_pairing]
  change (∑ e,firstKind P a p u e b d*v e)=
    ∑ e,v e*lowering P a p u ((lowering P a p u).inverse (lowerVector P a p u b d)) e
  rw [(lowering_isInvertible P a p u hu).self_apply_inverse]
  apply Finset.sum_congr rfl
  intro e he
  change firstKind P a p u e b d*v e=v e*firstKind P a p u e b d
  ring

theorem firstKind_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (e b d : Fin 4) :
    ContDiffAt ℝ ω (fun v => firstKind P a p v e b d) u := by
  have H₁ : ContDiffAt ℝ ω (fun v => entry P a p v e d) u := (entry_analyticAt P a p u hu e d).contDiffAt
  have H₂ : ContDiffAt ℝ ω (fun v => entry P a p v e b) u := (entry_analyticAt P a p u hu e b).contDiffAt
  have H₃ : ContDiffAt ℝ ω (fun v => entry P a p v b d) u := (entry_analyticAt P a p u hu b d).contDiffAt
  have h₁ : ContDiffAt ℝ ω (fun v => fderiv ℝ (fun w => entry P a p w e d) v (coordinateVector b)) u :=
    (H₁.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
  have h₂ : ContDiffAt ℝ ω (fun v => fderiv ℝ (fun w => entry P a p w e b) v (coordinateVector d)) u :=
    (H₂.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
  have h₃ : ContDiffAt ℝ ω (fun v => fderiv ℝ (fun w => entry P a p w b d) v (coordinateVector e)) u :=
    (H₃.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
  exact ((h₁.add h₂).sub h₃).div_const 2

theorem coefficientCoordinates_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (b d : Fin 4) :
    ContDiffAt ℝ ω (fun v => coefficientCoordinates P a p v b d) u := by
  have hL : ContDiffAt ℝ ω (fun v => lowerVector P a p v b d) u :=
    contDiffAt_pi.mpr (fun e => firstKind_contDiffAt P a p u hu e b d)
  exact (inverse_lowering_contDiffAt P a p u hu).clm_apply hL

theorem coefficientCoordinates_analyticAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (b d : Fin 4) :
    AnalyticAt ℝ (fun v => coefficientCoordinates P a p v b d) u :=
  (coefficientCoordinates_contDiffAt P a p u hu b d).analyticAt

noncomputable def outputCoordinates (a : Piece) (p : Sphere) (U V : Field P) (u : E4) : E4 :=
  fderiv ℝ (C2KerrAllChartLocalConnection.pulled P a p V) u
      (C2KerrAllChartLocalConnection.pulled P a p U u)+
    ∑ b,∑ d,(C2KerrAllChartLocalConnection.pulled P a p U u b*
      C2KerrAllChartLocalConnection.pulled P a p V u d) • coefficientCoordinates P a p u b d

theorem localCovariant_coordinate_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P) :
    C2KerrAllChartLocalConnection.localCovariant P a p u hu U V=
      allDerivativeEquiv P a p u hu (outputCoordinates P a p U V u) := by
  dsimp only [C2KerrAllChartLocalConnection.localCovariant,C2KerrAllChartLocalConnection.correction,outputCoordinates]
  simp (config := {congrConsts := false}) only
    [map_add,map_sum,map_smul,nativeCoefficient_coordinate_return P a p u hu]

theorem pulled_contDiffAt_order (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (m : WithTop ℕ∞) (hm : m+1≤ ω) (V : Field P)
    (hV : ContMDiffAt ProductModel ProductModel.tangent m
      (fun z => (V z : TangentBundle ProductModel (Attached P))) (allParameter P a p u)) :
    ContDiffAt ℝ m (C2KerrAllChartLocalConnection.pulled P a p V) u := by
  have hi : (mfderiv CoordinateModel ProductModel (allParameter P a p) u).IsInvertible :=
    ⟨allDerivativeEquiv P a p u hu,rfl⟩
  have h := hV.mpullback_vectorField_preimage (allParameter_analyticAt P a p u hu) hi hm
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp h

/-- Precise all-chart order loss: no C1 assumption on the first slot is
needed even when n=0. Both inputs are actual native sections. -/
theorem outputCoordinates_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (n : ℕ) (U V : Field P)
    (hU : ContMDiffAt ProductModel ProductModel.tangent n
      (fun z => (U z : TangentBundle ProductModel (Attached P))) (allParameter P a p u))
    (hV : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun z => (V z : TangentBundle ProductModel (Attached P))) (allParameter P a p u)) :
    ContDiffAt ℝ n (outputCoordinates P a p U V) u := by
  have hU' := pulled_contDiffAt_order P a p u hu (n:WithTop ℕ∞) (by simp) U hU
  have hV' := pulled_contDiffAt_order P a p u hu ((n+1:ℕ):WithTop ℕ∞) (by simp) V hV
  have hVn : ContDiffAt ℝ n (C2KerrAllChartLocalConnection.pulled P a p V) u :=
    hV'.of_le (by exact_mod_cast Nat.le_succ n)
  have hD : ContDiffAt ℝ n (fun v =>
      fderiv ℝ (C2KerrAllChartLocalConnection.pulled P a p V) v
        (C2KerrAllChartLocalConnection.pulled P a p U v)) u :=
    (hV'.fderiv_right (m := (n:WithTop ℕ∞)) (by simp)).clm_apply hU'
  have hC : ContDiffAt ℝ n (fun v => ∑ b,∑ d,
      (C2KerrAllChartLocalConnection.pulled P a p U v b*
        C2KerrAllChartLocalConnection.pulled P a p V v d) • coefficientCoordinates P a p v b d) u := by
    apply ContDiffAt.sum
    intro b hb
    apply ContDiffAt.sum
    intro d hd
    exact ((contDiffAt_pi.mp hU' b).mul (contDiffAt_pi.mp hVn d)).smul
      ((coefficientCoordinates_contDiffAt P a p u hu b d).of_le (by simp))
  exact hD.add hC

/-- Actual inverse-chart pullback, globally defined as a native section;
only its genuine chart-source values are used as a local connection. -/
noncomputable def localNativeCovariant (a : Piece) (p : Sphere) (U V : Field P) : Field P :=
  VectorField.mpullback ProductModel CoordinateModel (allChart P a p) (outputCoordinates P a p U V)

theorem localNativeCovariant_center (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P) :
    localNativeCovariant P a p U V (allParameter P a p u)=
      C2KerrAllChartLocalConnection.localCovariant P a p u hu U V := by
  have hc : allChart P a p (allParameter P a p u)=u := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
  change (mfderiv ProductModel CoordinateModel (allChart P a p) (allParameter P a p u)).inverse
    (outputCoordinates P a p U V (allChart P a p (allParameter P a p u)))=_
  rw [allChart_derivative_return P a p u hu,ContinuousLinearMap.inverse_equiv,hc,
    localCovariant_coordinate_return P a p u hu U V]
  rfl

theorem localNativeCovariant_contMDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (n : ℕ) (U V : Field P)
    (hU : ContMDiffAt ProductModel ProductModel.tangent n
      (fun z => (U z : TangentBundle ProductModel (Attached P))) (allParameter P a p u))
    (hV : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun z => (V z : TangentBundle ProductModel (Attached P))) (allParameter P a p u)) :
    ContMDiffAt ProductModel ProductModel.tangent n
      (fun z => (localNativeCovariant P a p U V z : TangentBundle ProductModel (Attached P)))
      (allParameter P a p u) := by
  have hq : allParameter P a p u∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  have hc : allChart P a p (allParameter P a p u)=u := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
  have hi : (mfderiv ProductModel CoordinateModel (allChart P a p) (allParameter P a p u)).IsInvertible :=
    ⟨(allDerivativeEquiv P a p u hu).symm,(allChart_derivative_return P a p u hu).symm⟩
  have ho : ContMDiffAt CoordinateModel CoordinateModel.tangent n
      (fun v => (⟨v,outputCoordinates P a p U V v⟩ : TangentBundle CoordinateModel E4))
      (allChart P a p (allParameter P a p u)) := by
    rw [hc]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (outputCoordinates_contDiffAt P a p u hu n U V hU hV)
  exact ho.mpullback_vectorField_preimage (allChart_analyticAt P a p _ hq) hi (by simp)

theorem localCovariant_first_value (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U U' V : Field P)
    (hU : U (allParameter P a p u)=U' (allParameter P a p u)) :
    C2KerrAllChartLocalConnection.localCovariant P a p u hu U V=
      C2KerrAllChartLocalConnection.localCovariant P a p u hu U' V := by
  have hp : C2KerrAllChartLocalConnection.pulled P a p U u=
      C2KerrAllChartLocalConnection.pulled P a p U' u := by
    change (mfderiv CoordinateModel ProductModel (allParameter P a p) u).inverse
      (U (allParameter P a p u))=_
    rw [hU]
    rfl
  dsimp only [C2KerrAllChartLocalConnection.localCovariant]
  simp (config := {congrConsts := false}) only [hp]

/-- Strengthen overlap to an ARBITRARY first-slot field: its value can be
replaced by an earned C1 test extension. This is needed for the n=0 global
mapping law, rather than silently assuming first-slot C1. -/
theorem localCovariant_overlap_arbitrary_first (a b : Piece) (p q : Sphere) (u v : E4)
    (hu : u∈(allChart P a p).target) (hv : v∈(allChart P b q).target)
    (hsame : allParameter P b q v=allParameter P a p u) (U V : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) :
    C2KerrAllChartLocalConnection.localCovariant P a p u hu U V=
      C2KerrAllChartLocalConnection.localCovariant P b q v hv U V := by
  obtain ⟨T,hT,hTU⟩ := C2KerrAllChartLocalConnection.exists_native_C1_test P a p u hu
    (U (allParameter P a p u))
  calc
    _=C2KerrAllChartLocalConnection.localCovariant P a p u hu T V :=
      localCovariant_first_value P a p u hu U T V hTU.symm
    _=C2KerrAllChartLocalConnection.localCovariant P b q v hv T V :=
      C2KerrAllChartLocalConnection.localCovariant_overlap P a b p q u v hu hv hsame T V hT hV
    _=_ := localCovariant_first_value P b q v hv T U V (by rw [hsame]; exact hTU)

/-- Only actual chart DATA are chosen. This type does not carry a supplied
connection, overlap, regularity or any target endpoint. -/
noncomputable def representation (z : Attached P) :
    Σ a : Piece,Σ p : Sphere,{u : E4 // u∈(allChart P a p).target ∧ allParameter P a p u=z} :=
  Classical.choice (by
    obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
    exact ⟨⟨a,p,u,hu,hz⟩⟩)

/-- A concrete global ACTUAL native output section, obtained by choosing
one earned chart at each native point. Chart independence and regular
gluing are theorems below, not fields in this definition. -/
noncomputable def globalCovariant (U V : Field P) : Field P := fun z =>
  let R := representation P z
  C2KerrAllChartLocalConnection.localCovariant P R.1 R.2.1 R.2.2.1 R.2.2.2.1 U V

theorem globalCovariant_local_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) :
    globalCovariant P U V (allParameter P a p u)=
      C2KerrAllChartLocalConnection.localCovariant P a p u hu U V := by
  let R := representation P (allParameter P a p u)
  have hr : allParameter P R.1 R.2.1 R.2.2.1=allParameter P a p u := R.2.2.2.2
  change C2KerrAllChartLocalConnection.localCovariant P R.1 R.2.1 R.2.2.1 R.2.2.2.1 U V=_
  exact (localCovariant_overlap_arbitrary_first P a R.1 p R.2.1 u R.2.2.1
    hu R.2.2.2.1 hr U V hV).symm

theorem globalCovariant_native_return (a : Piece) (p : Sphere) (z : Attached P)
    (hz : z∈(allChart P a p).source) (U V : Field P) (hV : FieldC1At P V z) :
    globalCovariant P U V z=localNativeCovariant P a p U V z := by
  have hu := (allChart P a p).map_source hz
  have he : allParameter P a p (allChart P a p z)=z := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hz
  have hV' : FieldC1At P V (allParameter P a p (allChart P a p z)) := by rw [he]; exact hV
  have hg := globalCovariant_local_return P a p _ hu U V hV'
  have hl := localNativeCovariant_center P a p _ hu U V
  rw [he] at hg hl
  exact hg.trans hl.symm

/-- Genuine neighborhood equality of ACTUAL native sections, not merely
pointwise chosen-chart equality. Only V needs native C1 at the center. -/
theorem globalCovariant_eventuallyEq_local (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) :
    globalCovariant P U V=ᶠ[𝓝 (allParameter P a p u)]localNativeCovariant P a p U V := by
  have hq : allParameter P a p u∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  have hVn : ∀ᶠ z in 𝓝 (allParameter P a p u),FieldC1At P V z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hV
  filter_upwards [(allChart P a p).open_source.mem_nhds hq,hVn] with z hz hzV
  exact globalCovariant_native_return P a p z hz U V hzV

/-- Actual global OUTPUT SECTION regularity at EVERY native point and
every natural n INCLUDING n=0. This uses neighborhood section gluing. -/
theorem globalCovariant_contMDiffAt (z : Attached P) (n : ℕ) (U V : Field P)
    (hU : ContMDiffAt ProductModel ProductModel.tangent n
      (fun q => (U q : TangentBundle ProductModel (Attached P))) z)
    (hV : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun q => (V q : TangentBundle ProductModel (Attached P))) z) :
    ContMDiffAt ProductModel ProductModel.tangent n
      (fun q => (globalCovariant P U V q : TangentBundle ProductModel (Attached P))) z := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  have hV₁ : FieldC1At P V (allParameter P a p u) := hV.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hloc := localNativeCovariant_contMDiffAt P a p u hu n U V hU hV
  apply hloc.congr_of_eventuallyEq
  filter_upwards [globalCovariant_eventuallyEq_local P a p u hu U V hV₁] with q hq
  exact congrArg (fun Z : GlobalNative P q => (Z : TangentBundle ProductModel (Attached P))) hq

theorem globalCovariant_torsion (z : Attached P) (U V : Field P)
    (hU : FieldC1At P U z) (hV : FieldC1At P V z) :
    globalCovariant P U V z-globalCovariant P V U z=VectorField.mlieBracket ProductModel U V z := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu U V hV,globalCovariant_local_return P a p u hu V U hU]
  exact C2KerrAllChartLocalConnection.localCovariant_torsion P a p u hu U V hU hV

theorem globalCovariant_metric_compatible (z : Attached P) (U V W : Field P)
    (hV : FieldC1At P V z) (hW : FieldC1At P W z) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (fun q => metric P q (V q) (W q)) z (U z)=
      metric P z (globalCovariant P U V z) (W z)+metric P z (V z) (globalCovariant P U W z) := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu U V hV,globalCovariant_local_return P a p u hu U W hW]
  exact C2KerrAllChartLocalConnection.localCovariant_metric_compatible P a p u hu U V W hV hW

theorem globalCovariant_Koszul (z : Attached P) (U V W : Field P)
    (hU : FieldC1At P U z) (hV : FieldC1At P V z) (hW : FieldC1At P W z) :
    2*metric P z (globalCovariant P U V z) (W z)=C2KerrNativeKoszulOverlap.nativeKoszulRHS P z U V W := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu U V hV]
  exact C2KerrAllChartLocalConnection.localCovariant_Koszul P a p u hu U V W hU hV hW

theorem pulled_add (a : Piece) (p : Sphere) (U V : Field P) :
    C2KerrAllChartLocalConnection.pulled P a p (fun z => U z+V z)=
      fun u => C2KerrAllChartLocalConnection.pulled P a p U u+
        C2KerrAllChartLocalConnection.pulled P a p V u := by
  funext u
  dsimp only [C2KerrAllChartLocalConnection.pulled]
  simp (config := {congrConsts := false}) only [VectorField.mpullback,map_add]

theorem pulled_scale (a : Piece) (p : Sphere) (phi : Attached P → ℝ) (V : Field P) :
    C2KerrAllChartLocalConnection.pulled P a p (fun z => phi z • V z)=
      fun u => phi (allParameter P a p u) • C2KerrAllChartLocalConnection.pulled P a p V u := by
  funext u
  dsimp only [C2KerrAllChartLocalConnection.pulled]
  simp (config := {congrConsts := false}) only [VectorField.mpullback,map_smul]

theorem correction_add_left (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w z : E4) :
    C2KerrAllChartLocalConnection.correction P a p u hu (v+w) z=
      C2KerrAllChartLocalConnection.correction P a p u hu v z+
        C2KerrAllChartLocalConnection.correction P a p u hu w z := by
  dsimp only [C2KerrAllChartLocalConnection.correction]
  simp (config := {congrConsts := false}) only [Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]

theorem correction_scale_left (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (c : ℝ) (v w : E4) :
    C2KerrAllChartLocalConnection.correction P a p u hu (c • v) w=
      c • C2KerrAllChartLocalConnection.correction P a p u hu v w := by
  dsimp only [C2KerrAllChartLocalConnection.correction]
  simp (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul,
    Finset.smul_sum,smul_smul,mul_assoc]

theorem correction_add_right (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w z : E4) :
    C2KerrAllChartLocalConnection.correction P a p u hu v (w+z)=
      C2KerrAllChartLocalConnection.correction P a p u hu v w+
        C2KerrAllChartLocalConnection.correction P a p u hu v z := by
  dsimp only [C2KerrAllChartLocalConnection.correction]
  simp (config := {congrConsts := false}) only [Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]

theorem correction_scale_right (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (c : ℝ) (v w : E4) :
    C2KerrAllChartLocalConnection.correction P a p u hu v (c • w)=
      c • C2KerrAllChartLocalConnection.correction P a p u hu v w := by
  dsimp only [C2KerrAllChartLocalConnection.correction]
  simp (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  ring

theorem localCovariant_add_first (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U W V : Field P) :
    C2KerrAllChartLocalConnection.localCovariant P a p u hu (fun z => U z+W z) V=
      C2KerrAllChartLocalConnection.localCovariant P a p u hu U V+
        C2KerrAllChartLocalConnection.localCovariant P a p u hu W V := by
  dsimp only [C2KerrAllChartLocalConnection.localCovariant]
  simp (config := {congrConsts := false}) only [pulled_add,Pi.add_apply,map_add,correction_add_left]
  abel

theorem localCovariant_scale_first (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (phi : Attached P → ℝ) (U V : Field P) :
    C2KerrAllChartLocalConnection.localCovariant P a p u hu (fun z => phi z • U z) V=
      phi (allParameter P a p u) • C2KerrAllChartLocalConnection.localCovariant P a p u hu U V := by
  dsimp only [C2KerrAllChartLocalConnection.localCovariant]
  simp (config := {congrConsts := false}) only [pulled_scale,map_smul,correction_scale_left,smul_add]

theorem localCovariant_add_second (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V W : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) (hW : FieldC1At P W (allParameter P a p u)) :
    C2KerrAllChartLocalConnection.localCovariant P a p u hu U (fun z => V z+W z)=
      C2KerrAllChartLocalConnection.localCovariant P a p u hu U V+
        C2KerrAllChartLocalConnection.localCovariant P a p u hu U W := by
  have hv := C2KerrAllChartLocalConnection.pulled_differentiableAt P a p u hu V hV
  have hw := C2KerrAllChartLocalConnection.pulled_differentiableAt P a p u hu W hW
  dsimp only [C2KerrAllChartLocalConnection.localCovariant]
  simp (config := {congrConsts := false}) only [pulled_add]
  rw [fderiv_fun_add hv hw]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,map_add,correction_add_right]
  abel

theorem localCovariant_Leibniz (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (phi : Attached P → ℝ) (U V : Field P)
    (hphi : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) phi (allParameter P a p u))
    (hV : FieldC1At P V (allParameter P a p u)) :
    C2KerrAllChartLocalConnection.localCovariant P a p u hu U (fun z => phi z • V z)=
      phi (allParameter P a p u) • C2KerrAllChartLocalConnection.localCovariant P a p u hu U V+
      (mfderiv ProductModel 𝓘(ℝ,ℝ) phi (allParameter P a p u) (U (allParameter P a p u))) •
        V (allParameter P a p u) := by
  have hv := C2KerrAllChartLocalConnection.pulled_differentiableAt P a p u hu V hV
  have hp : DifferentiableAt ℝ (phi ∘ allParameter P a p) u :=
    mdifferentiableAt_iff_differentiableAt.mp
      (hphi.comp u ((allParameter_analyticAt P a p u hu).mdifferentiableAt (by simp)))
  dsimp only [C2KerrAllChartLocalConnection.localCovariant]
  simp (config := {congrConsts := false}) only [pulled_scale]
  have hprod := fderiv_fun_smul hp hv
  change fderiv ℝ (fun v : E4 => phi (allParameter P a p v) •
    C2KerrAllChartLocalConnection.pulled P a p V v) u=_ at hprod
  rw [hprod]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,map_add,map_smul,correction_scale_right,smul_add,Function.comp_apply]
  rw [C2KerrAllChartLocalConnection.scalar_fderiv_return P a p u hu phi U hphi,
    C2KerrAllChartLocalConnection.pushed_pulled]
  abel

theorem globalCovariant_first_value (z : Attached P) (U U' V : Field P)
    (hU : U z=U' z) (hV : FieldC1At P V z) :
    globalCovariant P U V z=globalCovariant P U' V z := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu U V hV,globalCovariant_local_return P a p u hu U' V hV]
  exact localCovariant_first_value P a p u hu U U' V hU

/-- Tensorial first slot: scalar phi is completely arbitrary. -/
theorem globalCovariant_scale_first (z : Attached P) (phi : Attached P → ℝ) (U V : Field P)
    (hV : FieldC1At P V z) :
    globalCovariant P (fun q => phi q • U q) V z=phi z • globalCovariant P U V z := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu _ V hV,globalCovariant_local_return P a p u hu U V hV]
  exact localCovariant_scale_first P a p u hu phi U V

theorem globalCovariant_add_first (z : Attached P) (U W V : Field P) (hV : FieldC1At P V z) :
    globalCovariant P (fun q => U q+W q) V z=globalCovariant P U V z+globalCovariant P W V z := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu _ V hV,
    globalCovariant_local_return P a p u hu U V hV,globalCovariant_local_return P a p u hu W V hV]
  exact localCovariant_add_first P a p u hu U W V

theorem globalCovariant_add_second (z : Attached P) (U V W : Field P)
    (hV : FieldC1At P V z) (hW : FieldC1At P W z) :
    globalCovariant P U (fun q => V q+W q) z=globalCovariant P U V z+globalCovariant P U W z := by
  have hVW : FieldC1At P (fun q => V q+W q) z := hV.add_section hW
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu U _ hVW,
    globalCovariant_local_return P a p u hu U V hV,globalCovariant_local_return P a p u hu U W hW]
  exact localCovariant_add_second P a p u hu U V W hV hW

/-- Genuine global native Leibniz law on native C1 scalar/field inputs;
the product-section regularity required by chart independence is EARNED. -/
theorem globalCovariant_Leibniz (z : Attached P) (phi : Attached P → ℝ) (U V : Field P)
    (hphi : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) 1 phi z) (hV : FieldC1At P V z) :
    globalCovariant P U (fun q => phi q • V q) z=phi z • globalCovariant P U V z+
      (mfderiv ProductModel 𝓘(ℝ,ℝ) phi z (U z)) • V z := by
  have hphiV : FieldC1At P (fun q => phi q • V q) z := hphi.smul_section hV
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  subst z
  rw [globalCovariant_local_return P a p u hu U _ hphiV,globalCovariant_local_return P a p u hu U V hV]
  exact localCovariant_Leibniz P a p u hu phi U V (hphi.mdifferentiableAt (by norm_num)) hV

theorem globalCovariant_smul_second (z : Attached P) (c : ℝ) (U V : Field P)
    (hV : FieldC1At P V z) :
    globalCovariant P U (fun q => c • V q) z=c • globalCovariant P U V z := by
  have h := globalCovariant_Leibniz P z (fun _ => c) U V contMDiffAt_const hV
  simpa (config := {congrConsts := false}) only [mfderiv_const,ContinuousLinearMap.zero_apply,zero_smul,add_zero] using h

theorem globalCovariant_EF_return_C1 (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P)
    (hU : FieldC1At P U (attachedEuler P c x)) (hV : FieldC1At P V (attachedEuler P c x)) :
    globalCovariant P U V (attachedEuler P c x)=
      C2KerrNativeLocalConnection.localCovariant P c x hx hθ U V := by
  apply native_pairing_ext P (attachedEuler P c x)
  intro Z
  obtain ⟨W,hW,hWZ⟩ := C2KerrNativeKoszulOverlap.exists_native_C1_test P c x hx hθ Z
  have h₁ := globalCovariant_Koszul P (attachedEuler P c x) U V W hU hV hW
  have h₂ := C2KerrNativeKoszulOverlap.localCovariant_Koszul P c x hx hθ U V W hU hV hW
  rw [hWZ] at h₁ h₂
  linarith

theorem EF_localCovariant_first_value (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U U' V : Field P)
    (hU : U (attachedEuler P c x)=U' (attachedEuler P c x)) :
    C2KerrNativeLocalConnection.localCovariant P c x hx hθ U V=
      C2KerrNativeLocalConnection.localCovariant P c x hx hθ U' V := by
  have hp : C2KerrNativeLocalConnection.pulled P c U x=C2KerrNativeLocalConnection.pulled P c U' x := by
    change (mfderiv CoordinateModel NativeModel (attachedEuler P c) x).inverse
      (U (attachedEuler P c x))=_
    rw [hU]
    rfl
  simp (config := {congrConsts := false}) only [C2KerrNativeLocalConnection.localCovariant,hp]

/-- Actual EF identification, for an ARBITRARY first field, with the
same physical parameters, every regular nonpolar real radius and every
native tangent. No coordinate coefficient identification is a premise. -/
theorem globalCovariant_EF_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) :
    globalCovariant P U V (attachedEuler P c x)=
      C2KerrNativeLocalConnection.localCovariant P c x hx hθ U V := by
  obtain ⟨T,hT,hTU⟩ := C2KerrNativeKoszulOverlap.exists_native_C1_test P c x hx hθ
    (U (attachedEuler P c x))
  calc
    _=globalCovariant P T V (attachedEuler P c x) :=
      globalCovariant_first_value P _ U T V hTU.symm hV
    _=C2KerrNativeLocalConnection.localCovariant P c x hx hθ T V :=
      globalCovariant_EF_return_C1 P c x hx hθ T V hT hV
    _=_ := EF_localCovariant_first_value P c x hx hθ T U V hTU

/-- Preserve the FIXED-anchor native EF neighborhood needed for curvature:
the same global native output agrees with the existing actual local native
EF section on a genuine neighborhood, not only at each moving center. -/
theorem globalCovariant_eventuallyEq_EF (c : Chart) (x₀ : E4)
    (hx₀ : x₀∈eulerRegularSet P) (hθ₀ : Real.sin (x₀ 2)≠0) (U V : Field P)
    (hV : FieldC1At P V (attachedEuler P c x₀)) :
    globalCovariant P U V=ᶠ[𝓝 (attachedEuler P c x₀)]
      C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ U V := by
  have hVn : ∀ᶠ z in 𝓝 (attachedEuler P c x₀),FieldC1At P V z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hV
  filter_upwards [C2KerrNativeLocalConnection.localNative_domain_eventually P c x₀ hx₀ hθ₀,hVn]
    with z hz hzV
  generalize hy : attachedEulerInverse P c x₀ hθ₀ z=y at *
  change y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z at hz
  rcases hz with ⟨hyr,hyθ,hfy⟩
  subst z
  have hlocal : C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ U V (attachedEuler P c y)=
      C2KerrNativeLocalConnection.localCovariant P c y hyr hyθ U V := by
    let q := attachedEulerInverse P c x₀ hθ₀ (attachedEuler P c y)
    have hq : q=y := hy
    have hqr : q∈eulerRegularSet P := by rw [hq]; exact hyr
    have hqt : Real.sin (q 2)≠0 := by rw [hq]; exact hyθ
    have hs : (⟨q,hqr,hqt⟩ : {r : E4 // r∈eulerRegularSet P ∧ Real.sin (r 2)≠0})=
        ⟨y,hyr,hyθ⟩ := Subtype.ext hq
    have hv := congrArg (fun r : {r : E4 // r∈eulerRegularSet P ∧ Real.sin (r 2)≠0} =>
      (C2KerrNativeLocalConnection.localCovariant P c r.1 r.2.1 r.2.2 U V : E2 × E2)) hs
    simp (config := {congrConsts := false}) only [C2KerrNativeLocalConnection.localNativeCovariant,hy]
    simp (config := {congrConsts := false}) [hyr,hyθ]
    exact hv
  rw [hlocal]
  exact globalCovariant_EF_return P c y hyr hyθ U V hzV

end SixBirdsQGGR.Continuum.C2KerrGlobalConnectionGluing
end
