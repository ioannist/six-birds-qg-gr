import SixBirdsQGGR.Continuum.ActualResponseConfinement
import SixBirdsQGGR.Continuum.ActualNativeStrongFamily
import SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
import SixBirdsQGGR.Continuum.ActualConstraintBrackets
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import SixBirdsQGGR.Continuum.ActualCoefficientBrick
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open SixBirdsQGGR.Continuum.ActualConstraintBrackets
open SixBirdsQGGR.Continuum.ActualUniformConstraintDefect
open SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
open SixBirdsQGGR.Continuum.ActualResponseConfinement
noncomputable section

/- Frozen input: FixedVectorDifferentialBound.lean -/

/-! P6586 SOURCE ONLY. The fixed-vector observation order and constant are
DERIVED from the ACTUAL primitive/outer/Finsupp grammar on the original brick.
No target differential bound, native separability, norm on F or unit-ball
operator estimate is supplied. ROOT alone compiles/qualifies. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FixedVectorDifferentialBound
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open UniformNonlinearShellRate ActualWeightedCoefficient

private def atomGraph (p : Atom) (ub : F × p.B) : p.Y × FiniteJet p.order :=
  (p.base ub.2,jetAlong p.point p.order ub.1 ub.2)

private theorem atomGraph_continuous (p : Atom) : Continuous (atomGraph p) :=
  (p.base.continuous.comp continuous_snd).prodMk
    (continuous_eval.comp
      (((jetAlong p.point p.order).continuous.comp continuous_fst).prodMk continuous_snd))

private theorem jetAlong_point_bound (p : Atom) (h : F) (b : p.B) :
    ‖jetAt p.order h (p.point b)‖ ≤ UniformNonlinearShellRate.p p.order h := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (J p.order h))).mpr
  intro i
  exact (derivative_global_bound i.val h (p.point b)).trans
    (derivativeObservation_le_p h i.val p.order (by omega))

/-- Primitive weights remain the original L1 weights, including rough native
region indicators. No differentiation of the weight or region boundary. -/
theorem atom_uniform_bound (p0 : Atom) (B : Set F) (hB : IsCompact B)
    (ha : ∀ u ∈ B, p0.Admit u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : F) (hu : u ∈ B), ∀ h : F,
      |p0.differential u (ha u hu) h| ≤ C*UniformNonlinearShellRate.p p0.order h := by
  let K := atomGraph p0 '' (B ×ˢ (Set.univ : Set p0.B))
  have hK : IsCompact K := (hB.prod isCompact_univ).image (atomGraph_continuous p0)
  have hKO : K ⊆ p0.locus := by
    rintro q ⟨⟨u,b⟩,⟨hu,hb⟩,rfl⟩
    exact ha u hu b
  have hd : ContinuousOn (fderiv ℝ p0.density) K :=
    (p0.smooth_density.continuousOn_fderiv_of_isOpen p0.open_locus (by simp (config := {congrConsts := false}))).mono hKO
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ p0.density) hd
  let D0 := max D 0
  let W := ∫ b, ‖p0.weight b‖ ∂p0.measure
  have hD0 : 0 ≤ D0 := le_max_right _ _
  have hW : 0 ≤ W := integral_nonneg (fun b => norm_nonneg _)
  refine ⟨W*D0,mul_nonneg hW hD0,?_⟩
  intro u hu h
  have hgraph : Continuous (fun b => (p0.base b,jetAt p0.order u (p0.point b))) :=
    p0.base.continuous.prodMk (jetAlong p0.point p0.order u).continuous
  have hFD : Continuous (fun b => fderiv ℝ p0.density (p0.base b,jetAt p0.order u (p0.point b))) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    exact ((p0.smooth_density.continuousOn_fderiv_of_isOpen p0.open_locus (by simp (config := {congrConsts := false}))).continuousAt
      (p0.open_locus.mem_nhds (ha u hu b))).comp
        (f := fun b : p0.B => (p0.base b,jetAt p0.order u (p0.point b))) hgraph.continuousAt
  let v : C(p0.B,ℝ) :=
    ⟨fun b => fderiv ℝ p0.density (p0.base b,jetAt p0.order u (p0.point b))
      (0,jetAt p0.order h (p0.point b)),
      hFD.clm_apply (continuous_const.prodMk (jetAlong p0.point p0.order h).continuous)⟩
  have hv : ‖v‖ ≤ D0*UniformNonlinearShellRate.p p0.order h := by
    have hp : 0 ≤ UniformNonlinearShellRate.p p0.order h := norm_nonneg (J p0.order h)
    apply (ContinuousMap.norm_le v (mul_nonneg hD0 hp)).mpr
    intro b
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    have hnorm : ‖fderiv ℝ p0.density (p0.base b,jetAt p0.order u (p0.point b))‖ ≤ D0 :=
      (hD _ ⟨(u,b),⟨hu,Set.mem_univ b⟩,rfl⟩).trans (le_max_left _ _)
    simpa (config := {congrConsts := false}) only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
      mul_le_mul hnorm (jetAlong_point_bound p0 h b) (norm_nonneg _) hD0
  have hi := Primitive.weighted_integral_bound p0.measure p0.weight p0.integrable v
  have he : p0.differential u (ha u hu) h = ∫ b, p0.weight b • v b ∂p0.measure := by
    delta Atom.differential
    rw [Primitive.primitiveDifferential_apply]
    dsimp only [Primitive.graph]
    simp (config := {congrConsts := false}) only [zero_add,jetAlong_apply]
    rfl
  rw [he,← Real.norm_eq_abs]
  exact hi.trans ((mul_le_mul_of_nonneg_left hv hW).trans_eq (by ring))

/-- Finite outer gradients are bounded on the compact actual atom-value
image; this does not assume a differential estimate on the whole F. -/
theorem expr_uniform_bound (e : Expr) (B : Set F) (hB : IsCompact B)
    (ha : ∀ u ∈ B, e.Admit u) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : F) (hu : u ∈ B), ∀ h : F,
      |e.differential u (ha u hu) h| ≤ C*UniformNonlinearShellRate.p m h := by
  have hac : ∀ i : e.I, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : F) (hu : u ∈ B), ∀ h : F,
      |(e.atoms i).differential u ((ha u hu).1 i) h| ≤
        C*UniformNonlinearShellRate.p (e.atoms i).order h := by
    intro i
    exact atom_uniform_bound (e.atoms i) B hB (fun u hu => (ha u hu).1 i)
  choose C hC hCb using hac
  let m : ℕ := ∑ i : e.I, (e.atoms i).order
  let C0 : ℝ := ∑ i : e.I, C i
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg (fun i hi => hC i)
  have hvalues : ContinuousOn e.values B := by
    apply continuousOn_pi.mpr
    intro i u hu
    exact ((e.atoms i).continuousAt_eval u ((ha u hu).1 i)).continuousWithinAt
  have hK := hB.image_of_continuousOn hvalues
  have hKO : e.values '' B ⊆ e.outerLocus := by
    rintro q ⟨u,hu,rfl⟩
    exact (ha u hu).2
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ e.outer)
    ((e.smooth_outer.continuousOn_fderiv_of_isOpen e.open_outerLocus (by simp (config := {congrConsts := false}))).mono hKO)
  let D0 := max D 0
  have hD0 : 0 ≤ D0 := le_max_right _ _
  refine ⟨m,D0*C0,mul_nonneg hD0 hC0,?_⟩
  intro u hu h
  have hgrad : ‖fderiv ℝ e.outer (e.values u)‖ ≤ D0 :=
    (hD _ ⟨u,hu,rfl⟩).trans (le_max_left _ _)
  have hv : ‖(fun i : e.I => (e.atoms i).differential u ((ha u hu).1 i) h)‖ ≤
      C0*UniformNonlinearShellRate.p m h := by
    have hp : 0 ≤ UniformNonlinearShellRate.p m h := norm_nonneg (J m h)
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hp)).mpr
    intro i
    have hoi : (e.atoms i).order ≤ m := Finset.single_le_sum
      (f := fun j : e.I => (e.atoms j).order)
      (fun j hj => Nat.zero_le ((e.atoms j).order)) (Finset.mem_univ i)
    have hci : C i ≤ C0 := Finset.single_le_sum (fun j hj => hC j) (Finset.mem_univ i)
    exact (hCb i u hu h).trans (mul_le_mul hci (p_mono h hoi) (norm_nonneg (J (e.atoms i).order h)) hC0)
  change ‖fderiv ℝ e.outer (e.values u)
    (fun i => (e.atoms i).differential u ((ha u hu).1 i) h)‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul hgrad hv (norm_nonneg _) hD0).trans_eq (by ring))

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

theorem eligible_uniform_bound (e : Eligible c hepsilon) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Coefficients c modes epsilon, ∀ h : F,
      |e.val.differential (S c modes hepsilon a) (e.property a) h| ≤ C*p m h := by
  have ha : ∀ u ∈ BrickImage c modes hepsilon, e.val.Admit u := by
    rintro u ⟨a,rfl⟩
    exact e.property a
  obtain ⟨m,C,hC,hbound⟩ := expr_uniform_bound e.val (BrickImage c modes hepsilon)
    (actualBrickImage_isCompact c modes hepsilon) ha
  exact ⟨m,C,hC,fun a h => hbound _ ⟨a,rfl⟩ h⟩

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
local instance realSpace : NormedSpace ℝ V := NormedSpace.complexToReal

/-- The ORIGINAL fixed Expr/Finsupp vector, with arbitrary constant vectors
in the ENTIRE native K at the actual application. m and C depend on σ. -/
theorem fixed_vector_uniform_differential (σ : Coeff c hepsilon V) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Coefficients c modes epsilon, ∀ h : F,
      ‖differential c hepsilon V σ a h‖ ≤ C*p m h := by
  have he : ∀ i : σ.support, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : Coefficients c modes epsilon, ∀ h : F,
        |i.val.val.differential (S c modes hepsilon a) (i.val.property a) h| ≤ C*p m h :=
    fun i => eligible_uniform_bound c hepsilon i.val
  choose m C hC hbound using he
  let M : ℕ := ∑ i : σ.support, m i
  let B : ℝ := ∑ i : σ.support, C i*‖σ i.val‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i hi => mul_nonneg (hC i) (norm_nonneg _))
  refine ⟨M,B,hB,?_⟩
  intro a h
  have hm (i : σ.support) : m i ≤ M :=
    Finset.single_le_sum (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
  delta differential
  rw [Finsupp.sum]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  apply (norm_sum_le _ _).trans
  rw [← Finset.sum_coe_sort σ.support]
  calc
    _ ≤ ∑ i : σ.support, (C i*‖σ i.val‖)*p M h := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs]
      have hb := (hbound i a h).trans (mul_le_mul_of_nonneg_left (p_mono h (hm i)) (hC i))
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)
    _ = B*p M h := by rw [Finset.sum_mul]

end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FixedVectorDifferentialBound

end

/- Frozen input: FiniteConstraintBox.lean -/

/-! P6584 SOURCE ONLY. Original positive finite product boxes have full
relative support and the ambient interior is dense in the closed box.
No boundary-tangency or derivative premise is supplied. ROOT alone compiles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FiniteConstraintBox
variable {J : Type*} [Fintype J] (r : J → ℝ) (hr : ∀ j, 0 < r j)

abbrev Parameter := J → ℝ
abbrev Box := (j : J) → ActualCoefficientBrick.Interval (r j)

def coordinates (b : Box r) : Parameter (J:=J) := fun j => (b j).val

def ambientBox : Set (Parameter (J:=J)) := Set.pi univ (fun j => Icc (-r j) (r j))

theorem coordinates_continuous : Continuous (coordinates r) :=
  continuous_pi (fun j => continuous_subtype_val.comp (continuous_apply j))

theorem coordinates_mem (b : Box r) : coordinates r b ∈ ambientBox r :=
  fun j _ => (b j).property

def ofAmbient (a : Parameter (J:=J)) (ha : a ∈ ambientBox r) : Box r :=
  fun j => ⟨a j,ha j (mem_univ _)⟩

theorem coordinates_ofAmbient (a : Parameter (J:=J)) (ha : a ∈ ambientBox r) :
    coordinates r (ofAmbient r a ha) = a := rfl

theorem ambientBox_closed : IsClosed (ambientBox r) :=
  isClosed_set_pi (fun _ _ => isClosed_Icc)

theorem ambientBox_convex : Convex ℝ (ambientBox r) :=
  convex_pi (fun _ _ => convex_Icc _ _)

include hr in
theorem zero_interior : (0 : Parameter (J:=J)) ∈ interior (ambientBox r) := by
  rw [ambientBox,interior_pi_set (Set.toFinite univ)]
  intro j _
  change (0 : ℝ) ∈ interior (Icc (-r j) (r j))
  rw [interior_Icc]
  exact ⟨by linarith [hr j],hr j⟩

include hr in
/-- Every boundary point is approached from genuine ambient interior,
including simultaneous endpoints. This earns full normal derivatives. -/
theorem closure_interior : closure (interior (ambientBox r)) = ambientBox r := by
  rw [(ambientBox_convex r).closure_interior_eq_closure_of_nonempty_interior ⟨0,zero_interior r hr⟩,
    (ambientBox_closed r).closure_eq]

def measure : Measure (Box r) :=
  Measure.pi (fun j => ActualCoefficientBrick.intervalProbability (r j))

local instance intervalProbability (j : J) :
    IsProbabilityMeasure (ActualCoefficientBrick.intervalProbability (r j)) :=
  ActualCoefficientBrick.intervalProbability_isProbability _ (hr j)
local instance intervalOpenPos (j : J) :
    (ActualCoefficientBrick.intervalProbability (r j)).IsOpenPosMeasure :=
  ActualCoefficientBrick.intervalProbability_isOpenPos _ (hr j)

include hr in
theorem measure_probability : IsProbabilityMeasure (measure r) := by
  letI : ∀ j : J, IsProbabilityMeasure (ActualCoefficientBrick.intervalProbability (r j)) :=
    fun j => ActualCoefficientBrick.intervalProbability_isProbability _ (hr j)
  unfold measure
  infer_instance

include hr in
theorem measure_openPos : (measure r).IsOpenPosMeasure := by
  letI : ∀ j : J, IsProbabilityMeasure (ActualCoefficientBrick.intervalProbability (r j)) :=
    fun j => ActualCoefficientBrick.intervalProbability_isProbability _ (hr j)
  letI : ∀ j : J, (ActualCoefficientBrick.intervalProbability (r j)).IsOpenPosMeasure :=
    fun j => ActualCoefficientBrick.intervalProbability_isOpenPos _ (hr j)
  unfold measure
  infer_instance

/-- Primitive local regularity only: an honest function smooth on SOME
open neighborhood of the unchanged closed box. No L2/descent/domain
conclusion is part of this predicate. -/
def NearSmooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Parameter (J:=J) → V) : Prop :=
  ∃ U : Set (Parameter (J:=J)), IsOpen U ∧ ambientBox r ⊆ U ∧ ContDiffOn ℝ ∞ f U

namespace NearSmooth
variable {r} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : Parameter (J:=J) → V}

theorem const (v : V) : NearSmooth r (fun _ => v) :=
  ⟨univ,isOpen_univ,subset_univ _,contDiffOn_const⟩

theorem add (hf : NearSmooth r f) (hg : NearSmooth r g) : NearSmooth r (f+g) := by
  obtain ⟨U,hU,hBU,hf⟩ := hf
  obtain ⟨V,hV,hBV,hg⟩ := hg
  exact ⟨U∩V,hU.inter hV,fun a ha => ⟨hBU ha,hBV ha⟩,
    (hf.mono inter_subset_left).add (hg.mono inter_subset_right)⟩

theorem finset_sum {A : Type*} (s : Finset A) (q : A → Parameter (J:=J) → V)
    (hq : ∀ a ∈ s, NearSmooth r (q a)) : NearSmooth r (fun b => ∑ a ∈ s, q a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa (config := {congrConsts := false}) only [Finset.sum_empty] using (NearSmooth.const (r:=r) (0:V))
  | @insert a s ha ih =>
    simpa (config := {congrConsts := false}) only [Finset.sum_insert ha] using
      (hq a (Finset.mem_insert_self _ _)).add
        (ih (fun b hb => hq b (Finset.mem_insert_of_mem hb)))

theorem clm (hf : NearSmooth r f) (L : V →L[ℝ] W) : NearSmooth r (fun a => L (f a)) := by
  obtain ⟨U,hU,hBU,hf⟩ := hf
  exact ⟨U,hU,hBU,L.contDiff.comp_contDiffOn hf⟩

theorem contDiffAt (hf : NearSmooth r f) {a : Parameter (J:=J)} (ha : a ∈ ambientBox r) :
    ContDiffAt ℝ ∞ f a := by
  obtain ⟨U,hU,hBU,hf⟩ := hf
  exact hf.contDiffAt (hU.mem_nhds (hBU ha))

theorem restriction_continuous (hf : NearSmooth r f) :
    Continuous (fun b : Box r => f (coordinates r b)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  exact (hf.contDiffAt (coordinates_mem r b)).continuousAt.comp (coordinates_continuous r).continuousAt

theorem fderiv_continuousOn (hf : NearSmooth r f) :
    ContinuousOn (fderiv ℝ f) (ambientBox r) := by
  obtain ⟨U,hU,hBU,hf⟩ := hf
  exact (hf.continuousOn_fderiv_of_isOpen hU (by simp (config := {congrConsts := false}))).mono hBU

include hr in
/-- If a profile vanishes on the closed box then ALL of its first
derivative vanishes there, not just tangent derivatives. -/
theorem fderiv_eq_zero_on_box (hf : NearSmooth r f)
    (hz : ∀ a ∈ ambientBox r, f a = 0) :
    ∀ a ∈ ambientBox r, fderiv ℝ f a = 0 := by
  have hi : EqOn (fderiv ℝ f) (fun _ => 0) (interior (ambientBox r)) := by
    intro a ha
    have he : f =ᶠ[𝓝 a] (fun _ => (0:V)) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds ha)
        (fun b hb => hz b (interior_subset hb))
    simpa (config := {congrConsts := false}) only [fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)
  have hc : ambientBox r ⊆ closure (interior (ambientBox r)) := by
    rw [FiniteConstraintBox.closure_interior r hr]
  exact hi.of_subset_closure hf.fderiv_continuousOn continuousOn_const interior_subset hc
end NearSmooth
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FiniteConstraintBox
end



/- Frozen input: ActualFiniteResponseBrackets.lean -/

/-! P6580 source only. Exact actual density/Fourier return for every
finite subset. No full-F derivative realization is postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteResponseBrackets
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.ActualNativeFields
open ActualSmoothConstraintAdmission.SpectralStages
open ActualRegulatorCylinder ActualMixedJetReturn ActualPeriodicBracketReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

def responseCoordinates (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (h : F) : I → ℝ :=
  fun j => ∫ x : Cube, scalarMode (modes j.val) x.val *
    responseField X.order X.density (S c modes hepsilon a) h x.val (modes j.val).component ∂cubeMeasure

theorem response_continuous (X : Generator c hepsilon) (a : Coefficients c modes epsilon) (h : F) :
    Continuous (fun x : Cube => responseField X.order X.density (S c modes hepsilon a) h x.val) := by
  have hgraph : Continuous (fun x : Cube => (x.val,jetAt X.order (S c modes hepsilon a) x.val)) :=
    cubePoint.continuous.prodMk (jetAlong cubePoint X.order (S c modes hepsilon a)).continuous
  have hD : Continuous (fun x : Cube => fderiv ℝ X.density
      (x.val,jetAt X.order (S c modes hepsilon a) x.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((X.smooth_density.continuousOn_fderiv_of_isOpen X.open_locus (by simp (config := {congrConsts := false}))).continuousAt
      (X.open_locus.mem_nhds (X.admitted a x.val))).comp
        (f := fun x : Cube => (x.val,jetAt X.order (S c modes hepsilon a) x.val)) hgraph.continuousAt
  exact hD.clm_apply (continuous_const.prodMk (jetAlong cubePoint X.order h).continuous)

private theorem actual_cube_integrable (f : Cube → ℝ) (hf : Continuous f) :
    Integrable f cubeMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem responseCoordinates_sub (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (h k : F) :
    responseCoordinates c hepsilon I X a (h-k) =
      responseCoordinates c hepsilon I X a h-responseCoordinates c hepsilon I X a k := by
  funext j
  have hh := actual_cube_integrable _ ((modeWeight j.val).continuous.mul
    ((continuous_apply (modes j.val).component).comp (response_continuous c hepsilon X a h)))
  have hk := actual_cube_integrable _ ((modeWeight j.val).continuous.mul
    ((continuous_apply (modes j.val).component).comp (response_continuous c hepsilon X a k)))
  change Integrable (fun x : Cube => scalarMode (modes j.val) x.val *
    responseField X.order X.density (S c modes hepsilon a) h x.val (modes j.val).component) cubeMeasure at hh
  change Integrable (fun x : Cube => scalarMode (modes j.val) x.val *
    responseField X.order X.density (S c modes hepsilon a) k x.val (modes j.val).component) cubeMeasure at hk
  simp (config := {congrConsts := false}) only [responseCoordinates,Pi.sub_apply]
  rw [← integral_sub hh hk]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    have hj : jetAt X.order (h-k) x.val = jetAt X.order h x.val-jetAt X.order k x.val := by
      change (jetAlong cubePoint X.order (h-k)) x = _
      rw [map_sub]
      rfl
    simp (config := {congrConsts := false}) only [responseField,hj]
    congr 1
    rw [show ((0 : SmoothTangent.Source),jetAt X.order h x.val-jetAt X.order k x.val) =
      (0,jetAt X.order h x.val)-(0,jetAt X.order k x.val) by simp (config := {congrConsts := false})]
    simp (config := {congrConsts := false}) only [map_sub,Pi.sub_apply,mul_sub])

theorem coefficientResponse_coordinates (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (h : F) :
    coefficientResponse c hepsilon I X a h =
      synthesis I (responseCoordinates c hepsilon I X (restrictCoefficient c modes hepsilon I a) h) := by
  apply congrArg (synthesis I)
  funext j
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [finiteProjection_S,componentDensity_fderiv]
  · rfl
  · exact X.admitted _ x.val

theorem coefficient_cube (j : ℕ) (h : F) :
    (∫ x : Cube, scalarMode (modes j) x.val * h.val x.val (modes j).component ∂cubeMeasure) =
      coefficient (modes j) h := by
  have he := fourierAtom_eval (modes j) h
  conv_lhs at he =>
    delta Atom.eval fourierAtom Primitive.primitive Primitive.graph
    simp (config := {congrConsts := false}) only [zero_add,jetAlong_apply,one_smul,ContinuousMap.coe_mk,cubePoint]
  change (∫ x : Cube, h.val x.val (modes j).component * scalarMode (modes j) x.val ∂cubeMeasure) = _ at he
  simpa (config := {congrConsts := false}) only [mul_comm] using he

theorem finiteVelocity_actual (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) :
    finiteVelocity c hepsilon I X (finiteCoefficientMap I (S c modes hepsilon a)) =
      finiteCoefficientMap I (X.field (restrictCoefficient c modes hepsilon I a)) := by
  funext j
  delta finiteVelocity
  rw [synthesis_coordinates,finiteProjection_S]
  change Eligible.eval c hepsilon (coefficientExpression c hepsilon X j.val)
    (S c modes hepsilon (restrictCoefficient c modes hepsilon I a)) = _
  exact coefficientExpression_return c hepsilon X j.val _

theorem coordinates_synthesis (I : Finset ℕ) (b : I → ℝ) :
    finiteCoefficientMap I (synthesis I b) = b := by
  funext j
  change coefficientCLM (modes j.val) (synthesis I b) = b j
  rw [synthesis_apply,map_sum]
  simp (config := {congrConsts := false}) only [map_smul,smul_eq_mul]
  change (∑ i : I, b i * coefficient (modes j.val) (txMode (modes i.val))) = b j
  simp_rw (config := {congrConsts := false}) [enumeration_orthogonality]
  simp (config := {congrConsts := false}) [Subtype.val_inj]

theorem finiteDerivative_coordinates (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (d : I → ℝ) :
    finiteDerivative c hepsilon I X (finiteCoefficientMap I (S c modes hepsilon a)) d =
      responseCoordinates c hepsilon I X (restrictCoefficient c modes hepsilon I a) (synthesis I d) := by
  funext j
  rw [finiteDerivative_apply]
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    rw [synthesis_coordinates,finiteProjection_S,componentDensity_fderiv]
    · rfl
    · exact X.admitted _ x.val
  · intro x
    rw [synthesis_coordinates,finiteProjection_S]
    exact X.admitted _ x.val

/-- Generic integration law is immediately instantiated below with the
three DERIVED actual geometric identities. It does not replace them. -/
theorem integrate_negative_bracket (I : Finset ℕ) (X Y Z : Generator c hepsilon)
    (a : Coefficients c modes epsilon)
    (hgeo : ∀ x : SmoothTangent.Source,
      responseField Y.order Y.density (S c modes hepsilon a) (X.field a) x -
        responseField X.order X.density (S c modes hepsilon a) (Y.field a) x = -(Z.field a).val x) :
    responseCoordinates c hepsilon I Y a (X.field a) -
      responseCoordinates c hepsilon I X a (Y.field a) = -finiteCoefficientMap I (Z.field a) := by
  funext j
  have hY := actual_cube_integrable _ ((modeWeight j.val).continuous.mul
    ((continuous_apply (modes j.val).component).comp (response_continuous c hepsilon Y a (X.field a))))
  have hX := actual_cube_integrable _ ((modeWeight j.val).continuous.mul
    ((continuous_apply (modes j.val).component).comp (response_continuous c hepsilon X a (Y.field a))))
  change Integrable (fun x : Cube => scalarMode (modes j.val) x.val *
    responseField Y.order Y.density (S c modes hepsilon a) (X.field a) x.val (modes j.val).component) cubeMeasure at hY
  change Integrable (fun x : Cube => scalarMode (modes j.val) x.val *
    responseField X.order X.density (S c modes hepsilon a) (Y.field a) x.val (modes j.val).component) cubeMeasure at hX
  change (∫ x : Cube, scalarMode (modes j.val) x.val *
      responseField Y.order Y.density (S c modes hepsilon a) (X.field a) x.val (modes j.val).component ∂cubeMeasure) -
    (∫ x : Cube, scalarMode (modes j.val) x.val *
      responseField X.order X.density (S c modes hepsilon a) (Y.field a) x.val (modes j.val).component ∂cubeMeasure) = _
  rw [← integral_sub hY hX]
  calc
    _ = ∫ x : Cube, -(scalarMode (modes j.val) x.val * (Z.field a).val x.val (modes j.val).component) ∂cubeMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        have hg := congrFun (hgeo x.val) (modes j.val).component
        change responseField Y.order Y.density (S c modes hepsilon a) (X.field a) x.val (modes j.val).component -
          responseField X.order X.density (S c modes hepsilon a) (Y.field a) x.val (modes j.val).component =
            -(Z.field a).val x.val (modes j.val).component at hg
        dsimp only
        rw [← mul_sub,hg,mul_neg])
    _ = -(finiteCoefficientMap I (Z.field a)) j := by
      rw [integral_neg,coefficient_cube]
      rfl

section Actual
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell

theorem actual_NN_coordinates (I : Finset ℕ) (a : Coefficients c modes η)
    (N L : SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    let X := normalG c M hM pole z hz hT hell N hN hNs
    let Y := normalG c M hM pole z hz hT hell L hL hLs
    let Z := betaG c M hM pole z hz hT hell N L hN hL hNs hLs
    responseCoordinates c hη I Y a (X.field a) - responseCoordinates c hη I X a (Y.field a) =
      -finiteCoefficientMap I (Z.field a) := by
  apply integrate_negative_bracket
  intro x
  exact actual_NN_response M hM T0 ell (S c modes hη a)
    (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).1
    N L hN hL hNs hLs x

theorem actual_YN_coordinates (I : Finset ℕ) (a : Coefficients c modes η)
    (Y : SmoothTangent.Source → SmoothTangent.Source) (hY : ContDiff ℝ ∞ Y)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (N : SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    let X := shiftG c M hM pole z hz hT hell Y hY hYs
    let YN := normalG c M hM pole z hz hT hell N hN hNs
    let Z := normalG c M hM pole z hz hT hell (actLapse N Y)
      (actLapse_smooth N Y hN hY) (actLapse_support N Y hYs)
    responseCoordinates c hη I YN a (X.field a) - responseCoordinates c hη I X a (YN.field a) =
      -finiteCoefficientMap I (Z.field a) := by
  apply integrate_negative_bracket
  intro x
  exact actual_YN_response M hM T0 ell (S c modes hη a)
    (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).1
    Y hY hYs N hN hNs x

theorem actual_YZ_coordinates (I : Finset ℕ) (a : Coefficients c modes η)
    (Y Z : SmoothTangent.Source → SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    let X := shiftG c M hM pole z hz hT hell Y hY hYs
    let YZ := shiftG c M hM pole z hz hT hell Z hZ hZs
    let R := shiftG c M hM pole z hz hT hell (sourceLie Y Z)
      (sourceLie_smooth Y Z hY hZ) (sourceLie_support Y Z hYs hZs)
    responseCoordinates c hη I YZ a (X.field a) - responseCoordinates c hη I X a (YZ.field a) =
      -finiteCoefficientMap I (R.field a) := by
  apply integrate_negative_bracket
  intro x
  exact actual_YZ_response T0 ell (S c modes hη a) Y Z hY hZ hYs hZs x
end Actual
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteResponseBrackets
end



/- Frozen input: ActualChosenSourceTail.lean -/

/-! P6580 source only. Reuses the accepted actual mass/relative-frame C1
laws on the EXACT Common.epsilon brick. Compact actual source admission,
not a new epsilon/shrink, supplies the common margin. ROOT sole compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualChosenSourceTail
open C2D3CompletedFieldReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintAdmission.SourceChart
open ActualOriginalSourceFrames ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualNativeVolumeFirstDerivative

def margin (z : D3CountingMatter.Parameter) : ℝ :=
  min (min z.1 (1-z.1)) (min z.2 (1-z.2))

theorem margin_pos (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) : 0 < margin z := by
  rcases hz with ⟨hp,hp1,hq,hq1⟩
  exact lt_min (lt_min hp (sub_pos.mpr hp1)) (lt_min hq (sub_pos.mpr hq1))

theorem margin_continuous : Continuous margin :=
  (continuous_fst.min (continuous_const.sub continuous_fst)).min
    (continuous_snd.min (continuous_const.sub continuous_snd))

theorem margin_box (z : D3CountingMatter.Parameter) (d : ℝ) (hd : d ≤ margin z) : z ∈ sourceBox d := by
  have hp0 := hd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hp1 := hd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq0 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq1 := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨⟨hp0,hq0⟩,⟨by linarith,by linarith⟩⟩

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell

abbrev A := Coefficients c modes η
local instance coefficientCompact : CompactSpace (A c M hM pole z hz hT hell) :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)

/-- One strict source margin for the actual chosen brick AND the actual
continuum reference base. No relation between unrelated epsilons assumed. -/
theorem compact_chosen_margin : ∃ d : ℝ, 0 < d ∧ z ∈ sourceBox (2*d) ∧
    ∀ a : A c M hM pole z hz hT hell,
      sourceMass c M hM pole z hz (S c modes hη a) ∈ sourceBox (2*d) := by
  let f : A c M hM pole z hz hT hell → ℝ := fun a =>
    min (margin (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.massParameter c M hM pole z hz hT hell a))
      (margin z)
  have hf : Continuous f :=
    (margin_continuous.comp
      (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.massParameter_continuous c M hM pole z hz hT hell)).min
        continuous_const
  have hp : ∀ a, 0 < f a := fun a => lt_min
    (margin_pos _ (ActualNativeStrongFamily.ActualCoupledTransport.Chosen.massParameter_chart c M hM pole z hz hT hell a))
    (margin_pos z hz)
  let a0 : A c M hM pole z hz hT hell :=
    ⟨0,fun j => by simpa (config := {congrConsts := false}) only [Pi.zero_apply,abs_zero] using (delta_pointwise c modes hη j).1.le⟩
  obtain ⟨b,hb,hmin⟩ := (isCompact_univ : IsCompact (Set.univ : Set (A c M hM pole z hz hT hell))).exists_isMinOn
    ⟨a0,mem_univ _⟩ hf.continuousOn
  have hscale : ∀ x : ℝ, 0 ≤ x → 2*(x/4) ≤ x := by
    intro x hx
    linarith only [hx]
  refine ⟨f b/4,div_pos (hp b) (by norm_num),?_,?_⟩
  · apply margin_box
    have hh : f b ≤ margin z := min_le_right _ _
    exact (hscale (f b) (hp b).le).trans hh
  · intro a
    apply margin_box
    have hba : f b ≤ f a := hmin (mem_univ a)
    have ha : f a ≤ margin (sourceMass c M hM pole z hz (S c modes hη a)) := min_le_left _ _
    exact (hscale (f b) (hp b).le).trans (hba.trans ha)

/-- The SAME accepted C1 law, returned to every lawful finite Fourier point
lying in the chosen brick. `hbrick` is an actual finite-source identity,
not a chart/derivative/rate premise; actual finite subsets supply it. -/
theorem relative_uniform_C1 : ∀ H : ℝ, 0 ≤ H → ∀ e : ℝ, 0 < e →
    ∀ᶠ n in atTop, ∀ p : DirectionalParameter c (1/2) H,
      (∃ a : A c M hM pole z hz hT hell, finiteDirection p.modes p.coefficient = S c modes hη a) →
      D3CountingMatter.chart (mass M hM pole c p.modes z hz p.coefficient) ∧
      D3CountingMatter.chart (sampledMass M hM pole c p.modes z hz n p.coefficient) ∧
      D3CountingMatter.chart (C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n) ∧
      ‖actualRelativeFrame M hM pole c p.modes z hz n p.coefficient-ContinuousLinearMap.id ℂ _‖ +
      ‖fderiv ℝ (actualRelativeFrame M hM pole c p.modes z hz n) p.coefficient p.direction‖ < e := by
  obtain ⟨d,hd,hzbox,hmargin⟩ := compact_chosen_margin c M hM pole z hz hT hell
  obtain ⟨C,hC,hframe⟩ := relative_frame_C1_bound d hd
  obtain ⟨B,hB,hbound⟩ := common_mass_direction_bound M hM pole c z hz
  intro H hH e he
  have hBH : 0 ≤ B*H := mul_nonneg (by linarith) hH
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hden : 0 < C*(2+B*H)+1 := by positivity
  let δ := min (d/2) (e/(C*(2+B*H)+1))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos he hden)
  have hδd : δ ≤ d := (min_le_left _ _).trans (by linarith)
  have hδe : C*(δ+δ*(1+B*H)) < e := by
    have hh := (le_div_iff₀ hden).mp (min_le_right (d/2) (e/(C*(2+B*H)+1)))
    nlinarith
  filter_upwards [actual_mass_first_jets_uniform M hM pole c H hH z hz δ hδ] with n hn
  intro p hbrick
  obtain ⟨a,ha⟩ := hbrick
  have hcur : mass M hM pole c p.modes z hz p.coefficient ∈ sourceBox (2*d) := by
    rw [← sourceMass_finite c M hM pole p.modes z hz p.coefficient p.admissible,ha]
    exact hmargin a
  have hzero : mass M hM pole c p.modes z hz 0 ∈ sourceBox (2*d) := by
    simpa (config := {congrConsts := false}) only [mass_zero] using hzbox
  let p0 : DirectionalParameter c (1/2) H :=
    ⟨p.dim,p.modes,0,zero_coefficient_admissible c p.modes (1/2) (by norm_num),0,
      by intro x hx; simp (config := {congrConsts := false}); exact hH⟩
  have hnp := hn p
  have hn0 := (hn p0).1
  have hnc := sourceBox_perturb hd.le hcur (hnp.1.le.trans hδd)
  have hnb := sourceBox_perturb hd.le hzero (hn0.le.trans hδd)
  have hcx : mass M hM pole c p.modes z hz p.coefficient ∈ sourceBox d := by
    exact ⟨⟨by linarith [hcur.1.1],by linarith [hcur.1.2]⟩,
      ⟨by linarith [hcur.2.1],by linarith [hcur.2.2]⟩⟩
  have hbx : mass M hM pole c p.modes z hz 0 ∈ sourceBox d := by
    exact ⟨⟨by linarith [hzero.1.1],by linarith [hzero.1.2]⟩,
      ⟨by linarith [hzero.2.1],by linarith [hzero.2.2]⟩⟩
  let x : FramePoint := (mass M hM pole c p.modes z hz p.coefficient,mass M hM pole c p.modes z hz 0)
  let y : FramePoint := (sampledMass M hM pole c p.modes z hz n p.coefficient,sampledMass M hM pole c p.modes z hz n 0)
  let u : FramePoint := (massDerivative M hM pole c p.modes z hz p.coefficient p.direction,0)
  let v : FramePoint := (sampledMassDerivative M hM pole c p.modes z hz n p.coefficient p.direction,0)
  have hxy : ‖y-x‖ ≤ δ := max_le hnp.1.le hn0.le
  have hvu : ‖v-u‖ ≤ δ := by
    change max ‖sampledMassDerivative M hM pole c p.modes z hz n p.coefficient p.direction -
      massDerivative M hM pole c p.modes z hz p.coefficient p.direction‖ ‖(0 : D3CountingMatter.Parameter)-(0 : D3CountingMatter.Parameter)‖ ≤ δ
    rw [sub_self,norm_zero]
    exact max_le hnp.2.le hδ.le
  have hub : ‖u‖ ≤ B*H := by
    simpa (config := {congrConsts := false}) [u,Prod.norm_def] using hbound p.modes p.coefficient p.admissible p.direction H hH p.direction_bound
  have hs := hframe x ⟨hcx,hbx⟩ y ⟨hnc,hnb⟩ u v
  have hdiff := actualRelativeFrame_hasFDerivAt M hM pole c p.modes z hz n p.coefficient
    p.admissible (sourceBox_chart hd hcx) (sourceBox_chart hd hbx)
      (sourceBox_chart hd hnc) (sourceBox_chart hd hnb)
  refine ⟨sourceBox_chart hd hcx,sourceBox_chart hd hnc,?_,?_⟩
  · simpa (config := {congrConsts := false}) only [p0,sampledMass_zero] using sourceBox_chart hd hnb
  · rw [hdiff.fderiv]
    change ‖relativeFunction (x,y)-ContinuousLinearMap.id ℂ InternalHilbert‖ +
      ‖fderiv ℝ relativeFunction (x,y) (u,v)‖ < e
    calc
      _ ≤ C*‖y-x‖+C*(‖v-u‖+‖y-x‖*‖u‖) := add_le_add hs.1 hs.2
      _ ≤ C*(δ+δ*(1+B*H)) := by
        nlinarith [mul_nonneg (norm_nonneg (y-x)) (norm_nonneg u),
          mul_le_mul hxy hub (norm_nonneg u) hδ.le]
      _ < e := hδe

private theorem actual_linear_derivative_bound
    {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (hL : ∀ v, ‖L v‖ ≤ ‖v‖)
    (f : P → V) (x v : P) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y => L (f y)) x v‖ ≤ ‖fderiv ℝ f x v‖ := by
  change ‖fderiv ℝ (L ∘ f) x v‖ ≤ _
  rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  change ‖L (fderiv ℝ f x v)‖ ≤ _
  exact hL _

/-- Dimension-independent actual Source C1 return, on Common.epsilon.
Only the accepted sourceLift contraction is applied to the earned
internal relative-frame estimate; no source-size or Fourier-size factor. -/
theorem finite_source_uniform_C1 : ∀ H : ℝ, 0 ≤ H → ∀ e : ℝ, 0 < e →
    ∀ᶠ n in atTop, ∀ p : DirectionalParameter c (1/2) H,
      (∃ a : A c M hM pole z hz hT hell, finiteDirection p.modes p.coefficient = S c modes hη a) →
      ‖actualFiniteSourceRelative M hM pole c p.modes z hz n p.coefficient-ContinuousLinearMap.id ℂ _‖ +
      ‖fderiv ℝ (actualFiniteSourceRelative M hM pole c p.modes z hz n) p.coefficient p.direction‖ < e := by
  intro H hH e he
  filter_upwards [relative_uniform_C1 c M hM pole z hz hT hell H hH e he] with n hn
  intro p hbrick
  obtain ⟨hc,hnc,hnb,herr⟩ := hn p hbrick
  have hb : D3CountingMatter.chart (mass M hM pole c p.modes z hz 0) := by
    simpa (config := {congrConsts := false}) only [mass_zero] using hz
  have hnb' : D3CountingMatter.chart (sampledMass M hM pole c p.modes z hz n 0) := by
    simpa (config := {congrConsts := false}) only [sampledMass_zero] using hnb
  have hd := actualRelativeFrame_hasFDerivAt M hM pole c p.modes z hz n p.coefficient
    p.admissible hc hb hnc hnb'
  have hfirst := sourceLiftOperator_error_le (E := C2GlobalNativeSampling.Sample M hM n)
    (actualRelativeFrame M hM pole c p.modes z hz n p.coefficient)
  have hsecond := actual_linear_derivative_bound
    ((sourceLiftOperator (E := C2GlobalNativeSampling.Sample M hM n)).restrictScalars ℝ)
    (fun v => sourceLiftCLM_norm_le v)
    (actualRelativeFrame M hM pole c p.modes z hz n) p.coefficient p.direction hd.differentiableAt
  exact (add_le_add hfirst hsecond).trans_lt herr

end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualChosenSourceTail
end


/- Frozen input: ActualSampledConstraintReturn.lean -/

/-! P6580 actual finite Source / sampled-W return, SOURCE ONLY.
The finite constraints are ordinary finite embedding-coordinate derivatives.
No ordinary derivative of W(a) on arbitrary/sharp native vectors is used.
ROOT alone compiles/integrates. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualSampledConstraintReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualOriginalSourceFrames ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualNativeVolumeFirstDerivative C2D3CompletedFieldReturn

theorem sourceLift_comp {E : Type*} [Fintype E] (A B : Op)
    (v : EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=C2D3CompletedFieldReturn.Physical))) :
    sourceLift A (sourceLift B v) = sourceLift (A.comp B) v := by
  ext s
  have h := congrArg (fun v : InternalHilbert => v s.1)
    ((sourceSlice_action A (sourceLift B v) s.2).trans
      ((congrArg A (sourceSlice_action B v s.2)).trans (sourceSlice_action (A.comp B) v s.2).symm))
  exact h

section FiniteParameters
variable {J : Type*} [Fintype J] {T0 ell : ℝ}
    (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ)

private abbrev nativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeComplex : NormedSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeComplex
private abbrev nativeReal : NormedSpace ℝ (K M hM) := NormedSpace.complexToReal
attribute [local instance] nativeReal

abbrev Source := EuclideanSpace ℂ (FiniteSource M hM n)

def continuumW (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (mass M hM pole c m z hz a))
    (hb : D3CountingMatter.chart (mass M hM pole c m z hz 0)) : K M hM ≃ₗᵢ[ℂ] K M hM :=
  (NativePerturbationHilbertTransport.fieldUnitary M hM pole (ActualInfiniteNativeReturn.ofFinite c m a ha)).trans
    (ActualNativeStrongFamily.ActualCoupledTransport.sourceUnitary M hM
      (mass M hM pole c m z hz a) (mass M hM pole c m z hz 0) hc hb).symm

def sampledW (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0)) : K M hM ≃ₗᵢ[ℂ] K M hM :=
  (NativePerturbationHilbertTransport.fieldUnitary M hM pole (ActualInfiniteNativeReturn.ofFinite c m a ha)).trans
    (ActualNativeStrongFamily.ActualCoupledTransport.sourceUnitary M hM
      (sampledMass M hM pole c m z hz n a) (sampledMass M hM pole c m z hz n 0) hc hb).symm

def Qvalue (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0))
    (v : Source M hM n) : K M hM :=
  (sampledW M hM pole c m z hz n a ha hc hb).symm (fieldIsometry M hM n v)

theorem Qvalue_norm (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0)) (v : Source M hM n) :
    ‖Qvalue M hM pole c m z hz n a ha hc hb v‖ = ‖v‖ := by
  rw [Qvalue,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

private theorem actual_unitary_cancel {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P S T : V ≃ₗᵢ[ℂ] V) (v : V) :
    (P.trans S.symm) ((P.trans T.symm).symm v) = S.symm (T v) := by
  change S.symm (P (P.symm (T v))) = S.symm (T v)
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem actual_two_intertwiners {E K : Type*}
    (J : E → K) (S T : K → K) (A B : E → E)
    (hS : ∀ v, S (J v) = J (A v)) (hT : ∀ v, T (J v) = J (B v)) (v : E) :
    S (T (J v)) = J (A (B v)) :=
  (congrArg S (hT v)).trans (hS (B v))

/-- Literal cancellation of the IDENTICAL native half-density factors.
The two source frames retain their OWN actual bases. This is the actual
finite comparison identity, not a field stored as a premise. -/
theorem actual_untwisted_Q (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (mass M hM pole c m z hz a))
    (hb : D3CountingMatter.chart (mass M hM pole c m z hz 0))
    (hnc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hnb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0)) (v : Source M hM n) :
    continuumW M hM pole c m z hz a ha hc hb (Qvalue M hM pole c m z hz n a ha hnc hnb v) =
      fieldIsometry M hM n (actualFiniteSourceRelative M hM pole c m z hz n a v) := by
  unfold continuumW Qvalue sampledW
  rw [actual_unitary_cancel,
    ActualNativeStrongFamily.ActualCoupledTransport.sourceUnitary_reverse_apply]
  change nativeFrame M hM (mass M hM pole c m z hz 0) (mass M hM pole c m z hz a) hb hc
    (nativeFrame M hM (sampledMass M hM pole c m z hz n a)
      (sampledMass M hM pole c m z hz n 0) hnc hnb (fieldIsometry M hM n v)) = _
  have hF := actual_two_intertwiners (fieldIsometry M hM n)
    (nativeFrame M hM (mass M hM pole c m z hz 0) (mass M hM pole c m z hz a) hb hc)
    (nativeFrame M hM (sampledMass M hM pole c m z hz n a)
      (sampledMass M hM pole c m z hz n 0) hnc hnb)
    (sourceLift (sourceFrame (mass M hM pole c m z hz 0) (mass M hM pole c m z hz a)))
    (sourceLift (sourceFrame (sampledMass M hM pole c m z hz n a)
      (sampledMass M hM pole c m z hz n 0)))
    (fieldIsometry_naturality M hM n (mass M hM pole c m z hz 0)
      (mass M hM pole c m z hz a) hb hc)
    (fieldIsometry_naturality M hM n (sampledMass M hM pole c m z hz n a)
      (sampledMass M hM pole c m z hz n 0) hnc hnb) v
  refine hF.trans ?_
  apply congrArg (fieldIsometry M hM n)
  rw [sourceLift_comp,ActualNativeStrongFamily.ActualCoupledTransport.sourceFrame_reverse]
  rfl

theorem finite_relative_differentiable (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (mass M hM pole c m z hz a))
    (hb : D3CountingMatter.chart (mass M hM pole c m z hz 0))
    (hnc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hnb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0)) :
    DifferentiableAt ℝ (actualFiniteSourceRelative M hM pole c m z hz n) a :=
  (((sourceLiftOperator (E:=C2GlobalNativeSampling.Sample M hM n)).restrictScalars ℝ).hasFDerivAt.comp a
    (actualRelativeFrame_hasFDerivAt M hM pole c m z hz n a ha hc hb hnc hnb)).differentiableAt

def coefficientProfile (χ : (J → ℝ) → Source M hM n) (a : J → ℝ) : K M hM :=
  fieldIsometry M hM n (actualFiniteSourceRelative M hM pole c m z hz n a (χ a))

private theorem actual_embedded_product_derivative
    {P E K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (J : E →L[ℂ] K) (R : P → E →L[ℂ] E) (χ : P → E) (a ξ : P)
    (hR : DifferentiableAt ℝ R a) (hχ : DifferentiableAt ℝ χ a) :
    fderiv ℝ (fun b => J (R b (χ b))) a ξ =
      J (R a (fderiv ℝ χ a ξ)) + J (fderiv ℝ R a ξ (χ a)) := by
  let T := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hT := T.hasFDerivAt.comp a hR.hasFDerivAt
  have hp := hT.clm_apply hχ.hasFDerivAt
  have hJ := (J.restrictScalars ℝ).hasFDerivAt.comp a hp
  have he := congrArg (fun D : P →L[ℝ] K => D ξ) hJ.fderiv
  simpa (config := {congrConsts := false}) only [Function.comp_def,T,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.coe_restrictScalars,
    ContinuousLinearMap.coe_restrict_scalarsL',map_add] using he

private theorem actual_covariant_product_error
    {P E K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (J : E →L[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) (Q : E → K)
    (R : P → E →L[ℂ] E) (χ : P → E) (a ξ : P)
    (hR : DifferentiableAt ℝ R a) (hχ : DifferentiableAt ℝ χ a)
    (hQ : ∀ v, U (Q v) = J (R a v)) :
    U.symm (fderiv ℝ (fun b => J (R b (χ b))) a ξ) - Q (fderiv ℝ χ a ξ) =
      U.symm (J (fderiv ℝ R a ξ (χ a))) := by
  have hD := actual_embedded_product_derivative J R χ a ξ hR hχ
  have hq : Q (fderiv ℝ χ a ξ) = U.symm (J (R a (fderiv ℝ χ a ξ))) :=
    (Equiv.eq_symm_apply U.toLinearEquiv.toEquiv).2 (hQ _)
  rw [hD,hq,map_add]
  abel

/-- Actual finite derivative-generator return. It differentiates the
FINITE Source relative matrix and χ, never a sharp native vector or W.
This is exactly the covariant coefficient derivative W^*D(WQχ). -/
theorem finite_constraint_product_rule
    (χ : (J → ℝ) → Source M hM n) (a ξ : J → ℝ)
    (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (mass M hM pole c m z hz a))
    (hb : D3CountingMatter.chart (mass M hM pole c m z hz 0))
    (hnc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hnb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0))
    (hχ : DifferentiableAt ℝ χ a) :
    (continuumW M hM pole c m z hz a ha hc hb).symm
        (fderiv ℝ (coefficientProfile M hM pole c m z hz n χ) a ξ) -
      Qvalue M hM pole c m z hz n a ha hnc hnb (fderiv ℝ χ a ξ) =
      (continuumW M hM pole c m z hz a ha hc hb).symm
        (fieldIsometry M hM n
          (fderiv ℝ (actualFiniteSourceRelative M hM pole c m z hz n) a ξ (χ a))) := by
  exact actual_covariant_product_error (fieldIsometry M hM n).toContinuousLinearMap
    (continuumW M hM pole c m z hz a ha hc hb)
    (Qvalue M hM pole c m z hz n a ha hnc hnb)
    (actualFiniteSourceRelative M hM pole c m z hz n) χ a ξ
    (finite_relative_differentiable M hM pole c m z hz n a ha hc hb hnc hnb) hχ
    (actual_untwisted_Q M hM pole c m z hz n a ha hc hb hnc hnb)

/-- FULL native vector remainder, with no Source/site cardinality loss. -/
theorem finite_constraint_error_norm
    (χ : (J → ℝ) → Source M hM n) (a ξ : J → ℝ)
    (ha : a ∈ coefficientDomain c m (1/2))
    (hc : D3CountingMatter.chart (mass M hM pole c m z hz a))
    (hb : D3CountingMatter.chart (mass M hM pole c m z hz 0))
    (hnc : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hnb : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0))
    (hχ : DifferentiableAt ℝ χ a) :
    ‖(continuumW M hM pole c m z hz a ha hc hb).symm
        (fderiv ℝ (coefficientProfile M hM pole c m z hz n χ) a ξ) -
      Qvalue M hM pole c m z hz n a ha hnc hnb (fderiv ℝ χ a ξ)‖ ≤
      ‖fderiv ℝ (actualFiniteSourceRelative M hM pole c m z hz n) a ξ‖ * ‖χ a‖ := by
  rw [finite_constraint_product_rule M hM pole c m z hz n χ a ξ ha hc hb hnc hnb hχ,
    LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
  exact ContinuousLinearMap.le_opNorm _ _
end FiniteParameters
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualSampledConstraintReturn
end


/- Frozen input: ActualFiniteProfileAdmission.lean -/

/-! P6580 source only. Actual finite sampler matrices are smooth on an
earned open native/source chart; finite smooth Source profiles therefore
have honest eligible scalar components. No all-Bastiani-K domain premise.
ROOT sole compiler/integrator. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteProfileAdmission
local notation "mass" => ActualOriginalSourceFrames.ActualNativeSourceFrameReturn.mass
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintAdmission.CompactAdmission
open ActualSmoothConstraintAdmission.SourceChart
open ActualOriginalSourceFrames ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open ActualRegulatorCylinder
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualNativeVolumeFirstDerivative C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling

variable {J : Type*} [Fintype J] {T0 ell : ℝ} (c : Cutoff T0 ell) (m : J → Mode)

def synthesisModes : (J → ℝ) →L[ℝ] F :=
  ∑ j : J, (ContinuousLinearMap.proj j).smulRight (txMode (m j))

theorem synthesisModes_actual (a : J → ℝ) : synthesisModes m a = finiteDirection m a := by
  simp (config := {congrConsts := false}) only [synthesisModes,finiteDirection,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]

def nativeStage : Set (J → ℝ) := coefficientDomain c m (1/2) ∩
  synthesisModes m ⁻¹' nativeAdmissible c

theorem nativeStage_open : IsOpen (nativeStage c m) :=
  (coefficientDomain_open c m (1/2)).inter
    ((nativeAdmissible_open c).preimage (synthesisModes m).continuous)

theorem transportedVolume_smooth (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤:ENNReal)) :
    ContDiffOn ℝ ∞ (transportedVolume M hM pole c m (1/2) (by norm_num) R) (nativeStage c m) := by
  let p := regionAtom c M hM pole R hR hRfin
  have hp := ActualRegulatorCylinder.Atom.linear_family_smooth p (synthesisModes m)
  have hvol : ContDiffOn ℝ ∞ (fun a => regionVolume c M hM pole R hR hRfin (synthesisModes m a))
      (nativeStage c m) := by
    exact contDiffOn_const.add (hp.mono (fun a ha =>
      regionAtom_admit c M hM pole R hR hRfin _ ha.2))
  apply hvol.congr
  intro a ha
  rw [synthesisModes_actual]
  exact (regionVolume_finite c M hM pole m R hR hRfin a ha.1).symm

theorem sampledVolume_smooth (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (n : ℕ) (R : Set FullTarget) :
    ContDiffOn ℝ ∞ (sampledVolume M hM pole c m (1/2) (by norm_num) n R) (nativeStage c m) := by
  unfold sampledVolume
  apply ContDiffOn.sum
  intro i hi
  by_cases hsite : C2GlobalNativeSampling.site M hM n i ∈ R
  · simpa (config := {congrConsts := false}) only [if_pos hsite] using transportedVolume_smooth c m M hM pole
      (C2NativeLocalizedQuantum.nativeCell M hM n i)
      (C2NativeLocalizedQuantum.nativeCell_measurable M hM n i)
      (C2NativeLocalizedQuantum.nativeCell_lt_top M hM n i).ne
  · simpa (config := {congrConsts := false}) only [if_neg hsite] using (contDiffOn_const :
      ContDiffOn ℝ ∞ (fun _ : J → ℝ => (0:ℝ)) (nativeStage c m))

theorem mass_smooth (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ContDiffOn ℝ ∞ (mass M hM pole c m z hz) (nativeStage c m) := by
  unfold ActualOriginalSourceFrames.ActualNativeSourceFrameReturn.mass
  exact (transportedVolume_smooth c m M hM pole _
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measurableSet
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measure_lt_top.ne).prodMk
      ((transportedVolume_smooth c m M hM pole _
        (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measurableSet
        (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measure_lt_top.ne).div_const 2)

theorem sampledMass_smooth (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    ContDiffOn ℝ ∞ (sampledMass M hM pole c m z hz n) (nativeStage c m) := by
  unfold sampledMass sampledSourceParameter
  exact (sampledVolume_smooth c m M hM pole n _).prodMk
    ((sampledVolume_smooth c m M hM pole n _).div_const 2)

def framePoint (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (a : J → ℝ) :
    FramePoint × FramePoint :=
  ((mass M hM pole c m z hz a,mass M hM pole c m z hz 0),
    (sampledMass M hM pole c m z hz n a,sampledMass M hM pole c m z hz n 0))

def sourceStage (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) : Set (J → ℝ) :=
  nativeStage c m ∩ framePoint c m M hM pole z hz n ⁻¹' (frameDomain ×ˢ frameDomain)

theorem framePoint_smooth (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    ContDiffOn ℝ ∞ (framePoint c m M hM pole z hz n) (nativeStage c m) :=
  ((mass_smooth c m M hM pole z hz).prodMk contDiffOn_const).prodMk
    ((sampledMass_smooth c m M hM pole z hz n).prodMk contDiffOn_const)

theorem sourceStage_open (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    IsOpen (sourceStage c m M hM pole z hz n) :=
  (framePoint_smooth c m M hM pole z hz n).continuousOn.isOpen_inter_preimage
    (nativeStage_open c m) (frameDomain_open.prod frameDomain_open)

private theorem actual_linear_smooth_comp
    {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (f : P → V) (U : Set P) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun a => L (f a)) U :=
  L.contDiff.comp_contDiffOn hf

theorem actualFiniteSourceRelative_smooth (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    ContDiffOn ℝ ∞ (actualFiniteSourceRelative M hM pole c m z hz n)
      (sourceStage c m M hM pole z hz n) := by
  have hfp : ContDiffOn ℝ ∞ (framePoint c m M hM pole z hz n)
      (sourceStage c m M hM pole z hz n) :=
    (framePoint_smooth c m M hM pole z hz n).mono inter_subset_left
  have h0 := relativeFunction_smooth.comp hfp (fun _ h => h.2)
  have hrel : ContDiffOn ℝ ∞ (actualRelativeFrame M hM pole c m z hz n)
      (sourceStage c m M hM pole z hz n) := by
    dsimp only [actualRelativeFrame,actualFrame,actualSampledFrame]
    simpa (config := {congrConsts := false}) only
      [relativeFunction,frameFunction,framePoint,Function.comp_def] using h0
  have h := actual_linear_smooth_comp
    ((sourceLiftOperator (E:=C2GlobalNativeSampling.Sample M hM n)).restrictScalars ℝ)
    (actualRelativeFrame M hM pole c m z hz n) (sourceStage c m M hM pole z hz n) hrel
  dsimp only [actualFiniteSourceRelative]
  simpa (config := {congrConsts := false}) only
    [ContinuousLinearMap.coe_restrictScalars] using h

section Chosen
open ActualSmoothConstraintAdmission.SpectralStages
variable (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell

def labels (I : Finset ℕ) (j : Fin (Fintype.card I)) : Mode := modes ((Fintype.equivFin I).symm j).val
def parameter (I : Finset ℕ) (a : Coefficients c modes η) : Fin (Fintype.card I) → ℝ :=
  fun j => a.val ((Fintype.equivFin I).symm j).val

def reindex (I : Finset ℕ) : (I → ℝ) →L[ℝ] (Fin (Fintype.card I) → ℝ) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj ((Fintype.equivFin I).symm j))

theorem parameter_coordinates (I : Finset ℕ) (a : Coefficients c modes η) :
    parameter c M hM pole z hz hT hell I a =
      reindex I (finiteCoefficientMap I (S c modes hη a)) := by
  funext j
  exact (coefficient_extract c hη a ((Fintype.equivFin I).symm j).val).symm

theorem parameter_direction (I : Finset ℕ) (a : Coefficients c modes η) :
    finiteDirection (labels I) (parameter c M hM pole z hz hT hell I a) =
      S c modes hη (restrictCoefficient c modes hη I a) := by
  rw [S_restrict_finiteDirection c modes hη]
  unfold finiteDirection labels parameter
  exact (Fintype.equivFin I).symm.sum_comp
    (fun j : I => a.val j.val • txMode (modes j.val))

theorem parameter_admissible (I : Finset ℕ) (a : Coefficients c modes η) :
    parameter c M hM pole z hz hT hell I a ∈ coefficientDomain c (labels I) (1/2) := by
  have heq : lipschitzBudget c (labels I) (parameter c M hM pole z hz hT hell I a) =
      lipschitzBudget c (fun j : I => modes j.val) (fun j : I => a.val j.val) := by
    unfold lipschitzBudget labels parameter
    exact (Fintype.equivFin I).symm.sum_comp
      (fun j : I => ‖a.val j.val‖₊ * modeLipschitz c (modes j.val))
  change (lipschitzBudget c (labels I) (parameter c M hM pole z hz hT hell I a) : ℝ) < 1/2
  rw [heq]
  have hs := ActualSmoothConstraintAdmission.Common.epsilon_small c M hM pole z hz hT hell
  have ha := finiteSubset_coefficientDomain c modes hη hs I a
  change (lipschitzBudget c (fun j : I => modes j.val) (fun j : I => a.val j.val) : ℝ) < 1/2 at ha
  exact ha

/-- ONE cofinal sampler tail earns the full finite/native/source chart
before EVERY finite subset and coefficient point, on Common.epsilon.
It keeps each sampler's OWN recovered base and all old labels. -/
theorem all_finite_sourceStage_eventually : ∀ᶠ n in atTop,
    ∀ (I : Finset ℕ) (a : Coefficients c modes η),
      parameter c M hM pole z hz hT hell I a ∈ sourceStage c (labels I) M hM pole z hz n := by
  filter_upwards [ActualChosenSourceTail.relative_uniform_C1 c M hM pole z hz hT hell 0 le_rfl 1 zero_lt_one] with n hn
  intro I a
  let p : DirectionalParameter c (1/2) 0 :=
    ⟨Fintype.card I,labels I,parameter c M hM pole z hz hT hell I a,
      parameter_admissible c M hM pole z hz hT hell I a,0,
      by intro x hx; simp (config := {congrConsts := false})⟩
  have hp : ∃ b : ActualChosenSourceTail.A c M hM pole z hz hT hell,
      finiteDirection p.modes p.coefficient = S c modes hη b :=
    ⟨restrictCoefficient c modes hη I a,parameter_direction c M hM pole z hz hT hell I a⟩
  have hs := hn p hp
  refine ⟨⟨p.admissible,?_⟩,⟨⟨hs.1,?_⟩,⟨hs.2.1,?_⟩⟩⟩
  · change synthesisModes (labels I) (parameter c M hM pole z hz hT hell I a) ∈ nativeAdmissible c
    rw [synthesisModes_actual,parameter_direction c M hM pole z hz hT hell]
    exact (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell _).2.1
  · change D3CountingMatter.chart (mass M hM pole c (labels I) z hz (0 : Fin (Fintype.card I) → ℝ))
    simpa (config := {congrConsts := false}) only [mass_zero] using hz
  · change D3CountingMatter.chart (sampledMass M hM pole c (labels I) z hz n (0 : Fin (Fintype.card I) → ℝ))
    simpa (config := {congrConsts := false}) only [sampledMass_zero] using hs.2.2.1
end Chosen
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteProfileAdmission
end


/- Frozen input: ActualFiniteSourceCore.lean -/

/-! P6580 source only. Concrete finite Source smooth-profile inclusion in
the SAME accepted Expr/Finsupp(K) core. ROOT alone compiles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteSourceCore
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualRegulatorCylinder
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable {E V : Type*} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def valueLinear (u : F) : Coeff c hepsilon V →ₗ[ℂ] V :=
  Finsupp.lsum ℂ (fun e => (Eligible.eval c hepsilon e u : ℂ) • LinearMap.id)

theorem valueLinear_eq (u : F) (s : Coeff c hepsilon V) :
    valueLinear c hepsilon u s = value c hepsilon V s u := by
  simp (config := {congrConsts := false}) only [valueLinear,Finsupp.lsum_apply,value,LinearMap.smul_apply,LinearMap.id_coe,id_eq]
  apply Finsupp.sum_congr
  intro e he
  change (Eligible.eval c hepsilon e u : ℂ) • s e = Eligible.eval c hepsilon e u • s e
  exact (RCLike.real_smul_eq_coe_smul (Eligible.eval c hepsilon e u) (s e)).symm

theorem cylinder_eval (I : Finset ℕ) (f : (I → ℝ) → ℝ) (Ω : Set (I → ℝ))
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω)
    (u : F) :
    Eligible.eval c hepsilon (cylinder c hepsilon I f Ω hΩ hf ha) u = f (finiteCoefficientMap I u) := by
  change f (fun j : I => (fourierAtom (modes j.val)).eval u) = _
  simp (config := {congrConsts := false}) only [fourierAtom_eval]
  rfl

/-- Both real and imaginary components of the ACTUAL finite-dimensional
smooth Source profile are explicit eligible Fourier cylinders. -/
def profileCoeff (I : Finset ℕ) (L : EuclideanSpace ℂ E →ₗ[ℂ] V)
    (χ : (I → ℝ) → EuclideanSpace ℂ E) (Ω : Set (I → ℝ))
    (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω) :
    Coeff c hepsilon V :=
  ∑ s : E, (
    Finsupp.single
      (cylinder c hepsilon I (fun b => (χ b s).re) Ω hΩ
        (Complex.reCLM.contDiff.comp_contDiffOn
          (((PiLp.proj (𝕜 := ℂ) 2 (fun _ : E => ℂ) s).restrictScalars ℝ).contDiff.comp_contDiffOn hχ)) ha)
      (L (EuclideanSpace.single s 1)) +
    Finsupp.single
      (cylinder c hepsilon I (fun b => (χ b s).im) Ω hΩ
        (Complex.imCLM.contDiff.comp_contDiffOn
          (((PiLp.proj (𝕜 := ℂ) 2 (fun _ : E => ℂ) s).restrictScalars ℝ).contDiff.comp_contDiffOn hχ)) ha)
      (Complex.I • L (EuclideanSpace.single s 1)))

/-- The equality holds globally as an expression equality. Only its
admission proof uses the original brick. Finsupp addition retains vector
data when two scalar expressions happen to coincide. -/
theorem profileCoeff_value (I : Finset ℕ) (L : EuclideanSpace ℂ E →ₗ[ℂ] V)
    (χ : (I → ℝ) → EuclideanSpace ℂ E) (Ω : Set (I → ℝ))
    (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω)
    (u : F) :
    value c hepsilon V (profileCoeff c hepsilon I L χ Ω hΩ hχ ha) u =
      L (χ (finiteCoefficientMap I u)) := by
  rw [← valueLinear_eq]
  simp (config := {congrConsts := false}) only [profileCoeff,map_sum,map_add,valueLinear,Finsupp.lsum_single,
    LinearMap.smul_apply,LinearMap.id_coe,id_eq,cylinder_eval]
  let b := finiteCoefficientMap I u
  have hterm (s : E) :
      ((χ b s).re : ℂ) • L (EuclideanSpace.single s 1) +
        ((χ b s).im : ℂ) • (Complex.I • L (EuclideanSpace.single s 1)) =
      L ((χ b s) • EuclideanSpace.single s 1) := by
    rw [smul_smul,← add_smul,Complex.re_add_im,map_smul]
  change (∑ s : E, (
    ((χ b s).re : ℂ) • L (EuclideanSpace.single s 1) +
    ((χ b s).im : ℂ) • (Complex.I • L (EuclideanSpace.single s 1)))) = L (χ b)
  simp_rw (config := {congrConsts := false}) [hterm]
  rw [← map_sum]
  apply congrArg L
  simpa (config := {congrConsts := false}) only [EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun E ℂ).sum_repr (χ b)

/-- The old core differential of a concrete finite Source cylinder IS
its ordinary finite-coordinate derivative. The proof uses the accepted
actual line rule and uniqueness on a real line; full F is never normed. -/
theorem profileCoeff_differential (I : Finset ℕ) (L : EuclideanSpace ℂ E →L[ℂ] V)
    (χ : (I → ℝ) → EuclideanSpace ℂ E) (Ω : Set (I → ℝ))
    (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω)
    (a : Coefficients c modes epsilon) (h : F) :
    differential c hepsilon V (profileCoeff c hepsilon I L.toLinearMap χ Ω hΩ hχ ha) a h =
      L (fderiv ℝ χ (finiteCoefficientMap I (S c modes hepsilon a)) (finiteCoefficientMap I h)) := by
  let b := finiteCoefficientMap I (S c modes hepsilon a)
  let d := finiteCoefficientMap I h
  have hl : HasDerivAt (fun t : ℝ => b+t • d) d 0 := by
    simpa (config := {congrConsts := false}) only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add b
  have hc := ((hχ.contDiffAt (hΩ.mem_nhds (ha a))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hχline := hc.comp_hasDerivAt_of_eq 0 hl (by
    simp (config := {congrConsts := false}) only [zero_smul,add_zero]
    rfl)
  have hd := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hχline
  have heq : (fun t : ℝ => value c hepsilon V
      (profileCoeff c hepsilon I L.toLinearMap χ Ω hΩ hχ ha) (S c modes hepsilon a+t • h)) =
      (fun t : ℝ => L (χ (b+t • d))) := by
    funext t
    rw [profileCoeff_value,map_add,map_smul]
    rfl
  have hline := value_line_rule c hepsilon V
    (profileCoeff c hepsilon I L.toLinearMap χ Ω hΩ hχ ha) a h
  change HasDerivAt _ _ 0 at hline
  rw [heq] at hline
  exact hline.unique hd

theorem profileCoeff_derived (I : Finset ℕ) (L : EuclideanSpace ℂ E →L[ℂ] V)
    (χ : (I → ℝ) → EuclideanSpace ℂ E) (Ω : Set (I → ℝ))
    (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω)
    (X : WeightedGenerator c hepsilon) (a : Coefficients c modes epsilon) :
    value c hepsilon V
      (X.deriveCoefficients c hepsilon V (profileCoeff c hepsilon I L.toLinearMap χ Ω hΩ hχ ha))
      (S c modes hepsilon a) =
    L (fderiv ℝ χ (finiteCoefficientMap I (S c modes hepsilon a))
      (finiteCoefficientMap I (X.field c hepsilon a))) := by
  rw [WeightedGenerator.derived_value,profileCoeff_differential]

section Actual
open ActualFiniteProfileAdmission
open ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open C2D3CompletedFieldReturn
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
private abbrev nativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeComplex : NormedSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] nativeComplete

def profileStage (I : Finset ℕ) (n : ℕ) (Ω : Set (Fin (Fintype.card I) → ℝ)) : Set (I → ℝ) :=
  reindex I ⁻¹' (sourceStage c (labels I) M hM pole z hz n ∩ Ω)

theorem profileStage_open (I : Finset ℕ) (n : ℕ) (Ω : Set (Fin (Fintype.card I) → ℝ))
    (hΩ : IsOpen Ω) : IsOpen (profileStage c M hM pole z hz I n Ω) :=
  ((sourceStage_open c (labels I) M hM pole z hz n).inter hΩ).preimage (reindex I).continuous

def relativeProfile (I : Finset ℕ) (n : ℕ)
    (χ : (Fin (Fintype.card I) → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n))
    (b : I → ℝ) : EuclideanSpace ℂ (FiniteSource M hM n) :=
  actualFiniteSourceRelative M hM pole c (labels I) z hz n (reindex I b) (χ (reindex I b))

theorem relativeProfile_smooth (I : Finset ℕ) (n : ℕ)
    (χ : (Fin (Fintype.card I) → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n))
    (Ω : Set (Fin (Fintype.card I) → ℝ)) (hχ : ContDiffOn ℝ ∞ χ Ω) :
    ContDiffOn ℝ ∞ (relativeProfile c M hM pole z hz I n χ)
      (profileStage c M hM pole z hz I n Ω) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ
    (EuclideanSpace ℂ (FiniteSource M hM n)) (EuclideanSpace ℂ (FiniteSource M hM n)) ℝ ℝ
  have hR : ContDiffOn ℝ ∞ (actualFiniteSourceRelative M hM pole c (labels I) z hz n)
      (sourceStage c (labels I) M hM pole z hz n ∩ Ω) :=
    (actualFiniteSourceRelative_smooth c (labels I) M hM pole z hz n).mono inter_subset_left
  have hχ' : ContDiffOn ℝ ∞ χ (sourceStage c (labels I) M hM pole z hz n ∩ Ω) :=
    hχ.mono inter_subset_right
  have h := (R.contDiff.comp_contDiffOn hR).clm_apply hχ'
  exact h.comp (reindex I).contDiff.contDiffOn (fun _ h => h)

/-- Explicit image inclusion for the literal finite Source, with its OWN
recovered base, all old labels and all complex coherences. The sampler
chart is earned by all_finite_sourceStage_eventually on Common.epsilon. -/
def actualSourceCoeff (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (χ : (Fin (Fintype.card I) → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n))
    (Ω : Set (Fin (Fintype.card I) → ℝ)) (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (haχ : ∀ a : A₀, parameter c M hM pole z hz hT hell I a ∈ Ω) :
    Coeff c hη (K M hM) :=
  profileCoeff c hη I (fieldIsometry M hM n).toLinearMap
    (relativeProfile c M hM pole z hz I n χ) (profileStage c M hM pole z hz I n Ω)
    (profileStage_open c M hM pole z hz I n Ω hΩ)
    (relativeProfile_smooth c M hM pole z hz I n χ Ω hχ)
    (fun a => by
      change reindex I (finiteCoefficientMap I (S c modes hη a)) ∈
        sourceStage c (labels I) M hM pole z hz n ∩ Ω
      rw [← parameter_coordinates c M hM pole z hz hT hell]
      exact ⟨hn I a,haχ a⟩)

theorem actualSourceCoeff_value (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (χ : (Fin (Fintype.card I) → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n))
    (Ω : Set (Fin (Fintype.card I) → ℝ)) (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (haχ : ∀ a : A₀, parameter c M hM pole z hz hT hell I a ∈ Ω) (a : A₀) :
    value c hη (K M hM)
      (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)
      (S c modes hη a) =
    fieldIsometry M hM n
      (actualFiniteSourceRelative M hM pole c (labels I) z hz n
        (parameter c M hM pole z hz hT hell I a)
        (χ (parameter c M hM pole z hz hT hell I a))) := by
  rw [actualSourceCoeff,profileCoeff_value]
  unfold relativeProfile
  rw [← parameter_coordinates c M hM pole z hz hT hell]
  rfl

theorem actualSourceCoeff_mem (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (χ : (Fin (Fintype.card I) → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n))
    (Ω : Set (Fin (Fintype.card I) → ℝ)) (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (haχ : ∀ a : A₀, parameter c M hM pole z hz hT hell I a ∈ Ω) :
    evaluation c hη (K M hM)
      (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ) ∈
      actualDomain c hη (K M hM) := ⟨_,rfl⟩
end Actual
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteSourceCore
end



/- Frozen input: ActualFiniteGraphConstraints.lean -/

/-! P6580 exact promoted finite Source graph constraints. Their parameter
is the ORIGINAL finite Fourier box, their fiber is the literal finite
Source. No sampler-dependent rescaling is introduced. SOURCE ONLY. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteGraphConstraints
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open ActualRegulatorCylinder ActualFiniteResponseBrackets ActualPeriodicBracketReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual unscaled finite derivative constraint. It is ordinary
differentiation ONLY on the normed finite embedding-coordinate space. -/
def T (I : Finset ℕ) (X : Generator c hepsilon) (χ : (I → ℝ) → V) (b : I → ℝ) : V :=
  fderiv ℝ χ b (finiteVelocity c hepsilon I X b)

def epsilonCoordinates (I : Finset ℕ) (X Y : Generator c hepsilon)
    (a : Coefficients c modes epsilon) : I → ℝ :=
  let aI := restrictCoefficient c modes hepsilon I a
  responseCoordinates c hepsilon I X aI (Y.field aI-finiteProjection I (Y.field aI)) -
    responseCoordinates c hepsilon I Y aI (X.field aI-finiteProjection I (X.field aI))

/-- Exact bridge to P6582's uniformly bounded physical Fourier error.
The finite Source derivative consumes these SAME coefficients. -/
theorem epsilonCoordinates_field (I : Finset ℕ) (X Y : Generator c hepsilon)
    (a : Coefficients c modes epsilon) :
    synthesis I (epsilonCoordinates c hepsilon I X Y a) =
      coefficientResponse c hepsilon I X a
        (Y.field (restrictCoefficient c modes hepsilon I a)-
          finiteProjection I (Y.field (restrictCoefficient c modes hepsilon I a))) -
      coefficientResponse c hepsilon I Y a
        (X.field (restrictCoefficient c modes hepsilon I a)-
          finiteProjection I (X.field (restrictCoefficient c modes hepsilon I a))) := by
  rw [coefficientResponse_coordinates,coefficientResponse_coordinates,← map_sub]
  rfl

/-- Exact finite projection defect, with an applicability premise that
is immediately earned for all3 actual pairs below from P6574 geometry.
DX never occurs as an assumed full-F derivative. -/
theorem finite_bracket_defect (I : Finset ℕ) (X Y Z : Generator c hepsilon)
    (a : Coefficients c modes epsilon)
    (hgeo : let aI := restrictCoefficient c modes hepsilon I a
      responseCoordinates c hepsilon I Y aI (X.field aI) -
        responseCoordinates c hepsilon I X aI (Y.field aI) = -finiteCoefficientMap I (Z.field aI)) :
    let b := finiteCoefficientMap I (S c modes hepsilon a)
    finiteDerivative c hepsilon I Y b (finiteVelocity c hepsilon I X b) -
      finiteDerivative c hepsilon I X b (finiteVelocity c hepsilon I Y b) +
        finiteVelocity c hepsilon I Z b = epsilonCoordinates c hepsilon I X Y a := by
  simp (config := {congrConsts := false}) only [finiteDerivative_coordinates,finiteVelocity_actual,synthesis_coordinates,
    epsilonCoordinates,responseCoordinates_sub]
  linear_combination hgeo

/-- The full V-vector defect, using the accepted ONE finite normed
Hessian cancellation law. It applies in particular to the whole literal
finite Source, not just to scalar readouts. -/
theorem graph_full_error (I : Finset ℕ) (X Y Z : Generator c hepsilon)
    (a : Coefficients c modes epsilon) (χ : (I → ℝ) → V)
    (hχ : ContDiffAt ℝ ∞ χ (finiteCoefficientMap I (S c modes hepsilon a)))
    (hgeo : let aI := restrictCoefficient c modes hepsilon I a
      responseCoordinates c hepsilon I Y aI (X.field aI) -
        responseCoordinates c hepsilon I X aI (Y.field aI) = -finiteCoefficientMap I (Z.field aI)) :
    let b := finiteCoefficientMap I (S c modes hepsilon a)
    T c hepsilon I X (T c hepsilon I Y χ) b -
      T c hepsilon I Y (T c hepsilon I X χ) b + T c hepsilon I Z χ b =
        fderiv ℝ χ b (epsilonCoordinates c hepsilon I X Y a) := by
  let b := finiteCoefficientMap I (S c modes hepsilon a)
  have hvel (G : Generator c hepsilon) : DifferentiableAt ℝ (finiteVelocity c hepsilon I G) b := by
    apply (finiteVelocity_hasFDerivAt c hepsilon I G b _).differentiableAt
    intro x
    rw [synthesis_coordinates,finiteProjection_S]
    exact G.admitted _ x.val
  have hc := ActualThreeBracketReturn.finite_derivation_commutator χ
    (finiteVelocity c hepsilon I X) (finiteVelocity c hepsilon I Y) b hχ (hvel X) (hvel Y)
  change T c hepsilon I X (T c hepsilon I Y χ) b -
    T c hepsilon I Y (T c hepsilon I X χ) b = _ at hc
  rw [finiteDerivative_actual c hepsilon I X a,finiteDerivative_actual c hepsilon I Y a] at hc
  change T c hepsilon I X (T c hepsilon I Y χ) b -
    T c hepsilon I Y (T c hepsilon I X χ) b + T c hepsilon I Z χ b =
      fderiv ℝ χ b (epsilonCoordinates c hepsilon I X Y a)
  rw [hc]
  change fderiv ℝ χ b (_-_)+fderiv ℝ χ b _ = _
  rw [← map_add,finite_bracket_defect c hepsilon I X Y Z a hgeo]

theorem projected_coordinates (I : Finset ℕ) (X : Generator c hepsilon)
    (a : Coefficients c modes epsilon) :
    finiteCoefficientMap I ((projectedGenerator c hepsilon I X).field c hepsilon a) =
      finiteVelocity c hepsilon I X (finiteCoefficientMap I (S c modes hepsilon a)) := by
  rw [projectedGenerator_actual,← synthesis_coordinates,coordinates_synthesis,finiteVelocity_actual]

section CoreReturn
variable {E K : Type*} [Fintype E] [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

/-- The actual graph constraint is represented by the POPULATED
projected WeightedGenerator on the old finite Expr/Finsupp(K) core.
Consequently its null representative independence and all-word domain
invariance are precisely the previously accepted theorems. -/
theorem projected_core_derivative (I : Finset ℕ) (X : Generator c hepsilon)
    (L : EuclideanSpace ℂ E →L[ℂ] K) (χ : (I → ℝ) → EuclideanSpace ℂ E)
    (Ω : Set (I → ℝ)) (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (ha : ∀ a : Coefficients c modes epsilon, finiteCoefficientMap I (S c modes hepsilon a) ∈ Ω)
    (a : Coefficients c modes epsilon) :
    value c hepsilon K
      ((projectedGenerator c hepsilon I X).deriveCoefficients c hepsilon K
        (ActualFiniteSourceCore.profileCoeff c hepsilon I L.toLinearMap χ Ω hΩ hχ ha))
      (S c modes hepsilon a) =
      L (T c hepsilon I X χ (finiteCoefficientMap I (S c modes hepsilon a))) := by
  rw [ActualFiniteSourceCore.profileCoeff_derived,projected_coordinates]
  rfl
end CoreReturn

section Actual
variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell

/-- All THREE actual promoted finite constraints, actual inverse-Gram beta
and full error vectors, for ONE arbitrary finite subset I. D_Y=-T_shiftY;
no frozen beta, prefix cutoff, HDA field or anomaly premise appears. -/
theorem actual_three_graph_errors (I : Finset ℕ) (a : Coefficients c modes η)
    (χ : (I → ℝ) → V) (hχ : ContDiffAt ℝ ∞ χ (finiteCoefficientMap I (S c modes hη a)))
    (N L : SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (Y Z : SmoothTangent.Source → SmoothTangent.Source)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    let b := finiteCoefficientMap I (S c modes hη a)
    let GN := normalG c M hM pole z hz hT hell N hN hNs
    let G_L := normalG c M hM pole z hz hT hell L hL hLs
    let GY := shiftG c M hM pole z hz hT hell Y hY hYs
    let GZ := shiftG c M hM pole z hz hT hell Z hZ hZs
    let GB := betaG c M hM pole z hz hT hell N L hN hL hNs hLs
    let GYN := normalG c M hM pole z hz hT hell (actLapse N Y)
      (actLapse_smooth N Y hN hY) (actLapse_support N Y hYs)
    let GYZ := shiftG c M hM pole z hz hT hell (sourceLie Y Z)
      (sourceLie_smooth Y Z hY hZ) (sourceLie_support Y Z hYs hZs)
    (T c hη I GN (T c hη I G_L χ) b-T c hη I G_L (T c hη I GN χ) b+T c hη I GB χ b =
      fderiv ℝ χ b (epsilonCoordinates c hη I GN G_L a)) ∧
    (-(T c hη I GY (T c hη I GN χ) b-T c hη I GN (T c hη I GY χ) b)-T c hη I GYN χ b =
      -fderiv ℝ χ b (epsilonCoordinates c hη I GY GN a)) ∧
    (T c hη I GY (T c hη I GZ χ) b-T c hη I GZ (T c hη I GY χ) b+T c hη I GYZ χ b =
      fderiv ℝ χ b (epsilonCoordinates c hη I GY GZ a)) := by
  refine ⟨?_,?_,?_⟩
  · exact graph_full_error c hη I _ _ _ a χ hχ
      (actual_NN_coordinates c M hM pole z hz hT hell I _ N L hN hL hNs hLs)
  · have he := graph_full_error c hη I _ _ _ a χ hχ
      (actual_YN_coordinates c M hM pole z hz hT hell I _ Y hY hYs N hN hNs)
    calc
      _ = -(T c hη I _ (T c hη I _ χ) _-T c hη I _ (T c hη I _ χ) _+T c hη I _ χ _) := by abel
      _ = _ := congrArg Neg.neg he
  · exact graph_full_error c hη I _ _ _ a χ hχ
      (actual_YZ_coordinates c M hM pole z hz hT hell I _ Y Z hY hZ hYs hZs)
end Actual
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFiniteGraphConstraints
end



/- Frozen input: FiniteConstraintDomain.lean -/

/-! P6584 SOURCE ONLY. The same finite Source L2 domain supports EVERY
smooth finite vector field. Raw derivatives need not be linear outside
their neighborhood; derivative-EVALUATION is proved linear on the box.
ROOT alone compiles/qualifies. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FiniteConstraintDomain
open ActualConstraintBrackets
open FiniteConstraintBox
variable {J : Type*} [Fintype J] (r : J → ℝ) (hr : ∀ j, 0 < r j)
variable (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

/- The real action is fixed by restriction from the declared scalar field,
not an independent real topology/action supplied by the application. -/
local instance realSpace : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
local instance probability : IsProbabilityMeasure (FiniteConstraintBox.measure r) :=
  FiniteConstraintBox.measure_probability r hr
local instance finiteMeasure : IsFiniteMeasure (FiniteConstraintBox.measure r) := by
  letI := FiniteConstraintBox.measure_probability r hr
  infer_instance
local instance openPos : (FiniteConstraintBox.measure r).IsOpenPosMeasure :=
  FiniteConstraintBox.measure_openPos r hr
local instance exponent : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

def profiles : Submodule 𝕜 (Parameter (J:=J) → V) where
  carrier := {f | NearSmooth r f}
  zero_mem' := NearSmooth.const 0
  add_mem' hf hg := hf.add hg
  smul_mem' z f hf := by
    obtain ⟨U,hU,hBU,hf⟩ := hf
    exact ⟨U,hU,hBU,hf.const_smul z⟩

abbrev Profile := profiles r 𝕜 V

def restriction : Profile r 𝕜 V →ₗ[𝕜] C(Box r,V) where
  toFun f := ⟨fun b => f.val (coordinates r b),f.property.restriction_continuous⟩
  map_add' f g := by ext b; rfl
  map_smul' z f := by ext b; rfl

def evaluation (positive : ∀ j, 0 < r j) :
    Profile r 𝕜 V →ₗ[𝕜] Lp V 2 (FiniteConstraintBox.measure r) := by
  letI := FiniteConstraintBox.measure_probability r positive
  exact (ContinuousMap.toLp 2 (FiniteConstraintBox.measure r) 𝕜).toLinearMap.comp (restriction r 𝕜 V)

theorem evaluation_ae (f : Profile r 𝕜 V) :
    evaluation r 𝕜 V hr f =ᵐ[FiniteConstraintBox.measure r]
      (fun b => f.val (coordinates r b)) :=
  by
    letI := FiniteConstraintBox.measure_probability r hr
    exact ContinuousMap.coeFn_toLp (p:=2) (𝕜:=𝕜) (FiniteConstraintBox.measure r) (restriction r 𝕜 V f)

def domain : Submodule 𝕜 (Lp V 2 (FiniteConstraintBox.measure r)) :=
  LinearMap.range (evaluation r 𝕜 V hr)

def nullSubmodule : Submodule 𝕜 (Profile r 𝕜 V) :=
  LinearMap.ker (evaluation r 𝕜 V hr)

def toDomain (f : Profile r 𝕜 V) : domain r hr 𝕜 V :=
  ⟨evaluation r 𝕜 V hr f,⟨f,rfl⟩⟩

theorem null_value_zero (f : Profile r 𝕜 V)
    (hf : f ∈ nullSubmodule r hr 𝕜 V) :
    ∀ a ∈ ambientBox r, f.val a = 0 := by
  letI := FiniteConstraintBox.measure_openPos r hr
  letI := FiniteConstraintBox.measure_probability r hr
  have hLp : ContinuousMap.toLp 2 (FiniteConstraintBox.measure r) 𝕜 (restriction r 𝕜 V f) = 0 := hf
  have hC : restriction r 𝕜 V f = 0 :=
    (ContinuousMap.toLp_injective (𝕜:=𝕜) (p:=2) (μ:=FiniteConstraintBox.measure r)) (by simpa (config := {congrConsts := false}) using hLp)
  intro a ha
  exact congrArg (fun q : C(Box r,V) => q (ofAmbient r a ha)) hC

/-- ALL full first derivatives vanish, at boundary as well as interior.
The proof earns this from actual positive L2 support and smoothness. -/
theorem null_derivative_zero (f : Profile r 𝕜 V)
    (hf : f ∈ nullSubmodule r hr 𝕜 V) :
    ∀ a ∈ ambientBox r, fderiv ℝ f.val a = 0 :=
  f.property.fderiv_eq_zero_on_box hr (null_value_zero r hr 𝕜 V f hf)

/-- A field supplies only its primitive finite smooth function near the
box. It does not supply an invariance, bracket or density assertion. -/
abbrev Field := Profile r ℝ (Parameter (J:=J))

def derivativeProfile (X : Field r) (f : Profile r 𝕜 V) : Profile r 𝕜 V :=
  ⟨fun a => fderiv ℝ f.val a (X.val a),by
    obtain ⟨U,hU,hBU,hf⟩ := f.property
    obtain ⟨W,hW,hBW,hX⟩ := X.property
    exact ⟨U∩W,hU.inter hW,fun a ha => ⟨hBU ha,hBW ha⟩,
      ((hf.mono inter_subset_left).fderiv_of_isOpen (hU.inter hW) (by simp (config := {congrConsts := false}))).clm_apply
        (hX.mono inter_subset_right)⟩⟩

/-- Only the restriction is claimed linear: arbitrary totalized fderiv
outside the smooth neighborhoods is not used as a linear profile map. -/
def derivativeRestriction (X : Field r) : Profile r 𝕜 V →ₗ[𝕜] C(Box r,V) where
  toFun f := restriction r 𝕜 V (derivativeProfile r 𝕜 V X f)
  map_add' f g := by
    ext b
    change fderiv ℝ (f.val+g.val) (coordinates r b) _ = _
    rw [fderiv_add
      ((f.property.contDiffAt (coordinates_mem r b)).differentiableAt (by simp (config := {congrConsts := false})))
      ((g.property.contDiffAt (coordinates_mem r b)).differentiableAt (by simp (config := {congrConsts := false})))]
    rfl
  map_smul' z f := by
    ext b
    change fderiv ℝ (z • f.val) (coordinates r b) _ = _
    rw [fderiv_const_smul ((f.property.contDiffAt (coordinates_mem r b)).differentiableAt (by simp (config := {congrConsts := false})))]
    rfl

def derivativeEvaluation (X : Field r) :
    Profile r 𝕜 V →ₗ[𝕜] Lp V 2 (FiniteConstraintBox.measure r) := by
  letI := FiniteConstraintBox.measure_probability r hr
  exact (ContinuousMap.toLp 2 (FiniteConstraintBox.measure r) 𝕜).toLinearMap.comp
    (derivativeRestriction r 𝕜 V X)

theorem derivativeEvaluation_eq (X : Field r) (f : Profile r 𝕜 V) :
    derivativeEvaluation r hr 𝕜 V X f =
      evaluation r 𝕜 V hr (derivativeProfile r 𝕜 V X f) := rfl

/-- ONE structural kernel-invariance law for EVERY field, with no
tangency condition at the box boundary. -/
theorem null_invariant (X : Field r) :
    nullSubmodule r hr 𝕜 V ≤ LinearMap.ker (derivativeEvaluation r hr 𝕜 V X) := by
  intro f hf
  letI := FiniteConstraintBox.measure_probability r hr
  have hz := null_derivative_zero r hr 𝕜 V f hf
  have hC : derivativeRestriction r 𝕜 V X f = 0 := by
    ext b
    change fderiv ℝ f.val (coordinates r b) (X.val (coordinates r b)) = 0
    rw [hz _ (coordinates_mem r b),ContinuousLinearMap.zero_apply]
  change ContinuousMap.toLp 2 (FiniteConstraintBox.measure r) 𝕜 _ = 0
  rw [hC,map_zero]

def derivativeToDomain (X : Field r) : Profile r 𝕜 V →ₗ[𝕜] domain r hr 𝕜 V :=
  (derivativeEvaluation r hr 𝕜 V X).codRestrict (domain r hr 𝕜 V)
    (fun f => ⟨derivativeProfile r 𝕜 V X f,rfl⟩)

def quotientEquivalence :
    (Profile r 𝕜 V ⧸ nullSubmodule r hr 𝕜 V) ≃ₗ[𝕜] domain r hr 𝕜 V :=
  (evaluation r 𝕜 V hr).quotKerEquivRange

/-- Genuine operator on the actual finite L2 subspace. Its SAME domain
is invariant for all fields because derivativeProfile stays in profiles. -/
def operator (X : Field r) : domain r hr 𝕜 V →ₗ[𝕜] domain r hr 𝕜 V :=
  ((nullSubmodule r hr 𝕜 V).liftQ (derivativeToDomain r hr 𝕜 V X) (by
    intro f hf
    apply Subtype.ext
    exact null_invariant r hr 𝕜 V X hf)).comp
      (quotientEquivalence r hr 𝕜 V).symm.toLinearMap

theorem operator_evaluation (X : Field r) (f : Profile r 𝕜 V) :
    operator r hr 𝕜 V X (toDomain r hr 𝕜 V f) =
      toDomain r hr 𝕜 V (derivativeProfile r 𝕜 V X f) := by
  have hq : (quotientEquivalence r hr 𝕜 V).symm (toDomain r hr 𝕜 V f) =
      (nullSubmodule r hr 𝕜 V).mkQ f := by
    apply (quotientEquivalence r hr 𝕜 V).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [operator,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hq]
  rfl

theorem operator_ae (X : Field r) (f : Profile r 𝕜 V) :
    (operator r hr 𝕜 V X (toDomain r hr 𝕜 V f)).val =ᵐ[FiniteConstraintBox.measure r]
      (fun b => fderiv ℝ f.val (coordinates r b) (X.val (coordinates r b))) := by
  rw [operator_evaluation]
  exact evaluation_ae r hr 𝕜 V _

/-- Any actual L2 representative has the same first operator image;
this equality is through the quotient, not point evaluation of L2. -/
theorem representative_independent (X : Field r) (f g : Profile r 𝕜 V)
    (hfg : evaluation r 𝕜 V hr f = evaluation r 𝕜 V hr g) :
    derivativeEvaluation r hr 𝕜 V X f = derivativeEvaluation r hr 𝕜 V X g := by
  have hnull : f-g ∈ nullSubmodule r hr 𝕜 V := by
    change evaluation r 𝕜 V hr (f-g) = 0
    rw [map_sub,hfg,sub_self]
  have hz := null_invariant r hr 𝕜 V X hnull
  simpa (config := {congrConsts := false}) only [LinearMap.mem_ker,map_sub,sub_eq_zero] using hz

def fieldBracket (X Y : Field r) : Field r :=
  derivativeProfile r ℝ (Parameter (J:=J)) X Y-
    derivativeProfile r ℝ (Parameter (J:=J)) Y X

def bracket (A B : domain r hr 𝕜 V →ₗ[𝕜] domain r hr 𝕜 V) :=
  A.comp B-B.comp A

/-- Exact commutator for well-defined common-domain products. The
finite-dimensional Schwarz law is reused, with actual profile hypotheses. -/
theorem operator_bracket (X Y : Field r) :
    bracket r hr 𝕜 V (operator r hr 𝕜 V X) (operator r hr 𝕜 V Y) =
      operator r hr 𝕜 V (fieldBracket r X Y) := by
  apply LinearMap.ext
  intro d
  obtain ⟨f,hf⟩ := d.property
  have hd : d = toDomain r hr 𝕜 V f := Subtype.ext hf.symm
  subst d
  apply Subtype.ext
  simp (config := {congrConsts := false}) only [bracket,LinearMap.sub_apply,LinearMap.comp_apply,operator_evaluation]
  apply Lp.ext
  filter_upwards [evaluation_ae r hr 𝕜 V (derivativeProfile r 𝕜 V X (derivativeProfile r 𝕜 V Y f)),
    evaluation_ae r hr 𝕜 V (derivativeProfile r 𝕜 V Y (derivativeProfile r 𝕜 V X f)),
    evaluation_ae r hr 𝕜 V (derivativeProfile r 𝕜 V (fieldBracket r X Y) f),
    Lp.coeFn_sub (evaluation r 𝕜 V hr (derivativeProfile r 𝕜 V X (derivativeProfile r 𝕜 V Y f)))
      (evaluation r 𝕜 V hr (derivativeProfile r 𝕜 V Y (derivativeProfile r 𝕜 V X f)))] with b h1 h2 h3 hsub
  change (((evaluation r 𝕜 V hr (derivativeProfile r 𝕜 V X (derivativeProfile r 𝕜 V Y f)) -
    evaluation r 𝕜 V hr (derivativeProfile r 𝕜 V Y (derivativeProfile r 𝕜 V X f)) :
      Lp V 2 (FiniteConstraintBox.measure r)) : Box r → V) b) =
      (evaluation r 𝕜 V hr (derivativeProfile r 𝕜 V (fieldBracket r X Y) f) : Box r → V) b
  rw [hsub]
  simp (config := {congrConsts := false}) only [Pi.sub_apply]
  rw [h1,h2,h3]
  exact ActualConstraintBrackets.ActualThreeBracketReturn.finite_derivation_commutator f.val X.val Y.val (coordinates r b)
    (f.property.contDiffAt (coordinates_mem r b))
    ((X.property.contDiffAt (coordinates_mem r b)).differentiableAt (by simp (config := {congrConsts := false})))
    ((Y.property.contDiffAt (coordinates_mem r b)).differentiableAt (by simp (config := {congrConsts := false})))

theorem operator_jacobi (X Y Z : Field r) :
    bracket r hr 𝕜 V (operator r hr 𝕜 V X)
        (bracket r hr 𝕜 V (operator r hr 𝕜 V Y) (operator r hr 𝕜 V Z)) +
    bracket r hr 𝕜 V (operator r hr 𝕜 V Y)
        (bracket r hr 𝕜 V (operator r hr 𝕜 V Z) (operator r hr 𝕜 V X)) +
    bracket r hr 𝕜 V (operator r hr 𝕜 V Z)
        (bracket r hr 𝕜 V (operator r hr 𝕜 V X) (operator r hr 𝕜 V Y)) = 0 :=
  ActualConstraintBrackets.ActualThreeBracketReturn.endomorphism_jacobi _ _ _
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FiniteConstraintDomain
end



/- Frozen input: FiniteConstraintDensity.lean -/

/-! P6584 SOURCE ONLY. Density is earned by separating smooth coordinates,
continuous-to-L2 density and the accepted Bochner simple-function pattern.
It is not an input to the finite-domain construction. ROOT alone compiles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FiniteConstraintDensity
open FiniteConstraintBox FiniteConstraintDomain
variable {J : Type*} [Fintype J] (r : J → ℝ) (hr : ∀ j, 0 < r j)
local instance probability : IsProbabilityMeasure (FiniteConstraintBox.measure r) :=
  FiniteConstraintBox.measure_probability r hr
local instance finiteMeasure : IsFiniteMeasure (FiniteConstraintBox.measure r) := by
  letI := FiniteConstraintBox.measure_probability r hr
  infer_instance
local instance exponent : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

def scalarConst (z : ℝ) : Profile r ℝ ℝ := ⟨fun _ => z,NearSmooth.const z⟩

def scalarProduct (f g : Profile r ℝ ℝ) : Profile r ℝ ℝ :=
  ⟨fun a => f.val a*g.val a,by
    obtain ⟨U,hU,hBU,hf⟩ := f.property
    obtain ⟨W,hW,hBW,hg⟩ := g.property
    exact ⟨U∩W,hU.inter hW,fun a ha => ⟨hBU ha,hBW ha⟩,
      (hf.mono inter_subset_left).mul (hg.mono inter_subset_right)⟩⟩

def scalarCoordinate (j : J) : Profile r ℝ ℝ :=
  ⟨fun a => a j,⟨univ,isOpen_univ,subset_univ _,(contDiff_apply ℝ ℝ j).contDiffOn⟩⟩

/-- Concrete smooth restriction algebra, containing all finite coordinate
polynomials. It is constructed before applying Stone-Weierstrass. -/
def scalarAlgebra : Subalgebra ℝ C(Box r,ℝ) where
  carrier := {f | ∃ g : Profile r ℝ ℝ, f = restriction r ℝ ℝ g}
  zero_mem' := ⟨scalarConst r 0,rfl⟩
  one_mem' := ⟨scalarConst r 1,rfl⟩
  add_mem' := by
    rintro f g ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,rfl⟩
  mul_mem' := by
    rintro f g ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨scalarProduct r u v,rfl⟩
  algebraMap_mem' z := ⟨scalarConst r z,rfl⟩

theorem scalarAlgebra_separates : (scalarAlgebra r).SeparatesPoints := by
  intro a b hab
  have hj : ∃ j, (a j).val ≠ (b j).val := by
    by_contra h
    push_neg at h
    exact hab (funext (fun j => Subtype.ext (h j)))
  obtain ⟨j,hj⟩ := hj
  exact ⟨restriction r ℝ ℝ (scalarCoordinate r j),
    ⟨_,⟨scalarCoordinate r j,rfl⟩,rfl⟩,hj⟩

theorem scalar_restriction_denseRange : DenseRange (restriction r ℝ ℝ) := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (scalarAlgebra r) (scalarAlgebra_separates r)
  have hd : Dense (scalarAlgebra r : Set C(Box r,ℝ)) := by
    apply dense_iff_closure_eq.mpr
    change ((scalarAlgebra r).topologicalClosure : Set C(Box r,ℝ)) = univ
    rw [h]
    rfl
  have heq : (scalarAlgebra r : Set C(Box r,ℝ)) = Set.range (restriction r ℝ ℝ) := by
    ext f
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g,rfl⟩
  rw [heq] at hd
  exact hd

theorem scalar_evaluation_denseRange : DenseRange (evaluation r ℝ ℝ hr) := by
  letI := FiniteConstraintBox.measure_probability r hr
  exact (ContinuousMap.toLp_denseRange ℝ (FiniteConstraintBox.measure r) ℝ
    (p:=2) (by norm_num : (2:ENNReal) ≠ ⊤)).comp
      (scalar_restriction_denseRange r)
      (ContinuousMap.toLp 2 (FiniteConstraintBox.measure r) ℝ).continuous

variable (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
local instance realSpace : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V

def scalarTensor (f : Profile r ℝ ℝ) (v : V) : Profile r 𝕜 V :=
  ⟨fun a => f.val a • v,f.property.clm (ContinuousLinearMap.toSpanSingleton ℝ v)⟩

theorem scalarTensor_evaluation (f : Profile r ℝ ℝ) (v : V) :
    evaluation r 𝕜 V hr (scalarTensor r 𝕜 V f v) =
      (ContinuousLinearMap.toSpanSingleton ℝ v).compLp (evaluation r ℝ ℝ hr f) := by
  apply Lp.ext
  filter_upwards [evaluation_ae r hr 𝕜 V (scalarTensor r 𝕜 V f v),
    (ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp (evaluation r ℝ ℝ hr f),
    evaluation_ae r hr ℝ ℝ f] with b h1 h2 h3
  rw [h1,h2,h3]
  rfl

theorem all_scalar_values_mem_closure (v : V) (f : Lp ℝ 2 (FiniteConstraintBox.measure r)) :
    (ContinuousLinearMap.toSpanSingleton ℝ v).compLp f ∈
      (domain r hr 𝕜 V).topologicalClosure := by
  let L := (ContinuousLinearMap.toSpanSingleton ℝ v).compLpL 2 (FiniteConstraintBox.measure r)
  let C := (domain r hr 𝕜 V).topologicalClosure
  have hclosed : IsClosed {g : Lp ℝ 2 (FiniteConstraintBox.measure r) | L g ∈ C} :=
    (domain r hr 𝕜 V).isClosed_topologicalClosure.preimage L.continuous
  have hsub : Set.range (evaluation r ℝ ℝ hr) ⊆ {g | L g ∈ C} := by
    rintro _ ⟨g,rfl⟩
    apply (domain r hr 𝕜 V).le_topologicalClosure
    change (ContinuousLinearMap.toSpanSingleton ℝ v).compLp (evaluation r ℝ ℝ hr g) ∈ domain r hr 𝕜 V
    rw [← scalarTensor_evaluation r hr 𝕜 V]
    exact ⟨_,rfl⟩
  exact hclosed.closure_subset_iff.mpr hsub ((scalar_evaluation_denseRange r hr) f)

/-- Density in the ACTUAL finite Bochner L2 space, for every complete
value carrier. No global value separability premise is introduced. -/
theorem domain_dense : Dense (domain r hr 𝕜 V : Set (Lp V 2 (FiniteConstraintBox.measure r))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  intro f hf
  refine Lp.induction (p:=2) (by norm_num : (2:ENNReal) ≠ ⊤)
    (fun g : Lp V 2 (FiniteConstraintBox.measure r) => g ∈ (domain r hr 𝕜 V).topologicalClosure) ?_ ?_ ?_ f
  · intro v s hs hμs
    change indicatorConstLp 2 hs hμs.ne v ∈ _
    rw [indicatorConstLp_eq_toSpanSingleton_compLp hs hμs.ne v]
    exact all_scalar_values_mem_closure r hr 𝕜 V v _
  · intro f g hf hg hdisj ihf ihg
    exact (domain r hr 𝕜 V).topologicalClosure.add_mem ihf ihg
  · exact (domain r hr 𝕜 V).isClosed_topologicalClosure
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.FiniteConstraintDensity
end



/- Frozen input: ActualFinitePhysicalReturn.lean -/

/-! P6580 actual finite Source physical comparison to W*D0, full-vector
readout return. All definitions use accepted generic unitary multiplication.
No arbitrary smooth-K/domain equality or sharp native derivative. SOURCE ONLY. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical
namespace SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFinitePhysicalReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintDomain.NullQuotient
open ActualSmoothConstraintAdmission.SpectralStages
open ActualSmoothConstraintAdmission.SourceChart
open ActualFiniteProfileAdmission ActualRegulatorCylinder ActualFiniteSourceCore
open ActualOriginalSourceFrames ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open ActualSampledConstraintReturn C2D3CompletedFieldReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT : T0^2 < 1) (hell : 0 < ell)
local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell
local notation "A₀" => Coefficients c modes η
local notation "μ₀" => ActualCoefficientBrick.actualCoefficientMeasure c modes η
local notation "W₀" => ActualNativeStrongFamily.ActualCoupledTransport.Chosen.W c M hM pole z hz hT hell

private abbrev nativeGroup : NormedAddCommGroup (K M hM) := inferInstance
attribute [local instance] nativeGroup
private abbrev nativeComplex : NormedSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeComplex
private abbrev nativeComplete : CompleteSpace (K M hM) := inferInstance
attribute [local instance] nativeComplete
private abbrev nativeInner : InnerProductSpace ℂ (K M hM) := inferInstance
attribute [local instance] nativeInner
local instance exponentAtLeastOne : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
local instance finiteProbability (I : Finset ℕ) :
    IsProbabilityMeasure (ActualFiniteHilbertComparison.measure c (epsilon := η) I) :=
  FiniteConstraintBox.measure_probability
    (fun j : I => ActualCoefficientBrick.actualRadius c modes η j.val)
    (fun j => ActualCoefficientBrick.actualRadius_positive c modes η hη j.val)
local instance coefficientProbability : IsProbabilityMeasure μ₀ :=
  ActualCoefficientBrick.actualCoefficientMeasure_isProbability c modes η hη
local instance coefficientSecondCountable : SecondCountableTopology A₀ :=
  ActualNativeStrongFamily.ActualCoupledTransport.Chosen.coefficientSecondCountable c M hM pole z hz hT hell
local instance coefficientPseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace A₀ :=
  ActualNativeStrongFamily.ActualCoupledTransport.Chosen.coefficientPseudoMetrizable c M hM pole z hz hT hell
local instance coefficientCompact : CompactSpace A₀ :=
  isCompact_univ_iff.mp (coefficientCarrier_isCompact c modes)

private theorem actual_source_unitary_congr (M : ℝ) (hM : 0 < M)
    {p b q d : D3CountingMatter.Parameter}
    (hp : D3CountingMatter.chart p) (hb : D3CountingMatter.chart b)
    (hq : D3CountingMatter.chart q) (hd : D3CountingMatter.chart d)
    (he : p = q) (hbase : b = d) :
    ActualNativeStrongFamily.ActualCoupledTransport.sourceUnitary M hM p b hp hb =
      ActualNativeStrongFamily.ActualCoupledTransport.sourceUnitary M hM q d hq hd := by
  cases he
  cases hbase
  rfl

/-- No second finite unitary is silently substituted. The old arbitrary
finite alphabet return supplies literally the accepted infinite native
unitary at this original finite restriction; sourceMass_finite supplies
the source frame, with mass(0)=z and proof irrelevance for chart proofs. -/
theorem continuumW_chosen (I : Finset ℕ) (a : A₀) :
    let p := parameter c M hM pole z hz hT hell I a
    let hp := parameter_admissible c M hM pole z hz hT hell I a
    continuumW M hM pole c (labels I) z hz p hp
      (by
        rw [← sourceMass_finite c M hM pole (labels I) z hz p hp,parameter_direction]
        exact ActualSmoothConstraintAdmission.Common.chosenBrick_source_chart c M hM pole z hz hT hell _)
      (by simpa (config := {congrConsts := false}) only [mass_zero] using hz) =
    W₀ (restrictCoefficient c modes hη I a) := by
  have hp := parameter_admissible c M hM pole z hz hT hell I a
  have hu := (ActualInfiniteNativeReturn.finiteAlphabet_return c hη
    (ActualSmoothConstraintAdmission.Common.epsilon_small c M hM pole z hz hT hell)
    (restrictCoefficient c modes hη I a) (labels I)
    (parameter c M hM pole z hz hT hell I a) hp
    (parameter_direction c M hM pole z hz hT hell I a).symm M hM pole).2.2
  have hm := sourceMass_finite c M hM pole (labels I) z hz
    (parameter c M hM pole z hz hT hell I a) hp
  rw [parameter_direction] at hm
  dsimp only
  apply congrArg₂ (fun (P Q : K M hM ≃ₗᵢ[ℂ] K M hM) => P.trans Q.symm)
  · dsimp only [ActualInfiniteNativeReturn.Chosen.unitary,
      ActualInfiniteNativeReturn.Chosen.perturbation,
      ActualInfiniteNativeReturn.wholeFieldUnitary] at hu ⊢
    exact hu.symm
  · dsimp only
      [ActualNativeStrongFamily.ActualCoupledTransport.Chosen.frame,
       ActualNativeStrongFamily.ActualCoupledTransport.Chosen.massParameter]
    exact actual_source_unitary_congr M hM _ _ _ _ hm.symm
      (mass_zero M hM pole c (labels I) z hz)

def Qat (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (a : A₀) : EuclideanSpace ℂ (FiniteSource M hM n) →ₗᵢ[ℂ] K M hM :=
  (sampledW M hM pole c (labels I) z hz n
    (parameter c M hM pole z hz hT hell I a) (hn I a).1.1 (hn I a).2.2.1 (hn I a).2.2.2).symm.toLinearIsometry.comp
      (fieldIsometry M hM n)

theorem Qat_untwist (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (a : A₀) (v : EuclideanSpace ℂ (FiniteSource M hM n)) :
    W₀ (restrictCoefficient c modes hη I a) (Qat c M hM pole z hz hT hell I n hn a v) =
      fieldIsometry M hM n (actualFiniteSourceRelative M hM pole c (labels I) z hz n
        (parameter c M hM pole z hz hT hell I a) v) := by
  have hh := actual_untwisted_Q M hM pole c (labels I) z hz n
    (parameter c M hM pole z hz hT hell I a)
    (hn I a).1.1 (hn I a).2.1.1 (hn I a).2.1.2 (hn I a).2.2.1 (hn I a).2.2.2 v
  have hw := continuumW_chosen c M hM pole z hz hT hell I a
  dsimp only at hw
  simpa (config := {congrConsts := false}) only [hw,Qat,Qvalue,
    LinearIsometry.comp_apply,LinearIsometryEquiv.coe_toLinearIsometry] using hh

/-- Every full finite graph error remains the SAME full native vector
norm under the actual sampled physical map. No scalar norm surrogate. -/
theorem Qat_full_error_norm (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (a : A₀) (e : EuclideanSpace ℂ (FiniteSource M hM n)) :
    ‖Qat c M hM pole z hz hT hell I n hn a e‖ = ‖e‖ :=
  (Qat c M hM pole z hz hT hell I n hn a).norm_map e

/-- The literal native bounded readout compressed through the actual
sampled-Q isometry; this is P6519(8.1), retaining the embedding coordinate.
No native readout is required to preserve the differential domain. -/
def finiteReadout (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (a : A₀) (O : K M hM →L[ℂ] K M hM) :
    EuclideanSpace ℂ (FiniteSource M hM n) →L[ℂ] EuclideanSpace ℂ (FiniteSource M hM n) :=
  let Q := (Qat c M hM pole z hz hT hell I n hn a).toContinuousLinearMap
  Q.adjoint.comp (O.comp Q)

private theorem actual_compressed_readout
    {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : E →L[ℂ] K) (O : K →L[ℂ] K) (v w : E) :
    inner ℂ v ((Q.adjoint.comp (O.comp Q)) w) = inner ℂ (Q v) (O (Q w)) :=
  ContinuousLinearMap.adjoint_inner_right Q v (O (Q w))

theorem finiteReadout_actual (I : Finset ℕ) (n : ℕ)
    (hn : ∀ (J : Finset ℕ) (a : A₀), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
    (a : A₀) (O : K M hM →L[ℂ] K M hM)
    (v w : EuclideanSpace ℂ (FiniteSource M hM n)) :
    inner ℂ v (finiteReadout c M hM pole z hz hT hell I n hn a O w) =
      inner ℂ (Qat c M hM pole z hz hT hell I n hn a v)
        (O (Qat c M hM pole z hz hT hell I n hn a w)) := by
  exact actual_compressed_readout (E := EuclideanSpace ℂ (FiniteSource M hM n))
    (K := K M hM) (Qat c M hM pole z hz hT hell I n hn a).toContinuousLinearMap O v w

def boxCoordinates (I : Finset ℕ) (b : ActualFiniteHilbertComparison.Box c (epsilon := η) I) : I → ℝ :=
  fun j => (b j).val

theorem boxCoordinates_continuous (I : Finset ℕ) :
    Continuous (boxCoordinates c M hM pole z hz hT hell I) :=
  FiniteConstraintBox.coordinates_continuous
    (fun j : I => ActualCoefficientBrick.actualRadius c modes η j.val)

theorem boxCoordinates_restrict (I : Finset ℕ) (a : A₀) :
    boxCoordinates c M hM pole z hz hT hell I (ActualFiniteHilbertComparison.restrict c I a) =
      finiteCoefficientMap I (S c modes hη a) := by
  funext j
  exact (coefficient_extract c hη a j.val).symm

private theorem actual_inverse_continuous_toLp
    {A V : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] [SecondCountableTopology A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [Fact (1 ≤ (2 : ENNReal))]
    (μ : Measure A) [IsFiniteMeasure μ]
    (U : A → V ≃ₗᵢ[ℂ] V)
    (hU : Continuous (fun p : A × V => U p.1 p.2))
    (hUi : Continuous (fun p : A × V => (U p.1).symm p.2))
    (hid : StronglyMeasurable (id : A → A)) (f : C(A,V)) :
    (ActualNativeStrongFamily.UnitaryLp.familyUnitary μ U hU hUi hid).symm
      (ContinuousMap.toLp 2 μ ℂ f) =ᵐ[μ]
        (fun a => (U a).symm (f a)) := by
  filter_upwards [ActualNativeStrongFamily.UnitaryLp.familyUnitary_symm_ae
    μ U hU hUi hid (ContinuousMap.toLp 2 μ ℂ f),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ f] with a h1 h2
  rw [h1,h2]

private theorem actual_inverse_from_forward
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] V) (x y : V) (h : U x = y) : U.symm y = x := by
  rw [← h,LinearIsometryEquiv.symm_apply_apply]

private theorem actual_continuous_pullback_toLp
    {A B V : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] [SecondCountableTopology A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [CompactSpace B] [SecondCountableTopology B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [Fact (1 ≤ (2 : ENNReal))]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (r : A → B) (hr : MeasurePreserving r μ ν) (f : C(B,V)) (g : C(A,V))
    (h : ∀ a, f (r a) = g a) :
    Lp.compMeasurePreservingₗᵢ ℂ r hr (ContinuousMap.toLp 2 ν ℂ f) =
      ContinuousMap.toLp 2 μ ℂ g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 ν ℂ f) hr,
    hr.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ν f),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ g] with a h1 h2 h3
  change (Lp.compMeasurePreservingₗᵢ ℂ r hr (ContinuousMap.toLp 2 ν ℂ f)) a =
    ((ContinuousMap.toLp 2 ν ℂ f) ∘ r) a at h1
  rw [h1]
  simp (config := {congrConsts := false}) only [Function.comp_apply]
  rw [h2,h3]
  exact h a

private theorem actual_unitary_comparison_return
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (U : W ≃ₗᵢ[ℂ] W) (T : V ≃ₗᵢ[ℂ] V) (J : V →ₗᵢ[ℂ] W)
    (f : V) (g : W) (h : J f = g) :
    (U.symm.toLinearIsometry.comp (J.comp T.toLinearIsometry)) (T.symm f) = U.symm g := by
  change U.symm (J (T (T.symm f))) = U.symm g
  rw [LinearIsometryEquiv.apply_symm_apply,h]

section ActualProfile
variable (I : Finset ℕ) (n : ℕ)
variable (hn : ∀ (J : Finset ℕ) (a : Coefficients c modes (ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell)), parameter c M hM pole z hz hT hell J a ∈
      sourceStage c (labels J) M hM pole z hz n)
variable (χ : (Fin (Fintype.card I) → ℝ) → EuclideanSpace ℂ (FiniteSource M hM n))
variable (Ω : Set (Fin (Fintype.card I) → ℝ))
variable (hΩ : IsOpen Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
variable (haχ : ∀ a : Coefficients c modes (ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell), parameter c M hM pole z hz hT hell I a ∈ Ω)

def finiteCoefficientProfile : C(ActualFiniteHilbertComparison.Box c (epsilon := η) I,K M hM) :=
  ⟨fun b => fieldIsometry M hM n (relativeProfile c M hM pole z hz I n χ
      (boxCoordinates c M hM pole z hz hT hell I b)),by
    have hR := relativeProfile_smooth c M hM pole z hz I n χ Ω hχ
    have hmem (b : ActualFiniteHilbertComparison.Box c (epsilon := η) I) :
        boxCoordinates c M hM pole z hz hT hell I b ∈
          profileStage c M hM pole z hz I n Ω := by
      let a := ActualFiniteHilbertComparison.extend c hη I b
      have he : boxCoordinates c M hM pole z hz hT hell I b =
          finiteCoefficientMap I (S c modes hη a) := by
        rw [← boxCoordinates_restrict c M hM pole z hz hT hell I a,
          ActualFiniteHilbertComparison.restrict_extend]
      rw [he]
      change reindex I (finiteCoefficientMap I (S c modes hη a)) ∈
        sourceStage c (labels I) M hM pole z hz n ∩ Ω
      rw [← parameter_coordinates c M hM pole z hz hT hell]
      exact ⟨hn I a,haχ a⟩
    apply (fieldIsometry M hM n).continuous.comp
    apply continuous_iff_continuousAt.mpr
    intro b
    exact (hR.continuousOn.continuousAt
      ((profileStage_open c M hM pole z hz I n Ω hΩ).mem_nhds (hmem b))).comp
        (boxCoordinates_continuous c M hM pole z hz hT hell I).continuousAt⟩

def finitePhysicalLp :
    Lp (K M hM) 2 (ActualFiniteHilbertComparison.measure c (epsilon := η) I) :=
  (ActualFiniteHilbertComparison.finiteMultiplication c M hM pole z hz hT hell I).symm
    (ContinuousMap.toLp 2 (ActualFiniteHilbertComparison.measure c I) ℂ
      (finiteCoefficientProfile c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ))

theorem finitePhysicalLp_actual :
    finitePhysicalLp c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ
      =ᵐ[ActualFiniteHilbertComparison.measure c (epsilon := η) I]
    (fun b => Qat c M hM pole z hz hT hell I n hn
      (ActualFiniteHilbertComparison.extend c hη I b)
      (χ (parameter c M hM pole z hz hT hell I (ActualFiniteHilbertComparison.extend c hη I b)))) := by
  have h := actual_inverse_continuous_toLp
    (ActualFiniteHilbertComparison.measure c (epsilon := η) I)
    (ActualFiniteHilbertComparison.finiteW c M hM pole z hz hT hell I)
    (ActualFiniteHilbertComparison.finiteW_joint_continuous c M hM pole z hz hT hell I)
    (ActualFiniteHilbertComparison.finiteW_inverse_joint_continuous c M hM pole z hz hT hell I)
    stronglyMeasurable_id
    (finiteCoefficientProfile c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)
  have hpoint (b : ActualFiniteHilbertComparison.Box c (epsilon := η) I) :
      (ActualFiniteHilbertComparison.finiteW c M hM pole z hz hT hell I b).symm
        (finiteCoefficientProfile c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ b) =
      Qat c M hM pole z hz hT hell I n hn
        (ActualFiniteHilbertComparison.extend c hη I b)
        (χ (parameter c M hM pole z hz hT hell I (ActualFiniteHilbertComparison.extend c hη I b))) := by
    let a := ActualFiniteHilbertComparison.extend c hη I b
    have hi : restrictCoefficient c modes hη I a = a := by
      rw [← ActualFiniteHilbertComparison.extend_restrict c hη I a,
        ActualFiniteHilbertComparison.restrict_extend]
    have hc : boxCoordinates c M hM pole z hz hT hell I b = finiteCoefficientMap I (S c modes hη a) := by
      rw [← boxCoordinates_restrict c M hM pole z hz hT hell I a,
        ActualFiniteHilbertComparison.restrict_extend]
    have hQ := Qat_untwist c M hM pole z hz hT hell I n hn a
      (χ (parameter c M hM pole z hz hT hell I a))
    simp (config := {congrConsts := false}) only [hi] at hQ
    have hinv := actual_inverse_from_forward (W₀ a) _ _ hQ
    have hf : relativeProfile c M hM pole z hz I n χ
        (boxCoordinates c M hM pole z hz hT hell I b) =
        actualFiniteSourceRelative M hM pole c (labels I) z hz n
          (parameter c M hM pole z hz hT hell I a)
          (χ (parameter c M hM pole z hz hT hell I a)) := by
      simp (config := {congrConsts := false}) only
        [relativeProfile,hc,← parameter_coordinates c M hM pole z hz hT hell I a]
    have hlift := congrArg (fun v : EuclideanSpace ℂ (FiniteSource M hM n) =>
      (W₀ a).symm (fieldIsometry M hM n v)) hf
    simpa (config := {congrConsts := false}) only
      [ActualFiniteHilbertComparison.finiteW,finiteCoefficientProfile] using hlift.trans hinv
  simpa (config := {congrConsts := false}) only
    [finitePhysicalLp,ActualFiniteHilbertComparison.finiteMultiplication] using
      h.trans (Eventually.of_forall hpoint)

/-- Exact comparison into the accepted computed common core. This is
the concrete image inclusion needed by the original finite graph model,
not an equality between independently described dense domains. -/
theorem coefficientLp_return :
    ActualFiniteHilbertComparison.bareLift c hη (K M hM) I
      (ContinuousMap.toLp 2 (ActualFiniteHilbertComparison.measure c (epsilon := η) I) ℂ
        (finiteCoefficientProfile c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)) =
    evaluation c hη (K M hM)
      (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ) := by
  have hpoint (a : A₀) :
      finiteCoefficientProfile c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ
        (ActualFiniteHilbertComparison.restrict c I a) =
      continuousEvaluation c hη (K M hM)
        (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ) a := by
    have hf : relativeProfile c M hM pole z hz I n χ
        (boxCoordinates c M hM pole z hz hT hell I (ActualFiniteHilbertComparison.restrict c I a)) =
        actualFiniteSourceRelative M hM pole c (labels I) z hz n
          (parameter c M hM pole z hz hT hell I a)
          (χ (parameter c M hM pole z hz hT hell I a)) := by
      simp (config := {congrConsts := false}) only [relativeProfile,
        boxCoordinates_restrict c M hM pole z hz hT hell I a,
        ← parameter_coordinates c M hM pole z hz hT hell I a]
    simpa (config := {congrConsts := false}) only
      [finiteCoefficientProfile,continuousEvaluation_apply,actualSourceCoeff_value] using
      congrArg (fieldIsometry M hM n) hf
  have h := actual_continuous_pullback_toLp μ₀
    (ActualFiniteHilbertComparison.measure c (epsilon := η) I)
    (ActualFiniteHilbertComparison.restrict c I)
    (ActualFiniteHilbertComparison.restrict_measurePreserving c hη I)
    (finiteCoefficientProfile c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)
    (continuousEvaluation c hη (K M hM)
      (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)) hpoint
  dsimp only [ActualSmoothConstraintDomain.NullQuotient.evaluation] at h ⊢
  simpa (config := {congrConsts := false}) only
    [ActualFiniteHilbertComparison.bareLift,
     LinearMap.comp_apply,ContinuousLinearMap.coe_coe] using h

theorem physicalLp_common_domain :
    ActualFiniteHilbertComparison.covariantLift c M hM pole z hz hT hell I
      (finitePhysicalLp c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ) =
    (ActualWTwistedDomain.equivalence c M hM pole z hz hT hell
      (quotientToActualDomain c hη (K M hM) ((nullSubmodule c hη (K M hM)).mkQ
        (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)))).val := by
  have heval := quotientToActualDomain_mk_coe c hη (K M hM)
    (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)
  have hdomain := (ActualWTwistedDomain.embedding_actual c M hM pole z hz hT hell
    (quotientToActualDomain c hη (K M hM) ((nullSubmodule c hη (K M hM)).mkQ
      (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)))).trans
    (congrArg (fun ψ : Lp (K M hM) 2 μ₀ =>
      (ActualFiniteHilbertComparison.fullMultiplication c M hM pole z hz hT hell).symm ψ) heval)
  have hphysical := actual_unitary_comparison_return
    (ActualFiniteHilbertComparison.fullMultiplication c M hM pole z hz hT hell)
    (ActualFiniteHilbertComparison.finiteMultiplication c M hM pole z hz hT hell I)
    (ActualFiniteHilbertComparison.bareLift c hη (K M hM) I)
    (ContinuousMap.toLp 2 (ActualFiniteHilbertComparison.measure c (epsilon := η) I) ℂ
      (finiteCoefficientProfile c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ))
    (evaluation c hη (K M hM)
      (actualSourceCoeff c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ))
    (coefficientLp_return c M hM pole z hz hT hell I n hn χ Ω hΩ hχ haχ)
  simpa (config := {congrConsts := false}) only
    [ActualFiniteHilbertComparison.covariantLift,finitePhysicalLp] using hphysical.trans hdomain.symm

end ActualProfile
end SixBirdsQGGR.Continuum.ActualFiniteConstraintCore.ActualFinitePhysicalReturn
end




end
