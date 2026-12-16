import SixBirdsQGGR.Continuum.KruskalTwoEndDefiningFunction
import SixBirdsQGGR.Continuum.KruskalConformalAnalyticDescent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
P5532 SOURCE ONLY, original V2.C2.FAMILY. The owning two-end overlap is
accepted; the exact two-end quotient/scalar owners remain proposed until
parent qualification. This source fixes THEIR existing carrier, topology and
scalar. Actual native/right/left parameters and all nine analytic changes
construct the analytic atlas. Actual mfderiv inverses/transport and analyticity
and zero-regularity of the EXISTING scalar are earned below. No atlas,
Jacobian, scalar regularity or derivative endpoint is supplied as an input.
Whole native UV<1, BOTH all-real-R ends and whole sphere/poles remain.
No global metric/Future, boundary model, causal or optional T23 claim is made.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalTwoEndAnalyticDescent
open C2GlobalSphere C2KruskalConformalEnd C2KruskalTwoEndOverlap
open C2KruskalGluedConformalEnd (Cross cross_iff_invariants)
open C2KruskalTwoEndQuotient
open C2KruskalTwoEndDefiningFunction
  (conformalFactor factor_native factor_right factor_left zero_locus_point_return zeroSection rightZero leftZero)

variable (M : ℝ) (hM : 0 < M)

abbrev Space := ProductSpace
abbrev E := E2 × E2
abbrev H := ModelProd E2 E2
abbrev I := ProductModel
abbrev Native (x : Space) := TangentSpace I x

/-- Accepted structural product-model homeomorphism; no new carrier. -/
abbrev modelHomeomorph := C2KruskalConformalAnalyticDescent.modelHomeomorph

/-- The already accepted actual inverse formula on UV<1,U<0. -/
def inverseRight (x : Space) : Space :=
  C2KruskalConformalAnalyticDescent.inverseNative M hM x

def inverseLeft (x : Space) : Space := inverseRight M hM (swapProduct x)
def toLeftNative (x : Space) : Space := swapProduct (toNative M x)

private theorem inverseRight_fromNative (x : FullTarget) :
    inverseRight M hM x.val = fromNative M hM x := rfl

private theorem inverseLeft_fromNative (x : FullTarget) :
    inverseLeft M hM x.val = fromNative M hM (nativeSwap x) := rfl

private theorem radialRho_analyticAt (z : E2) (hz : z 0 * z 1 < (1 : ℝ)) :
    ContDiffAt ℝ ω (fun w : E2 => (C2Kruskal.radius M hM (w 0 * w 1))⁻¹) z := by
  have hp : ContDiffAt ℝ ω (fun w : E2 => w 0 * w 1) z := by fun_prop
  have hr := (C2Kruskal.radius_analyticAt M hM hz).contDiffAt.comp z hp
  exact hr.inv (ne_of_gt (C2Kruskal.radius_spec M hM hz).1)

private theorem swapProduct_analyticAt (x : Space) : ContMDiffAt I I ω swapProduct x := by
  have hs : ContDiffAt ℝ ω (fun z : E2 => angles (z 1) (z 0)) x.1 := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ ω (fun z : E2 => z 1) x.1
      exact (angleProj 1).contDiff.contDiffAt
    · change ContDiffAt ℝ ω (fun z : E2 => z 0) x.1
      exact (angleProj 0).contDiff.contDiffAt
  exact hs.contMDiffAt.prodMap contMDiffAt_id

/-- Actual left inverse is analytic on the ENTIRE native V<0 overlap. -/
theorem actual_left_inverse_overlap_analytic (x : Space)
    (hx : x ∈ productDomain) (hv : x.1 1 < (0 : ℝ)) :
    ContMDiffAt I I ω (inverseLeft M hM) x := by
  have hs : swapProduct x ∈ productDomain := by
    change x.1 1 * x.1 0 < (1 : ℝ)
    simpa (config := {congrConsts := false}) only [mul_comm] using hx
  exact (C2KruskalConformalAnalyticDescent.actual_inverse_overlap_analytic M hM
    (swapProduct x) hs hv).comp x (swapProduct_analyticAt x)

private theorem toLeftNative_analyticAt (x : Space) (hx : x ∈ positiveDomain) :
    ContMDiffAt I I ω (toLeftNative M) x :=
  (swapProduct_analyticAt (toNative M x)).comp x (native_overlap_analytic M x hx)

include hM in
/-- NEW analytic right/left hinge on its actual earned threshold source. -/
theorem actual_cross_transition_analytic (x : EndSpace) (hx : x ∈ transitionDomain M) :
    ContMDiffAt I I ω (transition M) x := by
  have hc : CrossRL M hM x (transition M x) :=
    (crossRL_iff_transition M hM x (transition M x)).mpr ⟨hx, rfl⟩
  have hR : (0 : ℝ) < omega x := by
    rcases hc with ⟨hR, hS, hp⟩
    exact hR
  have hF : C2Kruskal.radialF M (omega x)⁻¹ ≠ (0 : ℝ) := by
    intro hz
    have he := ((crossRL_iff_invariants M hM x (transition M x)).mp hc).2.2.2
    change C2Kruskal.radialF M (omega x)⁻¹ *
      Real.exp ((x.1 0 + (transition M x).1 0) / (4 * M)) = (1 : ℝ) at he
    rw [hz, zero_mul] at he
    exact zero_ne_one he
  have hi : ContDiffAt ℝ ω (fun z : E2 => (z 1)⁻¹) x.1 :=
    (angleProj 1).contDiff.contDiffAt.inv (ne_of_gt hR)
  have hscalar : ContDiffAt ℝ ω (C2Kruskal.radialF M) ((omega x)⁻¹) :=
    (C2Kruskal.radialF_analytic M ((omega x)⁻¹)).contDiffAt
  have hf : ContDiffAt ℝ ω (fun z : E2 => C2Kruskal.radialF M ((z 1)⁻¹)) x.1 :=
    ContDiffAt.comp (g := C2Kruskal.radialF M)
      (f := fun z : E2 => (z 1)⁻¹) x.1 hscalar hi
  have hl := hf.log hF
  have ht : ContDiffAt ℝ ω (fun z : E2 =>
      angles (-z 0 - 4 * M * Real.log (C2Kruskal.radialF M (z 1)⁻¹)) (z 1)) x.1 := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ ω (fun z : E2 =>
        -z 0 - 4 * M * Real.log (C2Kruskal.radialF M (z 1)⁻¹)) x.1
      exact (angleProj 0).contDiff.contDiffAt.neg.sub (contDiffAt_const.mul hl)
    · change ContDiffAt ℝ ω (fun z : E2 => z 1) x.1
      exact (angleProj 1).contDiff.contDiffAt
  exact ht.contMDiffAt.prodMap contMDiffAt_id

inductive Piece where
  | native | right | left
  deriving DecidableEq, Fintype

def domainSet : Piece → Set Space
  | .native => productDomain
  | .right => Set.univ
  | .left => Set.univ

abbrev Domain (a : Piece) := ↥(domainSet a)

private theorem domain_open (a : Piece) : IsOpen (domainSet a) := by
  cases a
  · exact productDomain_open
  · exact isOpen_univ
  · exact isOpen_univ

def embedding : (a : Piece) → Domain a → Glued M hM
  | .native, x => intoNative M hM x
  | .right, x => intoRight M hM x.val
  | .left, x => intoLeft M hM x.val

private theorem embedding_open (a : Piece) : IsOpenEmbedding (embedding M hM a) := by
  cases a
  · exact (actual_open_embeddings M hM).1
  · exact (actual_open_embeddings M hM).2.1.comp isOpen_univ.isOpenEmbedding_subtypeVal
  · exact (actual_open_embeddings M hM).2.2.comp isOpen_univ.isOpenEmbedding_subtypeVal

instance domain_nonempty (a : Piece) : Nonempty (Domain a) := by
  cases a
  · exact ⟨⟨bifurcationSphere north, bifurcationSphere_in_domain north⟩⟩
  · exact ⟨⟨bifurcationSphere north, Set.mem_univ _⟩⟩
  · exact ⟨⟨bifurcationSphere north, Set.mem_univ _⟩⟩

instance glued_nonempty : Nonempty (Glued M hM) :=
  ⟨intoRight M hM (bifurcationSphere north)⟩

def embeddingPartial (a : Piece) : OpenPartialHomeomorph (Domain a) (Glued M hM) :=
  (embedding_open M hM a).toOpenPartialHomeomorph (embedding M hM a)

/-- Actual parameters on the EXISTING three-piece quotient topology. -/
def parameter (a : Piece) : OpenPartialHomeomorph Space (Glued M hM) :=
  (embeddingPartial M hM a).lift_openEmbedding (domain_open a).isOpenEmbedding_subtypeVal

@[simp] theorem parameter_source (a : Piece) : (parameter M hM a).source = domainSet a := by
  simp (config := {congrConsts := false}) [parameter, embeddingPartial]

@[simp] theorem parameter_target (a : Piece) :
    (parameter M hM a).target = Set.range (embedding M hM a) := by
  simp (config := {congrConsts := false}) [parameter, embeddingPartial]

theorem parameter_apply (a : Piece) (x : Domain a) :
    parameter M hM a x.val = embedding M hM a x := by
  rw [parameter, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact congrFun ((embedding_open M hM a).toOpenPartialHomeomorph_apply (embedding M hM a)) x

theorem parameter_inverse (a : Piece) (x : Domain a) :
    (parameter M hM a).symm (embedding M hM a x) = x.val := by
  change ((embeddingPartial M hM a).symm (embedding M hM a x)).val = x.val
  exact congrArg (fun y : Domain a => y.val)
    ((embedding_open M hM a).toOpenPartialHomeomorph_left_inv (embedding M hM a) (x := x))

theorem parameter_cover (z : Glued M hM) : ∃ a : Piece, z ∈ (parameter M hM a).target := by
  rcases cover M hM z with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨.native, by rw [parameter_target]; exact ⟨x, rfl⟩⟩
  · exact ⟨.right, by rw [parameter_target]; exact ⟨⟨x, Set.mem_univ _⟩, rfl⟩⟩
  · exact ⟨.left, by rw [parameter_target]; exact ⟨⟨x, Set.mem_univ _⟩, rfl⟩⟩

def changeMap (a b : Piece) : OpenPartialHomeomorph Space Space :=
  (parameter M hM a).trans (parameter M hM b).symm

private theorem change_data (a b : Piece) (x : Space)
    (hx : x ∈ (changeMap M hM a b).source) :
    x ∈ domainSet a ∧ changeMap M hM a b x ∈ domainSet b ∧
      parameter M hM b (changeMap M hM a b x) = parameter M hM a x := by
  exact ⟨(parameter_source M hM a) ▸ hx.1,
    (parameter_source M hM b) ▸ ((parameter M hM b).map_target hx.2),
    (parameter M hM b).right_inv hx.2⟩

private theorem native_right_data (x : Space)
    (hx : x ∈ (changeMap M hM .native .right).source) :
    x ∈ productDomain ∧ x.1 0 < (0 : ℝ) ∧
      changeMap M hM .native .right x = inverseRight M hM x := by
  have hd := change_data M hM .native .right x hx
  let y := changeMap M hM .native .right x
  have hc : Cross M (⟨x, hd.1⟩ : FullTarget) y := by
    apply (native_right_eq_iff M hM _ _).mp
    exact (parameter_apply M hM .native ⟨x, hd.1⟩).symm.trans
      (hd.2.2.symm.trans (parameter_apply M hM .right ⟨y, hd.2.1⟩))
  have hu : x.1 0 < (0 : ℝ) := by
    have he := ((cross_iff_invariants M hM _ _).mp hc).1
    change x.1 0 = -Real.exp (-(y.1 0 / (4 * M))) at he
    rw [he]
    exact neg_neg_of_pos (Real.exp_pos _)
  have hp : nativePoint M hM y hc.1 = (⟨x, hd.1⟩ : FullTarget) := Subtype.ext hc.2
  have hi : fromNative M hM (⟨x, hd.1⟩ : FullTarget) = y :=
    (congrArg (fromNative M hM) hp).symm.trans ((native_inverse_return M hM).1 y hc.1)
  exact ⟨hd.1, hu, hi.symm⟩

private theorem right_native_data (x : Space)
    (hx : x ∈ (changeMap M hM .right .native).source) :
    x ∈ positiveDomain ∧ changeMap M hM .right .native x = toNative M x := by
  have hd := change_data M hM .right .native x hx
  let y := changeMap M hM .right .native x
  have hc : Cross M (⟨y, hd.2.1⟩ : FullTarget) x := by
    apply (native_right_eq_iff M hM _ _).mp
    exact (parameter_apply M hM .native ⟨y, hd.2.1⟩).symm.trans
      (hd.2.2.trans (parameter_apply M hM .right ⟨x, hd.1⟩))
  exact ⟨hc.1, hc.2.symm⟩

private theorem native_left_data (x : Space)
    (hx : x ∈ (changeMap M hM .native .left).source) :
    x ∈ productDomain ∧ x.1 1 < (0 : ℝ) ∧
      changeMap M hM .native .left x = inverseLeft M hM x := by
  have hd := change_data M hM .native .left x hx
  let y := changeMap M hM .native .left x
  have hc : CrossLeft M (⟨x, hd.1⟩ : FullTarget) y := by
    apply (native_left_eq_iff M hM _ _).mp
    exact (parameter_apply M hM .native ⟨x, hd.1⟩).symm.trans
      (hd.2.2.symm.trans (parameter_apply M hM .left ⟨y, hd.2.1⟩))
  have hv : x.1 1 < (0 : ℝ) := by
    have he := ((cross_iff_invariants M hM (nativeSwap ⟨x, hd.1⟩) y).mp hc).1
    change x.1 1 = -Real.exp (-(y.1 0 / (4 * M))) at he
    rw [he]
    exact neg_neg_of_pos (Real.exp_pos _)
  have hp : nativePoint M hM y hc.1 = nativeSwap (⟨x, hd.1⟩ : FullTarget) :=
    Subtype.ext hc.2
  have hi : fromNative M hM (nativeSwap (⟨x, hd.1⟩ : FullTarget)) = y :=
    (congrArg (fromNative M hM) hp).symm.trans ((native_inverse_return M hM).1 y hc.1)
  exact ⟨hd.1, hv, hi.symm⟩

private theorem left_native_data (x : Space)
    (hx : x ∈ (changeMap M hM .left .native).source) :
    x ∈ positiveDomain ∧ changeMap M hM .left .native x = toLeftNative M x := by
  have hd := change_data M hM .left .native x hx
  let y := changeMap M hM .left .native x
  have hc : CrossLeft M (⟨y, hd.2.1⟩ : FullTarget) x := by
    apply (native_left_eq_iff M hM _ _).mp
    exact (parameter_apply M hM .native ⟨y, hd.2.1⟩).symm.trans
      (hd.2.2.trans (parameter_apply M hM .left ⟨x, hd.1⟩))
  rcases (crossLeft_iff_native_point M hM (⟨y, hd.2.1⟩ : FullTarget) x).mp hc with ⟨hp, he⟩
  exact ⟨hp, (congrArg Subtype.val he).symm⟩

private theorem crossRL_symm {z w : EndSpace} (h : CrossRL M hM z w) :
    CrossRL M hM w z := by
  rcases h with ⟨hz, hw, hp⟩
  exact ⟨hw, hz, ((congrArg nativeSwap hp).trans
    (nativeSwap_involutive (nativePoint M hM w hw))).symm⟩

private theorem right_left_data (x : Space)
    (hx : x ∈ (changeMap M hM .right .left).source) :
    x ∈ transitionDomain M ∧ changeMap M hM .right .left x = transition M x := by
  have hd := change_data M hM .right .left x hx
  let y := changeMap M hM .right .left x
  have hc : CrossRL M hM x y := by
    apply (right_left_eq_iff M hM x y).mp
    exact (parameter_apply M hM .right ⟨x, hd.1⟩).symm.trans
      (hd.2.2.symm.trans (parameter_apply M hM .left ⟨y, hd.2.1⟩))
  have hi := (crossRL_iff_transition M hM x y).mp hc
  exact ⟨hi.1, hi.2.symm⟩

private theorem left_right_data (x : Space)
    (hx : x ∈ (changeMap M hM .left .right).source) :
    x ∈ transitionDomain M ∧ changeMap M hM .left .right x = transition M x := by
  have hd := change_data M hM .left .right x hx
  let y := changeMap M hM .left .right x
  have hc : CrossRL M hM y x := by
    apply (left_right_eq_iff M hM x y).mp
    exact (parameter_apply M hM .left ⟨x, hd.1⟩).symm.trans
      (hd.2.2.symm.trans (parameter_apply M hM .right ⟨y, hd.2.1⟩))
  have hi := (crossRL_iff_transition M hM x y).mp (crossRL_symm M hM hc)
  exact ⟨hi.1, hi.2.symm⟩

private theorem native_at_of_eqOn_open (f g : Space → Space) (W : Set Space)
    (hW : IsOpen W) (x : Space) (hx : x ∈ W) (hg : ContMDiffAt I I ω g x)
    (he : Set.EqOn f g W) : ContMDiffAt I I ω f x := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hx] with y hy
  exact he hy

/-- ALL NINE actual changes are analytic on their actual open sources. -/
theorem actual_overlap_analytic (a b : Piece) (x : Space)
    (hx : x ∈ (changeMap M hM a b).source) : ContMDiffAt I I ω (changeMap M hM a b) x := by
  cases a <;> cases b
  · apply native_at_of_eqOn_open _ id _ (changeMap M hM .native .native).open_source x hx contMDiffAt_id
    intro y hy
    exact (parameter M hM .native).left_inv hy.1
  · have hd := native_right_data M hM x hx
    apply native_at_of_eqOn_open _ (inverseRight M hM) _ (changeMap M hM .native .right).open_source x hx
      (C2KruskalConformalAnalyticDescent.actual_inverse_overlap_analytic M hM x hd.1 hd.2.1)
    intro y hy
    exact (native_right_data M hM y hy).2.2
  · have hd := native_left_data M hM x hx
    apply native_at_of_eqOn_open _ (inverseLeft M hM) _ (changeMap M hM .native .left).open_source x hx
      (actual_left_inverse_overlap_analytic M hM x hd.1 hd.2.1)
    intro y hy
    exact (native_left_data M hM y hy).2.2
  · have hd := right_native_data M hM x hx
    apply native_at_of_eqOn_open _ (toNative M) _ (changeMap M hM .right .native).open_source x hx
      (native_overlap_analytic M x hd.1)
    intro y hy
    exact (right_native_data M hM y hy).2
  · apply native_at_of_eqOn_open _ id _ (changeMap M hM .right .right).open_source x hx contMDiffAt_id
    intro y hy
    exact (parameter M hM .right).left_inv hy.1
  · have hd := right_left_data M hM x hx
    apply native_at_of_eqOn_open _ (transition M) _ (changeMap M hM .right .left).open_source x hx
      (actual_cross_transition_analytic M hM x hd.1)
    intro y hy
    exact (right_left_data M hM y hy).2
  · have hd := left_native_data M hM x hx
    apply native_at_of_eqOn_open _ (toLeftNative M) _ (changeMap M hM .left .native).open_source x hx
      (toLeftNative_analyticAt M x hd.1)
    intro y hy
    exact (left_native_data M hM y hy).2
  · have hd := left_right_data M hM x hx
    apply native_at_of_eqOn_open _ (transition M) _ (changeMap M hM .left .right).open_source x hx
      (actual_cross_transition_analytic M hM x hd.1)
    intro y hy
    exact (left_right_data M hM y hy).2
  · apply native_at_of_eqOn_open _ id _ (changeMap M hM .left .left).open_source x hx contMDiffAt_id
    intro y hy
    exact (parameter M hM .left).left_inv hy.1

def globalChart (a : Piece) (e : OpenPartialHomeomorph Space H) :
    OpenPartialHomeomorph (Glued M hM) H := (parameter M hM a).symm.trans e

def atlasSet : Set (OpenPartialHomeomorph (Glued M hM) H) :=
  {g | ∃ a : Piece, ∃ e : OpenPartialHomeomorph Space H,
    e ∈ atlas H Space ∧ g = globalChart M hM a e}

def chosenPiece (z : Glued M hM) : Piece := Classical.choose (parameter_cover M hM z)

def preferredChart (z : Glued M hM) : OpenPartialHomeomorph (Glued M hM) H :=
  globalChart M hM (chosenPiece M hM z)
    (chartAt H ((parameter M hM (chosenPiece M hM z)).symm z))

instance gluedChartedSpace : ChartedSpace H (Glued M hM) where
  atlas := atlasSet M hM
  chartAt := preferredChart M hM
  mem_chart_source z :=
    ⟨Classical.choose_spec (parameter_cover M hM z),
      mem_chart_source H ((parameter M hM (chosenPiece M hM z)).symm z)⟩
  chart_mem_atlas z :=
    ⟨chosenPiece M hM z, chartAt H ((parameter M hM (chosenPiece M hM z)).symm z),
      chart_mem_atlas H _, rfl⟩

abbrev GlobalNative (z : Glued M hM) := TangentSpace I z

private theorem atlas_member_iff (g : OpenPartialHomeomorph (Glued M hM) H) :
    g ∈ atlas H (Glued M hM) ↔ ∃ a : Piece, ∃ e : OpenPartialHomeomorph Space H,
      e ∈ atlas H Space ∧ g = globalChart M hM a e := Iff.rfl

private theorem global_transition_data (a b : Piece) (e f : OpenPartialHomeomorph Space H) (z : H)
    (hz : z ∈ ((globalChart M hM a e).symm.trans (globalChart M hM b f)).source) :
    z ∈ e.target ∧ e.symm z ∈ (changeMap M hM a b).source ∧
      changeMap M hM a b (e.symm z) ∈ f.source := by
  change (z ∈ e.target ∧ e.symm z ∈ (parameter M hM a).source) ∧
    (parameter M hM a (e.symm z) ∈ (parameter M hM b).target ∧
      (parameter M hM b).symm (parameter M hM a (e.symm z)) ∈ f.source) at hz
  exact ⟨hz.1.1, ⟨hz.1.2, hz.2.1⟩, hz.2.2⟩

private theorem global_transition_function (a b : Piece) (e f : OpenPartialHomeomorph Space H) :
    (I ∘ ((globalChart M hM a e).symm.trans (globalChart M hM b f)) ∘ I.symm) =
      (f.extend I) ∘ changeMap M hM a b ∘ (e.extend I).symm := by
  funext z
  rfl

private theorem native_chart_extended_inverse_at (e : OpenPartialHomeomorph Space H)
    (he : e ∈ atlas H Space) (z : E) (hz : I.symm z ∈ e.target) :
    ContMDiffAt 𝓘(ℝ,E) I ω (e.extend I).symm z := by
  have hm : e ∈ maximalAtlas I ω Space := IsManifold.subset_maximalAtlas he
  have hi : z ∈ I '' e.target := ⟨I.symm z, hz, modelHomeomorph.apply_symm_apply z⟩
  have ho : IsOpen (I '' e.target) := modelHomeomorph.isOpenMap _ e.open_target
  exact (contMDiffOn_extend_symm hm).contMDiffAt (ho.mem_nhds hi)

private theorem global_transition_contDiffOn (a b : Piece) (e f : OpenPartialHomeomorph Space H)
    (he : e ∈ atlas H Space) (hf : f ∈ atlas H Space) :
    ContDiffOn ℝ ω (I ∘ ((globalChart M hM a e).symm.trans (globalChart M hM b f)) ∘ I.symm)
      (I.symm ⁻¹' ((globalChart M hM a e).symm.trans (globalChart M hM b f)).source ∩ Set.range I) := by
  rw [global_transition_function]
  intro z hz
  have hd := global_transition_data M hM a b e f (I.symm z) hz.1
  have hinv := native_chart_extended_inverse_at e he z hd.1
  have hmiddle := actual_overlap_analytic M hM a b (e.symm (I.symm z)) hd.2.1
  have hforward : ContMDiffAt I 𝓘(ℝ,E) ω (f.extend I)
      (changeMap M hM a b (e.symm (I.symm z))) :=
    contMDiffAt_extend (IsManifold.subset_maximalAtlas hf) hd.2.2
  have htotal : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ω
      ((f.extend I) ∘ changeMap M hM a b ∘ (e.extend I).symm) z :=
    hforward.comp z (hmiddle.comp z hinv)
  exact htotal.contDiffAt.contDiffWithinAt

/-- Analytic manifold on the SAME actual three-piece quotient topology. -/
theorem actual_analytic_manifold : IsManifold I ω (Glued M hM) := by
  apply isManifold_of_contDiffOn I ω (Glued M hM)
  intro g h hg hh
  rcases (atlas_member_iff M hM g).mp hg with ⟨a, e, he, rfl⟩
  rcases (atlas_member_iff M hM h).mp hh with ⟨b, f, hf, rfl⟩
  exact global_transition_contDiffOn M hM a b e f he hf

instance gluedAnalyticManifold : IsManifold I ω (Glued M hM) := actual_analytic_manifold M hM
instance gluedT2 : T2Space (Glued M hM) := glued_Hausdorff M hM
instance gluedSecondCountable : SecondCountableTopology (Glued M hM) := glued_secondCountable M hM

private theorem globalChart_mem (a : Piece) (e : OpenPartialHomeomorph Space H)
    (he : e ∈ atlas H Space) : globalChart M hM a e ∈ atlas H (Glued M hM) :=
  (atlas_member_iff M hM _).mpr ⟨a, e, he, rfl⟩

/-- True parameter analyticity on every actual native/right/left source. -/
theorem parameter_analyticAt (a : Piece) (x : Space) (hx : x ∈ (parameter M hM a).source) :
    ContMDiffAt I I ω (parameter M hM a) x := by
  let e := chartAt H x
  let g := globalChart M hM a e
  have he : x ∈ e.source := mem_chart_source H x
  have hg : e x ∈ g.target := by
    change e x ∈ e.target ∧ e.symm (e x) ∈ (parameter M hM a).source
    exact ⟨e.map_source he, by rwa [e.left_inv he]⟩
  have h := (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := I) (n := ω)
      (globalChart_mem M hM a e (chart_mem_atlas H x))) hg).comp x
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := I) (n := ω)
      (chart_mem_atlas H x)) he)
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameter M hM a).open_source.mem_nhds hx, e.open_source.mem_nhds he] with y hy hey
  change parameter M hM a y = parameter M hM a (e.symm (e y))
  rw [e.left_inv hey]

theorem parameter_inverse_analyticAt (a : Piece) (z : Glued M hM)
    (hz : z ∈ (parameter M hM a).target) :
    ContMDiffAt I I ω (parameter M hM a).symm z := by
  let x := (parameter M hM a).symm z
  let e := chartAt H x
  let g := globalChart M hM a e
  have he : x ∈ e.source := mem_chart_source H x
  have hg : z ∈ g.source := ⟨hz, he⟩
  have h := (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := I) (n := ω) (chart_mem_atlas H x)) (e.map_source he)).comp z
    (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := I) (n := ω)
        (globalChart_mem M hM a e (chart_mem_atlas H x))) hg)
  apply h.congr_of_eventuallyEq
  filter_upwards [g.open_source.mem_nhds hg] with w hw
  change (parameter M hM a).symm w = e.symm (e ((parameter M hM a).symm w))
  exact (e.left_inv hw.2).symm

private theorem parameter_mDifferentiable (a : Piece) : (parameter M hM a).MDifferentiable I I := by
  constructor
  · intro x hx
    exact ((parameter_analyticAt M hM a x hx).mdifferentiableAt (by simp (config := {congrConsts := false}))).mdifferentiableWithinAt
  · intro z hz
    exact ((parameter_inverse_analyticAt M hM a z hz).mdifferentiableAt (by simp (config := {congrConsts := false}))).mdifferentiableWithinAt

/-- Actual parameter mfderiv and actual inverse mfderiv, on every genuine tangent. -/
theorem actual_parameter_differential_inverse (a : Piece) (x : Space)
    (hx : x ∈ (parameter M hM a).source) :
    Bijective (mfderiv I I (parameter M hM a) x) ∧
    (∀ X : Native x, mfderiv I I (parameter M hM a).symm (parameter M hM a x)
      (mfderiv I I (parameter M hM a) x X) = X) ∧
    (∀ Y : GlobalNative M hM (parameter M hM a x), mfderiv I I (parameter M hM a) x
      (mfderiv I I (parameter M hM a).symm (parameter M hM a x) Y) = Y) := by
  let he := (parameter_mDifferentiable M hM a).mfderiv hx
  exact ⟨he.bijective, he.left_inv, he.right_inv⟩

/-- Literal true derivative transport between actual inverse parameters.
This is an enabling identity for later metric descent, not a supplied Jacobian. -/
theorem actual_parameter_differential_transport (a b : Piece) (z : Glued M hM)
    (ha : z ∈ (parameter M hM a).target) (hb : z ∈ (parameter M hM b).target)
    (X : GlobalNative M hM z) :
    mfderiv I I (changeMap M hM b a) ((parameter M hM b).symm z)
      (mfderiv I I (parameter M hM b).symm z X) =
        mfderiv I I (parameter M hM a).symm z X := by
  have hx : (parameter M hM b).symm z ∈ (changeMap M hM b a).source := by
    refine ⟨(parameter M hM b).map_target hb, ?_⟩
    change parameter M hM b ((parameter M hM b).symm z) ∈ (parameter M hM a).target
    rwa [(parameter M hM b).right_inv hb]
  have he : changeMap M hM b a ∘ (parameter M hM b).symm =ᶠ[𝓝 z]
      (parameter M hM a).symm := by
    filter_upwards [(parameter M hM b).open_target.mem_nhds hb] with w hw
    change (parameter M hM a).symm (parameter M hM b ((parameter M hM b).symm w)) =
      (parameter M hM a).symm w
    rw [(parameter M hM b).right_inv hw]
  rw [← mfderiv_comp_apply z
    ((actual_overlap_analytic M hM b a _ hx).mdifferentiableAt (by simp (config := {congrConsts := false})))
    ((parameter_inverse_analyticAt M hM b z hb).mdifferentiableAt (by simp (config := {congrConsts := false}))),
    he.mfderiv_eq] <;> rfl

def localFactor : Piece → Space → ℝ
  | .native, x => (productRadius M hM x)⁻¹
  | .right, x => omega x
  | .left, x => omega x

private theorem localFactor_analyticAt (a : Piece) (x : Space) (hx : x ∈ domainSet a) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ω (localFactor M hM a) x := by
  cases a
  · exact (radialRho_analyticAt M hM x.1 hx).contMDiffAt.comp x contMDiffAt_fst
  · exact ((angleProj 1).contMDiff.comp contMDiff_fst).contMDiffAt
  · exact ((angleProj 1).contMDiff.comp contMDiff_fst).contMDiffAt

theorem factor_parameter_return (a : Piece) (x : Space)
    (hx : x ∈ (parameter M hM a).source) :
    conformalFactor M hM (parameter M hM a x) = localFactor M hM a x := by
  have hd : x ∈ domainSet a := (parameter_source M hM a) ▸ hx
  rw [parameter_apply M hM a ⟨x, hd⟩]
  cases a
  · exact factor_native M hM ⟨x, hd⟩
  · exact factor_right M hM x
  · exact factor_left M hM x

/-- The EXISTING P5526 scalar is analytic on the ACTUAL two-end quotient manifold. -/
theorem actual_global_conformal_factor_analytic :
    ContMDiff I 𝓘(ℝ,ℝ) ω (conformalFactor M hM) := by
  intro z
  let a := chosenPiece M hM z
  have hz : z ∈ (parameter M hM a).target := Classical.choose_spec (parameter_cover M hM z)
  have hx := (parameter M hM a).map_target hz
  have hl := localFactor_analyticAt M hM a _ ((parameter_source M hM a) ▸ hx)
  have ht := hl.comp z (parameter_inverse_analyticAt M hM a z hz)
  apply ht.congr_of_eventuallyEq
  filter_upwards [(parameter M hM a).open_target.mem_nhds hz] with w hw
  have hr := factor_parameter_return M hM a ((parameter M hM a).symm w)
    ((parameter M hM a).map_target hw)
  rw [(parameter M hM a).right_inv hw] at hr
  exact hr

/-- True scalar differential return through every actual parameter and every tangent. -/
theorem factor_parameter_differential (a : Piece) (x : Space)
    (hx : x ∈ (parameter M hM a).source) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (parameter M hM a x)
      (mfderiv I I (parameter M hM a) x X) =
        mfderiv I 𝓘(ℝ,ℝ) (localFactor M hM a) x X := by
  have he : conformalFactor M hM ∘ parameter M hM a =ᶠ[𝓝 x] localFactor M hM a := by
    filter_upwards [(parameter M hM a).open_source.mem_nhds hx] with y hy
    exact factor_parameter_return M hM a y hy
  rw [← mfderiv_comp_apply x
    ((actual_global_conformal_factor_analytic M hM).contMDiffAt.mdifferentiableAt
      (by simp (config := {congrConsts := false})))
    ((parameter_analyticAt M hM a x hx).mdifferentiableAt (by simp (config := {congrConsts := false}))) X,
    he.mfderiv_eq]
  rfl

private theorem omega_mfderiv (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) omega x X = X.1 1 := by
  have hh : HasMFDerivAt I 𝓘(ℝ,ℝ) omega x (omegaDifferential x) :=
    (angleProj 1).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)
  rw [hh.mfderiv]
  rfl

theorem right_parameter_return (x : Space) : parameter M hM .right x = intoRight M hM x :=
  parameter_apply M hM .right ⟨x, Set.mem_univ _⟩

theorem left_parameter_return (x : Space) : parameter M hM .left x = intoLeft M hM x :=
  parameter_apply M hM .left ⟨x, Set.mem_univ _⟩

theorem intoRight_analytic : ContMDiff I I ω (intoRight M hM) := by
  intro x
  have hs : x ∈ (parameter M hM .right).source := by
    simp (config := {congrConsts := false}) [parameter_source, domainSet]
  apply (parameter_analyticAt M hM .right x hs).congr_of_eventuallyEq
  filter_upwards [] with y
  exact (right_parameter_return M hM y).symm

theorem intoLeft_analytic : ContMDiff I I ω (intoLeft M hM) := by
  intro x
  have hs : x ∈ (parameter M hM .left).source := by
    simp (config := {congrConsts := false}) [parameter_source, domainSet]
  apply (parameter_analyticAt M hM .left x hs).congr_of_eventuallyEq
  filter_upwards [] with y
  exact (left_parameter_return M hM y).symm

theorem intoNative_analytic : ContMDiff I I ω (intoNative M hM) := by
  intro x
  have hs : x.val ∈ (parameter M hM .native).source := by
    rw [parameter_source]
    exact x.property
  have hc : ContMDiffAt I I ω (fun y : FullTarget => parameter M hM .native y.val) x :=
    (parameter_analyticAt M hM .native x.val hs).comp x
      (contMDiff_subtype_val (I := I) (n := ω) (U := productOpen)).contMDiffAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [] with y
  exact (parameter_apply M hM .native y).symm

private theorem end_factor_omega (a : Piece) (ha : a ≠ .native) : localFactor M hM a = omega := by
  cases a
  · exact False.elim (ha rfl)
  · rfl
  · rfl

/-- Actual nonzero scalar differential at EVERY zero in either whole end parameter. -/
theorem actual_end_boundary_defining_function (a : Piece) (ha : a ≠ .native)
    (x : EndSpace) (hx : omega x = (0 : ℝ)) :
    conformalFactor M hM (parameter M hM a x) = (0 : ℝ) ∧
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (parameter M hM a x) ≠ 0 := by
  have hs : x ∈ (parameter M hM a).source := by
    rw [parameter_source]
    cases a
    · exact False.elim (ha rfl)
    · exact Set.mem_univ _
    · exact Set.mem_univ _
  constructor
  · have hr := factor_parameter_return M hM a x hs
    rw [end_factor_omega M hM a ha] at hr
    exact hr.trans hx
  · have hd := factor_parameter_differential M hM a x hs (angles 0 1, 0)
    rw [end_factor_omega M hM a ha, omega_mfderiv] at hd
    have hd1 : mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (parameter M hM a x)
        (mfderiv I I (parameter M hM a) x (angles 0 1, 0)) = (1 : ℝ) := by
      simpa (config := {congrConsts := false}) [angles] using hd
    intro hz
    rw [hz] at hd1
    exact (zero_ne_one : (0 : ℝ) ≠ 1) hd1

theorem actual_right_boundary_defining_function (x : EndSpace) (hx : omega x = (0 : ℝ)) :
    conformalFactor M hM (intoRight M hM x) = (0 : ℝ) ∧
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoRight M hM x) ≠ 0 := by
  have h := actual_end_boundary_defining_function M hM .right (by decide) x hx
  rw [right_parameter_return M hM x] at h
  exact h

theorem actual_left_boundary_defining_function (x : EndSpace) (hx : omega x = (0 : ℝ)) :
    conformalFactor M hM (intoLeft M hM x) = (0 : ℝ) ∧
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoLeft M hM x) ≠ 0 := by
  have h := actual_end_boundary_defining_function M hM .left (by decide) x hx
  rw [left_parameter_return M hM x] at h
  exact h

/-- Whole-quotient zero regularity uses the EXISTING exact two-end zero return. -/
theorem actual_global_zero_regular (z : Glued M hM) (hz : conformalFactor M hM z = (0 : ℝ)) :
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) z ≠ 0 := by
  rcases (zero_locus_point_return M hM z).mp hz with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (actual_right_boundary_defining_function M hM (zeroSection a) rfl).2
  · exact (actual_left_boundary_defining_function M hM (zeroSection a) rfl).2

end SixBirdsQGGR.Continuum.C2KruskalTwoEndAnalyticDescent

end
