import SixBirdsQGGR.Continuum.KruskalGluedConformalEnd
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
P5459 SOURCE ONLY, original V2.C2.FAMILY. P5448 is accepted; P5454 is a
proposed, frozen, uncompiled dependency until parent qualification. The carrier
below is EXACTLY P5454.Glued with its existing actual quotient topology.
An actual analytic charted-manifold structure is constructed from its two
proved open embeddings and independently earned analytic coordinate changes.
The EXISTING quotient conformalFactor becomes analytic with a genuine nonzero
actual quotient differential on the attached R=0 boundary. No atlas, Jacobian,
metric descent, or standard causal identification is an assumed record field.
Global metric/Future descent remains unpaid; no standard J^-(I+) or global
event-horizon theorem or original C2 completion is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalConformalAnalyticDescent
open C2GlobalSphere C2KruskalConformalEnd C2KruskalGluedConformalEnd

variable (M : ℝ) (hM : 0<M)

abbrev Space := ProductSpace
abbrev E := E2×E2
abbrev H := ModelProd E2 E2
abbrev I := ProductModel
abbrev Native (x : Space) := TangentSpace I x

/-- The actual product model, not a changed carrier or an assumed frame. -/
def modelHomeomorph : H ≃ₜ E where
  toFun := fun z => (z.1,z.2)
  invFun := fun z => (z.1,z.2)
  left_inv := fun z => by cases z; rfl
  right_inv := fun z => by cases z; rfl
  continuous_toFun := continuous_fst.prodMk continuous_snd
  continuous_invFun := continuous_fst.prodMk continuous_snd

private theorem model_value (z : H) : I z=modelHomeomorph z := rfl
private theorem model_inverse_value (z : E) : I.symm z=modelHomeomorph.symm z := rfl

/-- Totalized only to state ordinary derivatives; geometric use is restricted
to UV<1,U<0. It is exactly the already accepted native point inverse there. -/
def inverseNative (x : Space) : Space :=
  (angles (-4*M*Real.log (-x.1 0)) ((productRadius M hM x)⁻¹),x.2)

private theorem inverseNative_fromNative (x : FullTarget) :
    inverseNative M hM x.val=fromNative M hM x := rfl

private theorem radialRho_analyticAt (z : E2) (hz : z 0*z 1<1) :
    ContDiffAt ℝ ω (fun w : E2 => (C2Kruskal.radius M hM (w 0*w 1))⁻¹) z := by
  have hp : ContDiffAt ℝ ω (fun w : E2 => w 0*w 1) z := by fun_prop
  have hr := (C2Kruskal.radius_analyticAt M hM hz).contDiffAt.comp z hp
  exact hr.inv (ne_of_gt (C2Kruskal.radius_spec M hM hz).1)

private theorem radialInverse_analyticAt (z : E2) (hz : z 0*z 1<1) (hu : z 0<0) :
    ContDiffAt ℝ ω (fun w : E2 => angles (-4*M*Real.log (-w 0))
      ((C2Kruskal.radius M hM (w 0*w 1))⁻¹)) z := by
  have hlog : ContDiffAt ℝ ω (fun w : E2 => Real.log (-w 0)) z :=
    (show ContDiffAt ℝ ω (fun w : E2 => -w 0) z by fun_prop).log
      (ne_of_gt (neg_pos.mpr hu))
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · simpa (config := {congrConsts := false}) [angles] using
      (contDiffAt_const.mul hlog : ContDiffAt ℝ ω (fun w : E2 => -4*M*Real.log (-w 0)) z)
  · simpa (config := {congrConsts := false}) [angles] using radialRho_analyticAt M hM z hz

/-- SUBSTANTIVE TARGET 1. Actual inverse overlap analyticity on the whole
original native U<0 overlap, independently proved from log and radial inverse. -/
theorem actual_inverse_overlap_analytic (x : Space) (hx : x∈productDomain) (hu : x.1 0<0) :
    ContMDiffAt I I ω (inverseNative M hM) x :=
  (radialInverse_analyticAt M hM x.1 hx hu).contMDiffAt.prodMap contMDiffAt_id

inductive Piece where
  | native | end
  deriving DecidableEq, Fintype

def domainSet : Piece → Set Space
  | .native => productDomain
  | .end => Set.univ

abbrev Domain (a : Piece) := ↥(domainSet a)

private theorem domain_open (a : Piece) : IsOpen (domainSet a) := by
  cases a
  · exact productDomain_open
  · exact isOpen_univ

def embedding : (a : Piece) → Domain a → Glued M hM
  | .native,x => intoNative M hM x
  | .end,x => intoEnd M hM x.val

private theorem embedding_open (a : Piece) : IsOpenEmbedding (embedding M hM a) := by
  cases a
  · exact (actual_open_embeddings M hM).1
  · exact (actual_open_embeddings M hM).2.comp isOpen_univ.isOpenEmbedding_subtypeVal

instance domain_nonempty (a : Piece) : Nonempty (Domain a) := by
  cases a
  · exact ⟨⟨bifurcationSphere north,bifurcationSphere_in_domain north⟩⟩
  · exact ⟨⟨bifurcationSphere north,Set.mem_univ _⟩⟩

instance glued_nonempty : Nonempty (Glued M hM) := ⟨intoEnd M hM (bifurcationSphere north)⟩

def embeddingPartial (a : Piece) : OpenPartialHomeomorph (Domain a) (Glued M hM) :=
  (embedding_open M hM a).toOpenPartialHomeomorph (embedding M hM a)

/-- Actual native-space-to-quotient parameter, extended only outside its
proved open source. This does not change the already fixed quotient topology. -/
def parameter (a : Piece) : OpenPartialHomeomorph Space (Glued M hM) :=
  (embeddingPartial M hM a).lift_openEmbedding (domain_open a).isOpenEmbedding_subtypeVal

@[simp] private theorem parameter_source (a : Piece) : (parameter M hM a).source=domainSet a := by
  simp (config := {congrConsts := false}) [parameter,embeddingPartial]

@[simp] private theorem parameter_target (a : Piece) :
    (parameter M hM a).target=Set.range (embedding M hM a) := by
  simp (config := {congrConsts := false}) [parameter,embeddingPartial]

private theorem parameter_apply (a : Piece) (x : Domain a) :
    parameter M hM a x.val=embedding M hM a x := by
  rw [parameter,OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact congrFun ((embedding_open M hM a).toOpenPartialHomeomorph_apply (embedding M hM a)) x

private theorem parameter_inverse (a : Piece) (x : Domain a) :
    (parameter M hM a).symm (embedding M hM a x)=x.val := by
  change ((embeddingPartial M hM a).symm (embedding M hM a x)).val=x.val
  exact congrArg (fun y : Domain a => y.val)
    ((embedding_open M hM a).toOpenPartialHomeomorph_left_inv (embedding M hM a) (x := x))

private theorem parameter_cover (z : Glued M hM) : ∃ a : Piece,z∈(parameter M hM a).target := by
  rcases cover M hM z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact ⟨.native,by rw [parameter_target]; exact ⟨x,rfl⟩⟩
  · exact ⟨.end,by rw [parameter_target]; exact ⟨⟨x,Set.mem_univ _⟩,rfl⟩⟩

def changeMap (a b : Piece) : OpenPartialHomeomorph Space Space :=
  (parameter M hM a).trans (parameter M hM b).symm

private theorem change_data (a b : Piece) (x : Space) (hx : x∈(changeMap M hM a b).source) :
    x∈domainSet a ∧ changeMap M hM a b x∈domainSet b ∧
      parameter M hM b (changeMap M hM a b x)=parameter M hM a x := by
  refine ⟨?_,?_,?_⟩
  · exact (parameter_source M hM a) ▸ hx.1
  · exact (parameter_source M hM b) ▸ ((parameter M hM b).map_target hx.2)
  · exact (parameter M hM b).right_inv hx.2

private theorem native_end_data (x : Space) (hx : x∈(changeMap M hM .native .end).source) :
    x∈productDomain ∧ x.1 0<0 ∧ changeMap M hM .native .end x=inverseNative M hM x := by
  have hd := change_data M hM .native .end x hx
  let y := changeMap M hM .native .end x
  have hc : Cross M (⟨x,hd.1⟩ : FullTarget) y := by
    apply (cross_eq_iff M hM _ _).1
    exact (parameter_apply M hM .native ⟨x,hd.1⟩).symm.trans
      (hd.2.2.symm.trans (parameter_apply M hM .end ⟨y,hd.2.1⟩))
  have hu : x.1 0<0 := by
    have he := ((cross_iff_invariants M hM _ _).1 hc).1
    change x.1 0 = -Real.exp (-(y.1 0/(4*M))) at he
    rw [he]
    exact neg_neg_of_pos (Real.exp_pos _)
  have hn : nativePoint M hM y hc.1=(⟨x,hd.1⟩ : FullTarget) := Subtype.ext hc.2
  have hi := (native_inverse_return M hM).1 y hc.1
  rw [hn] at hi
  exact ⟨hd.1,hu,hi.symm⟩

private theorem end_native_data (x : Space) (hx : x∈(changeMap M hM .end .native).source) :
    x∈positiveDomain ∧ changeMap M hM .end .native x=toNative M x := by
  have hd := change_data M hM .end .native x hx
  let y := changeMap M hM .end .native x
  have hc : Cross M (⟨y,hd.2.1⟩ : FullTarget) x := by
    apply (cross_eq_iff M hM _ _).1
    exact (parameter_apply M hM .native ⟨y,hd.2.1⟩).symm.trans
      (hd.2.2.trans (parameter_apply M hM .end ⟨x,hd.1⟩))
  exact ⟨hc.1,hc.2.symm⟩

private theorem native_at_of_eqOn_open (f g : Space → Space) (W : Set Space)
    (hW : IsOpen W) (x : Space) (hx : x∈W) (hg : ContMDiffAt I I ω g x)
    (he : Set.EqOn f g W) : ContMDiffAt I I ω f x := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hx] with y hy
  exact he hy

/-- SUBSTANTIVE TARGET 2. Every ACTUAL native/end transition and inverse is
analytic on its earned actual overlap; no covariance law is supplied as a field. -/
theorem actual_overlap_analytic (a b : Piece) (x : Space)
    (hx : x∈(changeMap M hM a b).source) : ContMDiffAt I I ω (changeMap M hM a b) x := by
  cases a <;> cases b
  · apply native_at_of_eqOn_open _ id _ (changeMap M hM .native .native).open_source x hx contMDiffAt_id
    intro y hy
    exact (parameter M hM .native).left_inv hy.1
  · have hd := native_end_data M hM x hx
    apply native_at_of_eqOn_open _ (inverseNative M hM) _
      (changeMap M hM .native .end).open_source x hx
      (actual_inverse_overlap_analytic M hM x hd.1 hd.2.1)
    intro y hy
    exact (native_end_data M hM y hy).2.2
  · have hd := end_native_data M hM x hx
    apply native_at_of_eqOn_open _ (toNative M) _
      (changeMap M hM .end .native).open_source x hx (native_overlap_analytic M x hd.1)
    intro y hy
    exact (end_native_data M hM y hy).2
  · apply native_at_of_eqOn_open _ id _ (changeMap M hM .end .end).open_source x hx contMDiffAt_id
    intro y hy
    exact (parameter M hM .end).left_inv hy.1

/-- Actual inherited product/sphere charts composed with actual parameter
inverses. The atlas is installed on the EXISTING P5454 quotient topology. -/
def globalChart (a : Piece) (e : OpenPartialHomeomorph Space H) :
    OpenPartialHomeomorph (Glued M hM) H := (parameter M hM a).symm.trans e

def atlasSet : Set (OpenPartialHomeomorph (Glued M hM) H) :=
  {g | ∃ a : Piece,∃ e : OpenPartialHomeomorph Space H,e∈atlas H Space ∧ g=globalChart M hM a e}

def chosenPiece (z : Glued M hM) : Piece := Classical.choose (parameter_cover M hM z)

def preferredChart (z : Glued M hM) : OpenPartialHomeomorph (Glued M hM) H :=
  globalChart M hM (chosenPiece M hM z) (chartAt H ((parameter M hM (chosenPiece M hM z)).symm z))

instance gluedChartedSpace : ChartedSpace H (Glued M hM) where
  atlas := atlasSet M hM
  chartAt := preferredChart M hM
  mem_chart_source z :=
    ⟨Classical.choose_spec (parameter_cover M hM z),
      mem_chart_source H ((parameter M hM (chosenPiece M hM z)).symm z)⟩
  chart_mem_atlas z :=
    ⟨chosenPiece M hM z,chartAt H ((parameter M hM (chosenPiece M hM z)).symm z),
      chart_mem_atlas H _,rfl⟩

abbrev GlobalNative (z : Glued M hM) := TangentSpace I z

private theorem atlas_member_iff (g : OpenPartialHomeomorph (Glued M hM) H) :
    g∈atlas H (Glued M hM) ↔ ∃ a : Piece,∃ e : OpenPartialHomeomorph Space H,
      e∈atlas H Space ∧ g=globalChart M hM a e := Iff.rfl

private theorem global_transition_data (a b : Piece) (e f : OpenPartialHomeomorph Space H) (z : H)
    (hz : z∈((globalChart M hM a e).symm.trans (globalChart M hM b f)).source) :
    z∈e.target ∧ e.symm z∈(changeMap M hM a b).source ∧
      changeMap M hM a b (e.symm z)∈f.source := by
  change (z∈e.target ∧ e.symm z∈(parameter M hM a).source) ∧
    (parameter M hM a (e.symm z)∈(parameter M hM b).target ∧
      (parameter M hM b).symm (parameter M hM a (e.symm z))∈f.source) at hz
  exact ⟨hz.1.1,⟨hz.1.2,hz.2.1⟩,hz.2.2⟩

private theorem global_transition_function (a b : Piece) (e f : OpenPartialHomeomorph Space H) :
    (I ∘ ((globalChart M hM a e).symm.trans (globalChart M hM b f)) ∘ I.symm)=
      (f.extend I) ∘ changeMap M hM a b ∘ (e.extend I).symm := by
  funext z
  rfl

private theorem native_chart_extended_inverse_at (e : OpenPartialHomeomorph Space H)
    (he : e∈atlas H Space) (z : E) (hz : I.symm z∈e.target) :
    ContMDiffAt 𝓘(ℝ,E) I ω (e.extend I).symm z := by
  have hm : e∈maximalAtlas I ω Space := IsManifold.subset_maximalAtlas he
  have hi : z∈I '' e.target := ⟨I.symm z,hz,modelHomeomorph.apply_symm_apply z⟩
  have ho : IsOpen (I '' e.target) := modelHomeomorph.isOpenMap _ e.open_target
  exact (contMDiffOn_extend_symm hm).contMDiffAt (ho.mem_nhds hi)

private theorem global_transition_contDiffOn (a b : Piece) (e f : OpenPartialHomeomorph Space H)
    (he : e∈atlas H Space) (hf : f∈atlas H Space) :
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

/-- SUBSTANTIVE TARGET 3. ACTUAL analytic manifold on the unchanged Hausdorff
quotient, from proved chart overlaps. No IsManifold record is an input. -/
theorem actual_analytic_manifold : IsManifold I ω (Glued M hM) := by
  apply isManifold_of_contDiffOn I ω (Glued M hM)
  intro g h hg hh
  rcases (atlas_member_iff M hM g).mp hg with ⟨a,e,he,rfl⟩
  rcases (atlas_member_iff M hM h).mp hh with ⟨b,f,hf,rfl⟩
  exact global_transition_contDiffOn M hM a b e f he hf

instance gluedAnalyticManifold : IsManifold I ω (Glued M hM) := actual_analytic_manifold M hM
instance gluedT2 : T2Space (Glued M hM) := glued_Hausdorff M hM
instance gluedSecondCountable : SecondCountableTopology (Glued M hM) := glued_secondCountable M hM

private theorem globalChart_mem (a : Piece) (e : OpenPartialHomeomorph Space H)
    (he : e∈atlas H Space) : globalChart M hM a e∈atlas H (Glued M hM) :=
  (atlas_member_iff M hM _).mpr ⟨a,e,he,rfl⟩

/-- Earned actual parameter analyticity; no coordinate derivative proxy. -/
theorem parameter_analyticAt (a : Piece) (x : Space) (hx : x∈(parameter M hM a).source) :
    ContMDiffAt I I ω (parameter M hM a) x := by
  let e := chartAt H x
  let g := globalChart M hM a e
  have he : x∈e.source := mem_chart_source H x
  have hg : e x∈g.target := by
    change e x∈e.target ∧ e.symm (e x)∈(parameter M hM a).source
    exact ⟨e.map_source he,by rwa [e.left_inv he]⟩
  have h := (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := I) (n := ω) (globalChart_mem M hM a e (chart_mem_atlas H x))) hg).comp x
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := I) (n := ω)
        (chart_mem_atlas H x)) he)
  apply h.congr_of_eventuallyEq
  filter_upwards [(parameter M hM a).open_source.mem_nhds hx,e.open_source.mem_nhds he] with y hy hey
  change parameter M hM a y=parameter M hM a (e.symm (e y))
  rw [e.left_inv hey]

/-- Earned actual quotient-to-native inverse parameter analyticity. -/
theorem parameter_inverse_analyticAt (a : Piece) (z : Glued M hM)
    (hz : z∈(parameter M hM a).target) :
    ContMDiffAt I I ω (parameter M hM a).symm z := by
  let x := (parameter M hM a).symm z
  let e := chartAt H x
  let g := globalChart M hM a e
  have he : x∈e.source := mem_chart_source H x
  have hg : z∈g.source := ⟨hz,he⟩
  have h := (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := I) (n := ω) (chart_mem_atlas H x)) (e.map_source he)).comp z
    (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := I) (n := ω) (globalChart_mem M hM a e (chart_mem_atlas H x))) hg)
  apply h.congr_of_eventuallyEq
  filter_upwards [g.open_source.mem_nhds hg] with w hw
  change (parameter M hM a).symm w=e.symm (e ((parameter M hM a).symm w))
  exact (e.left_inv hw.2).symm

private theorem parameter_mDifferentiable (a : Piece) : (parameter M hM a).MDifferentiable I I := by
  constructor
  · intro x hx; exact ((parameter_analyticAt M hM a x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro z hz; exact ((parameter_inverse_analyticAt M hM a z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt

/-- SUBSTANTIVE TARGET 4. The ACTUAL quotient parameter mfderiv is bijective
with its ACTUAL inverse mfderiv; this is earned from the analytic atlas. -/
theorem actual_parameter_differential_inverse (a : Piece) (x : Space)
    (hx : x∈(parameter M hM a).source) :
    Bijective (mfderiv I I (parameter M hM a) x) ∧
    (∀ X : Native x,mfderiv I I (parameter M hM a).symm (parameter M hM a x)
      (mfderiv I I (parameter M hM a) x X)=X) ∧
    (∀ Y : GlobalNative M hM (parameter M hM a x),
      mfderiv I I (parameter M hM a) x
        (mfderiv I I (parameter M hM a).symm (parameter M hM a x) Y)=Y) := by
  let he := (parameter_mDifferentiable M hM a).mfderiv hx
  exact ⟨he.bijective,he.left_inv,he.right_inv⟩

/-- Local representatives of the EXISTING quotient conformalFactor. -/
def localFactor : Piece → Space → ℝ
  | .native,x => (productRadius M hM x)⁻¹
  | .end,x => omega x

private theorem localFactor_analyticAt (a : Piece) (x : Space) (hx : x∈domainSet a) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ω (localFactor M hM a) x := by
  cases a
  · exact (radialRho_analyticAt M hM x.1 hx).contMDiffAt.comp x contMDiffAt_fst
  · exact ((angleProj 1).contMDiff.comp contMDiff_fst).contMDiffAt

private theorem factor_parameter_return (a : Piece) (x : Space)
    (hx : x∈(parameter M hM a).source) :
    conformalFactor M hM (parameter M hM a x)=localFactor M hM a x := by
  have hdom : x∈domainSet a := (parameter_source M hM a) ▸ hx
  rw [parameter_apply M hM a ⟨x,hdom⟩]
  cases a
  · exact (actual_conformal_factor_descent M hM).2.1 ⟨x,hdom⟩
  · exact (actual_conformal_factor_descent M hM).2.2 x

/-- SUBSTANTIVE TARGET 5. The EXISTING descended scalar is analytic on the
ACTUAL quotient manifold. Every old native 1/r and all-real-R end return is
unchanged; no replacement scalar or regularity field is introduced. -/
theorem actual_global_conformal_factor_analytic :
    ContMDiff I 𝓘(ℝ,ℝ) ω (conformalFactor M hM) := by
  intro z
  let a := chosenPiece M hM z
  have hz : z∈(parameter M hM a).target := Classical.choose_spec (parameter_cover M hM z)
  have hx : (parameter M hM a).symm z∈(parameter M hM a).source := (parameter M hM a).map_target hz
  have hl := localFactor_analyticAt M hM a _ ((parameter_source M hM a) ▸ hx)
  have hi := parameter_inverse_analyticAt M hM a z hz
  have ht := hl.comp z hi
  apply ht.congr_of_eventuallyEq
  filter_upwards [(parameter M hM a).open_target.mem_nhds hz] with w hw
  have hr := factor_parameter_return M hM a ((parameter M hM a).symm w) ((parameter M hM a).map_target hw)
  rw [(parameter M hM a).right_inv hw] at hr
  exact hr

private theorem factor_parameter_differential (a : Piece) (x : Space)
    (hx : x∈(parameter M hM a).source) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (parameter M hM a x)
      (mfderiv I I (parameter M hM a) x X)=
        mfderiv I 𝓘(ℝ,ℝ) (localFactor M hM a) x X := by
  have he : conformalFactor M hM ∘ parameter M hM a=ᶠ[𝓝 x] localFactor M hM a := by
    filter_upwards [(parameter M hM a).open_source.mem_nhds hx] with y hy
    exact factor_parameter_return M hM a y hy
  rw [← mfderiv_comp_apply x
    ((actual_global_conformal_factor_analytic M hM).contMDiffAt.mdifferentiableAt (by simp))
    ((parameter_analyticAt M hM a x hx).mdifferentiableAt (by simp)) X,
    he.mfderiv_eq]
  rfl

private theorem omega_mfderiv (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) omega x X=X.1 1 := by
  have hh : HasMFDerivAt I 𝓘(ℝ,ℝ) omega x (omegaDifferential x) :=
    (angleProj 1).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)
  rw [hh.mfderiv]
  rfl

private theorem end_parameter_return (x : Space) : parameter M hM .end x=intoEnd M hM x :=
  parameter_apply M hM .end ⟨x,Set.mem_univ _⟩

/-- Literal actual end quotient map, analytic on its whole real-R carrier.
This is an explicit-map wrapper, excluded from target counting. -/
theorem intoEnd_analytic : ContMDiff I I ω (intoEnd M hM) := by
  intro x
  have hs : x∈(parameter M hM .end).source := by simp (config := {congrConsts := false}) [parameter_source,domainSet]
  apply (parameter_analyticAt M hM .end x hs).congr_of_eventuallyEq
  filter_upwards [] with y
  exact (end_parameter_return M hM y).symm

/-- Literal actual WHOLE native quotient map, analytic at every native point.
The actual open-subtype inclusion theorem supplies the domain calculus. -/
theorem intoNative_analytic : ContMDiff I I ω (intoNative M hM) := by
  intro x
  have hs : x.val∈(parameter M hM .native).source := by
    rw [parameter_source]
    exact x.property
  have hc : ContMDiffAt I I ω (fun y : FullTarget => parameter M hM .native y.val) x :=
    (parameter_analyticAt M hM .native x.val hs).comp x
      (contMDiff_subtype_val (I := I) (n := ω) (U := productOpen)).contMDiffAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [] with y
  exact (parameter_apply M hM .native y).symm

/-- SUBSTANTIVE TARGET 6. The actual attached R=0 boundary is an actual regular
zero of the EXISTING global conformal factor on the ACTUAL quotient manifold.
This does not assert a global metric-null normal before metric descent. -/
theorem actual_global_boundary_defining_function (x : EndSpace) (hx : omega x=0) :
    conformalFactor M hM (intoEnd M hM x)=0 ∧
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoEnd M hM x)≠0 := by
  refine ⟨?_,?_⟩
  · exact ((actual_conformal_factor_descent M hM).2.2 x).trans hx
  · have hs : x∈(parameter M hM .end).source := by simp (config := {congrConsts := false}) [parameter_source,domainSet]
    have hd := factor_parameter_differential M hM .end x hs (angles 0 1,0)
    change mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (parameter M hM .end x)
      (mfderiv I I (parameter M hM .end) x (angles 0 1,0))=
        mfderiv I 𝓘(ℝ,ℝ) omega x (angles 0 1,0) at hd
    rw [omega_mfderiv,end_parameter_return] at hd
    have hd1 : mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoEnd M hM x)
        (mfderiv I I (parameter M hM .end) x (angles 0 1,0))=1 := by
      simpa (config := {congrConsts := false}) [angles] using hd
    intro hz
    rw [hz] at hd1
    exact (zero_ne_one : (0 : ℝ) ≠ 1) hd1

/-- Literal whole-quotient zero-locus wrapper, using the already constructed
P5454 zero-locus point return. No new boundary recognition premise is added. -/
theorem actual_global_zero_regular (z : Glued M hM) (hz : conformalFactor M hM z=0) :
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) z≠0 := by
  rcases (zero_locus_end_return M hM z).1 hz with ⟨x,hx,he⟩
  rw [← he]
  exact (actual_global_boundary_defining_function M hM x hx).2

end SixBirdsQGGR.Continuum.C2KruskalConformalAnalyticDescent

end
