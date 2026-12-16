import SixBirdsQGGR.Continuum.KruskalConformalEnd
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff

/-!
P5454 SOURCE ONLY; original V2.C2.FAMILY. No compiler/qualification claimed.
P5448 is an explicitly proposed dependency until the root accepts its actual
owner; this packet does not edit or re-qualify it. The quotient below is an
ACTUAL constructed topological space, with actual point identifications, open
embeddings, closed kernel/Hausdorff theorem and continuous conformal-factor
descent. The old carrier is the WHOLE accepted FullTarget and the end is the
WHOLE all-real-R E2 x actual S2. No gluing/Hausdorff/descent conclusion is an
input record field. No smooth atlas/tangent descent or standard J^-(I+) theorem
is claimed. All sphere angles/poles and all native UV<1 points are retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalGluedConformalEnd
open C2GlobalSphere C2KruskalConformalEnd

variable (M : ℝ) (hM : 0<M)

/-- The physical conformal factor on the ENTIRE unchanged old carrier. -/
def nativeOmega (x : FullTarget) : ℝ := (productRadius M hM x.val)⁻¹

private theorem nativeOmega_pos (x : FullTarget) : 0<nativeOmega M hM x :=
  inv_pos.mpr (productRadius_positive M hM x.property)

private theorem nativeRadius_continuous :
    Continuous (fun x : FullTarget => productRadius M hM x.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (C2Kruskal.radius_analyticAt M hM x.property).continuousAt.comp
    (f := fun y : FullTarget => fullTargetU y * fullTargetV y)
    (continuous_fullTargetU.mul continuous_fullTargetV).continuousAt

private theorem nativeOmega_continuous : Continuous (nativeOmega M hM) :=
  (nativeRadius_continuous M hM).inv₀ (fun x => ne_of_gt (productRadius_positive M hM x.property))

private theorem omega_continuous : Continuous omega :=
  (angleProj 1).continuous.comp continuous_fst

private theorem endU_continuous : Continuous (fun z : EndSpace => z.1 0) :=
  (angleProj 0).continuous.comp continuous_fst

private theorem angle_continuous : Continuous (fun z : EndSpace => z.2) := continuous_snd

private theorem nativeAngle_continuous : Continuous (fun x : FullTarget => x.val.2) :=
  continuous_snd.comp continuous_subtype_val

private theorem positive_open : IsOpen positiveDomain :=
  isOpen_lt continuous_const omega_continuous

private theorem right_open : IsOpen {x : FullTarget | fullTargetU x<0} :=
  isOpen_lt continuous_fullTargetU continuous_const

abbrev PositiveEnd := {z : EndSpace // z∈positiveDomain}
abbrev RightNative := {x : FullTarget // fullTargetU x<0}

def endToRight (z : PositiveEnd) : RightNative :=
  ⟨nativePoint M hM z.val z.property,by
    change -Real.exp (-(z.val.1 0/(4*M)))<0
    exact neg_neg_of_pos (Real.exp_pos _)⟩

def rightToEnd (x : RightNative) : PositiveEnd :=
  ⟨fromNative M hM x.val,((native_inverse_return M hM).2 x.val x.property).1⟩

private theorem overlap_left_inverse (z : PositiveEnd) :
    rightToEnd M hM (endToRight M hM z)=z := by
  apply Subtype.ext
  exact (native_inverse_return M hM).1 z.val z.property

private theorem overlap_right_inverse (x : RightNative) :
    endToRight M hM (rightToEnd M hM x)=x := by
  apply Subtype.ext
  apply Subtype.ext
  exact ((native_inverse_return M hM).2 x.val x.property).2

private theorem continuous_endToRight : Continuous (endToRight M hM) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (native_overlap_analytic M z.val z.property).continuousAt.comp
    continuous_subtype_val.continuousAt

private theorem angles_continuous : Continuous (fun z : ℝ×ℝ => angles z.1 z.2) := by
  unfold angles
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem continuous_rightToEnd : Continuous (rightToEnd M hM) := by
  apply Continuous.subtype_mk
  have hU : Continuous (fun x : RightNative => -fullTargetU x.val) :=
    (continuous_fullTargetU.comp continuous_subtype_val).neg
  have hlog := hU.log (fun x => ne_of_gt (neg_pos.mpr x.property))
  have hrad : Continuous (fun x : RightNative => nativeOmega M hM x.val) :=
    (nativeOmega_continuous M hM).comp continuous_subtype_val
  have htime : Continuous (fun x : RightNative => -4*M*Real.log (-fullTargetU x.val)) :=
    continuous_const.mul hlog
  exact (angles_continuous.comp (htime.prodMk hrad)).prodMk
    (nativeAngle_continuous.comp continuous_subtype_val)

/-- Actual overlap HOMEOMORPHISM from positive R to the whole native U<0
side, with earned two-sided point returns and continuity. Definition excluded
from target counting; actual_overlap_homeomorphism is its public proof target. -/
def overlapHomeomorph : PositiveEnd ≃ₜ RightNative where
  toFun := endToRight M hM
  invFun := rightToEnd M hM
  left_inv := overlap_left_inverse M hM
  right_inv := overlap_right_inverse M hM
  continuous_toFun := continuous_endToRight M hM
  continuous_invFun := continuous_rightToEnd M hM

/-- Actual overlap inclusion into the whole original carrier. -/
def endOverlap (z : PositiveEnd) : FullTarget := (overlapHomeomorph M hM z).val

/-- Actual inverse-overlap inclusion into the whole all-real-R end. -/
def nativeOverlap (x : RightNative) : EndSpace := ((overlapHomeomorph M hM).symm x).val

private theorem endOverlap_openEmbedding : IsOpenEmbedding (endOverlap M hM) :=
  right_open.isOpenEmbedding_subtypeVal.comp (overlapHomeomorph M hM).isOpenEmbedding

private theorem nativeOverlap_openEmbedding : IsOpenEmbedding (nativeOverlap M hM) :=
  positive_open.isOpenEmbedding_subtypeVal.comp (overlapHomeomorph M hM).symm.isOpenEmbedding

/-- SUBSTANTIVE TARGET 1. Earned actual overlap two-sided point returns and
both OPEN EMBEDDINGS into the whole original native/end carriers. -/
theorem actual_overlap_homeomorphism :
    (∀ z : PositiveEnd,rightToEnd M hM (endToRight M hM z)=z) ∧
    (∀ x : RightNative,endToRight M hM (rightToEnd M hM x)=x) ∧
    IsOpenEmbedding (endOverlap M hM) ∧ IsOpenEmbedding (nativeOverlap M hM) :=
  ⟨overlap_left_inverse M hM,overlap_right_inverse M hM,
    endOverlap_openEmbedding M hM,nativeOverlap_openEmbedding M hM⟩

/-- Identification is the actual positive end embedding, not a supplied graph. -/
def Cross (x : FullTarget) (z : EndSpace) : Prop :=
  z∈positiveDomain ∧ toNative M z=x.val

private theorem cross_inverse {x : FullTarget} {z : EndSpace}
    (h : Cross M x z) : fromNative M hM x=z := by
  have he : nativePoint M hM z h.1=x := Subtype.ext h.2
  rw [← he]
  exact (native_inverse_return M hM).1 z h.1

private theorem cross_left_unique {x y : FullTarget} {z : EndSpace}
    (hx : Cross M x z) (hy : Cross M y z) : x=y :=
  Subtype.ext (hx.2.symm.trans hy.2)

include hM in
private theorem cross_right_unique {x : FullTarget} {z w : EndSpace}
    (hz : Cross M x z) (hw : Cross M x w) : z=w :=
  (cross_inverse M hM hz).symm.trans (cross_inverse M hM hw)

/-- Continuous closed-graph characterization. The reciprocal-radius equation
is precisely the no-finite-native-limit barrier at R=0. -/
theorem cross_iff_invariants (x : FullTarget) (z : EndSpace) :
    Cross M x z ↔
      fullTargetU x = -Real.exp (-(z.1 0/(4*M))) ∧
      nativeOmega M hM x=omega z ∧ x.val.2=z.2 := by
  constructor
  · intro h
    have hi := cross_inverse M hM h
    refine ⟨?_,?_,?_⟩
    · change x.val.1 0 = -Real.exp (-(z.1 0/(4*M)))
      rw [← h.2]
      rfl
    · exact congrArg omega hi
    · have ha : x.val.2 = (toNative M z).2 := congrArg Prod.snd h.2.symm
      exact ha
  · rintro ⟨hu,hr,ha⟩
    have hx : fullTargetU x<0 := by rw [hu]; exact neg_neg_of_pos (Real.exp_pos _)
    have he : fromNative M hM x=z := by
      apply Prod.ext
      · ext i
        fin_cases i
        · change -4*M*Real.log (-fullTargetU x)=z.1 0
          rw [hu]
          simp (config := {congrConsts := false}) only [neg_neg,Real.log_exp]
          field_simp [ne_of_gt hM] <;> ring
        · exact hr
      · exact ha
    refine ⟨?_,?_⟩
    · change 0<omega z
      rw [← hr]
      exact nativeOmega_pos M hM x
    · rw [← he]
      exact ((native_inverse_return M hM).2 x hx).2

include hM in
/-- SUBSTANTIVE TARGET 2. ACTUAL cross graph is closed in FullTarget x EndSpace.
No compactification limit or separation condition is assumed. -/
theorem cross_graph_closed : IsClosed {p : FullTarget×EndSpace | Cross M p.1 p.2} := by
  have hU := isClosed_eq
    (continuous_fullTargetU.comp (continuous_fst : Continuous (Prod.fst : FullTarget×EndSpace → FullTarget)))
    (((endU_continuous.comp continuous_snd).div_const (4*M)).neg.rexp.neg)
  have hR := isClosed_eq ((nativeOmega_continuous M hM).comp continuous_fst)
    (omega_continuous.comp continuous_snd)
  have hA := isClosed_eq (nativeAngle_continuous.comp continuous_fst)
    (angle_continuous.comp continuous_snd)
  have hh := hU.inter (hR.inter hA)
  convert hh using 1
  ext p
  exact cross_iff_invariants M hM p.1 p.2

include hM in
/-- Explicit separation hinge: a cross-graph limit cannot have nonpositive R,
since every finite native point has strictly positive reciprocal radius. -/
theorem cross_closure_R_positive (x : FullTarget) (z : EndSpace)
    (h : (x,z)∈closure {p : FullTarget×EndSpace | Cross M p.1 p.2}) : 0<omega z := by
  rw [(cross_graph_closed M hM).closure_eq] at h
  exact h.1

include hM in
/-- No finite native limit can coexist with an actual end boundary limit,
for ANY nontrivial filter, not only for sequences or radial test curves. -/
theorem no_finite_native_boundary_limit {α : Type*} {l : Filter α} [NeBot l]
    (f : α → FullTarget) (g : α → EndSpace) (x : FullTarget) (z : EndSpace)
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 z))
    (hc : ∀ᶠ a in l,Cross M (f a) (g a)) (hz : omega z=0) : False := by
  have hcl : (x,z)∈closure {p : FullTarget×EndSpace | Cross M p.1 p.2} :=
    mem_closure_of_tendsto (hf.prodMk_nhds hg) hc
  have hp := cross_closure_R_positive M hM x z hcl
  rw [hz] at hp
  exact (lt_irrefl (0:ℝ)) hp

abbrev Raw := FullTarget ⊕ EndSpace

/-- Same-side equality and ONLY the actual positive overlap identification. -/
def Related : Raw → Raw → Prop
  | .inl x,.inl y => x=y
  | .inl x,.inr z => Cross M x z
  | .inr z,.inl x => Cross M x z
  | .inr z,.inr w => z=w

def gluingSetoid : Setoid Raw where
  r := Related M
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro a
      cases a <;> exact rfl
    · intro a b h
      cases a <;> cases b
      · exact h.symm
      · exact h
      · exact h
      · exact h.symm
    · intro a b c hab hbc
      cases a with
      | inl x =>
        cases b with
        | inl y =>
          cases c with
          | inl w => exact hab.trans hbc
          | inr z =>
            cases hab
            exact hbc
        | inr z =>
          cases c with
          | inl y => exact cross_left_unique M hab hbc
          | inr w =>
            cases hbc
            exact hab
      | inr z =>
        cases b with
        | inl x =>
          cases c with
          | inl y =>
            cases hbc
            exact hab
          | inr w => exact cross_right_unique M hM hab hbc
        | inr w =>
          cases c with
          | inl x =>
            cases hab
            exact hbc
          | inr v => exact hab.trans hbc

/-- ACTUAL quotient topology, not an abstract completion record. -/
abbrev Glued := Quotient (gluingSetoid M hM)

def projection : Raw → Glued M hM := Quotient.mk (gluingSetoid M hM)
def intoNative (x : FullTarget) : Glued M hM := projection M hM (.inl x)
def intoEnd (z : EndSpace) : Glued M hM := projection M hM (.inr z)

private theorem native_eq_iff (x y : FullTarget) :
    intoNative M hM x=intoNative M hM y ↔ x=y := Quotient.eq

private theorem end_eq_iff (z w : EndSpace) :
    intoEnd M hM z=intoEnd M hM w ↔ z=w := Quotient.eq

/-- Exact cross-copy quotient point return. -/
theorem cross_eq_iff (x : FullTarget) (z : EndSpace) :
    intoNative M hM x=intoEnd M hM z ↔ Cross M x z := Quotient.eq

private theorem intoNative_injective : Injective (intoNative M hM) :=
  fun x y h => (native_eq_iff M hM x y).1 h

private theorem intoEnd_injective : Injective (intoEnd M hM) :=
  fun z w h => (end_eq_iff M hM z w).1 h

private theorem intoNative_continuous : Continuous (intoNative M hM) :=
  continuous_quot_mk.comp continuous_inl

private theorem intoEnd_continuous : Continuous (intoEnd M hM) :=
  continuous_quot_mk.comp continuous_inr

/-- Both actual charts jointly cover every quotient point. -/
theorem cover (q : Glued M hM) :
    (∃ x : FullTarget,intoNative M hM x=q) ∨ (∃ z : EndSpace,intoEnd M hM z=q) := by
  rcases Quotient.exists_rep q with ⟨a,rfl⟩
  cases a with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr z => exact Or.inr ⟨z,rfl⟩

private theorem cross_endOverlap (z : PositiveEnd) : Cross M (endOverlap M hM z) z.val :=
  ⟨z.property,rfl⟩

private theorem cross_nativeOverlap (x : RightNative) : Cross M x.val (nativeOverlap M hM x) := by
  exact ⟨((native_inverse_return M hM).2 x.val x.property).1,
    ((native_inverse_return M hM).2 x.val x.property).2⟩

private theorem end_preimage_native_image (s : Set FullTarget) :
    intoEnd M hM ⁻¹' (intoNative M hM '' s)=
      nativeOverlap M hM '' ((Subtype.val : RightNative → FullTarget) ⁻¹' s) := by
  ext z
  constructor
  · rintro ⟨x,hx,hq⟩
    have hc := (cross_eq_iff M hM x z).1 hq
    have hu : fullTargetU x<0 := by
      rw [((cross_iff_invariants M hM x z).1 hc).1]
      exact neg_neg_of_pos (Real.exp_pos _)
    refine ⟨⟨x,hu⟩,hx,?_⟩
    exact cross_inverse M hM hc
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,(cross_eq_iff M hM _ _).2 (cross_nativeOverlap M hM x)⟩

private theorem native_preimage_end_image (s : Set EndSpace) :
    intoNative M hM ⁻¹' (intoEnd M hM '' s)=
      endOverlap M hM '' ((Subtype.val : PositiveEnd → EndSpace) ⁻¹' s) := by
  ext x
  constructor
  · rintro ⟨z,hz,hq⟩
    have hc := (cross_eq_iff M hM x z).1 hq.symm
    refine ⟨⟨z,hc.1⟩,hz,?_⟩
    exact (cross_left_unique M (cross_endOverlap M hM ⟨z,hc.1⟩) hc)
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.val,hz,((cross_eq_iff M hM _ _).2 (cross_endOverlap M hM z)).symm⟩

private theorem intoNative_isOpenMap : IsOpenMap (intoNative M hM) := by
  intro s hs
  change IsOpen (projection M hM ⁻¹' (intoNative M hM '' s))
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen (intoNative M hM ⁻¹' (intoNative M hM '' s))
    rw [Set.preimage_image_eq s (intoNative_injective M hM)]
    exact hs
  · change IsOpen (intoEnd M hM ⁻¹' (intoNative M hM '' s))
    rw [end_preimage_native_image M hM]
    exact (nativeOverlap_openEmbedding M hM).isOpenMap _ (hs.preimage continuous_subtype_val)

private theorem intoEnd_isOpenMap : IsOpenMap (intoEnd M hM) := by
  intro s hs
  change IsOpen (projection M hM ⁻¹' (intoEnd M hM '' s))
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen (intoNative M hM ⁻¹' (intoEnd M hM '' s))
    rw [native_preimage_end_image M hM]
    exact (endOverlap_openEmbedding M hM).isOpenMap _ (hs.preimage continuous_subtype_val)
  · change IsOpen (intoEnd M hM ⁻¹' (intoEnd M hM '' s))
    rw [Set.preimage_image_eq s (intoEnd_injective M hM)]
    exact hs

/-- SUBSTANTIVE TARGET 3. Both full actual chart injections are OPEN EMBEDDINGS.
They and their exact point-return/cover laws are earned from the actual overlap. -/
theorem actual_open_embeddings :
    IsOpenEmbedding (intoNative M hM) ∧ IsOpenEmbedding (intoEnd M hM) :=
  ⟨.of_continuous_injective_isOpenMap (intoNative_continuous M hM)
      (intoNative_injective M hM) (intoNative_isOpenMap M hM),
    .of_continuous_injective_isOpenMap (intoEnd_continuous M hM)
      (intoEnd_injective M hM) (intoEnd_isOpenMap M hM)⟩

private theorem projection_openQuotient : IsOpenQuotientMap (projection M hM) where
  surjective := fun q => Quotient.exists_rep q
  continuous := continuous_quot_mk
  isOpenMap := by
    have ho := (intoNative_isOpenMap M hM).sumElim (intoEnd_isOpenMap M hM)
    have he : Sum.elim (intoNative M hM) (intoEnd M hM)=projection M hM := by
      funext a
      cases a <;> rfl
    rw [he] at ho
    exact ho

/-- This nested sum is only a finite decomposition of the ACTUAL product
quotient kernel; it is not a substitute carrier for the gluing. -/
private abbrev Cells :=
  ((FullTarget×FullTarget) ⊕ (FullTarget×EndSpace)) ⊕
    ((EndSpace×FullTarget) ⊕ (EndSpace×EndSpace))

private def relationCells : Set Cells
  | .inl (.inl p) => p.1=p.2
  | .inl (.inr p) => Cross M p.1 p.2
  | .inr (.inl p) => Cross M p.2 p.1
  | .inr (.inr p) => p.1=p.2

include hM in
private theorem relationCells_closed : IsClosed (relationCells M) := by
  apply isClosed_sum_iff.mpr
  constructor
  · apply isClosed_sum_iff.mpr
    constructor
    · exact isClosed_eq continuous_fst continuous_snd
    · exact cross_graph_closed M hM
  · apply isClosed_sum_iff.mpr
    constructor
    · exact (cross_graph_closed M hM).preimage continuous_swap
    · exact isClosed_eq continuous_fst continuous_snd

private def distribute : Raw×Raw ≃ₜ Cells :=
  Homeomorph.sumProdDistrib.trans
    (Homeomorph.sumCongr Homeomorph.prodSumDistrib Homeomorph.prodSumDistrib)

include hM in
private theorem related_closed : IsClosed {p : Raw×Raw | Related M p.1 p.2} := by
  have hc := (relationCells_closed M hM).preimage distribute.continuous
  convert hc using 1
  ext p
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- SUBSTANTIVE TARGET 4. ACTUAL quotient is Hausdorff: its actual open
projection has closed kernel, including cross-boundary limiting cases. -/
theorem glued_Hausdorff : T2Space (Glued M hM) := by
  apply (t2Space_iff_of_isOpenQuotientMap (projection_openQuotient M hM)).mpr
  have hc := related_closed M hM
  convert hc using 1
  ext p
  exact Quotient.eq

/-- Countability regularity is also earned from the actual open quotient;
this enabling wrapper is excluded from substantive target counting. -/
theorem glued_secondCountable : SecondCountableTopology (Glued M hM) :=
  (projection_openQuotient M hM).isQuotientMap.secondCountableTopology
    (projection_openQuotient M hM).isOpenMap

/-- The two independently defined factors agree on every actual overlap. -/
private def rawOmega : Raw → ℝ := Sum.elim (nativeOmega M hM) omega

private theorem rawOmega_respects (a b : Raw) (h : Related M a b) :
    rawOmega M hM a=rawOmega M hM b := by
  cases a <;> cases b
  · exact congrArg (nativeOmega M hM) h
  · exact ((cross_iff_invariants M hM _ _).1 h).2.1
  · exact ((cross_iff_invariants M hM _ _).1 h).2.1.symm
  · exact congrArg omega h

/-- Actual descended continuous scalar on the actual quotient, not a field
asserting the existence of a conformal completion. -/
def conformalFactor : Glued M hM → ℝ :=
  Quotient.lift (rawOmega M hM) (rawOmega_respects M hM)

private theorem factor_native (x : FullTarget) :
    conformalFactor M hM (intoNative M hM x)=nativeOmega M hM x := rfl

private theorem factor_end (z : EndSpace) :
    conformalFactor M hM (intoEnd M hM z)=omega z := rfl

/-- SUBSTANTIVE TARGET 5. Earned continuous conformal-factor descent with
EXACT physical 1/r return on the whole old carrier and R return on the end. -/
theorem actual_conformal_factor_descent : Continuous (conformalFactor M hM) ∧
    (∀ x : FullTarget,conformalFactor M hM (intoNative M hM x)=
      (productRadius M hM x.val)⁻¹) ∧
    (∀ z : EndSpace,conformalFactor M hM (intoEnd M hM z)=omega z) := by
  refine ⟨?_,factor_native M hM,factor_end M hM⟩
  exact ((nativeOmega_continuous M hM).sumElim omega_continuous).quotient_lift
    (rawOmega_respects M hM)

/-- SUBSTANTIVE TARGET 6. The positive conformal locus is EXACTLY the whole
unchanged physical native carrier; the added nonpositive-R end has no spurious
physical points and does not collapse onto a finite native point. -/
theorem physical_image_eq_positive :
    Set.range (intoNative M hM)={q : Glued M hM | 0<conformalFactor M hM q} := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact nativeOmega_pos M hM x
  · intro hq
    rcases cover M hM q with ⟨x,rfl⟩ | ⟨z,rfl⟩
    · exact ⟨x,rfl⟩
    · have hz : z∈positiveDomain := hq
      refine ⟨nativePoint M hM z hz,?_⟩
      exact (cross_eq_iff M hM _ _).2 ⟨hz,rfl⟩

/-- Exact zero-locus point return; all boundary sphere points survive distinctly. -/
theorem zero_locus_end_return (q : Glued M hM) :
    conformalFactor M hM q=0 ↔
      ∃ z : EndSpace,omega z=0 ∧ intoEnd M hM z=q := by
  constructor
  · intro hq
    rcases cover M hM q with ⟨x,rfl⟩ | ⟨z,rfl⟩
    · exact False.elim ((ne_of_gt (nativeOmega_pos M hM x)) hq)
    · exact ⟨z,hq,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact hz

/-- The independently constructed local metrics match by the ACTUAL full
native tangent differential. This is an overlap compatibility wrapper, NOT a
global tangent-bundle or descended metric theorem. -/
theorem actual_local_metric_match (z : EndSpace) (hz : z∈positiveDomain)
    (X Y : EndFiber z) :
    metric M z X Y=(nativeOmega M hM (nativePoint M hM z hz))^2*
      productPairing M hM (toNative M z) (push M z X) (push M z Y) := by
  have hc : Cross M (nativePoint M hM z hz) z := ⟨hz,rfl⟩
  have hR := ((cross_iff_invariants M hM _ _).1 hc).2.1
  rw [hR]
  exact native_conformal_metric_return M hM z hz X Y

end SixBirdsQGGR.Continuum.C2KruskalGluedConformalEnd

end
