import SixBirdsQGGR.Continuum.KerrCornerAttachment

/-! P5109 SOURCE ONLY, original V2.C2.FAMILY. Concrete radial descent,
actual inverse-based coverage of BOTH old horizon levels, and Hausdorffness
of the actual Attached carrier. No separation/coverage/escape endpoint is
an assumed field. Root owns all compiler/import/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology
namespace SixBirdsQGGR.Continuum.C2KerrAttachedHausdorff
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment

variable (P : C2KerrCornerAttachment.Parameters)

theorem partner_radius (t : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P)) :
    (partner (C2KerrPuncturedCollarEmbeddings.regularParameters P) t).2.val.1 1=t.2.val.1 1 := by
  rcases t with ⟨i,x⟩
  by_cases hD : Delta P.M P.a (x.val.1 1)=0
  · simp (config := {congrConsts := false}) [partner,C2KerrPuncturedCollarEmbeddings.regularParameters,hD]
  · simp (config := {congrConsts := false}) [partner,C2KerrPuncturedCollarEmbeddings.regularParameters,hD,
      coordinateChange,regularTransition,C2KerrHorizonTransition.transition,angles]

def oldRadius : Old P → ℝ := Quotient.lift
  (fun t : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P) => t.2.val.1 1) (by
    intro t u h
    change Identified (C2KerrPuncturedCollarEmbeddings.regularParameters P) t u at h
    rcases h with h | h
    · subst u; rfl
    · subst u; exact (partner_radius P t).symm)

@[simp] theorem oldRadius_chart (c : Chart)
    (y : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P)) :
    oldRadius P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c y)=y.val.1 1 := rfl

theorem oldRadius_continuous : Continuous (oldRadius P) := by
  apply continuous_quot_lift
  exact (angleProj 1).continuous.comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))

theorem oldRadius_attach (t : Tag) (x : C2KerrCornerAttachment.Punctured P t.1) :
    oldRadius P (attach P t x)=C2KerrPuncturedCollarEmbeddings.radialValue P t.1 x.val := by
  rw [attach_rep,oldRadius_chart,rep_radius]

def attachedRadius (z : Attached P) : ℝ :=
  match z with
  | Sum.inl q => oldRadius P q
  | Sum.inr c => rootRadius P c.1.1

@[simp] theorem attachedRadius_old (q : Old P) : attachedRadius P (old P q)=oldRadius P q := rfl
@[simp] theorem attachedRadius_corner (t : Tag) (p : Sphere) :
    attachedRadius P (Sum.inr (t,p))=rootRadius P t.1 := rfl

theorem radialValue_inverse (inner : Bool) (x : Space) :
    C2KerrPuncturedCollarEmbeddings.radialValue P inner x=radialInverse P inner (s x) := by
  cases inner <;> rfl

theorem radialValue_corner (inner : Bool) (x : Space) (hx : isCorner x) :
    C2KerrPuncturedCollarEmbeddings.radialValue P inner x=rootRadius P inner := by
  rw [radialValue_inverse]
  have hs : s x=0 := by simp (config := {congrConsts := false}) [s,hx.1,hx.2]
  rw [hs,inverse_zero]

theorem attachedRadius_fullChart (t : Tag) (x : Collar P t.1) :
    attachedRadius P (fullChart P t x)=C2KerrPuncturedCollarEmbeddings.radialValue P t.1 x.val := by
  by_cases hx : isCorner x.val
  · simp (config := {congrConsts := false}) only [fullChart,dif_pos hx,attachedRadius_corner]
    exact (radialValue_corner P t.1 x.val hx).symm
  · simp (config := {congrConsts := false}) only [fullChart,dif_neg hx,attachedRadius_old]
    exact oldRadius_attach P t ⟨x.val,x.property,hx⟩

theorem radialInverse_continuousAt_small (inner : Bool) (x : Space) (hx : x∈collarSet P inner) :
    ContinuousAt (radialInverse P inner) (s x) := by
  have hb := (shrink_spec P inner x hx).1
  cases inner
  · have hc := C2KerrOuterEFCharts.subcollar_subset P hb
    exact (C2KerrOuterBifurcation.radius_collar P _ hc).2.2.continuousAt
  · have hc := C2KerrInnerEFCharts.subcollar_subset P hb
    exact (C2KerrInnerBifurcation.radius_collar P _ hc).2.2.continuousAt

theorem collarRadius_continuous (t : Tag) :
    Continuous (fun x : Collar P t.1 => C2KerrPuncturedCollarEmbeddings.radialValue P t.1 x.val) := by
  have hs : Continuous (fun x : Collar P t.1 => s x.val) := by
    have h0 : Continuous (fun x : Space => x.1 0) := (angleProj 0).continuous.comp continuous_fst
    have h1 : Continuous (fun x : Space => x.1 1) := (angleProj 1).continuous.comp continuous_fst
    exact (h0.mul h1).neg.comp continuous_subtype_val
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ContinuousAt (fun y : Collar P t.1 => radialInverse P t.1 (s y.val)) x :=
    (radialInverse_continuousAt_small P t.1 x.val x.property).comp'
      (f := fun y : Collar P t.1 => s y.val) hs.continuousAt
  simpa (config := {congrConsts := false}) only [radialValue_inverse] using h

theorem attachedRadius_continuous : Continuous (attachedRadius P) := by
  apply continuous_def.mpr
  intro U hU
  apply (C2KerrCornerAttachment.isOpen_iff P _).mpr
  constructor
  · simpa (config := {congrConsts := false}) only [Set.preimage_preimage,Function.comp_def,attachedRadius_old] using
      hU.preimage (oldRadius_continuous P)
  · intro t
    simpa (config := {congrConsts := false}) only [Set.preimage_preimage,Function.comp_def,attachedRadius_fullChart] using
      hU.preimage (collarRadius_continuous P t)

/-! Every old point on either actual root level is returned by an actual
sign-chart inverse. The sign and integer index are computed from its label. -/

def labelSign (inner : Bool) (c : Chart) : Bool :=
  if inner then if c.1 then !c.2.2 else c.2.2 else !c.2.2

theorem label_reconstruct (inner : Bool) (c : Chart) :
    C2KerrPuncturedCollarEmbeddings.label inner (cornerIndex inner c) c.1 (labelSign inner c)=c := by
  rcases c with ⟨i,k,b⟩
  cases inner <;> cases i <;> cases b
  all_goals apply Prod.ext
  all_goals first | rfl | apply Prod.ext
  all_goals first | rfl | change k+1-1=k | change k-1+1=k
  all_goals omega

theorem horizon_mem_target (inner incoming positive : Bool) (y : Space)
    (hy : y.1 1=rootRadius P inner) :
    y∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).target := by
  have he : y=(angles (y.1 0) (rootRadius P inner),y.2) := by
    apply Prod.ext
    · ext i
      fin_cases i
      · rfl
      · exact hy
    · rfl
  rw [he]
  cases inner
  · exact C2KerrOuterEFCharts.horizon_in_target P (y.1 0) y.2
  · exact C2KerrInnerEFCharts.horizon_in_target P (y.1 0) y.2

theorem inverse_s_root (inner incoming positive : Bool) (y : Space)
    (hy : y.1 1=rootRadius P inner) :
    s ((C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).symm y)=0 := by
  cases inner
  · change C2KerrOuterBifurcation.sCoord (C2KerrOuterEFCharts.inverseNull P incoming positive y.1)=0
    rw [C2KerrOuterEFCharts.inverse_sCoord,hy]
    exact C2KerrOuterBifurcation.radialF_outer P
  · change C2KerrInnerBifurcation.sCoord (C2KerrInnerEFCharts.inverseNull P incoming positive y.1)=0
    rw [C2KerrInnerEFCharts.inverse_sCoord,hy]
    exact C2KerrInnerBifurcation.radialF_center P

theorem horizon_representative_covered (inner : Bool) (c : Chart)
    (y : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P))
    (hy : y.val.1 1=rootRadius P inner) :
    ∃ k : ℤ,∃ x : C2KerrCornerAttachment.Punctured P inner,
      attach P (inner,k) x=chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c y := by
  let k := cornerIndex inner c
  let positive := labelSign inner c
  let e := C2KerrPuncturedCollarEmbeddings.patch P inner c.1 positive
  have ht : y.val∈e.target := horizon_mem_target P inner c.1 positive y.val hy
  let z : Space := e.symm y.val
  have hz : z∈e.source := e.map_target ht
  have hs : s z=0 := inverse_s_root P inner c.1 positive y.val hy
  have hsmall : z∈collarSet P inner := by
    change |s z| < size P inner
    rw [hs,abs_zero]
    exact size_positive P inner
  have hn : ¬(z.1 0=0 ∧ z.1 1=0) :=
    (C2KerrPuncturedCollarEmbeddings.source_subset_punctured P inner c.1 positive hz).2
  let x : C2KerrCornerAttachment.Punctured P inner := ⟨z,hsmall,hn⟩
  have hreg : C2KerrPuncturedCollarEmbeddings.regularEFPoint P inner c.1 positive ⟨z,hz⟩=y := by
    apply Subtype.ext
    rw [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
    have he : C2KerrPuncturedCollarEmbeddings.patch P inner c.1 positive z=y.val := e.right_inv ht
    simpa (config := {congrConsts := false}) only [C2KerrPuncturedCollarEmbeddings.patch_apply] using he
  refine ⟨k,x,?_⟩
  have ha := C2KerrPuncturedCollarEmbeddings.puncturedMap_eq_leaf P inner k
    (baseInclusion P inner x) c.1 positive hz
  change attach P (inner,k) x=
    C2KerrPuncturedCollarEmbeddings.leafMap P inner k c.1 positive ⟨z,hz⟩ at ha
  calc
    attach P (inner,k) x=C2KerrPuncturedCollarEmbeddings.leafMap P inner k c.1 positive ⟨z,hz⟩ := ha
    _=chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P)
        (C2KerrPuncturedCollarEmbeddings.label inner k c.1 positive) y := by
      change chartInto _ _ _=chartInto _ _ y
      rw [hreg]
    _=chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c y := by
      rw [show C2KerrPuncturedCollarEmbeddings.label inner k c.1 positive=c from label_reconstruct inner c]

theorem old_root_level_covered (inner : Bool) (q : Old P) (hq : oldRadius P q=rootRadius P inner) :
    ∃ k : ℤ,∃ x : C2KerrCornerAttachment.Punctured P inner,attach P (inner,k) x=q := by
  rcases Quotient.exists_rep q with ⟨⟨c,y⟩,rfl⟩
  exact horizon_representative_covered P inner c y hq

theorem old_root_level_fullChart (inner : Bool) (q : Old P) (hq : oldRadius P q=rootRadius P inner) :
    ∃ k : ℤ,old P q∈Set.range (fullChart P (inner,k)) := by
  rcases old_root_level_covered P inner q hq with ⟨k,x,hx⟩
  refine ⟨k,collarInclusion P inner x,?_⟩
  exact (fullChart_punctured P (inner,k) x).trans (congrArg (old P) hx)

/-! Actual pair separation. Hausdorff source pieces are used only through
the proved open embeddings; different-radius pairs use actual continuity.
The missing equal-radius old/corner case is settled by the coverage above. -/

def OpenSeparated (x y : Attached P) : Prop :=
  ∃ U V : Set (Attached P),IsOpen U ∧ IsOpen V ∧ x∈U ∧ y∈V ∧ Disjoint U V

theorem separated_symm (x y : Attached P) (h : OpenSeparated P x y) : OpenSeparated P y x := by
  rcases h with ⟨U,V,hU,hV,hx,hy,hd⟩
  exact ⟨V,U,hV,hU,hy,hx,hd.symm⟩

theorem separated_via_openEmbedding {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X → Attached P) (hf : IsOpenEmbedding f) (x y : X) (hne : f x≠f y) :
    OpenSeparated P (f x) (f y) := by
  have hxy : x≠y := fun h => hne (congrArg f h)
  rcases t2_separation hxy with ⟨U,V,hU,hV,hx,hy,hd⟩
  refine ⟨f '' U,f '' V,hf.isOpenMap _ hU,hf.isOpenMap _ hV,
    ⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,?_⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
  have he : b=a := hf.injective hba
  exact Set.disjoint_left.mp hd ha (by simpa (config := {congrConsts := false}) only [he] using hb)

theorem separated_by_real (f : Attached P → ℝ) (hf : Continuous f)
    (x y : Attached P) (hne : f x≠f y) : OpenSeparated P x y := by
  rcases t2_separation hne with ⟨U,V,hU,hV,hx,hy,hd⟩
  refine ⟨f ⁻¹' U,f ⁻¹' V,hU.preimage hf,hV.preimage hf,hx,hy,?_⟩
  exact Set.disjoint_left.mpr (fun z hzU hzV => Set.disjoint_left.mp hd hzU hzV)

theorem same_chart_separated (t : Tag) (x y : Attached P)
    (hx : x∈Set.range (fullChart P t)) (hy : y∈Set.range (fullChart P t)) (hne : x≠y) :
    OpenSeparated P x y := by
  rcases hx with ⟨a,rfl⟩
  rcases hy with ⟨b,rfl⟩
  exact separated_via_openEmbedding P (fullChart P t) (fullChart_isOpenEmbedding P t) a b hne

theorem distinct_charts_separated (t u : Tag) (htu : t≠u) (x y : Attached P)
    (hx : x∈Set.range (fullChart P t)) (hy : y∈Set.range (fullChart P u)) :
    OpenSeparated P x y :=
  ⟨Set.range (fullChart P t),Set.range (fullChart P u),
    (fullChart_isOpenEmbedding P t).isOpen_range,(fullChart_isOpenEmbedding P u).isOpen_range,
    hx,hy,attached_chart_ranges_disjoint P t u htu⟩

/-- This is the exact mixed pair that was unpaid in P5103. Its equal-root
case uses earned coverage of the entire OLD root level, not a graph axiom. -/
theorem corner_old_separated (t : Tag) (p : Sphere) (q : Old P) :
    OpenSeparated P (Sum.inr (t,p)) (old P q) := by
  have hcorner : (Sum.inr (t,p) : Attached P)∈Set.range (fullChart P t) :=
    ⟨cornerPoint P t p,fullChart_corner P t p⟩
  by_cases hr : oldRadius P q=rootRadius P t.1
  · rcases old_root_level_fullChart P t.1 q hr with ⟨k,hq⟩
    let u : Tag := (t.1,k)
    by_cases hu : u=t
    · have hqt : old P q∈Set.range (fullChart P t) := by
        change old P q∈Set.range (fullChart P u) at hq
        rw [hu] at hq
        exact hq
      exact same_chart_separated P t _ _ hcorner hqt (by intro h; cases h)
    · apply distinct_charts_separated P t u (Ne.symm hu) _ _ hcorner
      exact hq
  · apply separated_by_real P (attachedRadius P) (attachedRadius_continuous P) _ _
    simpa (config := {congrConsts := false}) only [attachedRadius_corner,attachedRadius_old] using Ne.symm hr

/-- Hausdorffness of the ACTUAL enlarged space, with both full corner
families and the original final topology. No separation field is assumed. -/
theorem attached_t2Space : T2Space (Attached P) := by
  refine ⟨?_⟩
  intro x y hxy
  change OpenSeparated P x y
  cases x with
  | inl q =>
    cases y with
    | inl r =>
      letI : T2Space (Old P) := QuotientTopology.precornerQuotient_t2Space
        (C2KerrPuncturedCollarEmbeddings.regularParameters P)
      exact separated_via_openEmbedding P (old P) (old_isOpenEmbedding P) q r hxy
    | inr c =>
      rcases c with ⟨t,p⟩
      exact separated_symm P _ _ (corner_old_separated P t p q)
  | inr c =>
    rcases c with ⟨t,p⟩
    cases y with
    | inl q => exact corner_old_separated P t p q
    | inr d =>
      rcases d with ⟨u,r⟩
      have ht : (Sum.inr (t,p) : Attached P)∈Set.range (fullChart P t) :=
        ⟨cornerPoint P t p,fullChart_corner P t p⟩
      have hu : (Sum.inr (u,r) : Attached P)∈Set.range (fullChart P u) :=
        ⟨cornerPoint P u r,fullChart_corner P u r⟩
      by_cases he : t=u
      · subst u
        exact same_chart_separated P t _ _ ht hu hxy
      · exact distinct_charts_separated P t u he _ _ ht hu

/-- Direct return to P5103's exact open-neighborhood debt. This is earned
for EVERY old point, so the old outside-range premise is unnecessary. -/
theorem corner_old_neighborhoods (t : Tag) (p : Sphere) (q : Old P) :
    ∃ (W : Set (Collar P t.1)) (O : Set (Old P)),
      IsOpen W ∧ cornerPoint P t p∈W ∧ IsOpen O ∧ q∈O ∧
        Disjoint O (attach P t '' (collarInclusion P t.1 ⁻¹' W)) := by
  rcases corner_old_separated P t p q with ⟨U,V,hU,hV,hp,hq,hd⟩
  refine ⟨fullChart P t ⁻¹' U,old P ⁻¹' V,
    hU.preimage (fullChart_continuous P t),?_,hV.preimage (old_continuous P),hq,?_⟩
  · change fullChart P t (cornerPoint P t p)∈U
    rw [fullChart_corner]
    exact hp
  · apply Set.disjoint_left.mpr
    intro r hr
    rintro ⟨z,hz,rfl⟩
    have hzu : old P (attach P t z)∈U := by
      change fullChart P t (collarInclusion P t.1 z)∈U at hz
      rwa [fullChart_punctured] at hz
    exact Set.disjoint_left.mp hd hzu hr

end SixBirdsQGGR.Continuum.C2KerrAttachedHausdorff
end

