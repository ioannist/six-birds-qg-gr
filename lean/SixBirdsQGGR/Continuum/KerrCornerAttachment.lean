import SixBirdsQGGR.Continuum.KerrPuncturedCollarEmbeddings

/-! P5103 SOURCE ONLY, original V2.C2.FAMILY. Both countable actual
corner-sphere families are attached to the EXISTING pre-corner quotient.
All maps/topology/shrinks are definitions with proofs; no attachment or
separation endpoint is an input field. Root owns compilation and axioms.
Hausdorffness of the enlarged carrier is NOT asserted in this packet. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology
namespace SixBirdsQGGR.Continuum.C2KerrCornerAttachment
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches

abbrev Parameters := C2KerrOuterBifurcation.Parameters
abbrev Tag := Bool × ℤ
variable (P : Parameters)
abbrev Old := PrecornerQuotient (C2KerrPuncturedCollarEmbeddings.regularParameters P)

def midpoint : ℝ := (rp P.M P.a+rm P.M P.a)/2
theorem midpoint_bounds : rm P.M P.a < midpoint P ∧ midpoint P < rp P.M P.a := by
  have h := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  unfold midpoint
  constructor <;> linarith

def baseSize (inner : Bool) : ℝ :=
  if inner then C2KerrInnerEFCharts.subcollarSize P else C2KerrOuterEFCharts.subcollarSize P
def radialInverse (inner : Bool) : ℝ → ℝ :=
  if inner then C2KerrInnerBifurcation.radius P else C2KerrOuterBifurcation.radius P
def rootRadius (inner : Bool) : ℝ := if inner then rm P.M P.a else rp P.M P.a
def radialHalf (inner : Bool) (r : ℝ) : Prop :=
  if inner then r < midpoint P else midpoint P < r
def s (x : Space) : ℝ := -(x.1 0*x.1 1)

theorem inverse_zero (inner : Bool) : radialInverse P inner 0=rootRadius P inner := by
  cases inner
  · exact C2KerrOuterBifurcation.radius_zero P
  · exact C2KerrInnerBifurcation.radius_zero P
theorem inverse_continuous_zero (inner : Bool) : ContinuousAt (radialInverse P inner) 0 := by
  cases inner
  · exact (C2KerrOuterBifurcation.radius_analytic_zero P).continuousAt
  · exact (C2KerrInnerBifurcation.radius_analytic_zero P).continuousAt
theorem baseSize_positive (inner : Bool) : 0 < baseSize P inner := by
  cases inner
  · exact C2KerrOuterEFCharts.subcollarSize_positive P
  · exact C2KerrInnerEFCharts.subcollarSize_positive P

/-- A derived common radial shrink over the WHOLE sphere. -/
theorem exists_shrink (inner : Bool) : ∃ ε : ℝ,0 < ε ∧ ∀ z : ℝ,|z| < ε →
    |z| < baseSize P inner ∧ radialHalf P inner (radialInverse P inner z) := by
  have hb : ∀ᶠ z in 𝓝 (0:ℝ),|z| < baseSize P inner :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      (by simpa (config := {congrConsts := false}) only [Set.mem_setOf_eq,abs_zero] using baseSize_positive P inner)
  have hh : ∀ᶠ z in 𝓝 (0:ℝ),radialHalf P inner (radialInverse P inner z) := by
    cases inner
    · have h0 : midpoint P < radialInverse P false 0 := by
        rw [inverse_zero]; exact (midpoint_bounds P).2
      exact (inverse_continuous_zero P false).tendsto.eventually
        (p := fun r : ℝ => midpoint P < r) (Ioi_mem_nhds h0)
    · have h0 : radialInverse P true 0 < midpoint P := by
        rw [inverse_zero]; exact (midpoint_bounds P).1
      exact (inverse_continuous_zero P true).tendsto.eventually
        (p := fun r : ℝ => r < midpoint P) (Iio_mem_nhds h0)
  rcases Metric.eventually_nhds_iff.mp (hb.and hh) with ⟨ε,hε,hall⟩
  exact ⟨ε,hε,fun z hz => hall (by simpa (config := {congrConsts := false}) only [Real.dist_eq,sub_zero] using hz)⟩

def size (inner : Bool) : ℝ := Classical.choose (exists_shrink P inner)
theorem size_positive (inner : Bool) : 0 < size P inner :=
  (Classical.choose_spec (exists_shrink P inner)).1
def collarSet (inner : Bool) : Set Space := {x | |s x| < size P inner}
abbrev Collar (inner : Bool) := ↥(collarSet P inner)
def puncturedSet (inner : Bool) : Set Space :=
  {x | x∈collarSet P inner ∧ ¬(x.1 0=0 ∧ x.1 1=0)}
abbrev Punctured (inner : Bool) := ↥(puncturedSet P inner)

theorem collar_open (inner : Bool) : IsOpen (collarSet P inner) := by
  have h0 : Continuous (fun x : Space => x.1 0) := (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : Space => x.1 1) := (angleProj 1).continuous.comp continuous_fst
  exact isOpen_lt (h0.mul h1).neg.abs continuous_const
theorem punctured_open (inner : Bool) : IsOpen (puncturedSet P inner) := by
  have h0 : Continuous (fun x : Space => x.1 0) := (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : Space => x.1 1) := (angleProj 1).continuous.comp continuous_fst
  exact (collar_open P inner).inter
    (((isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const)).isOpen_compl)

theorem shrink_spec (inner : Bool) (x : Space) (hx : x∈collarSet P inner) :
    x∈C2KerrPuncturedCollarEmbeddings.baseCollar P inner ∧
      radialHalf P inner (C2KerrPuncturedCollarEmbeddings.radialValue P inner x) := by
  have h := (Classical.choose_spec (exists_shrink P inner)).2 (s x) hx
  cases inner <;> exact h

theorem punctured_subset (inner : Bool) :
    puncturedSet P inner⊆C2KerrPuncturedCollarEmbeddings.puncturedSet P inner :=
  fun x hx => ⟨(shrink_spec P inner x hx.1).1,hx.2⟩

def baseInclusion (inner : Bool) : Punctured P inner → C2KerrPuncturedCollarEmbeddings.Punctured P inner :=
  Set.inclusion (punctured_subset P inner)
def collarInclusion (inner : Bool) : Punctured P inner → Collar P inner :=
  Set.inclusion (fun x hx => hx.1)
theorem baseInclusion_open (inner : Bool) : IsOpenEmbedding (baseInclusion P inner) :=
  IsOpenEmbedding.inclusion (punctured_subset P inner)
    ((punctured_open P inner).preimage continuous_subtype_val)
theorem collarInclusion_open (inner : Bool) : IsOpenEmbedding (collarInclusion P inner) :=
  IsOpenEmbedding.inclusion (fun x hx => hx.1)
    ((punctured_open P inner).preimage continuous_subtype_val)

def attach (t : Tag) : Punctured P t.1 → Old P :=
  C2KerrPuncturedCollarEmbeddings.puncturedMap P t.1 t.2 ∘ baseInclusion P t.1
theorem attach_openEmbedding (t : Tag) : IsOpenEmbedding (attach P t) :=
  (C2KerrPuncturedCollarEmbeddings.puncturedMap_isOpenEmbedding P t.1 t.2).comp
    (baseInclusion_open P t.1)

/-- Integer corner index read from an ACTUAL EF label. -/
def cornerIndex (inner : Bool) (c : Chart) : ℤ :=
  if inner then if c.2.2 then c.2.1+1 else c.2.1 else c.2.1
theorem cornerIndex_label (inner : Bool) (k : ℤ) (incoming positive : Bool) :
    cornerIndex inner (C2KerrPuncturedCollarEmbeddings.label inner k incoming positive)=k := by
  cases inner <;> cases incoming <;> cases positive
  all_goals first | rfl | change k-1+1=k
  all_goals omega

theorem cornerIndex_other (inner : Bool) (b : Region) (c : Chart)
    (hb : b≠(if inner then .exterior else .inner)) :
    cornerIndex inner (other b c)=cornerIndex inner c := by
  rcases c with ⟨i,k,s⟩
  cases inner <;> cases b <;> cases s <;>
    simp_all (config := {congrConsts := false}) [cornerIndex,other,mate] <;> omega

def rep (t : Tag) (x : Punctured P t.1) : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
  C2KerrPuncturedCollarEmbeddings.regularEFPoint P t.1
    (C2KerrPuncturedCollarEmbeddings.chosenKind x.val)
    (C2KerrPuncturedCollarEmbeddings.chosenSign x.val)
    ⟨x.val,C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 (baseInclusion P t.1 x)⟩
def repLabel (t : Tag) (x : Punctured P t.1) : Chart :=
  C2KerrPuncturedCollarEmbeddings.label t.1 t.2
    (C2KerrPuncturedCollarEmbeddings.chosenKind x.val)
    (C2KerrPuncturedCollarEmbeddings.chosenSign x.val)
theorem attach_rep (t : Tag) (x : Punctured P t.1) :
    attach P t x=chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) (repLabel P t x) (rep P t x) := rfl
theorem rep_radius (t : Tag) (x : Punctured P t.1) :
    (rep P t x).val.1 1=C2KerrPuncturedCollarEmbeddings.radialValue P t.1 x.val :=
  C2KerrPuncturedCollarEmbeddings.regularEFPoint_radius P _ _ _ _
theorem rep_half (t : Tag) (x : Punctured P t.1) : radialHalf P t.1 ((rep P t x).val.1 1) := by
  rw [rep_radius]
  exact (shrink_spec P t.1 x.val x.property.1).2

theorem rep_block_allowed (t : Tag) (x : Punctured P t.1) (b : Region)
    (hb : rep P t x∈blockDomain (C2KerrPuncturedCollarEmbeddings.regularParameters P) b) :
    b≠(if t.1 then .exterior else .inner) := by
  intro he
  subst b
  have hr := rep_half P t x
  have hm := midpoint_bounds P
  cases ht : t.1
  · simp only [ht, Bool.false_eq_true, if_false] at hb
    change (rep P t x).val.1 1 < rm P.M P.a at hb
    simp only [radialHalf,ht,Bool.false_eq_true,if_false] at hr
    linarith
  · simp only [ht,if_true] at hb
    change rp P.M P.a < (rep P t x).val.1 1 at hb
    simp only [radialHalf,ht,if_true] at hr
    linarith

/-- Extra disjointness is earned from the radial midpoint and exact label
incidence. It is not assumed from Hausdorffness of the old quotient. -/
theorem attach_eq_implies_tag (t u : Tag) (x : Punctured P t.1) (y : Punctured P u.1)
    (h : attach P t x=attach P u y) : t=u := by
  rw [attach_rep,attach_rep] at h
  have hr := (QuotientTopology.kernelRelation_fiber_mem
    (C2KerrPuncturedCollarEmbeddings.regularParameters P)
    (repLabel P t x) (repLabel P u y) (rep P t x) (rep P u y)).mp h
  have hrad : (rep P t x).val.1 1=(rep P u y).val.1 1 := by
    rcases hr with hd | ⟨b,hj,hb,hy⟩
    · exact congrArg (fun z : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) => z.val.1 1) hd.2
    · have he := congrArg (fun z : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) => z.val.1 1) hy
      exact he.symm
  have hroot : t.1=u.1 := by
    have ht := rep_half P t x
    have hu := rep_half P u y
    cases hf : t.1 <;> cases hg : u.1 <;> try rfl
    all_goals simp (config := {congrConsts := false}) [radialHalf,hf,hg] at ht hu; exfalso; linarith
  have hindex : t.2=u.2 := by
    rcases hr with hd | ⟨b,hj,hb,hy⟩
    · have hi := congrArg (cornerIndex t.1) hd.1
      simpa (config := {congrConsts := false}) only [repLabel,hroot,cornerIndex_label] using hi
    · have hi := congrArg (cornerIndex t.1) hj
      rw [cornerIndex_other t.1 b (repLabel P t x) (rep_block_allowed P t x b hb)] at hi
      have : u.2=t.2 := by simpa (config := {congrConsts := false}) only [repLabel,hroot,cornerIndex_label] using hi
      exact this.symm
  exact Prod.ext hroot hindex

/-- Actual enlarged carrier: old points and two countable families of
entire corner spheres. Only topology below changes their incidence. -/
def Attached := Old P ⊕ (Tag × Sphere)
def old : Old P → Attached P := Sum.inl
def isCorner (x : Space) : Prop := x.1 0=0 ∧ x.1 1=0
def fullChart (t : Tag) (x : Collar P t.1) : Attached P :=
  if h : isCorner x.val then Sum.inr (t,x.val.2)
  else old P (attach P t ⟨x.val,x.property,h⟩)
def cornerPoint (t : Tag) (p : Sphere) : Collar P t.1 :=
  ⟨(angles 0 0,p),by simpa (config := {congrConsts := false}) [collarSet,s,angles] using size_positive P t.1⟩

theorem old_injective : Function.Injective (old P) := by
  intro x y h
  exact Sum.inl.inj h
theorem fullChart_corner (t : Tag) (p : Sphere) :
    fullChart P t (cornerPoint P t p)=Sum.inr (t,p) := by
  simp (config := {congrConsts := false}) [fullChart,cornerPoint,isCorner,angles]
theorem fullChart_punctured (t : Tag) (x : Punctured P t.1) :
    fullChart P t (collarInclusion P t.1 x)=old P (attach P t x) := by
  simp (config := {congrConsts := false}) [fullChart,collarInclusion,isCorner,x.property.2]

theorem fullChart_injective (t : Tag) : Function.Injective (fullChart P t) := by
  intro x y h
  by_cases hx : isCorner x.val
  · by_cases hy : isCorner y.val
    · have he : (t,x.val.2)=(t,y.val.2) := by
        apply Sum.inr.inj
        simpa (config := {congrConsts := false}) only [fullChart,dif_pos hx,dif_pos hy] using h
      apply Subtype.ext
      apply Prod.ext
      · ext i
        fin_cases i
        · exact hx.1.trans hy.1.symm
        · exact hx.2.trans hy.2.symm
      · exact congrArg (fun z : Tag × Sphere => z.2) he
    · simp (config := {congrConsts := false}) [fullChart,hx,hy,old] at h
  · by_cases hy : isCorner y.val
    · simp (config := {congrConsts := false}) [fullChart,hx,hy,old] at h
    · have he : attach P t ⟨x.val,x.property,hx⟩=attach P t ⟨y.val,y.property,hy⟩ := by
        apply old_injective P
        simpa (config := {congrConsts := false}) only [fullChart,dif_neg hx,dif_neg hy] using h
      have he' := (attach_openEmbedding P t).injective he
      apply Subtype.ext
      exact congrArg (fun z : Punctured P t.1 => z.val) he'

theorem fullChart_eq_implies_tag (t u : Tag) (x : Collar P t.1) (y : Collar P u.1)
    (h : fullChart P t x=fullChart P u y) : t=u := by
  by_cases hx : isCorner x.val
  · by_cases hy : isCorner y.val
    · have he : (t,x.val.2)=(u,y.val.2) := by
        apply Sum.inr.inj
        simpa (config := {congrConsts := false}) only [fullChart,dif_pos hx,dif_pos hy] using h
      exact congrArg Prod.fst he
    · simp (config := {congrConsts := false}) [fullChart,hx,hy,old] at h
  · by_cases hy : isCorner y.val
    · simp (config := {congrConsts := false}) [fullChart,hx,hy,old] at h
    · apply attach_eq_implies_tag P t u ⟨x.val,x.property,hx⟩ ⟨y.val,y.property,hy⟩
      apply old_injective P
      simpa (config := {congrConsts := false}) only [fullChart,dif_neg hx,dif_neg hy] using h

theorem fullChart_old_iff (t : Tag) (x : Collar P t.1) (q : Old P) :
    fullChart P t x=old P q ↔ ∃ z : Punctured P t.1,
      collarInclusion P t.1 z=x ∧ attach P t z=q := by
  constructor
  · intro h
    by_cases hc : isCorner x.val
    · simp (config := {congrConsts := false}) [fullChart,hc,old] at h
    · refine ⟨⟨x.val,x.property,hc⟩,rfl,?_⟩
      apply old_injective P
      simpa (config := {congrConsts := false}) only [fullChart,dif_neg hc] using h
  · rintro ⟨z,rfl,he⟩
    exact (fullChart_punctured P t z).trans (congrArg (old P) he)

theorem preimage_old_image (t : Tag) (S : Set (Old P)) :
    fullChart P t ⁻¹' (old P '' S)=
      collarInclusion P t.1 '' (attach P t ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨q,hq,he⟩
    rcases (fullChart_old_iff P t x q).mp he.symm with ⟨z,hz,haz⟩
    exact ⟨z,by simpa (config := {congrConsts := false}) only [Set.mem_preimage,haz] using hq,hz⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨attach P t z,hz,(fullChart_punctured P t z).symm⟩

theorem old_preimage_chart_image (t : Tag) (U : Set (Collar P t.1)) :
    old P ⁻¹' (fullChart P t '' U)=
      attach P t '' (collarInclusion P t.1 ⁻¹' U) := by
  ext q
  constructor
  · rintro ⟨x,hx,he⟩
    rcases (fullChart_old_iff P t x q).mp he with ⟨z,hz,haz⟩
    exact ⟨z,by simpa (config := {congrConsts := false}) only [Set.mem_preimage,hz] using hx,haz⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨collarInclusion P t.1 z,hz,fullChart_punctured P t z⟩

/-- The actual final topology, explicitly constructed from preimages.
No topology/open-embedding endpoint is a caller-supplied field. -/
instance attachedTopology : TopologicalSpace (Attached P) where
  IsOpen U := IsOpen (old P ⁻¹' U) ∧ ∀ t : Tag,IsOpen (fullChart P t ⁻¹' U)
  isOpen_univ := ⟨by simpa (config := {congrConsts := false}) using (isOpen_univ : IsOpen (Set.univ : Set (Old P))),
    fun t => by simpa (config := {congrConsts := false}) using (isOpen_univ : IsOpen (Set.univ : Set (Collar P t.1)))⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1,fun t => (hU.2 t).inter (hV.2 t)⟩
  isOpen_sUnion S hS := by
    constructor
    · have he : old P ⁻¹' ⋃₀ S=⋃ U∈S,old P ⁻¹' U := by
        ext x; simp (config := {congrConsts := false})
      rw [he]
      exact isOpen_iUnion (fun U => isOpen_iUnion (fun hU => (hS U hU).1))
    · intro t
      have he : fullChart P t ⁻¹' ⋃₀ S=⋃ U∈S,fullChart P t ⁻¹' U := by
        ext x; simp (config := {congrConsts := false})
      rw [he]
      exact isOpen_iUnion (fun U => isOpen_iUnion (fun hU => (hS U hU).2 t))

theorem isOpen_iff (U : Set (Attached P)) :
    IsOpen U ↔ IsOpen (old P ⁻¹' U) ∧ ∀ t : Tag,IsOpen (fullChart P t ⁻¹' U) := Iff.rfl

theorem old_continuous : Continuous (old P) := by
  apply continuous_def.mpr
  intro U hU
  exact hU.1
theorem fullChart_continuous (t : Tag) : Continuous (fullChart P t) := by
  apply continuous_def.mpr
  intro U hU
  exact hU.2 t

theorem old_isOpenMap : IsOpenMap (old P) := by
  intro S hS
  apply (isOpen_iff P _).mpr
  constructor
  · have he : old P ⁻¹' (old P '' S)=S := by
      ext q
      constructor
      · rintro ⟨x,hx,he⟩
        exact (old_injective P he) ▸ hx
      · intro hq
        exact ⟨q,hq,rfl⟩
    rw [he]
    exact hS
  · intro t
    rw [preimage_old_image]
    exact (collarInclusion_open P t.1).isOpenMap _
      (hS.preimage (attach_openEmbedding P t).continuous)

theorem fullChart_isOpenMap (t : Tag) : IsOpenMap (fullChart P t) := by
  intro U hU
  apply (isOpen_iff P _).mpr
  constructor
  · rw [old_preimage_chart_image]
    exact (attach_openEmbedding P t).isOpenMap _
      (hU.preimage (collarInclusion_open P t.1).continuous)
  · intro u
    by_cases hu : u=t
    · subst u
      have he : fullChart P t ⁻¹' (fullChart P t '' U)=U := by
        ext x
        constructor
        · rintro ⟨y,hy,he⟩
          have hyx := fullChart_injective P t he
          simpa (config := {congrConsts := false}) only [hyx] using hy
        · intro hx; exact ⟨x,hx,rfl⟩
      rw [he]
      exact hU
    · have he : fullChart P u ⁻¹' (fullChart P t '' U)=∅ := by
        ext y
        constructor
        · rintro ⟨x,hx,he⟩
          exact False.elim (hu (fullChart_eq_implies_tag P t u x y he).symm)
        · intro hy; exact False.elim hy
      rw [he]
      exact isOpen_empty

theorem old_isOpenEmbedding : IsOpenEmbedding (old P) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (old_continuous P) (old_injective P) (old_isOpenMap P)
theorem fullChart_isOpenEmbedding (t : Tag) : IsOpenEmbedding (fullChart P t) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (fullChart_continuous P t) (fullChart_injective P t) (fullChart_isOpenMap P t)

/-- Exact coverage of THIS actual enlarged carrier, not maximal Kerr. -/
theorem attached_cover (z : Attached P) :
    (∃ q : Old P,old P q=z) ∨ ∃ t : Tag,∃ x : Collar P t.1,fullChart P t x=z := by
  cases z with
  | inl q => exact Or.inl ⟨q,rfl⟩
  | inr c =>
    rcases c with ⟨t,p⟩
    exact Or.inr ⟨t,cornerPoint P t p,fullChart_corner P t p⟩

theorem attached_chart_ranges_disjoint (t u : Tag) (htu : t≠u) :
    Disjoint (Set.range (fullChart P t)) (Set.range (fullChart P u)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,hy⟩
  exact htu (fullChart_eq_implies_tag P t u x y hy.symm)

end SixBirdsQGGR.Continuum.C2KerrCornerAttachment
end

