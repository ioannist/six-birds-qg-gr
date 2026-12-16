import SixBirdsQGGR.Continuum.KerrOuterEFCharts
import SixBirdsQGGR.Continuum.KerrInnerEFCharts
import SixBirdsQGGR.Continuum.KerrCarterQuotientTopology

/-! P5097 SOURCE ONLY, original V2.C2.FAMILY.
Actual punctured outer/inner collar embeddings into the EXISTING regular
EF quotient. All local coordinate and label data are concrete case splits
of the root-specific constructions, not an atlas/embedding-assuming record.
Root owns the sole compiler/import/axiom lane. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology Manifold ContDiff
namespace SixBirdsQGGR.Continuum.C2KerrPuncturedCollarEmbeddings
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches

abbrev Parameters := C2KerrOuterBifurcation.Parameters

/-- This is only conversion of the original physical parameters. -/
def regularParameters (P : Parameters) : C2CarterRegularEF.Parameters :=
  ⟨P.M,P.a,P.hM,P.ha,P.hsub⟩

variable (P : Parameters)

/-- false is outer, true is inner. No new geometric data are supplied. -/
def baseCollar (inner : Bool) : Set Space :=
  if inner then C2KerrInnerEFCharts.subcollar P else C2KerrOuterEFCharts.subcollar P
def patch (inner incoming positive : Bool) : OpenPartialHomeomorph Space Space :=
  if inner then C2KerrInnerEFCharts.efChart P incoming positive
  else C2KerrOuterEFCharts.efChart P incoming positive
def pointMap (inner incoming : Bool) : Space → Space :=
  if inner then C2KerrInnerBifurcation.efPoint P incoming
  else C2KerrOuterBifurcation.efPoint P incoming
def radialValue (inner : Bool) (x : Space) : ℝ :=
  if inner then C2KerrInnerBifurcation.rr P x else C2KerrOuterBifurcation.rr P x
def label (inner : Bool) (k : ℤ) (incoming positive : Bool) : Chart :=
  if inner then
    if incoming then C2KerrInnerEFCharts.inLabel k positive else C2KerrInnerEFCharts.outLabel k positive
  else
    if incoming then C2KerrOuterEFCharts.inLabel k positive else C2KerrOuterEFCharts.outLabel k positive

def selectedCoord (incoming : Bool) (z : E2) : ℝ := if incoming then z 1 else z 0
def branchSign (positive : Bool) : ℝ := if positive then 1 else -1
def signOf (z : ℝ) : Bool := decide (0 < z)

theorem signOf_spec (z : ℝ) (hz : z≠0) : 0 < branchSign (signOf z)*z := by
  by_cases hp : 0 < z
  · simpa (config := {congrConsts := false}) [branchSign,signOf,hp] using hp
  · have hn : z < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
    simpa (config := {congrConsts := false}) [branchSign,signOf,hp] using hn

theorem sign_unique (s t : Bool) (z : ℝ)
    (hs : 0 < branchSign s*z) (ht : 0 < branchSign t*z) : s=t := by
  cases s <;> cases t <;> simp_all (config := {congrConsts := false}) [branchSign] <;> linarith

theorem source_description (inner incoming positive : Bool) (x : Space) :
    x∈(patch P inner incoming positive).source ↔
      x∈baseCollar P inner ∧ 0 < branchSign positive*selectedCoord incoming x.1 := by
  cases inner <;> rfl

theorem selected_ne (inner incoming positive : Bool) (x : Space)
    (hx : x∈(patch P inner incoming positive).source) : selectedCoord incoming x.1≠0 := by
  have hp := ((source_description P inner incoming positive x).mp hx).2
  intro he
  simpa (config := {congrConsts := false}) only [he,mul_zero,lt_self_iff_false] using hp

theorem label_kind (inner : Bool) (k : ℤ) (incoming positive : Bool) :
    (label inner k incoming positive).1=incoming := by
  cases inner <;> cases incoming <;> cases positive <;> rfl

theorem label_sign_injective (inner : Bool) (k : ℤ) (incoming : Bool) :
    Function.Injective (label inner k incoming) := by
  intro s t h
  cases inner <;> cases incoming <;> cases s <;> cases t
  all_goals first | rfl | cases (congrArg (fun c : Chart => c.2.2) h)

theorem label_potential (inner : Bool) (k : ℤ) (incoming positive : Bool) :
    potential (label inner k incoming positive)=if incoming then 1/2 else -1/2 := by
  unfold potential
  rw [label_kind]

theorem baseCollar_open (inner : Bool) : IsOpen (baseCollar P inner) := by
  cases inner
  · exact C2KerrOuterEFCharts.subcollar_open P
  · exact C2KerrInnerEFCharts.subcollar_open P

def puncturedSet (inner : Bool) : Set Space :=
  {x | x∈baseCollar P inner ∧ ¬(x.1 0=0 ∧ x.1 1=0)}
abbrev Punctured (inner : Bool) := ↥(puncturedSet P inner)

theorem puncturedSet_open (inner : Bool) : IsOpen (puncturedSet P inner) := by
  have h0 : Continuous (fun x : Space => x.1 0) := (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : Space => x.1 1) := (angleProj 1).continuous.comp continuous_fst
  exact (baseCollar_open P inner).inter
    (((isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const)).isOpen_compl)

theorem source_subset_punctured (inner incoming positive : Bool) :
    (patch P inner incoming positive).source⊆puncturedSet P inner := by
  intro x hx
  refine ⟨((source_description P inner incoming positive x).mp hx).1,?_⟩
  rintro ⟨hU,hV⟩
  apply selected_ne P inner incoming positive x hx
  cases incoming <;> simpa (config := {congrConsts := false}) [selectedCoord,hU,hV]

theorem axisU_mem_punctured (inner : Bool) (V : ℝ) (hV : V≠0) (p : Sphere) :
    (angles 0 V,p)∈puncturedSet P inner := by
  refine ⟨?_,?_⟩
  · cases inner
    · exact C2KerrOuterEFCharts.axisU_in_subcollar P V p
    · exact C2KerrInnerEFCharts.axisU_in_subcollar P V p
  · intro h
    exact hV h.2

theorem axisV_mem_punctured (inner : Bool) (U : ℝ) (hU : U≠0) (p : Sphere) :
    (angles U 0,p)∈puncturedSet P inner := by
  refine ⟨?_,?_⟩
  · cases inner
    · exact C2KerrOuterEFCharts.axisV_in_subcollar P U p
    · exact C2KerrInnerEFCharts.axisV_in_subcollar P U p
  · intro h
    exact hU h.1

def patchInclusion (inner incoming positive : Bool) :
    (patch P inner incoming positive).source → Punctured P inner :=
  Set.inclusion (source_subset_punctured P inner incoming positive)

theorem patchInclusion_isOpenEmbedding (inner incoming positive : Bool) :
    IsOpenEmbedding (patchInclusion P inner incoming positive) :=
  IsOpenEmbedding.inclusion (source_subset_punctured P inner incoming positive)
    ((patch P inner incoming positive).open_source.preimage continuous_subtype_val)

/-- Actual EF targets are earned subsets of the original regular carrier. -/
theorem target_subset_regular (inner incoming positive : Bool) :
    (patch P inner incoming positive).target⊆regularSet (regularParameters P) := by
  intro y hy
  cases inner
  · exact C2KerrOuterEFCharts.target_regular P y hy
  · exact C2KerrInnerEFCharts.target_regular P y hy

def targetInclusion (inner incoming positive : Bool) :
    (patch P inner incoming positive).target → Regular (regularParameters P) :=
  Set.inclusion (target_subset_regular P inner incoming positive)

theorem targetInclusion_isOpenEmbedding (inner incoming positive : Bool) :
    IsOpenEmbedding (targetInclusion P inner incoming positive) :=
  IsOpenEmbedding.inclusion (target_subset_regular P inner incoming positive)
    ((patch P inner incoming positive).open_target.preimage continuous_subtype_val)

def regularEFPoint (inner incoming positive : Bool) :
    (patch P inner incoming positive).source → Regular (regularParameters P) :=
  targetInclusion P inner incoming positive ∘
    (patch P inner incoming positive).toHomeomorphSourceTarget

@[simp] theorem regularEFPoint_val (inner incoming positive : Bool)
    (x : (patch P inner incoming positive).source) :
    (regularEFPoint P inner incoming positive x).val=pointMap P inner incoming x.val := by
  cases inner <;> rfl

@[simp] theorem patch_apply (inner incoming positive : Bool) (x : Space) :
    patch P inner incoming positive x=pointMap P inner incoming x := by
  cases inner <;> rfl

@[simp] theorem regularEFPoint_radius (inner incoming positive : Bool)
    (x : (patch P inner incoming positive).source) :
    (regularEFPoint P inner incoming positive x).val.1 1=radialValue P inner x.val := by
  rw [regularEFPoint_val]
  cases inner <;> rfl

theorem regularEFPoint_isOpenEmbedding (inner incoming positive : Bool) :
    IsOpenEmbedding (regularEFPoint P inner incoming positive) :=
  (targetInclusion_isOpenEmbedding P inner incoming positive).comp
    (patch P inner incoming positive).toHomeomorphSourceTarget.isOpenEmbedding

def leafMap (inner : Bool) (k : ℤ) (incoming positive : Bool) :
    (patch P inner incoming positive).source → PrecornerQuotient (regularParameters P) :=
  chartInto (regularParameters P) (label inner k incoming positive) ∘
    regularEFPoint P inner incoming positive

theorem leafMap_isOpenEmbedding (inner : Bool) (k : ℤ) (incoming positive : Bool) :
    IsOpenEmbedding (leafMap P inner k incoming positive) :=
  (QuotientTopology.chartInto_isOpenEmbedding (regularParameters P)
    (label inner k incoming positive)).comp (regularEFPoint_isOpenEmbedding P inner incoming positive)

/-- The actual radial and label incidence is re-used through proved
inequalities/equalities, never assumed as a quotient compatibility field. -/
theorem concrete_sector (inner : Bool) (k : ℤ) (su sv : Bool) (x : Space)
    (hU : x∈(patch P inner false su).source) (hV : x∈(patch P inner true sv).source) :
    ∃ b : Region,
      regularEFPoint P inner true sv ⟨x,hV⟩∈blockDomain (regularParameters P) b ∧
      label inner k false su=other b (label inner k true sv) := by
  cases inner
  · have hd := C2KerrOuterEFCharts.sign_sector_dictionary P k su sv x hU hV
    by_cases hs : su=sv
    · rw [if_pos hs] at hd
      refine ⟨.middle,?_,hd.2.symm⟩
      change rm P.M P.a < (regularEFPoint P false true sv ⟨x,hV⟩).val.1 1 ∧
        (regularEFPoint P false true sv ⟨x,hV⟩).val.1 1 < rp P.M P.a
      simp (config := {congrConsts := false}) only [regularEFPoint_radius]
      exact hd.1
    · rw [if_neg hs] at hd
      refine ⟨.exterior,?_,hd.2.symm⟩
      change rp P.M P.a < (regularEFPoint P false true sv ⟨x,hV⟩).val.1 1
      rw [regularEFPoint_radius]
      exact hd.1
  · have hd := C2KerrInnerEFCharts.sign_sector_dictionary P k su sv x hU hV
    by_cases hs : su=sv
    · rw [if_pos hs] at hd
      refine ⟨.inner,?_,hd.2.symm⟩
      change (regularEFPoint P true true sv ⟨x,hV⟩).val.1 1 < rm P.M P.a
      rw [regularEFPoint_radius]
      exact hd.1.2
    · rw [if_neg hs] at hd
      refine ⟨.middle,?_,hd.2.symm⟩
      change rm P.M P.a < (regularEFPoint P true true sv ⟨x,hV⟩).val.1 1 ∧
        (regularEFPoint P true true sv ⟨x,hV⟩).val.1 1 < rp P.M P.a
      simp (config := {congrConsts := false}) only [regularEFPoint_radius]
      exact hd.1

theorem regular_coordinate_return (inner : Bool) (k : ℤ) (su sv : Bool) (x : Space)
    (hU : x∈(patch P inner false su).source) (hV : x∈(patch P inner true sv).source) :
    coordinateChange (regularParameters P) (label inner k true sv) (label inner k false su)
      (regularEFPoint P inner true sv ⟨x,hV⟩)=regularEFPoint P inner false su ⟨x,hU⟩ := by
  have hUn : x.1 0≠0 := selected_ne P inner false su x hU
  have hVn : x.1 1≠0 := selected_ne P inner true sv x hV
  have hc := ((source_description P inner true sv x).mp hV).1
  have he : potential (label inner k false su)-potential (label inner k true sv)= -1 := by
    rw [label_potential,label_potential]
    norm_num
  apply Subtype.ext
  change C2KerrHorizonTransition.transition
    (potential (label inner k false su)-potential (label inner k true sv)) P.M P.a
      (regularEFPoint P inner true sv ⟨x,hV⟩).val=(regularEFPoint P inner false su ⟨x,hU⟩).val
  rw [he,regularEFPoint_val,regularEFPoint_val]
  cases inner
  · exact C2KerrOuterEFCharts.ef_coordinate_commuting_inverse P x hc hUn hVn
  · exact C2KerrInnerEFCharts.ef_coordinate_commuting_inverse P x hc hUn hVn

theorem incoming_outgoing_agree (inner : Bool) (k : ℤ) (su sv : Bool) (x : Space)
    (hU : x∈(patch P inner false su).source) (hV : x∈(patch P inner true sv).source) :
    leafMap P inner k true sv ⟨x,hV⟩=leafMap P inner k false su ⟨x,hU⟩ := by
  rcases concrete_sector P inner k su sv x hU hV with ⟨b,hb,hl⟩
  have he := chartInto_edge (regularParameters P) b (label inner k true sv)
    (regularEFPoint P inner true sv ⟨x,hV⟩) hb
  rw [←hl,regular_coordinate_return P inner k su sv x hU hV] at he
  exact he

theorem leaf_agreement (inner : Bool) (k : ℤ) (i j s t : Bool) (x : Space)
    (hi : x∈(patch P inner i s).source) (hj : x∈(patch P inner j t).source) :
    leafMap P inner k i s ⟨x,hi⟩=leafMap P inner k j t ⟨x,hj⟩ := by
  cases i <;> cases j
  · have hs := sign_unique s t (selectedCoord false x.1)
      ((source_description P inner false s x).mp hi).2
      ((source_description P inner false t x).mp hj).2
    subst t; rfl
  · exact (incoming_outgoing_agree P inner k s t x hi hj).symm
  · exact incoming_outgoing_agree P inner k t s x hj hi
  · have hs := sign_unique s t (selectedCoord true x.1)
      ((source_description P inner true s x).mp hi).2
      ((source_description P inner true t x).mp hj).2
    subst t; rfl

def chosenKind (x : Space) : Bool := decide (x.1 1≠0)
def chosenSign (x : Space) : Bool := signOf (selectedCoord (chosenKind x) x.1)

theorem chosenCoord_ne (inner : Bool) (x : Punctured P inner) :
    selectedCoord (chosenKind x.val) x.val.1≠0 := by
  by_cases hV : x.val.1 1=0
  · have hU : x.val.1 0≠0 := fun hU => x.property.2 ⟨hU,hV⟩
    simpa (config := {congrConsts := false}) [chosenKind,selectedCoord,hV] using hU
  · simpa (config := {congrConsts := false}) [chosenKind,selectedCoord,hV] using hV

theorem chosenSource (inner : Bool) (x : Punctured P inner) :
    x.val∈(patch P inner (chosenKind x.val) (chosenSign x.val)).source :=
  (source_description P inner _ _ _).mpr
    ⟨x.property.1,signOf_spec _ (chosenCoord_ne P inner x)⟩

/-- ACTUAL chosen map. Incoming is selected whenever V is nonzero. -/
def puncturedMap (inner : Bool) (k : ℤ) (x : Punctured P inner) :
    PrecornerQuotient (regularParameters P) :=
  leafMap P inner k (chosenKind x.val) (chosenSign x.val) ⟨x.val,chosenSource P inner x⟩

/-- Independence of every available EF representation is EARNED. -/
theorem puncturedMap_eq_leaf (inner : Bool) (k : ℤ) (x : Punctured P inner)
    (incoming positive : Bool) (hx : x.val∈(patch P inner incoming positive).source) :
    puncturedMap P inner k x=leafMap P inner k incoming positive ⟨x.val,hx⟩ :=
  leaf_agreement P inner k _ _ _ _ x.val (chosenSource P inner x) hx

theorem puncturedMap_patchInclusion (inner : Bool) (k : ℤ) (incoming positive : Bool) :
    puncturedMap P inner k ∘ patchInclusion P inner incoming positive=
      leafMap P inner k incoming positive := by
  funext x
  exact puncturedMap_eq_leaf P inner k (patchInclusion P inner incoming positive x)
    incoming positive x.property

/-! Injectivity uses the EXISTING quotient's exact singleton/pair relation.
No global quotient inverse is selected or assumed. -/

theorem quotient_same_kind (i j : Chart) (u v : Regular (regularParameters P))
    (hkind : i.1=j.1)
    (h : chartInto (regularParameters P) i u=chartInto (regularParameters P) j v) :
    i=j ∧ u=v := by
  have hr := (QuotientTopology.kernelRelation_fiber_mem (regularParameters P) i j u v).mp h
  rcases hr with hd | ⟨b,hj,hb,hv⟩
  · exact hd
  · have hbit : j.1= !i.1 := congrArg Prod.fst hj
    have hn : i.1= !i.1 := hkind.trans hbit
    cases hi : i.1 <;> simp (config := {congrConsts := false}) [hi] at hn

theorem quotient_root_singleton (i j : Chart) (u v : Regular (regularParameters P))
    (hD : Delta P.M P.a (u.val.1 1)=0)
    (h : chartInto (regularParameters P) i u=chartInto (regularParameters P) j v) :
    i=j ∧ u=v := by
  have hr : Identified (regularParameters P) (i,u) (j,v) := Quotient.exact h
  have he : (j,v)=(i,u) := by
    rcases hr with hr | hr
    · exact hr
    · simpa (config := {congrConsts := false}) [partner,regularParameters,hD] using hr
  exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩

theorem leaf_same_kind_injective (inner : Bool) (k : ℤ) (incoming s t : Bool)
    (x : (patch P inner incoming s).source) (y : (patch P inner incoming t).source)
    (h : leafMap P inner k incoming s x=leafMap P inner k incoming t y) : x.val=y.val := by
  have hr := quotient_same_kind P (label inner k incoming s) (label inner k incoming t)
    (regularEFPoint P inner incoming s x) (regularEFPoint P inner incoming t y)
    (by rw [label_kind,label_kind]) h
  have hs : s=t := label_sign_injective inner k incoming hr.1
  subst t
  have hp : pointMap P inner incoming x.val=pointMap P inner incoming y.val := by
    simpa (config := {congrConsts := false}) only [regularEFPoint_val] using congrArg Subtype.val hr.2
  apply (patch P inner incoming s).injOn x.property y.property
  simpa (config := {congrConsts := false}) only [patch_apply] using hp

theorem pointMap_axisV_delta_zero (inner incoming : Bool) (x : Space) (hV : x.1 1=0) :
    Delta P.M P.a ((pointMap P inner incoming x).1 1)=0 := by
  rw [Delta_factor P.M P.a _ P.hsub]
  cases inner
  · change (C2KerrOuterBifurcation.radius P (-(x.1 0*x.1 1))-rp P.M P.a)*
      (C2KerrOuterBifurcation.radius P (-(x.1 0*x.1 1))-rm P.M P.a)=0
    rw [hV,mul_zero,neg_zero,C2KerrOuterBifurcation.radius_zero]
    change (rp P.M P.a-rp P.M P.a)*(rp P.M P.a-rm P.M P.a)=0
    ring
  · change (C2KerrInnerBifurcation.radius P (-(x.1 0*x.1 1))-rp P.M P.a)*
      (C2KerrInnerBifurcation.radius P (-(x.1 0*x.1 1))-rm P.M P.a)=0
    rw [hV,mul_zero,neg_zero,C2KerrInnerBifurcation.radius_zero]
    change (rm P.M P.a-rp P.M P.a)*(rm P.M P.a-rm P.M P.a)=0
    ring

theorem leaf_incoming_ne_outgoing_axis (inner : Bool) (k : ℤ) (s t : Bool)
    (x : (patch P inner true s).source) (y : (patch P inner false t).source)
    (hV : y.val.1 1=0) : leafMap P inner k true s x≠leafMap P inner k false t y := by
  intro h
  have hD : Delta P.M P.a ((regularEFPoint P inner false t y).val.1 1)=0 := by
    rw [regularEFPoint_val]
    exact pointMap_axisV_delta_zero P inner false y.val hV
  have hr := quotient_root_singleton P (label inner k false t) (label inner k true s)
    (regularEFPoint P inner false t y) (regularEFPoint P inner true s x) hD h.symm
  have hk := congrArg Prod.fst hr.1
  simp (config := {congrConsts := false}) only [label_kind] at hk
  cases hk

theorem puncturedMap_same_kind_injective (inner : Bool) (k : ℤ) (x y : Punctured P inner)
    (hk : chosenKind x.val=chosenKind y.val)
    (h : puncturedMap P inner k x=puncturedMap P inner k y) : x=y := by
  have hx : x.val∈(patch P inner (chosenKind y.val) (chosenSign x.val)).source := by
    simpa (config := {congrConsts := false}) only [hk] using chosenSource P inner x
  have hy := chosenSource P inner y
  apply Subtype.ext
  exact leaf_same_kind_injective P inner k (chosenKind y.val) (chosenSign x.val) (chosenSign y.val)
    ⟨x.val,hx⟩ ⟨y.val,hy⟩
    ((puncturedMap_eq_leaf P inner k x (chosenKind y.val) (chosenSign x.val) hx).symm.trans
      (h.trans (puncturedMap_eq_leaf P inner k y (chosenKind y.val) (chosenSign y.val) hy)))

theorem puncturedMap_injective (inner : Bool) (k : ℤ) :
    Function.Injective (puncturedMap P inner k) := by
  intro x y h
  by_cases hVx : x.val.1 1=0
  · by_cases hVy : y.val.1 1=0
    · exact puncturedMap_same_kind_injective P inner k x y
        (by simp (config := {congrConsts := false}) [chosenKind,hVx,hVy]) h
    · exfalso
      have hx : x.val∈(patch P inner false (chosenSign x.val)).source := by
        simpa (config := {congrConsts := false}) [chosenKind,hVx] using chosenSource P inner x
      have hy : y.val∈(patch P inner true (chosenSign y.val)).source := by
        simpa (config := {congrConsts := false}) [chosenKind,hVy] using chosenSource P inner y
      apply leaf_incoming_ne_outgoing_axis P inner k (chosenSign y.val) (chosenSign x.val)
        ⟨y.val,hy⟩ ⟨x.val,hx⟩ hVx
      exact (puncturedMap_eq_leaf P inner k y true (chosenSign y.val) hy).symm.trans
        (h.symm.trans (puncturedMap_eq_leaf P inner k x false (chosenSign x.val) hx))
  · by_cases hVy : y.val.1 1=0
    · exfalso
      have hx : x.val∈(patch P inner true (chosenSign x.val)).source := by
        simpa (config := {congrConsts := false}) [chosenKind,hVx] using chosenSource P inner x
      have hy : y.val∈(patch P inner false (chosenSign y.val)).source := by
        simpa (config := {congrConsts := false}) [chosenKind,hVy] using chosenSource P inner y
      apply leaf_incoming_ne_outgoing_axis P inner k (chosenSign x.val) (chosenSign y.val)
        ⟨x.val,hx⟩ ⟨y.val,hy⟩ hVy
      exact (puncturedMap_eq_leaf P inner k x true (chosenSign x.val) hx).symm.trans
        (h.trans (puncturedMap_eq_leaf P inner k y false (chosenSign y.val) hy))
    · exact puncturedMap_same_kind_injective P inner k x y
        (by simp (config := {congrConsts := false}) [chosenKind,hVx,hVy]) h

/-! Continuity and openness are proved by actual image/preimage unions.
Every local term factors through an earned open EF chart embedding. -/

theorem puncturedMap_preimage (inner : Bool) (k : ℤ)
    (U : Set (PrecornerQuotient (regularParameters P))) :
    puncturedMap P inner k ⁻¹' U=
      ⋃ incoming : Bool,⋃ positive : Bool,
        patchInclusion P inner incoming positive ''
          (leafMap P inner k incoming positive ⁻¹' U) := by
  ext x
  constructor
  · intro hx
    exact Set.mem_iUnion.mpr ⟨chosenKind x.val,Set.mem_iUnion.mpr
      ⟨chosenSign x.val,⟨⟨x.val,chosenSource P inner x⟩,hx,rfl⟩⟩⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i,hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨s,hs⟩
    rcases hs with ⟨z,hz,rfl⟩
    change puncturedMap P inner k (patchInclusion P inner i s z)∈U
    rw [show puncturedMap P inner k (patchInclusion P inner i s z)=leafMap P inner k i s z from
      congrFun (puncturedMap_patchInclusion P inner k i s) z]
    exact hz

theorem puncturedMap_continuous (inner : Bool) (k : ℤ) : Continuous (puncturedMap P inner k) := by
  apply continuous_def.mpr
  intro U hU
  rw [puncturedMap_preimage]
  apply isOpen_iUnion
  intro i
  apply isOpen_iUnion
  intro s
  exact (patchInclusion_isOpenEmbedding P inner i s).isOpenMap _
    (hU.preimage (leafMap_isOpenEmbedding P inner k i s).continuous)

theorem puncturedMap_image (inner : Bool) (k : ℤ) (S : Set (Punctured P inner)) :
    puncturedMap P inner k '' S=
      ⋃ incoming : Bool,⋃ positive : Bool,
        leafMap P inner k incoming positive ''
          (patchInclusion P inner incoming positive ⁻¹' S) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact Set.mem_iUnion.mpr ⟨chosenKind x.val,Set.mem_iUnion.mpr
      ⟨chosenSign x.val,⟨⟨x.val,chosenSource P inner x⟩,hx,rfl⟩⟩⟩
  · intro hq
    rcases Set.mem_iUnion.mp hq with ⟨i,hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨s,hs⟩
    rcases hs with ⟨z,hz,rfl⟩
    exact ⟨patchInclusion P inner i s z,hz,
      congrFun (puncturedMap_patchInclusion P inner k i s) z⟩

theorem puncturedMap_isOpenMap (inner : Bool) (k : ℤ) : IsOpenMap (puncturedMap P inner k) := by
  intro S hS
  rw [puncturedMap_image]
  apply isOpen_iUnion
  intro i
  apply isOpen_iUnion
  intro s
  exact (leafMap_isOpenEmbedding P inner k i s).isOpenMap _
    (hS.preimage (patchInclusion_isOpenEmbedding P inner i s).continuous)

theorem puncturedMap_range (inner : Bool) (k : ℤ) :
    Set.range (puncturedMap P inner k)=
      ⋃ incoming : Bool,⋃ positive : Bool,Set.range (leafMap P inner k incoming positive) := by
  simpa (config := {congrConsts := false}) only [Set.image_univ,Set.preimage_univ] using
    puncturedMap_image P inner k (Set.univ : Set (Punctured P inner))

/-- The requested concrete interface for a later corner attachment. -/
theorem puncturedMap_isOpenEmbedding (inner : Bool) (k : ℤ) :
    IsOpenEmbedding (puncturedMap P inner k) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (puncturedMap_continuous P inner k) (puncturedMap_injective P inner k)
    (puncturedMap_isOpenMap P inner k)

theorem puncturedMap_range_open (inner : Bool) (k : ℤ) :
    IsOpen (Set.range (puncturedMap P inner k)) :=
  (puncturedMap_isOpenEmbedding P inner k).isOpen_range

abbrev outerPuncturedMap (k : ℤ) := puncturedMap P false k
abbrev innerPuncturedMap (k : ℤ) := puncturedMap P true k

theorem outerPuncturedMap_isOpenEmbedding (k : ℤ) :
    IsOpenEmbedding (outerPuncturedMap P k) := puncturedMap_isOpenEmbedding P false k
theorem innerPuncturedMap_isOpenEmbedding (k : ℤ) :
    IsOpenEmbedding (innerPuncturedMap P k) := puncturedMap_isOpenEmbedding P true k

end SixBirdsQGGR.Continuum.C2KerrPuncturedCollarEmbeddings
end

