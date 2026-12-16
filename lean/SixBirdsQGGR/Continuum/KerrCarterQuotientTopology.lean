import SixBirdsQGGR.Continuum.KerrRegularEF
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.OpenQuotient

/-! P5079 SOURCE ONLY. Exact pre-corner Carter quotient topology.
Actual saturation openness and every actual EF chart's open embedding are
DERIVED from the concrete finite block overlap homeomorphisms. No global
partner continuity, quotient open-map field, or Hausdorffness is assumed.
The closed kernel and T2 theorem are additionally constructed from the
exact tortoise equation through explicit exponential root barriers.
The imported source is the root's intended merged KerrRegularEF owner;
root owns all compiler/import/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Topology Classical
namespace SixBirdsQGGR.Continuum.C2CarterRegularEF.Patches.QuotientTopology
open C2GlobalSphere C2KerrHorizonTransition

variable (P : Parameters)

def projection : Tagged P → PrecornerQuotient P := Quotient.mk (identificationSetoid P)
def saturation (S : Set (Tagged P)) : Set (Tagged P) := projection P ⁻¹' (projection P '' S)
def chartFiber (S : Set (Tagged P)) (i : Chart) : Set (Regular P) := {x | (i,x)∈S}

theorem projection_partner (t : Tagged P) : projection P (partner P t)=projection P t := by
  exact (Quotient.sound (show Identified P t (partner P t) from Or.inr rfl)).symm

theorem saturation_mem (S : Set (Tagged P)) (t : Tagged P) :
    t∈saturation P S ↔ t∈S ∨ partner P t∈S := by
  constructor
  · rintro ⟨u,hu,hq⟩
    have hr : Identified P t u := Quotient.exact hq.symm
    rcases hr with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (ht | ht)
    · exact ⟨t,ht,rfl⟩
    · exact ⟨partner P t,ht,projection_partner P t⟩

/-- The partner is used continuously ONLY on these actual open blocks. -/
theorem partner_on_block (b : Region) (i : Chart) (x : Regular P)
    (hx : x∈blockDomain P b) :
    partner P (i,x)=(other b i,coordinateChange P i (other b i) x) := by
  have hD := block_delta_ne P b x hx
  have hc : classify P (x.val.1 1)=b :=
    blocks_unique P _ _ x (classify_mem P x hD) hx
  simp (config := {congrConsts := false}) [partner,hD,hc]

/-- Exact chartwise saturation; the union is over the THREE actual radial
blocks, and every function is the previously constructed coordinate map. -/
theorem saturation_fiber (S : Set (Tagged P)) (i : Chart) :
    chartFiber P (saturation P S) i=chartFiber P S i ∪
      ⋃ b : Region,blockDomain P b ∩
        coordinateChange P i (other b i) ⁻¹' chartFiber P S (other b i) := by
  ext x
  change ((i,x)∈saturation P S ↔ _)
  rw [saturation_mem]
  constructor
  · rintro (ht | ht)
    · exact Or.inl ht
    · by_cases hD : C2KerrHorizonTransition.Delta P.M P.a (x.val.1 1)=0
      · exact Or.inl (by simpa (config := {congrConsts := false}) [partner,hD] using ht)
      · let b := classify P (x.val.1 1)
        have hx : x∈blockDomain P b := classify_mem P x hD
        exact Or.inr (Set.mem_iUnion.mpr ⟨b,hx,by
          simpa (config := {congrConsts := false}) only [partner_on_block P b i x hx] using ht⟩)
  · rintro (ht | ht)
    · exact Or.inl ht
    · rcases Set.mem_iUnion.mp ht with ⟨b,hb,hS⟩
      exact Or.inr (by rw [partner_on_block P b i x hb]; exact hS)

theorem chartFiber_open (S : Set (Tagged P)) (hS : IsOpen S) (i : Chart) :
    IsOpen (chartFiber P S i) :=
  hS.preimage (continuous_const.prodMk continuous_id)

/-- The countable copy topology is the actual discrete product topology. -/
theorem open_of_chartFibers (S : Set (Tagged P))
    (hS : ∀ i : Chart,IsOpen (chartFiber P S i)) : IsOpen S := by
  have heq : S=⋃ i : Chart,({i} : Set Chart) ×ˢ chartFiber P S i := by
    ext t
    rcases t with ⟨i,x⟩
    simp (config := {congrConsts := false}) [chartFiber]
  rw [heq]
  exact isOpen_iUnion (fun i => (isOpen_discrete _).prod (hS i))

/-- Openness is earned from the actual open partial homeomorphism, even
though its total extension need NOT be continuous at either horizon. -/
theorem overlap_preimage_open (b : Region) (i j : Chart) (U : Set (Regular P))
    (hU : IsOpen U) : IsOpen (blockDomain P b ∩ coordinateChange P i j ⁻¹' U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hd : blockDomain P b∈𝓝 x := (blockDomain_open P b).mem_nhds hx.1
  have hf : ContinuousAt (coordinateChange P i j) x :=
    ((blockPartial P b i j).continuousOn_toFun x hx.1).continuousAt hd
  exact Filter.inter_mem hd (hf.preimage_mem_nhds (hU.mem_nhds hx.2))

/-- ACTUAL saturation-openness debt from P5070, now constructed. -/
theorem saturation_open (S : Set (Tagged P)) (hS : IsOpen S) : IsOpen (saturation P S) := by
  apply open_of_chartFibers P
  intro i
  rw [saturation_fiber]
  apply (chartFiber_open P S hS i).union
  exact isOpen_iUnion (fun b => overlap_preimage_open P b i (other b i)
    (chartFiber P S (other b i)) (chartFiber_open P S hS (other b i)))

/-- The quotient topology is coinduced by this ACTUAL projection. Its
openness follows from the saturation proof, not an assumed quotient field. -/
theorem projection_isOpenMap : IsOpenMap (projection P) := by
  intro S hS
  change IsOpen (projection P ⁻¹' (projection P '' S))
  exact saturation_open P S hS

/-- Every actual EF copy has open image for every open subset of its full
regular whole-sphere carrier, including the negative-radius region. -/
theorem chartInto_isOpenMap (i : Chart) : IsOpenMap (chartInto P i) := by
  intro U hU
  have ho : IsOpen (({i} : Set Chart) ×ˢ U) := (isOpen_discrete _).prod hU
  have heq : chartInto P i '' U=projection P '' (({i} : Set Chart) ×ˢ U) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(i,x),⟨rfl,hx⟩,rfl⟩
    · rintro ⟨⟨j,x⟩,⟨hj,hx⟩,rfl⟩
      have hji : j=i := Set.mem_singleton_iff.mp hj
      subst j
      exact ⟨x,hx,rfl⟩
  rw [heq]
  exact projection_isOpenMap P _ ho

/-- Requested actual open embeddings. No target-equivalent field or
Hausdorff premise is used; the existing injection proof is reused. -/
theorem chartInto_isOpenEmbedding (i : Chart) : IsOpenEmbedding (chartInto P i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (chartInto_continuous P i) (chartInto_injective P i) (chartInto_isOpenMap P i)

theorem chartInto_range_open (i : Chart) : IsOpen (Set.range (chartInto P i)) :=
  (chartInto_isOpenEmbedding P i).isOpen_range

/-! The remaining construction uses the ACTUAL time component, not a
closed-graph assumption. Exponentiating its logarithmic equation produces
a continuous barrier near either simple root. Its zero value on the graph
and strictly positive value at a finite root pair exclude horizon limits. -/

def radial (x : Regular P) : ℝ := x.val.1 1
def temporal (x : Regular P) : ℝ := x.val.1 0

theorem radial_continuous : Continuous (radial P) :=
  (angleProj 1).continuous.comp (continuous_fst.comp continuous_subtype_val)
theorem temporal_continuous : Continuous (temporal P) :=
  (angleProj 0).continuous.comp (continuous_fst.comp continuous_subtype_val)

def outerLogCoefficient : ℝ := 2*P.M*rp P.M P.a/gap P.M P.a
def innerLogCoefficient : ℝ := -(2*P.M*rm P.M P.a/gap P.M P.a)

theorem outerLogCoefficient_positive : 0 < outerLogCoefficient P := by
  have hp := C2KerrTarget.horizon_radius_positive P.M P.a P.hM P.ha P.hsub
  exact div_pos (mul_pos (mul_pos (by norm_num) P.hM) hp.2)
    (gap_positive P.M P.a P.hsub)

theorem innerLogCoefficient_negative : innerLogCoefficient P < 0 := by
  have hp := C2KerrTarget.horizon_radius_positive P.M P.a P.hM P.ha P.hsub
  have hd := div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) P.hM) hp.1)
    (gap_positive P.M P.a P.hsub)
  change -(2*P.M*rm P.M P.a/gap P.M P.a) < 0
  linarith

theorem tortoise_split (r : ℝ) : tortoise P.M P.a r =
    r+outerLogCoefficient P*Real.log (r-rp P.M P.a)+
      innerLogCoefficient P*Real.log (r-rm P.M P.a) := by
  unfold tortoise outerLogCoefficient innerLogCoefficient
  ring

@[simp] theorem temporal_change (ε : ℝ) (x : Regular P) :
    temporal P (regularTransition P ε x)=
      temporal P x+ε*2*tortoise P.M P.a (radial P x) := rfl

def overlapGraph (ε : ℝ) : Set (Regular P × Regular P) :=
  {z | Delta P.M P.a (radial P z.1) ≠ 0 ∧ z.2=regularTransition P ε z.1}

/-- Explicit finite-coordinate obstruction. At the selected root α the
other logarithm (root β) is regular. c,d are actual log coefficients when
this function is applied below, not assumed transition/Jacobian fields. -/
def rootBarrier (ε α β c d : ℝ) (z : Regular P × Regular P) : ℝ :=
  Real.exp ((((temporal P z.2-temporal P z.1)/(ε*2)-radial P z.1)-
    d*Real.log (radial P z.1-β))/c)-|radial P z.1-α|

theorem rootBarrier_continuousAt (ε α β c d : ℝ)
    (z : Regular P × Regular P) (hβ : radial P z.1 ≠ β) :
    ContinuousAt (rootBarrier P ε α β c d) z := by
  have hr : Continuous (fun w : Regular P × Regular P => radial P w.1) :=
    (radial_continuous P).comp continuous_fst
  have ht₁ : Continuous (fun w : Regular P × Regular P => temporal P w.1) :=
    (temporal_continuous P).comp continuous_fst
  have ht₂ : Continuous (fun w : Regular P × Regular P => temporal P w.2) :=
    (temporal_continuous P).comp continuous_snd
  have hl : ContinuousAt (fun w : Regular P × Regular P =>
      Real.log (radial P w.1-β)) z :=
    (hr.continuousAt.sub continuousAt_const).log (sub_ne_zero.mpr hβ)
  exact (((((ht₂.continuousAt.sub ht₁.continuousAt).div_const (ε*2)).sub
    hr.continuousAt).sub (continuousAt_const.mul hl)).div_const c).rexp.sub
      ((hr.continuousAt.sub continuousAt_const).abs)

theorem rootBarrier_zero_on_graph (ε α β c d : ℝ) (hε : ε ≠ 0) (hc : c ≠ 0)
    (hsplit : ∀ r : ℝ,tortoise P.M P.a r=
      r+c*Real.log (r-α)+d*Real.log (r-β))
    (z : Regular P × Regular P) (hz : z∈overlapGraph P ε)
    (hα : radial P z.1 ≠ α) : rootBarrier P ε α β c d z=0 := by
  rcases z with ⟨x,y⟩
  change Delta P.M P.a (radial P x) ≠ 0 ∧ y=regularTransition P ε x at hz
  rcases hz with ⟨_,rfl⟩
  unfold rootBarrier
  rw [temporal_change]
  have he : ((((temporal P x+ε*2*tortoise P.M P.a (radial P x)-temporal P x)/
      (ε*2)-radial P x)-d*Real.log (radial P x-β))/c)=
      Real.log (radial P x-α) := by
    rw [hsplit]
    field_simp [hε,hc]
    <;> ring
  rw [he,Real.exp_log_eq_abs (sub_ne_zero.mpr hα),sub_self]

/-- Only a local continuity hypothesis is needed; the barrier is not
asserted globally continuous across its OTHER logarithmic root. -/
theorem continuousAt_zero_on_closure {X : Type*} [TopologicalSpace X]
    (S : Set X) (f : X → ℝ) (x : X) (hx : x∈closure S)
    (hf : ContinuousAt f x) (hz : ∀ y∈S,f y=0) : f x=0 := by
  have hm : f x∈closure ({0} : Set ℝ) :=
    hf.continuousWithinAt.mem_closure hx (fun y hy => hz y hy)
  simpa (config := {congrConsts := false}) only [isClosed_singleton.closure_eq,Set.mem_singleton_iff] using hm

theorem overlapGraph_closure_excludes_outer (ε : ℝ) (hε : ε ≠ 0)
    (z : Regular P × Regular P) (hz : z∈closure (overlapGraph P ε)) :
    radial P z.1 ≠ rp P.M P.a := by
  intro hr
  have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  have hother : radial P z.1 ≠ rm P.M P.a := by rw [hr]; exact ne_of_gt hord
  have hb : rootBarrier P ε (rp P.M P.a) (rm P.M P.a)
      (outerLogCoefficient P) (innerLogCoefficient P) z=0 := by
    apply continuousAt_zero_on_closure (overlapGraph P ε) _ z hz
      (rootBarrier_continuousAt P _ _ _ _ _ z hother)
    intro w hw
    exact rootBarrier_zero_on_graph P _ _ _ _ _ hε
      (ne_of_gt (outerLogCoefficient_positive P)) (tortoise_split P) w hw
      (roots_ne P w.1.val hw.1).1
  have hp : 0 < rootBarrier P ε (rp P.M P.a) (rm P.M P.a)
      (outerLogCoefficient P) (innerLogCoefficient P) z := by
    simp (config := {congrConsts := false}) only [rootBarrier,hr,sub_self,abs_zero,sub_zero]
    exact Real.exp_pos _
  linarith

theorem overlapGraph_closure_excludes_inner (ε : ℝ) (hε : ε ≠ 0)
    (z : Regular P × Regular P) (hz : z∈closure (overlapGraph P ε)) :
    radial P z.1 ≠ rm P.M P.a := by
  intro hr
  have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  have hother : radial P z.1 ≠ rp P.M P.a := by rw [hr]; exact ne_of_lt hord
  have hs : ∀ r : ℝ,tortoise P.M P.a r=
      r+innerLogCoefficient P*Real.log (r-rm P.M P.a)+
        outerLogCoefficient P*Real.log (r-rp P.M P.a) := by
    intro r; rw [tortoise_split]; ring
  have hb : rootBarrier P ε (rm P.M P.a) (rp P.M P.a)
      (innerLogCoefficient P) (outerLogCoefficient P) z=0 := by
    apply continuousAt_zero_on_closure (overlapGraph P ε) _ z hz
      (rootBarrier_continuousAt P _ _ _ _ _ z hother)
    intro w hw
    exact rootBarrier_zero_on_graph P _ _ _ _ _ hε
      (ne_of_lt (innerLogCoefficient_negative P)) hs w hw
      (roots_ne P w.1.val hw.1).2
  have hp : 0 < rootBarrier P ε (rm P.M P.a) (rp P.M P.a)
      (innerLogCoefficient P) (outerLogCoefficient P) z := by
    simp (config := {congrConsts := false}) only [rootBarrier,hr,sub_self,abs_zero,sub_zero]
    exact Real.exp_pos _
  linarith

/-- The actual punctured overlap graph is CLOSED. Its total extension
at Delta=0 need not be continuous; finite-coordinate root limits were
excluded above from the exact logarithmic time equation. -/
theorem overlapGraph_closed (ε : ℝ) (hε : ε ≠ 0) : IsClosed (overlapGraph P ε) := by
  apply isClosed_of_closure_subset
  intro z hz
  have hp := overlapGraph_closure_excludes_outer P ε hε z hz
  have hm := overlapGraph_closure_excludes_inner P ε hε z hz
  have hD : Delta P.M P.a (radial P z.1) ≠ 0 := by
    rw [Delta_factor P.M P.a _ P.hsub]
    exact mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hm)
  refine ⟨hD,?_⟩
  have hf : ContinuousAt (fun w : Regular P × Regular P =>
      dist w.2 (regularTransition P ε w.1)) z :=
    Filter.Tendsto.dist continuous_snd.continuousAt
      ((change_continuousAt P ε z.1 hD).comp continuous_fst.continuousAt)
  have he := continuousAt_zero_on_closure (overlapGraph P ε) _ z hz hf
    (fun w hw => by rw [hw.2]; exact dist_self _)
  exact dist_eq_zero.mp he

def weakBlock : Region → Set (Regular P)
  | .exterior => {x | rp P.M P.a ≤ radial P x}
  | .middle => {x | rm P.M P.a ≤ radial P x ∧ radial P x ≤ rp P.M P.a}
  | .inner => {x | radial P x ≤ rm P.M P.a}

theorem weakBlock_closed (b : Region) : IsClosed (weakBlock P b) := by
  cases b
  · exact isClosed_le continuous_const (radial_continuous P)
  · exact (isClosed_le continuous_const (radial_continuous P)).inter
      (isClosed_le (radial_continuous P) continuous_const)
  · exact isClosed_le (radial_continuous P) continuous_const

theorem weakBlock_strict (b : Region) (x : Regular P)
    (hD : Delta P.M P.a (radial P x) ≠ 0) :
    x∈weakBlock P b ↔ x∈blockDomain P b := by
  have hn := roots_ne P x.val hD
  cases b
  · change (rp P.M P.a ≤ radial P x ↔ rp P.M P.a < radial P x)
    exact ⟨fun h => lt_of_le_of_ne h hn.1.symm, fun h => le_of_lt h⟩
  · change ((rm P.M P.a ≤ radial P x ∧ radial P x ≤ rp P.M P.a) ↔
      (rm P.M P.a < radial P x ∧ radial P x < rp P.M P.a))
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 hn.2.symm,lt_of_le_of_ne h.2 hn.1⟩,
      fun h => ⟨le_of_lt h.1,le_of_lt h.2⟩⟩
  · change (radial P x ≤ rm P.M P.a ↔ radial P x < rm P.M P.a)
    exact ⟨fun h => lt_of_le_of_ne h hn.2, fun h => le_of_lt h⟩

def sectorGraph (b : Region) (i : Chart) : Set (Regular P × Regular P) :=
  {z | z.1∈blockDomain P b ∧ z.2=coordinateChange P i (other b i) z.1}

theorem potential_other_ne (b : Region) (i : Chart) :
    potential (other b i)-potential i ≠ 0 := by
  rw [potential_other]
  cases i.1 <;> norm_num

theorem sectorGraph_closed (b : Region) (i : Chart) : IsClosed (sectorGraph P b i) := by
  have he : sectorGraph P b i=
      overlapGraph P (potential (other b i)-potential i) ∩
        Prod.fst ⁻¹' weakBlock P b := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨block_delta_ne P b z.1 hz.1,hz.2⟩,
        (weakBlock_strict P b z.1 (block_delta_ne P b z.1 hz.1)).mpr hz.1⟩
    · rintro ⟨hz,hb⟩
      exact ⟨(weakBlock_strict P b z.1 hz.1).mp hb,hz.2⟩
  rw [he]
  exact (overlapGraph_closed P _ (potential_other_ne b i)).inter
    ((weakBlock_closed P b).preimage continuous_fst)

/-! The countably many labels are discrete. We prove closedness by their
individual fibers, never by an invalid infinite union of closed sets. -/

def pairFiber (S : Set (Tagged P × Tagged P)) (i j : Chart) :
    Set (Regular P × Regular P) := {z | ((i,z.1),(j,z.2))∈S}

theorem closed_of_pairFibers (S : Set (Tagged P × Tagged P))
    (hS : ∀ i j : Chart,IsClosed (pairFiber P S i j)) : IsClosed S := by
  rw [←isOpen_compl_iff]
  have he : Sᶜ=⋃ i : Chart,⋃ j : Chart,
      ((fun t : Tagged P × Tagged P => t.1.1) ⁻¹' ({i} : Set Chart)) ∩
      ((fun t : Tagged P × Tagged P => t.2.1) ⁻¹' ({j} : Set Chart)) ∩
      ((fun t : Tagged P × Tagged P => (t.1.2,t.2.2)) ⁻¹' (pairFiber P S i j)ᶜ) := by
    ext t
    rcases t with ⟨⟨i,x⟩,⟨j,y⟩⟩
    constructor
    · intro ht
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,⟨⟨rfl,rfl⟩,ht⟩⟩⟩
    · intro ht
      rcases Set.mem_iUnion.mp ht with ⟨a,ha⟩
      rcases Set.mem_iUnion.mp ha with ⟨b,hb⟩
      rcases hb with ⟨⟨hia,hjb⟩,hm⟩
      have ha : i=a := hia
      have hb : j=b := hjb
      subst a
      subst b
      exact hm
  rw [he]
  apply isOpen_iUnion
  intro i
  apply isOpen_iUnion
  intro j
  exact (((isOpen_discrete ({i} : Set Chart)).preimage continuous_fst.fst).inter
    ((isOpen_discrete ({j} : Set Chart)).preimage continuous_snd.fst)).inter
      ((hS i j).isOpen_compl.preimage (continuous_fst.snd.prodMk continuous_snd.snd))

def kernelRelation : Set (Tagged P × Tagged P) :=
  {t | projection P t.1=projection P t.2}

/-- Exact finite description in each ordered copy pair. Root orbits are
singletons, so they contribute only the ordinary same-copy diagonal. -/
theorem kernelRelation_fiber_mem (i j : Chart) (x y : Regular P) :
    projection P (i,x)=projection P (j,y) ↔
      (i=j ∧ x=y) ∨ ∃ b : Region,j=other b i ∧ (x,y)∈sectorGraph P b i := by
  constructor
  · intro h
    have hi : Identified P (i,x) (j,y) := Quotient.exact h
    rcases hi with hi | hi
    · exact Or.inl ⟨(congrArg Prod.fst hi).symm,(congrArg Prod.snd hi).symm⟩
    · by_cases hD : Delta P.M P.a (x.val.1 1)=0
      · have he : (j,y)=(i,x) := by simpa (config := {congrConsts := false}) [partner,hD] using hi
        exact Or.inl ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
      · let b := classify P (x.val.1 1)
        have hx : x∈blockDomain P b := classify_mem P x hD
        rw [partner_on_block P b i x hx] at hi
        exact Or.inr ⟨b,congrArg Prod.fst hi,hx,congrArg Prod.snd hi⟩
  · rintro (⟨rfl,rfl⟩ | ⟨b,rfl,hb,hy⟩)
    · rfl
    · change y=coordinateChange P i (other b i) x at hy
      rw [hy]
      exact chartInto_edge P b i x hb

theorem kernelRelation_fiber (i j : Chart) :
    pairFiber P (kernelRelation P) i j=
      (if i=j then Set.diagonal (Regular P) else ∅) ∪
        ⋃ b : Region,if j=other b i then sectorGraph P b i else ∅ := by
  ext z
  rcases z with ⟨x,y⟩
  change (projection P (i,x)=projection P (j,y) ↔ _)
  rw [kernelRelation_fiber_mem]
  by_cases hij : i=j <;> simp (config := {congrConsts := false}) [hij,Set.diagonal]

theorem kernelRelation_closed : IsClosed (kernelRelation P) := by
  apply closed_of_pairFibers P
  intro i j
  rw [kernelRelation_fiber]
  apply IsClosed.union
  · split_ifs
    · exact isClosed_diagonal
    · exact isClosed_empty
  · apply isClosed_iUnion_of_finite
    intro b
    split_ifs
    · exact sectorGraph_closed P b i
    · exact isClosed_empty

theorem projection_isOpenQuotientMap : IsOpenQuotientMap (projection P) where
  surjective := by intro q; exact Quotient.exists_rep q
  continuous := continuous_quot_mk
  isOpenMap := projection_isOpenMap P

/-- Hausdorffness of THIS concrete pre-corner quotient. No bifurcation
corners, global Carter coverage or maximality are claimed. -/
theorem precornerQuotient_t2Space : T2Space (PrecornerQuotient P) :=
  (t2Space_iff_of_isOpenQuotientMap (projection_isOpenQuotientMap P)).mpr
    (kernelRelation_closed P)

end SixBirdsQGGR.Continuum.C2CarterRegularEF.Patches.QuotientTopology
end
