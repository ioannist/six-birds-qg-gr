import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.KerrNativeRegionCapacity

/-!
P6034 / ORIGINAL V2.C2.FAMILY F16 nonmanifoldlike-order CAN-FAIL control.
SOURCE ONLY, uncompiled/unaccepted. Intrinsic LOCAL Kerr order only.
Arbitrary finite/growing antichains with nonnegative weights cannot return
the two actual positive native masses of earned ordered disjoint regions.
The class is inhabited at every growing size by actual equal-clock embeddings.
No general C2 foreclosure, global Kerr order, or fixed-two-event moment control.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Classical Topology BigOperators ENNReal

namespace SixBirdsQGGR.Continuum.C2AntichainNativeControl
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrNativeLocalOrders
open C2KerrNativeGlobalMeasure C2KerrNativeRegionCapacity

variable (P : Parameters) (a : Piece) (p : Sphere) (u₀ : Coord)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- All labels and zero weights remain. No order law or desired limit occurs
in the primitive finite data. Readouts sum the ORIGINAL supplied weights. -/
structure FiniteData (n : ℕ) where
  site : Fin n → LocalCarrier P a p u₀
  weight : Fin n → NNReal

def regionMass {n : ℕ} (d : FiniteData P a p u₀ n) (R : Set (Attached P)) : ℝ :=
  ∑ i : Fin n,if (d.site i).val ∈ R then (d.weight i : ℝ) else 0

/-- EXACT antichain order reflection, not mere monotonicity. This is the
operational admission law; its genuine OrderEmbedding is constructed below. -/
structure AntichainSample (n : ℕ) extends FiniteData P a p u₀ n where
  order_return : ∀ i j,LocalReach P a p u₀ (site i) (site j) ↔ i=j

def equalityOrder (n : ℕ) : PartialOrder (Fin n) where
  le := Eq
  lt := fun i j => i=j ∧ ¬j=i
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  le_antisymm := fun _ _ h _ => h

theorem sample_injective {n : ℕ} (d : AntichainSample P a p u₀ n) :
    Injective d.site := by
  intro i j hij
  apply (d.order_return i j).mp
  rw [hij]
  exact Relation.ReflTransGen.refl

def sampleOrderEmbedding {n : ℕ} (d : AntichainSample P a p u₀ n) :
    @OrderEmbedding (Fin n) (LocalCarrier P a p u₀)
      (equalityOrder n).toPreorder.toLE (localOrder P a p u₀).toPreorder.toLE where
  toFun := d.site
  inj' := sample_injective P a p u₀ d
  map_rel_iff' := fun {i j} => d.order_return i j

/-! The actual ordered rectangles are earned by accepted native timelike
sampling, compact/null-frontier basis refinement and positive native density.
Only a true-chart origin is primitive, chosen BEFORE candidate evaluation. -/
variable (hu₀ : u₀∈(allChart P a p).target)

def windows : WindowPair P a p u₀ := chosenWindows P a p u₀ hu₀
def sourceSet : Set (Attached P) := sourceRegion P a p u₀ (windows P a p u₀ hu₀)
def sinkSet : Set (Attached P) := sinkRegion P a p u₀ (windows P a p u₀ hu₀)
def sourceMass : ℝ := (nativeVolume P (sourceSet P a p u₀ hu₀)).toReal
def sinkMass : ℝ := (nativeVolume P (sinkSet P a p u₀ hu₀)).toReal

theorem actual_target_regions :
    Disjoint (sourceSet P a p u₀ hu₀) (sinkSet P a p u₀ hu₀) ∧
    (0<sourceMass P a p u₀ hu₀ ∧ 0<sinkMass P a p u₀ hu₀) ∧
    (MeasurableSet (sourceSet P a p u₀ hu₀) ∧
      IsCompact (closure (sourceSet P a p u₀ hu₀)) ∧
      nativeVolume P (frontier (sourceSet P a p u₀ hu₀))=0) ∧
    (MeasurableSet (sinkSet P a p u₀ hu₀) ∧
      IsCompact (closure (sinkSet P a p u₀ hu₀)) ∧
      nativeVolume P (frontier (sinkSet P a p u₀ hu₀))=0) := by
  let W := windows P a p u₀ hu₀
  have hR := source_volume_pos_finite P a p u₀ W
  have hT := sink_volume_pos_finite P a p u₀ W
  exact ⟨windows_disjoint P a p u₀ W,
    ⟨ENNReal.toReal_pos hR.1.ne' hR.2.ne,ENNReal.toReal_pos hT.1.ne' hT.2.ne⟩,
    source_region_hypotheses P a p u₀ W,sink_region_hypotheses P a p u₀ W⟩

/-- Every candidate stage misses AT LEAST ONE of the two entire target
regions. This is where order reflection is ESSENTIAL. Cardinality/weights
are arbitrary, and the labels of zero weight are still tested and retained. -/
theorem one_region_unpopulated {n : ℕ} (d : AntichainSample P a p u₀ n) :
    (∀ i,(d.site i).val∉sourceSet P a p u₀ hu₀) ∨
    (∀ j,(d.site j).val∉sinkSet P a p u₀ hu₀) := by
  by_cases h : ∃ i,(d.site i).val∈sourceSet P a p u₀ hu₀
  · obtain ⟨i,hi⟩ := h
    right
    intro j hj
    have hr := ((windows P a p u₀ hu₀).ordered (d.site i) (d.site j) hi hj).2.1
    have hij := (d.order_return i j).mp hr
    have hd := (actual_target_regions P a p u₀ hu₀).1
    exact Set.disjoint_left.mp hd hi (by simpa [hij] using hj)
  · exact Or.inl (by simpa only [not_exists] using h)

theorem one_mass_zero {n : ℕ} (d : AntichainSample P a p u₀ n) :
    regionMass P a p u₀ d.toFiniteData (sourceSet P a p u₀ hu₀)=0 ∨
    regionMass P a p u₀ d.toFiniteData (sinkSet P a p u₀ hu₀)=0 := by
  rcases one_region_unpopulated P a p u₀ hu₀ d with hR | hT
  · left; simp [regionMass,hR]
  · right; simp [regionMass,hT]

theorem mass_product_zero {n : ℕ} (d : AntichainSample P a p u₀ n) :
    regionMass P a p u₀ d.toFiniteData (sourceSet P a p u₀ hu₀) *
      regionMass P a p u₀ d.toFiniteData (sinkSet P a p u₀ hu₀)=0 := by
  rcases one_mass_zero P a p u₀ hu₀ d with h | h <;> simp [h]

/-- PRIMARY order-sensitive can-fail control. EVERY sequence in the explicit
antichain class fails this two-coordinate native geometric return, even with
arbitrary growing sizes and arbitrary lawful nonnegative stage weights.
This does not foreclose C2's other admissible finite-order families. -/
theorem antichains_no_native_mass_return (size : ℕ → ℕ)
    (d : (k : ℕ) → AntichainSample P a p u₀ (size k)) :
    ¬Tendsto (fun k =>
      (regionMass P a p u₀ (d k).toFiniteData (sourceSet P a p u₀ hu₀),
       regionMass P a p u₀ (d k).toFiniteData (sinkSet P a p u₀ hu₀))) atTop
      (𝓝 (sourceMass P a p u₀ hu₀,sinkMass P a p u₀ hu₀)) := by
  intro h
  have hp := ((continuous_fst.tendsto _).comp h).mul ((continuous_snd.tendsto _).comp h)
  have hz : Tendsto (fun k =>
      regionMass P a p u₀ (d k).toFiniteData (sourceSet P a p u₀ hu₀) *
      regionMass P a p u₀ (d k).toFiniteData (sinkSet P a p u₀ hu₀)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mass_product_zero P a p u₀ hu₀] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have he := tendsto_nhds_unique hp hz
  have hpos := (actual_target_regions P a p u₀ hu₀).2.1
  exact (ne_of_gt (mul_pos hpos.1 hpos.2)) he

/-! Non-vacuity on the SAME local native carrier/order. The four-dimensional
coordinate clock has a nonzero level direction. Openness earns a segment of
that actual affine line in the patch; clock rigidity forbids all distinct
relations on it. No order/reflection law is assumed for this construction. -/
theorem clock_has_nonzero_level_direction (c : Coord) :
    ∃ w : Coord,w≠0 ∧ clockForm c w=0 := by
  by_cases hc : c 0=0
  · refine ⟨![1,0,0,0],?_,?_⟩
    · intro h; have hh := congrFun h 0; norm_num at hh
    · simp [clockForm_apply,Fin.sum_univ_succ,hc]
  · refine ⟨![c 1,-c 0,0,0],?_,?_⟩
    · intro h
      have hh := congrFun h 1
      simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Pi.zero_apply] at hh
      exact hc (neg_eq_zero.mp hh)
    · simp [clockForm_apply,Fin.sum_univ_succ]; ring

include hu₀ in
theorem actual_infinite_antichain :
    ∃ f : ℕ → LocalCarrier P a p u₀,Injective f ∧
      ∀ i j,LocalReach P a p u₀ (f i) (f j) ↔ i=j := by
  obtain ⟨w,hw,hcw⟩ := clock_has_nonzero_level_direction (frozenCovector P a p u₀)
  let line : ℝ → Coord := fun t => u₀+t • w
  have hline : Continuous line := by fun_prop
  have ho : IsOpen (line ⁻¹' coordinatePatch P a p u₀) := isOpen_interior.preimage hline
  have hbase : 0∈line ⁻¹' coordinatePatch P a p u₀ := by
    simpa [line] using base_mem_coordinatePatch P a p u₀ hu₀
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 hbase
  let t : ℕ → ℝ := fun n => ε/((n:ℝ)+2)
  have ht (n : ℕ) : t n∈ball (0:ℝ) ε := by
    have hden : (0:ℝ)<(n:ℝ)+2 := by positivity
    have hpos : 0<t n := div_pos hε hden
    have hlt : t n<ε := by
      apply (div_lt_iff₀ hden).mpr
      have hn : (0:ℝ)≤n := by positivity
      nlinarith
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hpos] using hlt
  have hpatch (n : ℕ) := hball (ht n)
  have htarget (n : ℕ) : line (t n)∈(allChart P a p).target :=
    (interior_subset (hpatch n)).1
  have hret (n : ℕ) : allChart P a p (allParameter P a p (line (t n)))=line (t n) := by
    simpa only [allChart_inverse] using (allChart P a p).right_inv (htarget n)
  let f : ℕ → LocalCarrier P a p u₀ := fun n =>
    ⟨allParameter P a p (line (t n)),
      (by simpa only [allChart_inverse] using (allChart P a p).map_target (htarget n)),
      (by
        change allChart P a p (allParameter P a p (line (t n)))∈coordinatePatch P a p u₀
        rw [hret n]
        exact hpatch n)⟩
  have hi : Injective f := by
    intro n m hnm
    have he : line (t n)=line (t m) := by
      simpa only [f,hret] using congrArg (fun x : LocalCarrier P a p u₀ => allChart P a p x.val) hnm
    have htime : t n=t m := smul_left_injective ℝ hw (add_left_cancel he)
    have hn : (n:ℝ)+2≠0 := by positivity
    have hm : (m:ℝ)+2≠0 := by positivity
    have hc := (div_eq_div_iff hn hm).mp htime
    have hc' := mul_left_cancel₀ hε.ne' hc
    have hnm' : (n:ℝ)=(m:ℝ) := by linarith
    exact_mod_cast hnm'
  have hclock (n : ℕ) : clock P a p u₀ (f n).val=clockForm (frozenCovector P a p u₀) u₀ := by
    change clockForm (frozenCovector P a p u₀)
      (allChart P a p (allParameter P a p (line (t n))))=_
    rw [hret n]
    simp only [line,map_add,map_smul,hcw,smul_zero,add_zero]
  refine ⟨f,hi,?_⟩
  intro i j
  constructor
  · intro hij
    apply hi
    exact (local_reach_clock P a p u₀ hij).2 ((hclock i).trans (hclock j).symm)
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- The candidate class has genuine normalized positive-weight embeddings
at EVERY growing size, in this same actual local target. This is not an
empty-family obstruction or an artificial auxiliary-axis construction. -/
theorem growing_admitted_family (hu₀ : u₀∈(allChart P a p).target) :
    ∃ d : (k : ℕ) → AntichainSample P a p u₀ (k+1),
      ∀ k,(∀ i,0<(d k).weight i) ∧ ∑ i : Fin (k+1),((d k).weight i:ℝ)=1 := by
  obtain ⟨f,hf,horder⟩ := actual_infinite_antichain P a p u₀ hu₀
  let d : (k : ℕ) → AntichainSample P a p u₀ (k+1) := fun k =>
    { site := fun i => f i.val
      weight := fun _ => ⟨1/((k:ℝ)+1),by positivity⟩
      order_return := fun i j => (horder i.val j.val).trans Fin.val_inj }
  refine ⟨d,?_⟩
  intro k
  constructor
  · intro i; change (0:ℝ)<1/((k:ℝ)+1); positivity
  · change ∑ _i : Fin (k+1),(1/((k:ℝ)+1):ℝ)=1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp

/-- Order-ablation discriminator. Dropping JUST antichain reflection allows
two actual ordered native sites with nonnegative weights to match these SAME
two regional masses exactly. This is not a positive 4D reconstruction claim. -/
theorem without_antichain_order_two_masses_match :
    ∃ d : FiniteData P a p u₀ 2,
      regionMass P a p u₀ d (sourceSet P a p u₀ hu₀)=sourceMass P a p u₀ hu₀ ∧
      regionMass P a p u₀ d (sinkSet P a p u₀ hu₀)=sinkMass P a p u₀ hu₀ ∧
      ¬(∀ i j,LocalReach P a p u₀ (d.site i) (d.site j) ↔ i=j) := by
  let W := windows P a p u₀ hu₀
  obtain ⟨x,hx⟩ := C2KerrNativeNullFrontierBasis.basisBall_nonempty P W.sourceIndex
  obtain ⟨y,hy⟩ := C2KerrNativeNullFrontierBasis.basisBall_nonempty P W.sinkIndex
  let X : LocalCarrier P a p u₀ := ⟨x,W.source_subset hx⟩
  let Y : LocalCarrier P a p u₀ := ⟨y,W.sink_subset hy⟩
  have hd := (actual_target_regions P a p u₀ hu₀).1
  have hpos := (actual_target_regions P a p u₀ hu₀).2.1
  have hxT : x∉sinkSet P a p u₀ hu₀ := Set.disjoint_left.mp hd hx
  have hyR : y∉sourceSet P a p u₀ hu₀ := fun h => Set.disjoint_left.mp hd h hy
  let d : FiniteData P a p u₀ 2 :=
    ⟨![X,Y],![⟨sourceMass P a p u₀ hu₀,hpos.1.le⟩,
      ⟨sinkMass P a p u₀ hu₀,hpos.2.le⟩]⟩
  have hxR : x∈sourceSet P a p u₀ hu₀ := hx
  have hyT : y∈sinkSet P a p u₀ hu₀ := hy
  refine ⟨d,?_,?_,?_⟩
  · simp [regionMass,d,X,Y,Fin.sum_univ_succ,hxR,hyR]
  · simp [regionMass,d,X,Y,Fin.sum_univ_succ,hyT,hxT]
  · intro h
    have hr := (W.ordered X Y hx hy).2.1
    have hbad := (h (0 : Fin 2) (1 : Fin 2)).mp hr
    norm_num at hbad

end SixBirdsQGGR.Continuum.C2AntichainNativeControl
end
