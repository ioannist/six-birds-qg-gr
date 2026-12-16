import SixBirdsQGGR.Continuum.EvaporatingNativeTrapping
import Mathlib.Topology.Order.Compact

/-!
P5611, original V2.C2.FAMILY. UNCOMPILED construction; root owns qualification.
Actual ambient native Future curves are locally C1 on CLOSED intervals,
Future at BOTH endpoints, and Omega>=0 throughout. Finite joins use the
literal ReflTransGen protocol. A compact first-zero construction, true chart
derivatives and P5590's finite native trapping estimate earn positive Omega
at EVERY reached point. No no-contact/prefix-positive/no-reach field occurs.
All real ambient R and the whole sphere remain in the carrier.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2EvaporatingAmbientTrapping
open C2GlobalSphere C2EvaporatingConformalEnd
open C2EvaporatingNativeTrapping
  (halfWindow NativeArc NativeReach EndApproach native_trapped_time_bound)

/-- Physical admissibility is a protocol condition on the same ambient
carrier, not deletion of its negative-R points. Zero contacts are admitted
by this primitive and are excluded later for the specified trapped sources. -/
structure AmbientArc (μ κ a b : ℝ) where
  curve : ℝ → ProductSpace
  regular : ∀ t∈Icc a b, ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 1 curve t
  future : ∀ t∈Icc a b, ambientNativeFuture μ κ (curve t)
    (mfderiv 𝓘(ℝ,ℝ) ProductModel curve t 1)
  admissible : ∀ t∈Icc a b, 0≤ omega (curve t)

namespace AmbientArc
variable {μ κ a b : ℝ}

def restrict (c : AmbientArc μ κ a b) (l r : ℝ) (hsub : Icc l r⊆Icc a b) :
    AmbientArc μ κ l r where
  curve := c.curve
  regular := fun t ht => c.regular t (hsub ht)
  future := fun t ht => c.future t (hsub ht)
  admissible := fun t ht => c.admissible t (hsub ht)

theorem continuousOn (c : AmbientArc μ κ a b) : ContinuousOn c.curve (Icc a b) :=
  fun t ht => (c.regular t ht).continuousAt.continuousWithinAt

theorem omega_continuousOn (c : AmbientArc μ κ a b) :
    ContinuousOn (fun t => omega (c.curve t)) (Icc a b) :=
  ((angleProj 1).continuous.comp continuous_fst).comp_continuousOn c.continuousOn

/-- If ANY zero contact occurs, compactness gives a genuine FIRST zero,
strictly after the positive start, with an earned positive open prefix.
No monotonicity of Omega or assumed no-contact condition is used. -/
theorem first_zero (c : AmbientArc μ κ a b) (hab : a≤ b)
    (hstart : 0< omega (c.curve a))
    (hcontact : ∃ t∈Icc a b, omega (c.curve t)=0) :
    ∃ τ : ℝ, τ∈Ioc a b ∧ omega (c.curve τ)=0 ∧
      ∀ s∈Ico a τ, 0< omega (c.curve s) := by
  let Z : Set ℝ := Icc a b ∩ (fun t => omega (c.curve t)) ⁻¹' {(0 : ℝ)}
  have hZclosed : IsClosed Z :=
    c.omega_continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hZnonempty : Z.Nonempty := by
    rcases hcontact with ⟨t,ht,hzero⟩
    exact ⟨t,ht,by simpa (config := {congrConsts := false}) only [Set.mem_preimage,Set.mem_singleton_iff] using hzero⟩
  obtain ⟨τ,hτ⟩ := hZcompact.exists_isLeast hZnonempty
  have hτJ : τ∈Icc a b := hτ.1.1
  have hτzero : omega (c.curve τ)=0 := by
    simpa (config := {congrConsts := false}) only [Set.mem_preimage,Set.mem_singleton_iff] using hτ.1.2
  have hτafter : a< τ := by
    by_contra hn
    have he : τ=a := le_antisymm (le_of_not_gt hn) hτJ.1
    rw [he] at hτzero
    linarith
  refine ⟨τ,⟨hτafter,hτJ.2⟩,hτzero,?_⟩
  intro s hs
  have hsJ : s∈Icc a b := ⟨hs.1,hs.2.le.trans hτJ.2⟩
  have hnonneg := c.admissible s hsJ
  by_contra hn
  have hzero : omega (c.curve s)=0 := le_antisymm (le_of_not_gt hn) hnonneg
  have hsZ : s∈Z := ⟨hsJ,by simpa (config := {congrConsts := false}) only [Set.mem_preimage,Set.mem_singleton_iff] using hzero⟩
  have hleast : τ≤ s := hτ.2 hsZ
  exact (not_le_of_gt hs.2) hleast

/-- This actual single-approach interface is CONSTRUCTED from an arbitrary
ambient primitive's earned first zero. It is not the ambient protocol. -/
def firstZeroApproach (c : AmbientArc μ κ a b) (τ : ℝ) (hτ : τ∈Ioc a b)
    (hzero : omega (c.curve τ)=0)
    (hprefix : ∀ s∈Ico a τ, 0< omega (c.curve s)) : EndApproach μ κ a τ where
  curve := c.curve
  regular := fun s hs => c.regular s ⟨hs.1,hs.2.le.trans hτ.2⟩
  physical := hprefix
  future := fun s hs => c.future s ⟨hs.1,hs.2.le.trans hτ.2⟩
  end_continuous := (c.regular τ ⟨hτ.1.le,hτ.2⟩).continuousAt
  end_zero := hzero

/-- Once positivity has been EARNED, the entire CLOSED ambient segment
returns through the actual physical chart, including both endpoints. -/
def toNative (c : AmbientArc μ κ a b) (hκ : 0< κ)
    (hpositive : ∀ t∈Icc a b, 0< omega (c.curve t)) : NativeArc μ κ a b where
  curve := physicalPoint ∘ c.curve
  regular := by
    intro t ht
    exact ((physicalPoint_smoothAt (c.curve t) (hpositive t ht)).of_le (by simp)).comp t
      (c.regular t ht)
  positive := by
    intro t ht
    exact physicalPoint_mem (c.curve t) (hpositive t ht)
  future := by
    intro t ht
    have hp := (physicalPoint_smoothAt (c.curve t) (hpositive t ht)).mdifferentiableAt (by simp)
    have hc := (c.regular t ht).mdifferentiableAt (by norm_num)
    change physicalNativeFuture μ κ (physicalChart (c.curve t))
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (physicalChart ∘ c.curve) t 1)
    have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (physicalChart ∘ c.curve) t 1 =
        mfderiv ProductModel ProductModel physicalChart (c.curve t)
          (mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve t 1) :=
      mfderiv_comp_apply t hp hc 1
    rw [hd]
    exact (actual_native_future_return μ κ hκ (c.curve t) (hpositive t ht)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve t 1)).mp (c.future t ht)

end AmbientArc

/-- P5590's actual approach limit and true native prefixes also work AFTER
an arbitrary finite native history from the original trapped source.
The core finite-join trapping theorem is consumed, not reproved or assumed. -/
theorem approach_impossible_after_native_history (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {a b : ℝ} (c : EndApproach μ κ a b) (hab : a< b)
    (hhistory : NativeReach μ κ (angles v0 r0,p) (physicalPoint (c.curve a))) : False := by
  have hlarge := (tendsto_atTop.mp (c.physical_time_tendsto_atTop hab)) (v0+halfWindow κ+1)
  have hafter : ∀ᶠ t in 𝓝[<] b, a< t :=
    (eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds
  have hbefore : ∀ᶠ t in 𝓝[<] b, t< b := self_mem_nhdsWithin
  obtain ⟨t,htlarge,hat,htb⟩ := (hlarge.and (hafter.and hbefore)).exists
  let d := c.nativePrefix hκ t hat.le htb
  have hstep : C2EvaporatingNativeTrapping.ArcStep μ κ
      (physicalPoint (c.curve a)) (physicalPoint (c.curve t)) :=
    ⟨a,t,hat.le,d,rfl,rfl⟩
  have htotal : NativeReach μ κ (angles v0 r0,p) (physicalPoint (c.curve t)) :=
    hhistory.trans (Relation.ReflTransGen.single hstep)
  have hbound := native_trapped_time_bound μ κ v0 r0 hμ hκ hr0 hsmall p htotal
  linarith

/-- EVERY point of an arbitrary ambient primitive stays strictly positive
after a trapped native history. Internal touch-and-return contacts are
excluded by first-zero restriction, not by a positivity premise. -/
theorem arc_positive_after_native_history (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {a b : ℝ} (c : AmbientArc μ κ a b) (hab : a≤ b)
    (hstart : 0< omega (c.curve a))
    (hhistory : NativeReach μ κ (angles v0 r0,p) (physicalPoint (c.curve a))) :
    ∀ t∈Icc a b, 0< omega (c.curve t) := by
  intro t ht
  by_contra hn
  have hzero : omega (c.curve t)=0 :=
    le_antisymm (le_of_not_gt hn) (c.admissible t ht)
  obtain ⟨τ,hτ,hτzero,hprefix⟩ := c.first_zero hab hstart ⟨t,ht,hzero⟩
  exact approach_impossible_after_native_history μ κ v0 r0 hμ hκ hr0 hsmall p
    (c.firstZeroApproach τ hτ hτzero hprefix) hτ.1 hhistory

/-- Actual local-C1/Future/Omega>=0 segments on arbitrary closed intervals.
The endpoint derivative is part of the primitive; no matching is required
between different primitives at a finite join. -/
def AmbientStep (μ κ : ℝ) (x y : ProductSpace) : Prop :=
  ∃ a b : ℝ, a≤ b ∧ ∃ c : AmbientArc μ κ a b, c.curve a=x ∧ c.curve b=y

def AmbientJoin (μ κ : ℝ) : ProductSpace → ProductSpace → Prop :=
  Relation.ReflTransGen (AmbientStep μ κ)

/-- As in the accepted physical causal convention, even the empty path has
explicit physical admissibility at both endpoints. The carrier is unchanged. -/
def AmbientReach (μ κ : ℝ) (x y : ProductSpace) : Prop :=
  0≤ omega x ∧ 0≤ omega y ∧ AmbientJoin μ κ x y

theorem ambient_reach_refl (μ κ : ℝ) (x : ProductSpace) (hx : 0≤ omega x) : AmbientReach μ κ x x :=
  ⟨hx,hx,Relation.ReflTransGen.refl⟩

theorem ambient_reach_trans {μ κ : ℝ} {x y z : ProductSpace}
    (hxy : AmbientReach μ κ x y) (hyz : AmbientReach μ κ y z) : AmbientReach μ κ x z :=
  ⟨hxy.1,hyz.2.1,hxy.2.2.trans hyz.2.2⟩

/-- The substantive finite-path invariant. Positivity and the actual native
finite-history return are DERIVED at each join, including zero contacts that
could otherwise occur in the middle of a primitive. -/
theorem joined_native_return (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {x y : ProductSpace} (hjoin : AmbientJoin μ κ x y)
    (hx : 0< omega x)
    (hhistory : NativeReach μ κ (angles v0 r0,p) (physicalPoint x)) :
    0< omega y ∧ NativeReach μ κ (angles v0 r0,p) (physicalPoint y) := by
  revert hx hhistory
  induction hjoin using Relation.ReflTransGen.trans_induction_on with
  | refl q => intro hx hhistory; exact ⟨hx,hhistory⟩
  | single h =>
    intro hx hhistory
    rcases h with ⟨a,b,hab,c,ha,hb⟩
    have hstart : 0< omega (c.curve a) := by simpa (config := {congrConsts := false}) only [ha] using hx
    have hnative : NativeReach μ κ (angles v0 r0,p) (physicalPoint (c.curve a)) := by
      simpa (config := {congrConsts := false}) only [ha] using hhistory
    have hpositive := arc_positive_after_native_history μ κ v0 r0 hμ hκ hr0 hsmall p
      c hab hstart hnative
    let d := c.toNative hκ hpositive
    have hstep : C2EvaporatingNativeTrapping.ArcStep μ κ
        (physicalPoint (c.curve a)) (physicalPoint (c.curve b)) :=
      ⟨a,b,hab,d,rfl,rfl⟩
    refine ⟨?_,?_⟩
    · simpa (config := {congrConsts := false}) only [hb] using hpositive b (right_mem_Icc.mpr hab)
    · have ht := hnative.trans (Relation.ReflTransGen.single hstep)
      simpa (config := {congrConsts := false}) only [hb] using ht
  | trans hxy hyz ihxy ihyz =>
    intro hx hhistory
    have hm := ihxy hx hhistory
    exact ihyz hm.1 hm.2

/-- Concrete positive-source return for the full ambient finite-join
protocol. The actual chart/source equality is used only at the initial point. -/
theorem trapped_ambient_native_return (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {x y : ProductSpace} (hx : 0< omega x)
    (hsource : physicalPoint x=(angles v0 r0,p)) (hreach : AmbientReach μ κ x y) :
    0< omega y ∧ NativeReach μ κ (angles v0 r0,p) (physicalPoint y) := by
  apply joined_native_return μ κ v0 r0 hμ hκ hr0 hsmall p hreach.2.2 hx
  rw [hsource]
  exact Relation.ReflTransGen.refl

/-- Actual finite ambient paths cannot evade the advanced-time trap by
contacts, coarse endpoint choices or finite reparametrized joins. -/
theorem trapped_ambient_time_bound (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {x y : ProductSpace} (hx : 0< omega x)
    (hsource : physicalPoint x=(angles v0 r0,p)) (hreach : AmbientReach μ κ x y) :
    (physicalPoint y).1 0< v0+halfWindow κ := by
  have hr := trapped_ambient_native_return μ κ v0 r0 hμ hκ hr0 hsmall p hx hsource hreach
  exact native_trapped_time_bound μ κ v0 r0 hμ hκ hr0 hsmall p hr.2

/-- Required endpoint: no finite ambient reach of ANY Omega=0 point on the
SAME whole carrier, including every sphere point and pole. No standard-I+
classification or full-family negative certificate is asserted. -/
theorem trapped_no_ambient_zero_reach (μ κ v0 r0 : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (hr0 : 0< r0) (hsmall : r0< min (mass μ κ v0/2) (halfWindow κ/2))
    (p : Sphere) {x y : ProductSpace} (hx : 0< omega x)
    (hsource : physicalPoint x=(angles v0 r0,p)) (hy : omega y=0) :
    ¬AmbientReach μ κ x y := by
  intro hreach
  have hp := (trapped_ambient_native_return μ κ v0 r0 hμ hκ hr0 hsmall p hx hsource hreach).1
  rw [hy] at hp
  exact lt_irrefl _ hp

end SixBirdsQGGR.Continuum.C2EvaporatingAmbientTrapping

end
