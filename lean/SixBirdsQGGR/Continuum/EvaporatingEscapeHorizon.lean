import SixBirdsQGGR.Continuum.EvaporatingAmbientTrapping
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-!
P5618, original V2.C2.FAMILY. UNCOMPILED construction; root owns qualification.
Actual ambient finite-protocol escape, its PHYSICAL complement, and relative
frontier on Omega>0. Whole ambient ProductSpace/all real R is retained.
True end arcs earn escape; actual inverse-chart small-radius points earn
black witnesses; actual connectedness earns a nonempty internal frontier.
Escape openness, standard I+, and horizon location/regularity are unclaimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2EvaporatingEscapeHorizon
open C2GlobalSphere C2EvaporatingConformalEnd
open C2EvaporatingNativeTrapping (halfWindow halfWindow_positive)
open C2EvaporatingAmbientTrapping (AmbientArc AmbientStep AmbientReach trapped_no_ambient_zero_reach)

/-- Only the PHYSICAL readout/topological space is restricted. All paths and
their endpoints continue to live in the SAME full ambient ProductSpace. -/
abbrev Physical := ↥positiveDomain

def Escape (μ κ : ℝ) : Set Physical :=
  {x | ∃ y : ProductSpace, omega y=0 ∧ AmbientReach μ κ x.val y}

def Black (μ κ : ℝ) : Set Physical := (Escape μ κ)ᶜ

/-- Relative frontier in the positive physical subtype, not a frontier at
the attached zero end and not a classification of negative-R auxiliaries. -/
def Horizon (μ κ : ℝ) : Set Physical := frontier (Escape μ κ)

theorem space_coordinate_return (x : ProductSpace) :
    x=(angles (x.1 0) (x.1 1),x.2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl

/-- The accepted actual end arc becomes a genuine CLOSED-interval ambient
primitive. Nonnegative Omega includes t=1, and Future uses TRUE mfderiv at
BOTH endpoints rather than an arbitrary vector named velocity. -/
def endArcPrimitive (μ κ u0 R0 : ℝ) (p : Sphere) (hR0 : 0< R0)
    (hfuture : ∀ t∈Icc (0 : ℝ) 1,
      ambientFuture μ κ (endArc u0 R0 p t) (endArcVelocity u0 R0 p t)) :
    AmbientArc μ κ 0 1 where
  curve := endArc u0 R0 p
  regular := fun t ht => (endArc_smooth u0 R0 p).contMDiffAt.of_le (by simp)
  future := by
    intro t ht
    unfold ambientNativeFuture
    rw [endArc_actual_velocity]
    exact hfuture t ht
  admissible := by
    intro t ht
    rw [(endArc_coordinates u0 R0 p t).2]
    exact mul_nonneg hR0.le (sub_nonneg.mpr ht.2)

/-- Every actual end generator/time and every sphere point have a positive
source with a real declared-protocol escape witness. -/
theorem exists_escape_at_each_end_time (μ κ : ℝ) (hκ : 0< κ) (u0 : ℝ) (p : Sphere) :
    ∃ x : Physical, x.val.1 0=u0 ∧ x.val.2=p ∧ x∈Escape μ κ := by
  obtain ⟨R0,hR0,hphysical,hend,hfuture⟩ := exists_future_endArc μ κ hκ u0 p
  let c := endArcPrimitive μ κ u0 R0 p hR0 hfuture
  let x : Physical := ⟨(angles u0 R0,p),hR0⟩
  have hzero : omega (endArc u0 R0 p 1)=0 := by
    rw [hend]
    exact omega_zeroSection _
  have hstep : AmbientStep μ κ x.val (endArc u0 R0 p 1) := by
    refine ⟨0,1,by norm_num,c,?_,rfl⟩
    change endArc u0 R0 p 0=(angles u0 R0,p)
    simp (config := {congrConsts := false}) [endArc]
  refine ⟨x,rfl,rfl,?_⟩
  exact ⟨endArc u0 R0 p 1,hzero,⟨x.property.le,hzero.ge,Relation.ReflTransGen.single hstep⟩⟩

theorem escape_nonempty (μ κ : ℝ) (hκ : 0< κ) : (Escape μ κ).Nonempty := by
  obtain ⟨x,hu,hp,hx⟩ := exists_escape_at_each_end_time μ κ hκ 0 north
  exact ⟨x,hx⟩

/-- Actual physical chart on its entire positive source, used for the
physical small-radius readout. No continuity endpoint is assumed. -/
def physicalMap (x : Physical) : ProductSpace := physicalPoint x.val

theorem physicalMap_continuous : Continuous physicalMap := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (physicalPoint_smoothAt x.val x.property).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem physical_coordinate_continuous (i : Fin 2) : Continuous (fun x : Physical => (physicalMap x).1 i) :=
  ((angleProj i).continuous.comp continuous_fst).comp physicalMap_continuous

/-- Strict small-radius region in actual physical advanced time and radius.
Positivity of its physical radius follows from the actual chart source. -/
def SmallRadius (μ κ : ℝ) : Set Physical :=
  {x | (physicalMap x).1 1 <
    min (mass μ κ ((physicalMap x).1 0)/2) (halfWindow κ/2)}

theorem smallRadius_open (μ κ : ℝ) : IsOpen (SmallRadius μ κ) := by
  have hm : Continuous (fun x : Physical => mass μ κ ((physicalMap x).1 0)/2) :=
    ((mass_smooth μ κ).continuous.comp (physical_coordinate_continuous 0)).div_const 2
  exact isOpen_lt (physical_coordinate_continuous 1) (hm.min continuous_const)

/-- The black readout is an ACTUAL absence of ambient reach, obtained from
the finite-join trapping return at the reconstructed physical source point. -/
theorem smallRadius_subset_black (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) :
    SmallRadius μ κ⊆Black μ κ := by
  intro x hx
  change ¬ x∈Escape μ κ
  rintro ⟨y,hy,hreach⟩
  have hr : 0<(physicalMap x).1 1 := physicalPoint_mem x.val x.property
  have hsource : physicalPoint x.val=
      (angles ((physicalMap x).1 0) ((physicalMap x).1 1),(physicalMap x).2) :=
    space_coordinate_return (physicalMap x)
  exact trapped_no_ambient_zero_reach μ κ ((physicalMap x).1 0) ((physicalMap x).1 1)
    hμ hκ hr hx (physicalMap x).2 x.property hsource hy hreach

/-- Actual inverse physical chart gives small-radius/black witnesses for
EVERY physical advanced time and EVERY sphere point, including both poles. -/
theorem exists_black_at_each_physical_time (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ)
    (v0 : ℝ) (p : Sphere) :
    ∃ r0 : ℝ, 0< r0 ∧ ∃ x : Physical, physicalMap x=(angles v0 r0,p) ∧
      x∈SmallRadius μ κ ∧ x∈Black μ κ := by
  have hm : 0< mass μ κ v0/2 := div_pos (mass_positive μ κ v0 hμ) (by norm_num)
  have hd : 0< halfWindow κ/2 := div_pos (halfWindow_positive κ hκ) (by norm_num)
  obtain ⟨r0,hr0,hsmall⟩ := exists_between (lt_min hm hd)
  let z : ProductSpace := (angles v0 r0,p)
  have hz : z∈physicalDomain := hr0
  let x : Physical := ⟨inversePoint z,inversePoint_mem z hz⟩
  have hreturn : physicalMap x=z := physicalPoint_inversePoint z hz
  have hx : x∈SmallRadius μ κ := by
    change (physicalMap x).1 1< min (mass μ κ ((physicalMap x).1 0)/2) (halfWindow κ/2)
    rw [hreturn]
    exact hsmall
  exact ⟨r0,hr0,x,hreturn,hx,smallRadius_subset_black μ κ hμ hκ hx⟩

theorem smallRadius_nonempty (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) :
    (SmallRadius μ κ).Nonempty := by
  obtain ⟨r0,hr0,x,hr,hx,hb⟩ := exists_black_at_each_physical_time μ κ hμ hκ 0 north
  exact ⟨x,hx⟩

theorem black_interior_nonempty (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) :
    (interior (Black μ κ)).Nonempty := by
  obtain ⟨x,hx⟩ := smallRadius_nonempty μ κ hμ hκ
  exact ⟨x,interior_maximal (smallRadius_subset_black μ κ hμ hκ) (smallRadius_open μ κ) hx⟩

theorem black_nonempty (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) : (Black μ κ).Nonempty := by
  obtain ⟨x,hx⟩ := smallRadius_nonempty μ κ hμ hκ
  exact ⟨x,smallRadius_subset_black μ κ hμ hκ hx⟩

theorem escape_ne_univ (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) : Escape μ κ≠univ := by
  obtain ⟨x,hx⟩ := black_nonempty μ κ hμ hκ
  intro he
  change x∉Escape μ κ at hx
  apply hx
  rw [he]
  trivial

/-- Connectedness is earned for the ACTUAL full sphere in real dimension3,
with the exact rank>1 hypothesis of Mathlib's sphere theorem checked. -/
theorem sphere_connectedSpace : ConnectedSpace Sphere := by
  have hdim : 1< Module.finrank ℝ E3 := by simp (config := {congrConsts := false}) [E3]
  have hrank : 1< Module.rank ℝ E3 := Module.one_lt_rank_of_one_lt_finrank hdim
  exact Subtype.connectedSpace (isConnected_sphere hrank (0 : E3) (by norm_num : (0 : ℝ)≤1))

def radialHalfPlane : Set E2 := {z | 0< z 1}

/-- Entire positive physical source, with no bounded chart/capacity slice:
the radial half-plane is convex and the actual WHOLE sphere is connected. -/
theorem positiveDomain_connected : IsConnected positiveDomain := by
  have hc : Convex ℝ radialHalfPlane :=
    (convex_Ioi (0 : ℝ)).linear_preimage (angleProj 1).toLinearMap
  have hn : radialHalfPlane.Nonempty := ⟨angles 0 1,by change (0 : ℝ)<1; norm_num⟩
  have hh : IsConnected radialHalfPlane := hc.isConnected hn
  letI : ConnectedSpace Sphere := sphere_connectedSpace
  have hp := hh.prod (isConnected_univ : IsConnected (univ : Set Sphere))
  have he : radialHalfPlane ×ˢ (univ : Set Sphere)=positiveDomain := by
    ext x
    change (0 < x.1 1 ∧ x.2 ∈ (univ : Set Sphere)) ↔ 0 < x.1 1
    simp only [mem_univ, and_true]
  rw [he] at hp
  exact hp

theorem physical_connectedSpace : ConnectedSpace Physical :=
  Subtype.connectedSpace positiveDomain_connected

/-- Nonempty proper actual Escape in a connected physical space has a
nonempty RELATIVE frontier, WITHOUT an Escape-openness premise. -/
theorem horizon_nonempty (μ κ : ℝ) (hμ : 0< μ) (hκ : 0< κ) : (Horizon μ κ).Nonempty := by
  letI : ConnectedSpace Physical := physical_connectedSpace
  exact nonempty_frontier_iff.mpr ⟨escape_nonempty μ κ hκ,escape_ne_univ μ κ hμ hκ⟩

end SixBirdsQGGR.Continuum.C2EvaporatingEscapeHorizon

end
