import SixBirdsQGGR.Continuum.EvaporatingNativeTrapping
import Mathlib.Order.Hom.Basic

/-!
P5624, original V2.C2.FAMILY. SOURCE ONLY; root owns all Lean qualification.
Actual full-sphere native Future arcs and their literal NativeReach acquire a
temporal function and antisymmetry. Positive-radius physical events and arbitrary
injective finite samples carry their induced orders, with literal reflection.
No new path relation, angular restriction, measure or convergence is introduced.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Function
open scoped Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2EvaporatingNativeOrder
open C2GlobalSphere C2EvaporatingConformalEnd C2EvaporatingNativeTrapping

/-- A real-valued temporal readout on the actual product manifold. -/
def tau (x : ProductSpace) : ℝ := x.1 0-x.1 1

def tauDifferential (x : ProductSpace) : Native x →L[ℝ] ℝ :=
  coordinateDifferential 0 x-coordinateDifferential 1 x

theorem tau_hasMFDerivAt (x : ProductSpace) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) tau x (tauDifferential x) :=
  (coordinate_hasMFDerivAt 0 x).sub (coordinate_hasMFDerivAt 1 x)

theorem physical_lapse_lt_one (μ κ : ℝ) (hμ : 0< μ)
    (x : ProductSpace) (hx : 0< x.1 1) : physicalLapse μ κ x<1 := by
  have hm := mass_positive μ κ (x.1 0) hμ
  have hd : 0<2*mass μ κ (x.1 0)/(x.1 1) :=
    div_pos (mul_pos (by norm_num) hm) hx
  unfold physicalLapse
  linarith

/-- The complete angular cone implies this estimate; it is not its definition. -/
theorem coframe_tau_positive (f V R : ℝ) (hf : f≤1) (hV : 0≤ V)
    (hR : R≤ f/2*V) (hstrict : 0< V-(R-f/2*V)) : 0< V-R := by
  by_cases hz : V=0
  · rw [hz] at hstrict ⊢
    linarith
  · have hv : 0< V := lt_of_le_of_ne hV (Ne.symm hz)
    have hp : f*V≤ V := by simpa (config := {congrConsts := false}) only [one_mul] using mul_le_mul_of_nonneg_right hf hV
    nlinarith

theorem physical_native_tau_positive (μ κ : ℝ) (hμ : 0< μ)
    (x : ProductSpace) (hx : 0< x.1 1) (X : Native x)
    (hX : physicalNativeFuture μ κ x X) : 0< tauDifferential x X := by
  have hc := physicalFuture_coframe μ κ x hx (actualProductTangentEquiv x X) hX
  have ht := coframe_tau_positive _ _ _ (physical_lapse_lt_one μ κ hμ x hx).le
    hc.1 hc.2.1 hc.2.2
  change 0< X.1 0-X.1 1
  exact ht

namespace NativeArc
variable {μ κ a b : ℝ}

theorem tau_derivative (c : NativeArc μ κ a b) (t : ℝ) (ht : t∈Icc a b) :
    HasDerivAt (fun s => tau (c.curve s))
      (coordinateRate c.curve t 0-coordinateRate c.curve t 1) t :=
  (c.coordinate_derivative 0 t ht).sub (c.coordinate_derivative 1 t ht)

theorem tau_rate_positive (c : NativeArc μ κ a b) (hμ : 0< μ)
    (t : ℝ) (ht : t∈Icc a b) :
    0< coordinateRate c.curve t 0-coordinateRate c.curve t 1 := by
  have hc := c.rate_coframe t ht
  exact coframe_tau_positive _ _ _
    (physical_lapse_lt_one μ κ hμ (c.curve t) (c.positive t ht)).le hc.1 hc.2.1 hc.2.2

/-- Genuine real MVT, applied to derivatives earned from native C1. -/
theorem tau_strictMonoOn (c : NativeArc μ κ a b) (hμ : 0< μ) :
    StrictMonoOn (fun t => tau (c.curve t)) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · exact fun t ht => (tau_derivative c t ht).continuousAt.continuousWithinAt
  · intro t ht
    have htJ := interior_subset ht
    rw [(tau_derivative c t htJ).deriv]
    exact tau_rate_positive c hμ t htJ

theorem tau_endpoints_lt (c : NativeArc μ κ a b) (hμ : 0< μ) (hab : a< b) :
    tau (c.curve a)< tau (c.curve b) :=
  tau_strictMonoOn c hμ (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

/-- The allowed zero-length interval has equal native endpoints. -/
theorem tau_endpoints (c : NativeArc μ κ a b) (hμ : 0< μ) (hab : a≤ b) :
    tau (c.curve a)≤ tau (c.curve b) ∧
      (tau (c.curve a)=tau (c.curve b) → c.curve a=c.curve b) := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b
    exact ⟨le_rfl,fun _ => rfl⟩
  · have ht := tau_endpoints_lt c hμ hlt
    exact ⟨ht.le,fun heq => False.elim (ht.ne heq)⟩

end NativeArc

theorem arcStep_tau {μ κ : ℝ} (hμ : 0< μ) {x y : ProductSpace}
    (h : ArcStep μ κ x y) : tau x≤ tau y ∧ (tau x=tau y → x=y) := by
  rcases h with ⟨a,b,hab,c,ha,hb⟩
  have hh := NativeArc.tau_endpoints c hμ hab
  simpa (config := {congrConsts := false}) only [ha,hb] using hh

/-- Induction is on the imported literal finite closure, not a surrogate. -/
theorem native_reach_tau {μ κ : ℝ} (hμ : 0< μ) {x y : ProductSpace}
    (h : NativeReach μ κ x y) : tau x≤ tau y ∧ (tau x=tau y → x=y) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl q => exact ⟨le_rfl,fun _ => rfl⟩
  | single h => exact arcStep_tau hμ h
  | @trans x z y hxz hzy ihxz ihzy =>
    refine ⟨ihxz.1.trans ihzy.1,?_⟩
    intro heq
    have hxz : tau x=tau z := le_antisymm ihxz.1 (by rw [heq]; exact ihzy.1)
    have hzy : tau z=tau y := le_antisymm ihzy.1 (by rw [←heq]; exact ihxz.1)
    exact (ihxz.2 hxz).trans (ihzy.2 hzy)

theorem native_reach_tau_mono {μ κ : ℝ} (hμ : 0< μ) {x y : ProductSpace}
    (h : NativeReach μ κ x y) : tau x≤ tau y := (native_reach_tau hμ h).1

theorem native_reach_tau_eq_iff {μ κ : ℝ} (hμ : 0< μ) {x y : ProductSpace}
    (h : NativeReach μ κ x y) : tau x=tau y ↔ x=y := by
  constructor
  · exact (native_reach_tau hμ h).2
  · rintro rfl
    rfl

theorem native_reach_tau_strict {μ κ : ℝ} (hμ : 0< μ) {x y : ProductSpace}
    (h : NativeReach μ κ x y) (hne : x≠y) : tau x< tau y := by
  have hh := native_reach_tau hμ h
  exact lt_of_le_of_ne hh.1 (fun heq => hne (hh.2 heq))

theorem native_reach_antisymm (μ κ : ℝ) (hμ : 0< μ) (x y : ProductSpace)
    (hxy : NativeReach μ κ x y) (hyx : NativeReach μ κ y x) : x=y := by
  exact (native_reach_tau hμ hxy).2
    (le_antisymm (native_reach_tau_mono hμ hxy) (native_reach_tau_mono hμ hyx))

theorem native_reach_reverse_iff {μ κ : ℝ} (hμ : 0< μ) {x y : ProductSpace}
    (h : NativeReach μ κ x y) : NativeReach μ κ y x ↔ x=y := by
  constructor
  · exact native_reach_antisymm μ κ hμ x y h
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- Exactly the accepted physical target: all v, r>0 and the whole actual S2. -/
abbrev Physical := {x : ProductSpace // x∈physicalDomain}

/-- This definition earns its antisymmetry from actual native Future curves. -/
def physicalOrder (μ κ : ℝ) (hμ : 0< μ) : PartialOrder Physical where
  le := fun x y => NativeReach μ κ x.val y.val
  lt := fun x y => NativeReach μ κ x.val y.val ∧ ¬NativeReach μ κ y.val x.val
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ hxy hyz => hxy.trans hyz
  le_antisymm := fun x y hxy hyx =>
    Subtype.ext (native_reach_antisymm μ κ hμ x.val y.val hxy hyx)
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

theorem physical_order_return (μ κ : ℝ) (hμ : 0< μ) (x y : Physical) :
    @LE.le Physical (physicalOrder μ κ hμ).toPreorder.toLE x y ↔
      NativeReach μ κ x.val y.val := Iff.rfl

theorem physical_strict_order_return (μ κ : ℝ) (hμ : 0< μ) (x y : Physical) :
    @LT.lt Physical (physicalOrder μ κ hμ).toPreorder.toLT x y ↔
      NativeReach μ κ x.val y.val ∧ x≠y := by
  change (NativeReach μ κ x.val y.val ∧ ¬NativeReach μ κ y.val x.val) ↔ _
  constructor
  · rintro ⟨hxy,hn⟩
    refine ⟨hxy,?_⟩
    rintro rfl
    exact hn Relation.ReflTransGen.refl
  · rintro ⟨hxy,hne⟩
    refine ⟨hxy,?_⟩
    intro hyx
    exact hne (Subtype.ext (native_reach_antisymm μ κ hμ x.val y.val hxy hyx))

variable {ι : Type*}

/-- Pull back the SAME physical native reachability along an injective sample.
The construction works for any index type, hence for every finite index type. -/
def sampleOrder (μ κ : ℝ) (hμ : 0< μ) (sample : ι → Physical)
    (hinj : Injective sample) : PartialOrder ι where
  le := fun i j => NativeReach μ κ (sample i).val (sample j).val
  lt := fun i j => NativeReach μ κ (sample i).val (sample j).val ∧
    ¬NativeReach μ κ (sample j).val (sample i).val
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ hij hjk => hij.trans hjk
  le_antisymm := fun i j hij hji => hinj
    (Subtype.ext (native_reach_antisymm μ κ hμ (sample i).val (sample j).val hij hji))
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

def sampleEmbedding (μ κ : ℝ) (hμ : 0< μ) (sample : ι → Physical)
    (hinj : Injective sample) :
    @OrderEmbedding ι Physical (sampleOrder μ κ hμ sample hinj).toPreorder.toLE
      (physicalOrder μ κ hμ).toPreorder.toLE where
  toFun := sample
  inj' := hinj
  map_rel_iff' := fun {i j} => Iff.rfl

theorem sample_order_return (μ κ : ℝ) (hμ : 0< μ) (sample : ι → Physical)
    (hinj : Injective sample) (i j : ι) :
    @LE.le ι (sampleOrder μ κ hμ sample hinj).toPreorder.toLE i j ↔
      NativeReach μ κ (sample i).val (sample j).val := Iff.rfl

theorem sample_embedding_apply (μ κ : ℝ) (hμ : 0< μ) (sample : ι → Physical)
    (hinj : Injective sample) (i : ι) : sampleEmbedding μ κ hμ sample hinj i=sample i := rfl

/-- Every finite sample, including the empty one, has its literal induced order.
This is an exact finite order embedding, with no convergence assertion. -/
theorem finite_induced_embedding (μ κ : ℝ) (hμ : 0< μ) (n : ℕ)
    (sample : Fin n → Physical) (hinj : Injective sample) :
    ∃ P : PartialOrder (Fin n),
      ∃ e : @OrderEmbedding (Fin n) Physical P.toPreorder.toLE
        (physicalOrder μ κ hμ).toPreorder.toLE,
        (∀ i, e i=sample i) ∧
          ∀ i j, @LE.le (Fin n) P.toPreorder.toLE i j ↔
            NativeReach μ κ (sample i).val (sample j).val := by
  exact ⟨sampleOrder μ κ hμ sample hinj,sampleEmbedding μ κ hμ sample hinj,
    (fun _ => rfl),fun _ _ => Iff.rfl⟩

end SixBirdsQGGR.Continuum.C2EvaporatingNativeOrder

end
