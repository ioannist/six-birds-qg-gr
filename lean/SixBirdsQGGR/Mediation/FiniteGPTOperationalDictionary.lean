import SixBirdsQGGR.Mediation.NormalizedGPTBridge
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! P2918 UNEXECUTED SOURCE. Finite GPT classical-wire operational dictionary.
Raw carriers use the original classical G and actual standard E tensor G.
No AB local tomography, SEP-preserving primitive, word-return field or
entanglement-match hypothesis. A normalized state space has a specified
deterministic unit as in the primary discard-preserving circuit convention.
Its cone and unit faithfulness are derived from normalized preparations.
-/
noncomputable section
open scoped BigOperators TensorProduct

namespace SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary
open FiniteGPTMediation

universe u v w x y
variable {A : Type u} {B : Type v} {V : Type w} {G : Type x} {M : Type y}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup G] [Module ℝ G]
  [Fintype M] [DecidableEq M]

/-- Independently defined normalized preparations and their physical total
effect. No joint state, separability or dynamics conclusion is a field. -/
structure NormalizedSystem (E : Type*) [AddCommGroup E] [Module ℝ E] where
  states : Set E
  convex : Convex ℝ states
  unit : E →ₗ[ℝ] ℝ
  unit_states : ∀ a ∈ states, unit a=1

namespace NormalizedSystem
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def cone (S : NormalizedSystem E) : PointedCone ℝ E := PointedCone.span ℝ S.states

/-- Positivity/faithfulness of the unit is not an additional GPT axiom. Every
positive vector is a finite conic combination of normalized preparations. -/
theorem faithful (S : NormalizedSystem E) : NormalizedGPTBridge.FaithfulDiscard S.cone S.unit := by
  have hh {z : E} (hz : z ∈ S.cone) : 0 ≤ S.unit z ∧ (S.unit z=0 → z=0) := by
    delta cone at hz
    refine Submodule.span_induction (p := fun z _ => 0 ≤ S.unit z ∧ (S.unit z=0 → z=0))
      ?_ ?_ ?_ ?_ hz
    · intro a ha
      rw [S.unit_states a ha]
      exact ⟨by norm_num,by intro h; norm_num at h⟩
    · exact ⟨by simp only [map_zero,le_refl],fun _ => rfl⟩
    · intro a b _ha _hb ia ib
      refine ⟨by rw [map_add]; exact add_nonneg ia.1 ib.1,?_⟩
      intro h
      have hu : S.unit a+S.unit b=0 := by simpa only [map_add] using h
      have ha : S.unit a=0 := by linarith [ia.1,ib.1]
      have hb : S.unit b=0 := by linarith [ia.1,ib.1]
      rw [ia.2 ha,ib.2 hb,add_zero]
    · intro r a _ha ia
      change 0 ≤ S.unit (r.val • a) ∧ (S.unit (r.val • a)=0 → r.val • a=0)
      refine ⟨?_,?_⟩
      · rw [map_smul,smul_eq_mul]
        exact mul_nonneg r.property ia.1
      · intro h
        have hm : r.val*S.unit a=0 := by simpa only [map_smul,smul_eq_mul] using h
        rcases mul_eq_zero.mp hm with hr | ha
        · rw [hr,zero_smul]
        · rw [ia.2 ha,smul_zero]
  exact ⟨fun z hz => (hh hz).1,fun z hz => (hh hz).2⟩

/-- The physical state base is recovered, rather than replaced by a larger
unit slice. Finite conic coefficients have sum one because each state has unit1. -/
theorem base_eq (S : NormalizedSystem E) : NormalizedGPTBridge.Base S.cone S.unit = S.states := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨c,hc,hc0,hs⟩ := PointedCone.mem_span_set.mp hz.1
    change (∑ a ∈ c.support, c a • a)=z at hs
    have he : (∑ i : c.support, c i.val • i.val)=z := by
      rw [Finset.sum_coe_sort c.support (fun a : E => c a • a)]
      exact hs
    have hw : (∑ i : c.support, c i.val)=1 := by
      calc
        _ = ∑ i : c.support, c i.val*S.unit i.val := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [S.unit_states i.val (hc i.property),mul_one]
        _ = S.unit (∑ i : c.support, c i.val • i.val) := by
          simp only [map_sum,map_smul,smul_eq_mul]
        _ = 1 := by rw [he]; exact hz.2
    have hh : z ∈ convexHull ℝ S.states := mem_convexHull_of_exists_fintype
      (fun i : c.support => c i.val) (fun i : c.support => i.val)
      (fun i => hc0 i.val) hw (fun i => hc i.property) he
    rw [S.convex.convexHull_eq] at hh
    exact hh
  · intro z hz
    exact ⟨PointedCone.subset_span hz,S.unit_states z hz⟩
end NormalizedSystem

section Classical
variable (e : G ≃ₗ[ℝ] (M → ℝ))

def classicalStates : Set G := {g | (∀ i, 0 ≤ e g i) ∧ (∑ i, e g i)=1}
def classicalEffects : Set (G →ₗ[ℝ] ℝ) :=
  {q | ∀ g ∈ classicalStates e, 0 ≤ q g ∧ q g ≤ 1}

/-- Exactly the kinematic clauses of finite GPT classicality on independently
named raw preparation/effect sets. Standard composition is represented below
by the actual tensor carrier and its two independent positivity laws. -/
structure ClassicalKinematics where
  states : Set G
  effects : Set (G →ₗ[ℝ] ℝ)
  state_simplex : states=classicalStates e
  effect_hypercube : effects=classicalEffects e

def canonicalKinematics : ClassicalKinematics e :=
  ⟨classicalStates e,classicalEffects e,rfl,rfl⟩
def delta (i : M) : G := e.symm (Pi.single i 1)
def epsilon (i : M) : G →ₗ[ℝ] ℝ := (LinearMap.proj i).comp e.toLinearMap

theorem delta_coordinates (i : M) : e (delta e i) = Pi.single i 1 := e.apply_symm_apply _
theorem delta_state (i : M) : delta e i ∈ classicalStates e := by
  constructor
  · intro j
    rw [delta_coordinates]
    by_cases h : j=i <;> simp [Pi.single_apply,h,eq_comm]
  · rw [delta_coordinates]
    exact Fintype.sum_pi_single' i 1

/-- Raw identity resolution in the original G, not just its coordinate space. -/
theorem classical_identity (g : G) : (∑ i, e g i • delta e i)=g := by
  apply e.injective
  rw [map_sum]
  simp_rw [map_smul,delta_coordinates]
  ext j
  simp [Pi.single_apply]

def classicalCone : PointedCone ℝ G := PointedCone.span ℝ (classicalStates e)
theorem classical_positive_iff (g : G) : g ∈ classicalCone e ↔ ∀ i, 0 ≤ e g i := by
  constructor
  · intro hg
    refine Submodule.span_induction (p := fun g _ => ∀ i, 0 ≤ e g i) ?_ ?_ ?_ ?_ hg
    · intro g hg; exact hg.1
    · intro i; simp only [map_zero,Pi.zero_apply,le_refl]
    · intro g h _hg _hh ig ih i
      rw [map_add]
      exact add_nonneg (ig i) (ih i)
    · intro r g _hg ig i
      change 0 ≤ e (r.val • g) i
      rw [map_smul]
      exact mul_nonneg r.property (ig i)
  · intro hg
    rw [← classical_identity e g]
    apply (classicalCone e).sum_mem
    intro i _hi
    exact PointedCone.smul_mem _ (hg i) (PointedCone.subset_span (delta_state e i))

theorem atomic_pairing (i j : M) : epsilon e j (delta e i)=if i=j then 1 else 0 := by
  change e (delta e i) j = _
  rw [delta_coordinates]
  simp [Pi.single_apply,eq_comm]

theorem raw_effect_expansion (q : G →ₗ[ℝ] ℝ) (g : G) :
    q g = ∑ i, e g i*q (delta e i) := by
  conv_lhs => rw [← classical_identity e g]
  simp only [map_sum,map_smul,smul_eq_mul]

/-- Every physical normalized classical effect is exactly a hypercube vector,
and every such vector acts lawfully on the entire original simplex. -/
theorem effect_iff_hypercube (q : G →ₗ[ℝ] ℝ) : q ∈ classicalEffects e ↔
    ∀ i, 0 ≤ q (delta e i) ∧ q (delta e i) ≤ 1 := by
  constructor
  · intro h i
    exact h _ (delta_state e i)
  · intro h g hg
    rw [raw_effect_expansion e q g]
    constructor
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hg.1 i) (h i).1)
    · calc
        _ ≤ ∑ i, e g i*1 := Finset.sum_le_sum
          (fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hg.1 i))
        _ = 1 := by simpa only [mul_one] using hg.2

theorem epsilon_legal (i : M) : epsilon e i ∈ classicalEffects e := by
  rw [effect_iff_hypercube]
  intro j
  rw [atomic_pairing]
  split_ifs <;> norm_num

def effectOf (c : ClassicalEffect M) : G →ₗ[ℝ] ℝ := ∑ i, c.value i • epsilon e i
theorem effectOf_delta (c : ClassicalEffect M) (i : M) : effectOf e c (delta e i)=c.value i := by
  change (∑ j, c.value j • epsilon e j) (delta e i)=_
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,atomic_pairing]
  simp
theorem effectOf_legal (c : ClassicalEffect M) : effectOf e c ∈ classicalEffects e := by
  rw [effect_iff_hypercube]
  intro i
  rw [effectOf_delta]
  exact c.bounds i

def stateOf (p : ClassicalState M) : G := e.symm p.weight
theorem stateOf_legal (p : ClassicalState M) : stateOf e p ∈ classicalStates e := by
  change (∀ i, 0 ≤ e (e.symm p.weight) i) ∧ (∑ i, e (e.symm p.weight) i)=1
  rw [e.apply_symm_apply]
  exact ⟨p.nonnegative,p.normalized⟩
def toClassicalState (g : G) (hg : g ∈ classicalStates e) : ClassicalState M :=
  ⟨e g,hg.1,hg.2⟩
def toClassicalEffect (q : G →ₗ[ℝ] ℝ) (hq : q ∈ classicalEffects e) : ClassicalEffect M :=
  ⟨fun i => q (delta e i),(effect_iff_hypercube e q).mp hq⟩
theorem state_coverage (g : G) (hg : g ∈ classicalStates e) :
    stateOf e (toClassicalState e g hg)=g := e.symm_apply_apply g
theorem effect_coverage (q : G →ₗ[ℝ] ℝ) (hq : q ∈ classicalEffects e) :
    effectOf e (toClassicalEffect e q hq)=q := by
  ext g
  change (∑ i, q (delta e i) • epsilon e i) g=q g
  rw [raw_effect_expansion e q g]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,epsilon,
    LinearMap.comp_apply,LinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro i _hi
  exact mul_comm _ _

def discardCoordinates : ClassicalEffect M where
  value := fun _ => 1
  bounds := by intro i; norm_num
def classicalUnit : G →ₗ[ℝ] ℝ := effectOf e (discardCoordinates (M := M))
theorem classicalUnit_delta (i : M) : classicalUnit e (delta e i)=1 :=
  effectOf_delta e (discardCoordinates (M := M)) i
theorem classicalUnit_legal : classicalUnit e ∈ classicalEffects e :=
  effectOf_legal e (discardCoordinates (M := M))
theorem classicalUnit_apply (g : G) : classicalUnit e g=∑ i, e g i := by
  rw [raw_effect_expansion e]
  simp only [classicalUnit_delta,mul_one]
end Classical

section Wire
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (e : G ≃ₗ[ℝ] (M → ℝ))

/-- Actual standard classical composition on the same original G. The
equivalence is a library-constructed tensor/Pi isomorphism, not a model field. -/
def blocks : (E ⊗[ℝ] G) ≃ₗ[ℝ] (M → E) :=
  (TensorProduct.congr (LinearEquiv.refl ℝ E) e).trans
    (TensorProduct.piScalarRight ℝ ℝ E M)

theorem blocks_tmul (a : E) (g : G) (i : M) : blocks e (a ⊗ₜ[ℝ] g) i=e g i • a := by
  simp only [blocks,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]

theorem blocks_symm_single (a : E) (i : M) :
    (blocks e).symm (Pi.single i a)=a ⊗ₜ[ℝ] delta e i := by
  apply (blocks e).injective
  rw [(blocks e).apply_symm_apply]
  ext j
  rw [blocks_tmul,delta_coordinates]
  by_cases h : j=i <;> simp [Pi.single_apply,h,eq_comm]

theorem tensor_atomic_resolution (z : E ⊗[ℝ] G) :
    (∑ i, blocks e z i ⊗ₜ[ℝ] delta e i)=z := by
  calc
    _ = (blocks e).symm (∑ i, Pi.single i (blocks e z i)) := by
      rw [map_sum]
      simp_rw [blocks_symm_single]
    _ = z := by rw [atomic_identity,(blocks e).symm_apply_apply]

def rawReadout (q : G →ₗ[ℝ] ℝ) : (E ⊗[ℝ] G) →ₗ[ℝ] E :=
  (TensorProduct.rid ℝ E).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : E →ₗ[ℝ] E) q)
theorem rawReadout_tmul (q : G →ₗ[ℝ] ℝ) (a : E) (g : G) :
    rawReadout q (a ⊗ₜ[ℝ] g)=q g • a := by
  change (TensorProduct.rid ℝ E) (a ⊗ₜ[ℝ] q g)=q g • a
  exact TensorProduct.rid_tmul a (q g)

/-- The coordinate selector is the ACTUAL standard tensor effect id tensor
epsilon. This identity is proved before any positivity premise is used. -/
theorem atomic_readout_dictionary (z : E ⊗[ℝ] G) (i : M) :
    rawReadout (epsilon e i) z=blocks e z i := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearEquiv.map_zero,Pi.zero_apply]
  | tmul a g =>
    rw [rawReadout_tmul,blocks_tmul]
    rfl
  | add z z' ih ih' => simp only [map_add,LinearEquiv.map_add,Pi.add_apply,ih,ih']

/-- These are exactly positivity of product preparations and positive atomic
G effects under standard composition. Pointwise block positivity is proved. -/
structure WireCone (C : PointedCone ℝ E) where
  cone : PointedCone ℝ (E ⊗[ℝ] G)
  prepare_positive : ∀ a ∈ C, ∀ g ∈ classicalCone e, a ⊗ₜ[ℝ] g ∈ cone
  atomic_effect_positive : ∀ z ∈ cone, ∀ i, rawReadout (epsilon e i) z ∈ C

theorem wire_positive_iff (C : PointedCone ℝ E) (W : WireCone e C) (z : E ⊗[ℝ] G) :
    z ∈ W.cone ↔ ∀ i, blocks e z i ∈ C := by
  constructor
  · intro hz i
    rw [← atomic_readout_dictionary]
    exact W.atomic_effect_positive z hz i
  · intro h
    rw [← tensor_atomic_resolution e z]
    apply W.cone.sum_mem
    intro i _hi
    apply W.prepare_positive _ (h i) (delta e i)
    exact PointedCone.subset_span (delta_state e i)

theorem standard_composition_cone_unique (C : PointedCone ℝ E) (W W' : WireCone e C) :
    W.cone=W'.cone := by
  ext z
  exact (wire_positive_iff e C W z).trans (wire_positive_iff e C W' z).symm

/-- An actual standard-composition cone exists on every matter cone. This
control is not substituted for an arbitrary supplied physical wire cone. -/
def pointCone (C : PointedCone ℝ E) : PointedCone ℝ (M → E) where
  carrier := {f | ∀ i, f i ∈ C}
  zero_mem' := by intro i; exact C.zero_mem
  add_mem' := by intro f g hf hg i; exact C.add_mem (hf i) (hg i)
  smul_mem' := by intro r f hf i; exact Submodule.smul_mem C r (hf i)

def standardWireCone (C : PointedCone ℝ E) : WireCone e C where
  cone := PointedCone.comap (blocks e).toLinearMap (pointCone (M := M) C)
  prepare_positive := by
    intro a ha g hg
    change ∀ i, blocks e (a ⊗ₜ[ℝ] g) i ∈ C
    intro i
    rw [blocks_tmul]
    exact PointedCone.smul_mem C ((classical_positive_iff e g).mp hg i) ha
  atomic_effect_positive := by
    intro z hz i
    rw [atomic_readout_dictionary]
    exact hz i

def wireDiscard (u : E →ₗ[ℝ] ℝ) : (E ⊗[ℝ] G) →ₗ[ℝ] ℝ :=
  ∑ i, u.comp ((LinearMap.proj i).comp (blocks e).toLinearMap)
theorem wireDiscard_apply (u : E →ₗ[ℝ] ℝ) (z : E ⊗[ℝ] G) :
    wireDiscard e u z=∑ i, u (blocks e z i) := by
  simp only [wireDiscard,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rfl
theorem wireDiscard_tmul (u : E →ₗ[ℝ] ℝ) (a : E) (g : G) :
    wireDiscard e u (a ⊗ₜ[ℝ] g)=u a*(∑ i, e g i) := by
  rw [wireDiscard_apply]
  simp_rw [blocks_tmul,map_smul,smul_eq_mul]
  rw [← Finset.sum_mul,mul_comm]

/-- An independently declared physical product discard equals this constructed
unit by tensor extensionality. No reached-word normalization is assumed. -/
theorem physical_discard_unique (u : E →ₗ[ℝ] ℝ) (d : (E ⊗[ℝ] G) →ₗ[ℝ] ℝ)
    (h : ∀ a g, d (a ⊗ₜ[ℝ] g)=u a*(∑ i, e g i)) : d=wireDiscard e u := by
  apply TensorProduct.ext'
  intro a g
  exact (h a g).trans (wireDiscard_tmul e u a g).symm

theorem rawReadout_dictionary (q : G →ₗ[ℝ] ℝ) (z : E ⊗[ℝ] G) :
    rawReadout q z=classicalReadout (fun i => q (delta e i)) (blocks e z) := by
  calc
    _ = rawReadout q (∑ i, blocks e z i ⊗ₜ[ℝ] delta e i) := by
      rw [tensor_atomic_resolution]
    _ = _ := by
      rw [map_sum]
      simp_rw [rawReadout_tmul]
      rfl

def conjugate (T : (E ⊗[ℝ] G) →ₗ[ℝ] (E ⊗[ℝ] G)) : (M → E) →ₗ[ℝ] (M → E) :=
  (blocks e).toLinearMap.comp (T.comp (blocks e).symm.toLinearMap)
theorem conjugate_dictionary (T : (E ⊗[ℝ] G) →ₗ[ℝ] (E ⊗[ℝ] G)) (z : E ⊗[ℝ] G) :
    conjugate e T (blocks e z)=blocks e (T z) := by
  change blocks e (T ((blocks e).symm (blocks e z)))=_
  rw [(blocks e).symm_apply_apply]

/-- An actual primitive is positive and preserves its independently physical
product unit. There is no field about a second matter system or SEP. -/
structure RawInteraction (C : PointedCone ℝ E) (u : E →ₗ[ℝ] ℝ) (W : WireCone e C) where
  operation : (E ⊗[ℝ] G) →ₗ[ℝ] (E ⊗[ℝ] G)
  positive : ∀ z ∈ W.cone, operation z ∈ W.cone
  discard_preserving : ∀ z, wireDiscard e u (operation z)=wireDiscard e u z

def identityInteraction (C : PointedCone ℝ E) (u : E →ₗ[ℝ] ℝ) (W : WireCone e C) :
    RawInteraction e C u W where
  operation := LinearMap.id
  positive := fun _ hz => hz
  discard_preserving := fun _ => rfl

/-- Supply the ACTUAL primitive physical unit and its product law; uniqueness
derives the unit used in the translated core. This is a primitive-only bridge. -/
def interactionOfPhysicalUnit (C : PointedCone ℝ E) (u : E →ₗ[ℝ] ℝ) (W : WireCone e C)
    (d : (E ⊗[ℝ] G) →ₗ[ℝ] ℝ)
    (hd : ∀ a g, d (a ⊗ₜ[ℝ] g)=u a*(∑ i, e g i))
    (T : (E ⊗[ℝ] G) →ₗ[ℝ] (E ⊗[ℝ] G))
    (hT : ∀ z ∈ W.cone, T z ∈ W.cone) (hunit : ∀ z, d (T z)=d z) :
    RawInteraction e C u W where
  operation := T
  positive := hT
  discard_preserving := by
    intro z
    rw [← physical_discard_unique e u d hd]
    exact hunit z

def translateInteraction (C : PointedCone ℝ E) (u : E →ₗ[ℝ] ℝ) (W : WireCone e C)
    (L : RawInteraction e C u W) : Interaction C u M where
  operation := conjugate e L.operation
  positive := by
    intro f hf
    have hp : (blocks e).symm f ∈ W.cone := (wire_positive_iff e C W _).mpr (by
      rw [(blocks e).apply_symm_apply]
      exact hf)
    exact (wire_positive_iff e C W _).mp (L.positive _ hp)
  discard_preserving := by
    intro f
    have h := L.discard_preserving ((blocks e).symm f)
    rw [wireDiscard_apply,wireDiscard_apply,(blocks e).apply_symm_apply] at h
    exact h
end Wire

section Spectators
variable (e : G ≃ₗ[ℝ] (M → ℝ)) (product : A →ₗ[ℝ] B →ₗ[ℝ] V)

def attachLeft (b : B) : (A ⊗[ℝ] G) →ₗ[ℝ] (V ⊗[ℝ] G) :=
  TensorProduct.map (product.flip b) (LinearMap.id : G →ₗ[ℝ] G)
def attachRight (a : A) : (B ⊗[ℝ] G) →ₗ[ℝ] (V ⊗[ℝ] G) :=
  TensorProduct.map (product a) (LinearMap.id : G →ₗ[ℝ] G)

theorem blocks_attachLeft (b : B) (z : A ⊗[ℝ] G) (i : M) :
    blocks e (attachLeft product b z) i=product (blocks e z i) b := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearEquiv.map_zero,Pi.zero_apply,LinearMap.zero_apply]
  | tmul a g =>
    change blocks e (TensorProduct.map (product.flip b) LinearMap.id (a ⊗ₜ[ℝ] g)) i=_
    rw [TensorProduct.map_tmul,LinearMap.id_apply,blocks_tmul,blocks_tmul,
      map_smul,LinearMap.smul_apply]
    rfl
  | add z z' ih ih' =>
    simp only [map_add,LinearEquiv.map_add,Pi.add_apply,LinearMap.add_apply,ih,ih']

theorem blocks_attachRight (a : A) (z : B ⊗[ℝ] G) (i : M) :
    blocks e (attachRight product a z) i=product a (blocks e z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearEquiv.map_zero,Pi.zero_apply]
  | tmul b g =>
    change blocks e (TensorProduct.map (product a) LinearMap.id (b ⊗ₜ[ℝ] g)) i=_
    rw [TensorProduct.map_tmul,LinearMap.id_apply,blocks_tmul,blocks_tmul,map_smul]
  | add z z' ih ih' =>
    simp only [map_add,LinearEquiv.map_add,Pi.add_apply,ih,ih']

variable (SA : NormalizedSystem A) (SB : NormalizedSystem B) (SV : NormalizedSystem V)
variable (WA : WireCone e SA.cone) (WB : WireCone e SB.cone) (WV : WireCone e SV.cone)

/-- Raw monoidal spectator coherence on independently prepared AG and B.
This primitive wiring law neither mentions SEP nor quantifies final words. -/
structure RawAG where
  primitive : RawInteraction e SA.cone SA.unit WA
  joint : RawInteraction e SV.cone SV.unit WV
  spectator : ∀ (z : A ⊗[ℝ] G) (b : B),
    joint.operation (attachLeft product b z)=attachLeft product b (primitive.operation z)
structure RawBG where
  primitive : RawInteraction e SB.cone SB.unit WB
  joint : RawInteraction e SV.cone SV.unit WV
  spectator : ∀ (a : A) (z : B ⊗[ℝ] G),
    joint.operation (attachRight product a z)=attachRight product a (primitive.operation z)

def translateAG (L : RawAG e product SA SV WA WV) :
    GPTInteractionA SA.cone SA.unit product M where
  primitive := translateInteraction e SA.cone SA.unit WA L.primitive
  jointOperation := conjugate e L.joint.operation
  spectator_rule := by
    intro f b i
    have he : (blocks e).symm (fun j => product (f j) b)=
        attachLeft product b ((blocks e).symm f) := by
      apply (blocks e).injective
      rw [(blocks e).apply_symm_apply]
      funext j
      rw [blocks_attachLeft,(blocks e).apply_symm_apply]
    change blocks e (L.joint.operation ((blocks e).symm (fun j => product (f j) b))) i=
      product (blocks e (L.primitive.operation ((blocks e).symm f)) i) b
    rw [he,L.spectator,blocks_attachLeft]

def translateBG (L : RawBG e product SB SV WB WV) :
    GPTInteractionB SB.cone SB.unit product M where
  primitive := translateInteraction e SB.cone SB.unit WB L.primitive
  jointOperation := conjugate e L.joint.operation
  spectator_rule := by
    intro a f i
    have he : (blocks e).symm (fun j => product a (f j))=
        attachRight product a ((blocks e).symm f) := by
      apply (blocks e).injective
      rw [(blocks e).apply_symm_apply]
      funext j
      rw [blocks_attachRight,(blocks e).apply_symm_apply]
    change blocks e (L.joint.operation ((blocks e).symm (fun j => product a (f j)))) i=
      product a (blocks e (L.primitive.operation ((blocks e).symm f)) i)
    rw [he,L.spectator,blocks_attachRight]

inductive RawLetter where
  | ag : RawAG e product SA SV WA WV → RawLetter
  | bg : RawBG e product SB SV WB WV → RawLetter

def translateLetter : RawLetter e product SA SB SV WA WB WV →
    GPTLetter SA.cone SB.cone SA.unit SB.unit product M
  | .ag L => .ag (translateAG e product SA SV WA WV L)
  | .bg L => .bg (translateBG e product SB SV WB WV L)
def rawStep : RawLetter e product SA SB SV WA WB WV →
    (V ⊗[ℝ] G) →ₗ[ℝ] (V ⊗[ℝ] G)
  | .ag L => L.joint.operation
  | .bg L => L.joint.operation
def rawRun (word : List (RawLetter e product SA SB SV WA WB WV)) (z : V ⊗[ℝ] G) : V ⊗[ℝ] G :=
  word.foldl (fun z l => rawStep e product SA SB SV WA WB WV l z) z

theorem step_dictionary (l : RawLetter e product SA SB SV WA WB WV) (z : V ⊗[ℝ] G) :
    blocks e (rawStep e product SA SB SV WA WB WV l z)=
      actualStep SA.cone SB.cone SA.unit SB.unit product
        (translateLetter e product SA SB SV WA WB WV l) (blocks e z) := by
  cases l with
  | ag L => exact (conjugate_dictionary e L.joint.operation z).symm
  | bg L => exact (conjugate_dictionary e L.joint.operation z).symm

/-- Actual raw chronological computation, not a supplied circuit-return field. -/
theorem run_dictionary (word : List (RawLetter e product SA SB SV WA WB WV)) :
    ∀ z : V ⊗[ℝ] G,
    blocks e (rawRun e product SA SB SV WA WB WV word z)=
      actualRun SA.cone SB.cone SA.unit SB.unit product
        (word.map (translateLetter e product SA SB SV WA WB WV)) (blocks e z) := by
  induction word with
  | nil => intro z; rfl
  | cons l word ih =>
    intro z
    change blocks e (rawRun e product SA SB SV WA WB WV word
      (rawStep e product SA SB SV WA WB WV l z))=
      actualRun SA.cone SB.cone SA.unit SB.unit product
        (word.map (translateLetter e product SA SB SV WA WB WV))
        (actualStep SA.cone SB.cone SA.unit SB.unit product
          (translateLetter e product SA SB SV WA WB WV l) (blocks e z))
    rw [ih,step_dictionary]

theorem raw_run_positive (word : List (RawLetter e product SA SB SV WA WB WV)) :
    ∀ z ∈ WV.cone, rawRun e product SA SB SV WA WB WV word z ∈ WV.cone := by
  induction word with
  | nil => intro z hz; exact hz
  | cons l word ih =>
    intro z hz
    apply ih
    cases l with
    | ag L => exact L.joint.positive z hz
    | bg L => exact L.joint.positive z hz
end Spectators

section Return
variable (e : G ≃ₗ[ℝ] (M → ℝ))
variable (SA : NormalizedSystem A) (SB : NormalizedSystem B) (SV : NormalizedSystem V)
variable (product : A →ₗ[ℝ] B →ₗ[ℝ] V)
variable (factor : ∀ a b, SV.unit (product a b)=SA.unit a*SB.unit b)
variable (products_valid : ∀ a ∈ SA.states, ∀ b ∈ SB.states, product a b ∈ SV.states)
variable (WA : WireCone e SA.cone) (WB : WireCone e SB.cone) (WV : WireCone e SV.cone)

def FrameworkSeparable : Set V := convexHull ℝ (Set.image2 (fun a b => product a b) SA.states SB.states)
def FrameworkEntangled (z : V) : Prop := z ∈ SV.states ∧ z ∉ FrameworkSeparable SA SB product

theorem separability_dictionary : FrameworkSeparable SA SB product =
    convexHull ℝ (NormalizedGPTBridge.NormalizedProducts SA.cone SB.cone SA.unit SB.unit product) := by
  delta FrameworkSeparable NormalizedGPTBridge.NormalizedProducts
  rw [SA.base_eq,SB.base_eq]

include products_valid in
theorem separable_is_physical : FrameworkSeparable SA SB product ⊆ SV.states := by
  apply convexHull_min _ SV.convex
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact products_valid a ha b hb

/-- Preparation and the actual physical final G effect commute with the
derived representation for every raw finite local word. -/
theorem operational_return_dictionary
    (word : List (RawLetter e product SA SB SV WA WB WV)) (rho : V) (g : G)
    (q : G →ₗ[ℝ] ℝ) :
    rawReadout q (rawRun e product SA SB SV WA WB WV word (rho ⊗ₜ[ℝ] g))=
      classicalReadout (fun i => q (delta e i))
        (actualRun SA.cone SB.cone SA.unit SB.unit product
          (word.map (translateLetter e product SA SB SV WA WB WV)) (fun i => e g i • rho)) := by
  have hi : blocks e (rho ⊗ₜ[ℝ] g)=(fun i => e g i • rho) := by
    funext i
    exact blocks_tmul e rho g i
  rw [rawReadout_dictionary e,run_dictionary,hi]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

theorem operational_discard_dictionary
    (word : List (RawLetter e product SA SB SV WA WB WV)) (rho : V) (g : G) :
    rawReadout (classicalUnit e) (rawRun e product SA SB SV WA WB WV word (rho ⊗ₜ[ℝ] g))=
      ∑ i, actualRun SA.cone SB.cone SA.unit SB.unit product
        (word.map (translateLetter e product SA SB SV WA WB WV)) (fun i => e g i • rho) i := by
  rw [operational_return_dictionary]
  change (∑ i, classicalUnit e (delta e i) • _)=_
  simp only [classicalUnit_delta,one_smul]

include factor products_valid in
/-- Universal finite normalized GPT exclusion on the ORIGINAL raw carriers.
The states, positive cones, effects and monoidal primitive laws pay all core
and normalization inputs. No desired SEP/Ent/channel return is a field. -/
theorem finite_gpt_classical_discard
    (word : List (RawLetter e product SA SB SV WA WB WV))
    (rho : V) (hr : rho ∈ FrameworkSeparable SA SB product)
    (g : G) (hg : g ∈ classicalStates e) :
    let output := rawReadout (classicalUnit e)
      (rawRun e product SA SB SV WA WB WV word (rho ⊗ₜ[ℝ] g))
    output ∈ SV.states ∧ SV.unit output=1 ∧ output ∈ FrameworkSeparable SA SB product ∧
      ¬ FrameworkEntangled SA SB SV product output := by
  have hc : rho ∈ convexHull ℝ
      (NormalizedGPTBridge.NormalizedProducts SA.cone SB.cone SA.unit SB.unit product) := by
    rw [← separability_dictionary SA SB product]
    exact hr
  have h := NormalizedGPTBridge.normalized_actual_word SA.cone SB.cone SA.unit SB.unit product SV.unit
    SA.faithful SB.faithful factor
    (word.map (translateLetter e product SA SB SV WA WB WV)) rho hc (toClassicalState e g hg)
  dsimp only at h
  have hd := operational_discard_dictionary e SA SB SV product WA WB WV word rho g
  change rawReadout (classicalUnit e) _ = ∑ i, actualRun SA.cone SB.cone SA.unit SB.unit product
    (word.map (translateLetter e product SA SB SV WA WB WV))
      (fun j => (toClassicalState e g hg).weight j • rho) i at hd
  rw [← hd] at h
  have hs : rawReadout (classicalUnit e)
      (rawRun e product SA SB SV WA WB WV word (rho ⊗ₜ[ℝ] g)) ∈ FrameworkSeparable SA SB product := by
    rw [separability_dictionary SA SB product]
    exact h.2
  exact ⟨separable_is_physical SA SB SV product products_valid hs,h.1,hs,fun he => he.2 hs⟩

include factor products_valid in
/-- Final physical postselection is also transported. Zero events are the
zero vector; normalization is asserted only for strictly positive probability. -/
theorem finite_gpt_classical_postselection
    (word : List (RawLetter e product SA SB SV WA WB WV))
    (rho : V) (hr : rho ∈ FrameworkSeparable SA SB product)
    (g : G) (hg : g ∈ classicalStates e)
    (q : G →ₗ[ℝ] ℝ) (hq : q ∈ classicalEffects e) :
    let selected := rawReadout q (rawRun e product SA SB SV WA WB WV word (rho ⊗ₜ[ℝ] g))
    0 ≤ SV.unit selected ∧ SV.unit selected ≤ 1 ∧ (SV.unit selected=0 → selected=0) ∧
      (0 < SV.unit selected →
        let normalized := (SV.unit selected)⁻¹ • selected
        normalized ∈ SV.states ∧ SV.unit normalized=1 ∧
        normalized ∈ FrameworkSeparable SA SB product ∧
        ¬ FrameworkEntangled SA SB SV product normalized) := by
  have hc : rho ∈ convexHull ℝ
      (NormalizedGPTBridge.NormalizedProducts SA.cone SB.cone SA.unit SB.unit product) := by
    rw [← separability_dictionary SA SB product]
    exact hr
  have h := NormalizedGPTBridge.normalized_actual_postselection
    SA.cone SB.cone SA.unit SB.unit product SV.unit SA.faithful SB.faithful factor
    (word.map (translateLetter e product SA SB SV WA WB WV)) rho hc
    (toClassicalState e g hg) (toClassicalEffect e q hq)
  dsimp only at h
  have hd := operational_return_dictionary e SA SB SV product WA WB WV word rho g q
  change rawReadout q _ = classicalReadout (toClassicalEffect e q hq).value
    (actualRun SA.cone SB.cone SA.unit SB.unit product
      (word.map (translateLetter e product SA SB SV WA WB WV))
      (fun j => (toClassicalState e g hg).weight j • rho)) at hd
  rw [← hd] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro hp
  have hn := h.2.2.2 hp
  have hs : (SV.unit (rawReadout q (rawRun e product SA SB SV WA WB WV word
      (rho ⊗ₜ[ℝ] g))))⁻¹ • rawReadout q (rawRun e product SA SB SV WA WB WV word
      (rho ⊗ₜ[ℝ] g)) ∈ FrameworkSeparable SA SB product := by
    rw [separability_dictionary SA SB product]
    exact hn.2
  exact ⟨separable_is_physical SA SB SV product products_valid hs,hn.1,hs,fun he => he.2 hs⟩

include factor products_valid in
/-- Original named preparation/effect spaces are admitted through the actual
classicality equations, not silently replaced by a convenient subfamily. -/
theorem matched_finite_gpt_classical_exclusion
    (K : ClassicalKinematics e)
    (word : List (RawLetter e product SA SB SV WA WB WV))
    (rho : V) (hr : rho ∈ FrameworkSeparable SA SB product)
    (g : G) (hg : g ∈ K.states) :
    let output := rawReadout (classicalUnit e)
      (rawRun e product SA SB SV WA WB WV word (rho ⊗ₜ[ℝ] g))
    output ∈ SV.states ∧ SV.unit output=1 ∧ output ∈ FrameworkSeparable SA SB product ∧
      ¬ FrameworkEntangled SA SB SV product output := by
  have hg' : g ∈ classicalStates e := by rw [← K.state_simplex]; exact hg
  exact finite_gpt_classical_discard e SA SB SV product factor products_valid WA WB WV word rho hr g hg'

include factor products_valid in
theorem matched_finite_gpt_classical_postselection
    (K : ClassicalKinematics e)
    (word : List (RawLetter e product SA SB SV WA WB WV))
    (rho : V) (hr : rho ∈ FrameworkSeparable SA SB product)
    (g : G) (hg : g ∈ K.states) (q : G →ₗ[ℝ] ℝ) (hq : q ∈ K.effects) :
    let selected := rawReadout q (rawRun e product SA SB SV WA WB WV word (rho ⊗ₜ[ℝ] g))
    0 ≤ SV.unit selected ∧ SV.unit selected ≤ 1 ∧ (SV.unit selected=0 → selected=0) ∧
      (0 < SV.unit selected →
        let normalized := (SV.unit selected)⁻¹ • selected
        normalized ∈ SV.states ∧ SV.unit normalized=1 ∧
        normalized ∈ FrameworkSeparable SA SB product ∧
        ¬ FrameworkEntangled SA SB SV product normalized) := by
  have hg' : g ∈ classicalStates e := by rw [← K.state_simplex]; exact hg
  have hq' : q ∈ classicalEffects e := by rw [← K.effect_hypercube]; exact hq
  exact finite_gpt_classical_postselection e SA SB SV product factor products_valid WA WB WV
    word rho hr g hg' q hq'

end Return
end SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary

#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.NormalizedSystem.faithful
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.NormalizedSystem.base_eq
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.classical_identity
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.classical_positive_iff
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.effect_iff_hypercube
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.epsilon_legal
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.state_coverage
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.effect_coverage
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.classicalUnit_legal
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.blocks_tmul
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.blocks_symm_single
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.tensor_atomic_resolution
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.atomic_readout_dictionary
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.wire_positive_iff
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.standard_composition_cone_unique
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.standardWireCone
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.physical_discard_unique
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.rawReadout_dictionary
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.interactionOfPhysicalUnit
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.translateInteraction
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.blocks_attachLeft
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.blocks_attachRight
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.translateAG
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.translateBG
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.run_dictionary
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.raw_run_positive
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.separability_dictionary
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.operational_return_dictionary
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.operational_discard_dictionary
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.finite_gpt_classical_discard
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.finite_gpt_classical_postselection
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.matched_finite_gpt_classical_exclusion
#print axioms SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary.matched_finite_gpt_classical_postselection
