import SixBirdsQGGR.Operational.L0.ScalarTests
import SixBirdsQGGR.Operational.HistoryBlochCone

/-! The finite-dimensional ordered operational object and its effect maps are
constructed from native scalar event probabilities. No spin factor, matrix PSD
or represented-image membership defines admission. Geometry recognition follows
from checked all-word and preparation theorems. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Operational.History.NativeCone
open Process

def cone : PointedCone ℝ Data where
  carrier := {s | Positive s}
  zero_mem' := positive_zero
  add_mem' := fun hs ht => positive_add _ _ hs ht
  smul_mem' := fun a s hs => positive_smul a.val a.property s hs

theorem cone_membership (s : Data) : s ∈ cone ↔ Positive s := Iff.rfl

theorem cone_salient : cone.toConvexCone.Salient := by
  intro s hs hn hneg
  exact hn (positive_pointed s hs hneg)

def nativeOrder : PartialOrder Data := cone.toConvexCone.toPartialOrder
  cone.pointed_toConvexCone cone_salient

theorem native_order_rule (s t : Data) : @LE.le Data nativeOrder.toLE s t ↔ Positive (t-s) := Iff.rfl

theorem native_order_translation (s t u : Data) :
    @LE.le Data nativeOrder.toLE s t → @LE.le Data nativeOrder.toLE (s+u) (t+u) := by
  change Positive (t-s) → Positive (t+u-(s+u))
  intro h
  simpa only [add_sub_add_right_eq_sub] using h

theorem native_order_smul (r : ℝ) (hr : 0 ≤ r) (s t : Data) :
    @LE.le Data nativeOrder.toLE s t → @LE.le Data nativeOrder.toLE (r • s) (r • t) := by
  change Positive (t-s) → Positive (r • t-r • s)
  intro h
  rw [← smul_sub]
  exact positive_smul r hr _ h

theorem finite_real_dimension : Module.finrank ℝ Data = 4 := by
  simp [Data,Module.finrank_prod]

def massFunctional : Data →ₗ[ℝ] ℝ where
  toFun := mass
  map_add' := mass_add
  map_smul' := mass_smul

def effect (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P) (o : Qubit) : Data →ₗ[ℝ] ℝ where
  toFun s := probability s P w o
  map_add' s t := probability_add s t P w o
  map_smul' r s := probability_smul r s P w o

theorem effect_nonnegative (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P)
    (o : Qubit) (s : Data) (hs : s ∈ cone) : 0 ≤ effect P w o s := hs P w o

/-- The native cone generates the entire four-dimensional vector space;
this is not a positivity rule imposed only on an isolated preparation list. -/
theorem cone_generating (s : Data) :
    ∃ p q : Data,p ∈ cone ∧ q ∈ cone ∧ s = p-q := by
  let a := Complex.normSq s.2
  let r := |s.1 0| + |s.1 1| + a + 1
  let q : Data := (fun _ => r,0)
  have ha : 0 ≤ a := Complex.normSq_nonneg _
  have hr : 0 ≤ r := by dsimp [r];positivity
  have h0 : a+1 ≤ s.1 0+r := by
    dsimp [r]
    linarith [neg_abs_le (s.1 0),abs_nonneg (s.1 1)]
  have h1 : a+1 ≤ s.1 1+r := by
    dsimp [r]
    linarith [neg_abs_le (s.1 1),abs_nonneg (s.1 0)]
  have hp0 : 0 ≤ s.1 0+r := by linarith
  have hp1 : 0 ≤ s.1 1+r := by linarith
  have hprod : a ≤ (s.1 0+r)*(s.1 1+r) := by
    have hm := mul_le_mul h0 h1 (show 0 ≤ a+1 by linarith) hp0
    nlinarith [sq_nonneg a]
  have hq : Positive q := by
    apply (Wiring.positive_scalar_iff _).mpr
    change 0 ≤ r ∧ 0 ≤ r ∧ Complex.normSq 0 ≤ r*r
    simpa using And.intro hr (And.intro hr (mul_self_nonneg r))
  have hp : Positive (s+q) := by
    apply (Wiring.positive_scalar_iff _).mpr
    change 0 ≤ s.1 0+r ∧ 0 ≤ s.1 1+r ∧ Complex.normSq (s.2+0) ≤ (s.1 0+r)*(s.1 1+r)
    simpa only [add_zero] using And.intro hp0 (And.intro hp1 hprod)
  refine ⟨s+q,q,hp,hq,?_⟩
  abel

theorem normalized_cone_recognition (s : Data) (hn : History.Normalized s) :
    s ∈ cone ↔ Wiring.blochX s ^ 2 + Wiring.blochY s ^ 2 + Wiring.blochZ s ^ 2 ≤ 1 :=
  Wiring.normalized_bloch_ball s hn

theorem all_words_cone_recognition (s : Data) : Protocols.WordPositive s ↔ s ∈ cone :=
  Protocols.word_positive_iff s

theorem preparation_exact_cone (s : Data) :
    (∃ p : CauchyPreparation,evaluateLimit p=s) ↔ s ∈ cone ∧ massFunctional s = 1 :=
  completed_preparation_exact_range s

theorem native_state_representation_bijective : Function.Bijective canonicalGeometryRepresentation :=
  ⟨canonical_geometry_injective,canonical_geometry_surjective⟩

end SixBirdsQGGR.Operational.History.NativeCone
