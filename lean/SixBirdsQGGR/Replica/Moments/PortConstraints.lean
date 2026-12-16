import SixBirdsQGGR.Replica.Moments.Independence

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Replica.NativeMoments
universe u

def paired {ι : Type*} (s : Bool) (a b c d : ι) : Prop :=
  if s then a=d ∧ c=b else a=b ∧ c=d

instance {ι : Type*} [DecidableEq ι] (s : Bool) (a b c d : ι) : Decidable (paired s a b c d) := by
  cases s <;> dsimp [paired] <;> infer_instance

theorem choice_indicator {ι : Type*} [DecidableEq ι] (s : Bool) (a b c d : ι) :
    localChoice a b c d s=(if paired s a b c d then (1 : ℂ) else 0) := by
  cases s <;> rfl

theorem product_indicator {A : Type*} [Fintype A] (P : A→Prop) [DecidablePred P] :
    (∏ a,if P a then (1 : ℂ) else 0)=if ∀ a,P a then 1 else 0 := by
  classical
  by_cases h : ∀ a,P a
  · simp [h]
  · obtain ⟨a,ha⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

theorem owner_constraints (G : CutGraph.Graph V E) (attach : B→V) (σ : V→Bool)
    (a b c d : Global δ β) :
    (∀ v,paired (σ v) (view G attach a v) (view G attach b v)
      (view G attach c v) (view G attach d v)) ↔
    ∀ p : Port E B,paired (σ (owner G attach p)) (coordinate a p) (coordinate b p)
      (coordinate c p) (coordinate d p) := by
  constructor
  · intro h p
    have hp := h (owner G attach p)
    cases hs : σ (owner G attach p) <;> simp only [hs,paired,Bool.false_eq_true,if_false,if_true] at hp ⊢
    · exact ⟨congrFun hp.1 ⟨p,rfl⟩,congrFun hp.2 ⟨p,rfl⟩⟩
    · exact ⟨congrFun hp.1 ⟨p,rfl⟩,congrFun hp.2 ⟨p,rfl⟩⟩
  · intro h v
    cases hs : σ v <;> simp only [hs,paired,Bool.false_eq_true,if_false,if_true]
    · constructor
      · funext p
        have hp := h p.val
        rw [p.property,hs] at hp
        exact hp.1
      · funext p
        have hp := h p.val
        rw [p.property,hs] at hp
        exact hp.2
    · constructor
      · funext p
        have hp := h p.val
        rw [p.property,hs] at hp
        exact hp.1
      · funext p
        have hp := h p.val
        rw [p.property,hs] at hp
        exact hp.2

/-- Vertex-level Kronecker deltas split into every actual incident port;
no degree/rank simplification or graph contraction identity is assumed. -/
theorem vertex_to_ports (G : CutGraph.Graph V E) (attach : B→V) (σ : V→Bool)
    (a b c d : Global δ β) :
    (∏ v,localChoice (view G attach a v) (view G attach b v)
      (view G attach c v) (view G attach d v) (σ v))=
    ∏ p : Port E B,localChoice (coordinate a p) (coordinate b p)
      (coordinate c p) (coordinate d p) (σ (owner G attach p)) := by
  simp_rw [choice_indicator]
  rw [product_indicator,product_indicator]
  congr 1
  exact propext (owner_constraints G attach σ a b c d)

/-- The two independently named half-edge ports and all physical legs are
then grouped by edge/leg labels, preserving loops and parallel multiplicity. -/
theorem ports_group (G : CutGraph.Graph V E) (attach : B→V) (σ : V→Bool)
    (a b c d : Global δ β) :
    (∏ p : Port E B,localChoice (coordinate a p) (coordinate b p)
      (coordinate c p) (coordinate d p) (σ (owner G attach p)))=
    (∏ e,localChoice (a.1 e).1 (b.1 e).1 (c.1 e).1 (d.1 e).1 (σ (G.source e))*
      localChoice (a.1 e).2 (b.1 e).2 (c.1 e).2 (d.1 e).2 (σ (G.target e))) *
    (∏ j,localChoice (a.2 j) (b.2 j) (c.2 j) (d.2 j) (σ (attach j))) := by
  rw [Fintype.prod_sum_type]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro e _
  simp [Fintype.prod_bool,coordinate,owner,mul_comm]
end SixBirdsQGGR.Replica.NativeMoments
