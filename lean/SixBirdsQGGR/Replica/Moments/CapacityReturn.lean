import SixBirdsQGGR.Replica.Moments.Augmented

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.NativeMoments
open Real FiniteDesign
universe u
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

def edgeDimension : E⊕B→ℝ := Sum.elim (fun e => dim (δ e)) (fun b => dim (β b))
def capacities (q : ℝ) (e : E⊕B) : ℝ := log (edgeDimension (δ := δ) (β := β) e)/log q

theorem edge_dimension_positive (e : E⊕B) : 0<edgeDimension (δ := δ) (β := β) e := by
  cases e with
  | inl e => exact dim_pos
  | inr b => exact dim_pos

theorem edge_dimension_ge_one (e : E⊕B) : 1≤edgeDimension (δ := δ) (β := β) e := by
  cases e with
  | inl e =>
    change (1 : ℝ)≤(Fintype.card (δ e) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0<Fintype.card (δ e)))
  | inr b =>
    change (1 : ℝ)≤(Fintype.card (β b) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0<Fintype.card (β b)))

theorem capacities_nonnegative (q : ℝ) (hq : 1<q) (e : E⊕B) :
    0≤capacities (δ := δ) (β := β) q e :=
  div_nonneg (log_nonneg (edge_dimension_ge_one e)) (log_pos hq).le

/-- The actual positive integer dimensions, not formal irrational Hilbert
labels, satisfy D=q^c for each fixed common q>1. -/
theorem dimension_realization (q : ℝ) (hq : 1<q) (e : E⊕B) :
    q^(capacities (δ := δ) (β := β) q e)=edgeDimension (δ := δ) (β := β) e := by
  rw [rpow_def_of_pos (lt_trans zero_lt_one hq)]
  have he : log q*capacities (δ := δ) (β := β) q e=
      log (edgeDimension (δ := δ) (β := β) e) := by
    unfold capacities
    field_simp [(log_pos hq).ne']
  rw [he,exp_log (edge_dimension_positive e)]

theorem inverse_weight_capacity (q : ℝ) (hq : 1<q) (e : E⊕B) :
    inverseWeights (δ := δ) (β := β) e=
      exp (-capacities (δ := δ) (β := β) q e*log q) := by
  have he : -capacities (δ := δ) (β := β) q e*log q=
      -log (edgeDimension (δ := δ) (β := β) e) := by
    unfold capacities
    field_simp [(log_pos hq).ne']
  rw [he,exp_neg,exp_log (edge_dimension_positive e)]
  cases e <;> rfl

theorem partitionQ_return (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B)
    (q : ℝ) (hq : 1<q) :
    nativePartition (δ := δ) (β := β) G attach A=
      PositiveGluing.partitionQ (augmented G attach) terminals (terminalRegion (V := V) A)
        (capacities (δ := δ) (β := β) q) q := by
  unfold nativePartition PositiveGluing.partitionQ
  congr 1
  funext e
  exact inverse_weight_capacity q hq e
end SixBirdsQGGR.Replica.NativeMoments
