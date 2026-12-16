import SixBirdsQGGR.Replica.Moments.SpinSum
import SixBirdsQGGR.Replica.PositiveGluing.Native
import SixBirdsQGGR.Replica.PositiveGluing.GraphLimit

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
open Real FiniteDesign
universe u
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

/-- Each physical leg has its own terminal and edge, even when several are
attached to the same tensor vertex. Internal loops retain both native ports. -/
def augmented (G : CutGraph.Graph V E) (attach : B→V) : CutGraph.Graph (V⊕B) (E⊕B) where
  source := Sum.elim (fun e => Sum.inl (G.source e)) (fun b => Sum.inl (attach b))
  target := Sum.elim (fun e => Sum.inl (G.target e)) Sum.inr

def terminals : Finset (V⊕B) := by
  classical
  exact Finset.univ.filter (Sum.elim (fun _ => False) (fun _ => True))
def terminalRegion (A : Finset B) : Finset (V⊕B) :=
  by
    classical
    exact Finset.univ.filter (Sum.elim (fun _ => False) (fun b => b∈A))

def augmentedCutEquiv (A : Finset B) : (V→Bool) ≃
    CutGraph.Cut (terminals (V := V) (B := B)) (terminalRegion (V := V) A) where
  toFun σ := ⟨Sum.elim σ (fun b => decide (b∈A)),by
    intro z hz
    cases z with
    | inl v => simp [terminals] at hz
    | inr b => simp [terminalRegion]⟩
  invFun s := fun v => s.val (Sum.inl v)
  left_inv σ := rfl
  right_inv s := by
    apply Subtype.ext
    funext z
    cases z with
    | inl v => rfl
    | inr b =>
      have h := s.property (Sum.inr b) (by simp [terminals])
      simpa [terminalRegion] using h.symm

def inverseWeights : E⊕B→ℝ := Sum.elim (fun e => (dim (δ e))⁻¹) (fun b => (dim (β b))⁻¹)

theorem inverse_weights_positive : ∀ e : E⊕B,0 < inverseWeights (δ := δ) (β := β) e := by
  intro e
  cases e with
  | inl e => exact inv_pos.mpr dim_pos
  | inr b => exact inv_pos.mpr dim_pos

def nativePartition (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) : ℝ :=
  PositiveGluing.boundary (augmented G attach) terminals (inverseWeights (δ := δ) (β := β))
    (fun t => decide (t.val∈terminalRegion (V := V) A))

theorem native_partition_positive (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) :
    0<nativePartition (δ := δ) (β := β) G attach A :=
  PositiveGluing.boundary_pos _ _ _ inverse_weights_positive _

theorem native_boundary_cut_sum {W K : Type*} [Fintype W] [DecidableEq W] [Fintype K]
    (G : CutGraph.Graph W K) (T A : Finset W) (w : K→ℝ) :
    PositiveGluing.boundary G T w (fun v => decide (v.val∈A))=
      ∑ s : CutGraph.Cut T A,PositiveGluing.weight G w s.val :=
  (PositiveGluing.nativeEquiv T A).sum_comp (fun s => PositiveGluing.weight G w s.val)

theorem augmented_weight (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) (σ : V→Bool) :
    (PositiveGluing.weight (augmented G attach) (inverseWeights (δ := δ) (β := β))
      (augmentedCutEquiv A σ).val : ℂ)=spinWeight (δ := δ) (β := β) G attach A σ := by
  simp [PositiveGluing.weight,Fintype.prod_sum_type,augmented,inverseWeights,
    augmentedCutEquiv,PositiveGluing.edge,spinWeight,Complex.ofReal_prod,apply_ite]

/-- Exact native positive-graph adapter, from the explicitly constructed
assignment equivalence. No partition-catalog or contraction-return field. -/
theorem native_partition_return (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) :
    (nativePartition (δ := δ) (β := β) G attach A : ℂ)=
      ∑ σ : V→Bool,spinWeight (δ := δ) (β := β) G attach A σ := by
  unfold nativePartition
  rw [native_boundary_cut_sum,Complex.ofReal_sum]
  have h := (augmentedCutEquiv (V := V) A).sum_comp
    (fun s => (PositiveGluing.weight (augmented G attach)
      (inverseWeights (δ := δ) (β := β)) s.val : ℂ))
  rw [← h]
  apply Finset.sum_congr rfl
  intro σ _
  exact augmented_weight G attach A σ

/-- Both actual unnormalized quantum moments, under one identical positive
prefactor, returned to the existing full augmented native graph partition. -/
theorem actual_quantum_moments (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) :
    mean G attach (fun s : Sample G attach δ β => numerator A (boundaryOperator G attach s))=
      (prefactor (δ := δ) (β := β) G attach : ℂ)*nativePartition (δ := δ) (β := β) G attach A ∧
    mean G attach (fun s : Sample G attach δ β => denominator (boundaryOperator G attach s))=
      (prefactor (δ := δ) (β := β) G attach : ℂ)*nativePartition (δ := δ) (β := β) G attach ∅ := by
  constructor
  · rw [native_partition_return]
    exact native_numerator_spin G attach A
  · rw [native_partition_return]
    exact native_denominator_spin G attach
end SixBirdsQGGR.Replica.NativeMoments
