import SixBirdsQGGR.Replica.Normalization.Commensurate

noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.Normalization
open Real NativeMoments PositiveGluing
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]

/-- All internal and physical-leg dimensions vary along one fixed ensemble
family. Neither space nor distribution depends on the queried region. -/
abbrev internalSpace (b : ℕ) (n : E⊕B→ℕ) (k : ℕ) (e : E) := Fin (dimensionNat b n k (.inl e))
abbrev physicalSpace (b : ℕ) (n : E⊕B→ℕ) (k : ℕ) (a : B) := Fin (dimensionNat b n k (.inr a))

instance internal_nonempty (b : ℕ) [Fact (2≤b)] (n : E⊕B→ℕ) (k : ℕ) (e : E) :
    Nonempty (internalSpace b n k e) := ⟨⟨0,dimension_positive b n Fact.out k (.inl e)⟩⟩
instance physical_nonempty (b : ℕ) [Fact (2≤b)] (n : E⊕B→ℕ) (k : ℕ) (a : B) :
    Nonempty (physicalSpace b n k a) := ⟨⟨0,dimension_positive b n Fact.out k (.inr a)⟩⟩

variable (b : ℕ) [Fact (2≤b)] (n : E⊕B→ℕ)

def nativeNumerator (G : CutGraph.Graph V E) (attach : B→V) (k : ℕ) (A : Finset B) : ℝ :=
  numeratorMoment (δ := internalSpace b n k) (β := physicalSpace b n k) G attach A
def nativeDenominator (G : CutGraph.Graph V E) (attach : B→V) (k : ℕ) : ℝ :=
  denominatorMoment (δ := internalSpace b n k) (β := physicalSpace b n k) G attach

theorem full_edge_dimension (k : ℕ) (e : E⊕B) :
    edgeDimension (δ := internalSpace b n k) (β := physicalSpace b n k) e=
      (dimensionNat b n k e : ℝ) := by
  cases e <;> simp [edgeDimension,FiniteDesign.dim,internalSpace,physicalSpace]

theorem fixed_capacities (L : ℕ) (hL : 0<L) (k : ℕ) :
    capacities (δ := internalSpace b n k) (β := physicalSpace b n k) (scale b L k)=
      fun e => (n e : ℝ)/L := by
  funext e
  rw [capacities,full_edge_dimension]
  exact log_dimension_ratio b L n Fact.out hL k e

theorem empty_terminal_region : terminalRegion (V := V) (∅ : Finset B)=∅ := by
  ext v
  cases v <;> simp [terminalRegion]

/-- Unconditional use of the constructed native finite second-moment ensemble:
both actual moments have the SAME actual positive prefactor, for every k,A. -/
theorem varying_native_moments (G : CutGraph.Graph V E) (attach : B→V)
    (L : ℕ) (hL : 0<L) (k : ℕ) (A : Finset B) :
    0<prefactor (δ := internalSpace b n k) (β := physicalSpace b n k) G attach ∧
    nativeNumerator b n G attach k A=
      prefactor (δ := internalSpace b n k) (β := physicalSpace b n k) G attach*
      partitionQ (augmented G attach) terminals (terminalRegion (V := V) A)
        (fun e => (n e : ℝ)/L) (scale b L k) ∧
    nativeDenominator b n G attach k=
      prefactor (δ := internalSpace b n k) (β := physicalSpace b n k) G attach*
      partitionQ (augmented G attach) terminals ∅
        (fun e => (n e : ℝ)/L) (scale b L k) := by
  have h := actual_real_moments (δ := internalSpace b n k) (β := physicalSpace b n k) G attach A
  rw [partitionQ_return G attach A (scale b L k) (scale_gt_one b L Fact.out hL k),
    fixed_capacities b n L hL k] at h
  rw [partitionQ_return G attach ∅ (scale b L k) (scale_gt_one b L Fact.out hL k),
    fixed_capacities b n L hL k,empty_terminal_region] at h
  exact ⟨prefactor_positive G attach,h⟩

theorem varying_native_positive (G : CutGraph.Graph V E) (attach : B→V)
    (L : ℕ) (hL : 0<L) (k : ℕ) (A : Finset B) :
    0<nativeNumerator b n G attach k A ∧ 0<nativeDenominator b n G attach k := by
  obtain ⟨hC,hn,hd⟩ := varying_native_moments b n G attach L hL k A
  obtain ⟨hnum,hden,_⟩ := conditional_ratio _ _ _ _ _ hC
    (partitionQ_positive _ _ _ _ _) (partitionQ_positive _ _ _ _ _) hn hd
  exact ⟨hnum,hden⟩

theorem varying_native_return (G : CutGraph.Graph V E) (attach : B→V)
    (L : ℕ) (hL : 0<L) (k : ℕ) (A : Finset B) :
    annealed (scale b L k) (nativeNumerator b n G attach k A) (nativeDenominator b n G attach k)=
      normalizedPartition (augmented G attach) terminals (terminalRegion (V := V) A)
        (fun e => (n e : ℝ)/L) (scale b L k) := by
  obtain ⟨hC,hn,hd⟩ := varying_native_moments b n G attach L hL k A
  exact conditional_graph_return _ _ _ _ _ _ _ _ (scale_gt_one b L Fact.out hL k) hC hn hd

theorem varying_native_limit (G : CutGraph.Graph V E) (attach : B→V)
    (L : ℕ) (hL : 0<L) (A : Finset B) :
    Tendsto (fun k => annealed (scale b L k)
      (nativeNumerator b n G attach k A) (nativeDenominator b n G attach k)) atTop
      (𝓝 (CutGraph.minCut (augmented G attach) terminals (terminalRegion (V := V) A)
        (fun e => (n e : ℝ)/L))) := by
  have hc : ∀ e : E⊕B,0≤(n e : ℝ)/(L : ℝ) := fun e => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht := ((nonnegative_capacity_return (augmented G attach) terminals
    (terminalRegion (V := V) A) (fun e => (n e : ℝ)/L) hc).2).comp
      (scale_tendsto b L Fact.out hL)
  convert ht using 1
  funext k
  exact varying_native_return b n G attach L hL k A

theorem varying_native_two_sided (G : CutGraph.Graph V E) (attach : B→V)
    (L : ℕ) (hL : 0<L) (k : ℕ) (A : Finset B) :
    -(log (Fintype.card (CutGraph.Cut (terminals (V := V) (B := B)) (terminalRegion (V := V) A)))/log (scale b L k)) ≤
      annealed (scale b L k) (nativeNumerator b n G attach k A) (nativeDenominator b n G attach k)-
        CutGraph.minCut (augmented G attach) terminals (terminalRegion (V := V) A) (fun e => (n e : ℝ)/L) ∧
    annealed (scale b L k) (nativeNumerator b n G attach k A) (nativeDenominator b n G attach k)-
        CutGraph.minCut (augmented G attach) terminals (terminalRegion (V := V) A) (fun e => (n e : ℝ)/L) ≤
      log (Fintype.card (CutGraph.Cut (terminals (V := V) (B := B)) ∅))/log (scale b L k) := by
  rw [varying_native_return b n G attach L hL k A]
  have h := normalized_two_sided (augmented G attach) terminals (terminalRegion (V := V) A)
    (fun e => (n e : ℝ)/L) (scale b L k) (scale_gt_one b L Fact.out hL k)
  simpa [empty_region_minimum (augmented G attach) terminals (fun e => (n e : ℝ)/L)
    (fun e => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] using h

end SixBirdsQGGR.Replica.Normalization
