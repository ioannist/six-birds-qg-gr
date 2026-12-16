import SixBirdsQGGR.Replica.Normalization.NativeReturn

noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.Normalization
open Real NativeMoments PositiveGluing

variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]

/-- The conditional endpoint for arbitrary real capacities: eventual actual
moment identities and positivity suffice, with one fixed graph and family.
Without these inputs only normalized_limit's formal partition claim remains. -/
theorem conditional_family_limit (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (C num den : ℝ→ℝ) (hC : ∀ q,1<q→0<C q)
    (hnum : ∀ q,1<q→num q=C q*partitionQ G T A c q)
    (hden : ∀ q,1<q→den q=C q*partitionQ G T ∅ c q) :
    Tendsto (fun q => annealed q (num q) (den q)) atTop
      (𝓝 (CutGraph.minCut G T A c-CutGraph.minCut G T ∅ c)) := by
  apply (normalized_limit G T A c).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  exact (conditional_graph_return G T A c q (C q) (num q) (den q) hq
    (hC q hq) (hnum q hq) (hden q hq)).symm

/-- Every finite nonnegative rational internal+physical capacity family has
an actual varying finite-Hilbert-space native ensemble and its annealed limit.
The existential denominator is derived, never assumed. The chosen family is
fixed before every region query A. -/
theorem every_rational_native_limit (b : ℕ) [Fact (2≤b)]
    (G : CutGraph.Graph V E) (attach : B→V) (c : E⊕B→ℚ) (hc : ∀ e,0≤c e) :
    ∃ (L : ℕ) (n : E⊕B→ℕ),0<L ∧
      (∀ e,(c e : ℝ)=(n e : ℝ)/L) ∧
      Tendsto (scale b L) atTop atTop ∧
      (∀ k e,0<dimensionNat b n k e ∧
        (scale b L k)^((c e : ℝ))=(dimensionNat b n k e : ℝ)) ∧
      (∀ A : Finset B,Tendsto (fun k => annealed (scale b L k)
        (nativeNumerator b n G attach k A) (nativeDenominator b n G attach k)) atTop
        (𝓝 (CutGraph.minCut (augmented G attach) terminals (terminalRegion (V := V) A)
          (fun e => (c e : ℝ))))) := by
  obtain ⟨L,n,hL,he⟩ := rational_common_denominator c hc
  refine ⟨L,n,hL,he,scale_tendsto b L Fact.out hL,?_,?_⟩
  · intro k e
    refine ⟨dimension_positive b n Fact.out k e,?_⟩
    rw [he e]
    exact integer_rpow_realization b L n Fact.out hL k e
  · intro A
    have ht := varying_native_limit b n G attach L hL A
    have hfun : (fun e => (c e : ℝ))=(fun e => (n e : ℝ)/L) := funext he
    rw [hfun]
    exact ht

end SixBirdsQGGR.Replica.Normalization
