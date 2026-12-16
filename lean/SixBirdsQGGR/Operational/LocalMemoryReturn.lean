import SixBirdsQGGR.Operational.LocalMemoryPrograms
import SixBirdsQGGR.Operational.AncillaryOperationalReturn

/-! Actual applicability of the local memory compiler to native shared-ancilla
 testers. Quantifiers cover every program in two separately declared finite
 alphabets, all public leaves and arbitrary finite shared memories/final POVMs.
 Adaptivity within a lab uses its public history. Cross-lab feedback requires a
 separately specified joint history and is not inferred from this theorem. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.LocalMemory
open Process

variable {A B : Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type*} [Fintype γ]

def nativeResponse (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) : ℂ :=
  History.Ancillary.response s ψ (choi T l) (choi U m) E σ

theorem native_response_return (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    nativeResponse s ψ T U l m E σ =
    outcomeProbability (choi T l) (choi U m) E σ (switch ψ (History.matrix s)) :=
  History.Ancillary.response_return _ _ _ _ _ _

theorem native_response_nonnegative (s : History.Data) (hs : History.Positive s)
    (ψ : Qubit → ℂ) (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hE : E.PosSemidef) (hσ : σ.PosSemidef) : 0 ≤ nativeResponse s ψ T U l m E σ :=
  History.Ancillary.response_nonnegative s hs ψ _ _ E σ
    (choi_positive T l) (choi_positive U m) hE hσ

theorem native_normalized {C : Type*} [Fintype C] [DecidableEq γ]
    (s : History.Data) (hs : History.Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (T : Program A i) (U : Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ))
    (E : C → CMatrix (γ × Final) (γ × Final)) (hE : ∑ c, E c = 1) :
    (∑ l, ∑ m, ∑ c, nativeResponse s ψ T U l m (E c) σ.matrix) = 1 :=
  History.Ancillary.response_normalized s hs hn ψ hψ σ _ _ E (total_tp T) (total_tp U) hE

theorem native_probability_law {C : Type*} [Fintype C] [DecidableEq γ]
    (s : History.Data) (hs : History.Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (T : Program A i) (U : Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ))
    (E : C → CMatrix (γ × Final) (γ × Final))
    (hpE : ∀ c, (E c).PosSemidef) (hE : ∑ c, E c = 1) :
    (∑ l, ∑ m, ∑ c, (nativeResponse s ψ T U l m (E c) σ.matrix).re) = 1 ∧
    ∀ l m c, 0 ≤ (nativeResponse s ψ T U l m (E c) σ.matrix).re ∧
      (nativeResponse s ψ T U l m (E c) σ.matrix).re ≤ 1 :=
  History.Ancillary.probability_law s hs hn ψ hψ σ _ _ E
    (choi_positive T) (choi_positive U) hpE (total_tp T) (total_tp U) hE

def nativeLeafResponse (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (V : InstrumentTrees.Protocol) (n : InstrumentTrees.Leaves V)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) : ℂ :=
  History.Ancillary.leafResponse s ψ V n (choi T l) (choi U m) E σ

theorem native_leaf_return (s : History.Data) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (V : InstrumentTrees.Protocol) (n : InstrumentTrees.Leaves V)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    nativeLeafResponse s ψ T U l m V n E σ =
    outcomeProbability (choi T l) (choi U m) E σ
      (InstrumentTrees.branch V n (switch ψ (History.matrix s))) :=
  History.Ancillary.leaf_response_return _ _ _ _ _ _ _ _

theorem native_tree_normalized {C : Type*} [Fintype C] [DecidableEq γ]
    (s : History.Data) (hs : History.Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (T : Program A i) (U : Program B j)
    (V : InstrumentTrees.Protocol) (σ : Density ((A.memory i × B.memory j) × γ))
    (E : C → CMatrix (γ × Final) (γ × Final))
    (hpE : ∀ c, (E c).PosSemidef) (hE : ∑ c, E c = 1) :
    (∑ l, ∑ m, ∑ c, ∑ n, nativeLeafResponse s ψ T U l m V n (E c) σ.matrix) = 1 :=
  History.Ancillary.tree_normalized s hs hn ψ hψ V σ _ _ E
    (choi_positive T) (choi_positive U) hpE (total_tp T) (total_tp U) hE

end SixBirdsQGGR.Operational.LocalMemory
