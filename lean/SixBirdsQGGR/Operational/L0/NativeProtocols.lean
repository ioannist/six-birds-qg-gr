import SixBirdsQGGR.Operational.L0.PhysicalReturns
import SixBirdsQGGR.Operational.L0.ScalarTests

/-! Complete native local-program/final-tree experiments with all public
reports, including zero paths. The same independent source precedes all tested
programs. Final joint readouts are supporting trusted apparatus labels. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedFuture
open Process InstrumentTrees History.ExportedMemory
variable {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type*} [Fintype γ]

def nativeLeaf (s : Data) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (V : Protocol) (n : Leaves V)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  treeLeaf V n (LocalMemory.Exported.output s ψ T U l m σ)

def nativeWord (s : Data) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (u : List (KrausChannel Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  wordAction (LocalMemory.Exported.output s ψ T U l m σ) u

theorem native_leaf_return (s : Data) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (V : Protocol) (n : Leaves V)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    nativeLeaf s ψ T U l m V n σ = processOutput (branch V n (switch ψ (History.matrix s)))
      (LocalMemory.Exported.choi T l) (LocalMemory.Exported.choi U m) σ := by
  rw [nativeLeaf,LocalMemory.Exported.native_output_return,← process_tree_leaf_return]

theorem native_word_return (s : Data) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (u : List (KrausChannel Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    nativeWord s ψ T U l m u σ = processOutput (Continuation.run (switch ψ (History.matrix s)) u)
      (LocalMemory.Exported.choi T l) (LocalMemory.Exported.choi U m) σ := by
  rw [nativeWord,LocalMemory.Exported.native_output_return,← process_word_return]

theorem native_leaf_positive (s : Data) (hs : Protocols.WordPositive s) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (V : Protocol) (n : Leaves V)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef) : (nativeLeaf s ψ T U l m V n σ).PosSemidef :=
  tree_leaf_positive _ _ _ (LocalMemory.Exported.output_positive s
    ((Protocols.word_positive_iff s).mp hs) ψ T U l m σ hσ)

theorem native_complete_trace (s : Data) (hs : Protocols.WordPositive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j) (V : Protocol)
    (σ : Density ((A.memory i × B.memory j) × γ)) :
    (∑ l, ∑ m, ∑ n : Leaves V, Matrix.trace (nativeLeaf s ψ T U l m V n σ.matrix)) = 1 := by
  have h (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) :
      (∑ n : Leaves V, Matrix.trace (nativeLeaf s ψ T U l m V n σ.matrix)) =
        Matrix.trace (LocalMemory.Exported.output s ψ T U l m σ.matrix) := by
    rw [← Matrix.trace_sum]
    simp only [nativeLeaf,tree_forget,tree_total_trace]
  simp_rw [h]
  exact LocalMemory.Exported.all_programs_normalized s ((Protocols.word_positive_iff s).mp hs)
    hn ψ hψ T U σ

def scalarProbability (s : Data) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (V : Protocol) (n : Leaves V)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (E : CMatrix (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ)
      (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ)) : ℝ :=
  (Matrix.trace (E * nativeLeaf s ψ T U l m V n σ)).re

theorem scalar_probability_nonnegative (s : Data) (hs : Protocols.WordPositive s) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (V : Protocol) (n : Leaves V)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef)
    (E : CMatrix (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ)
      (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ))
    (hE : E.PosSemidef) : 0 ≤ scalarProbability s ψ T U l m V n σ E :=
  (Complex.nonneg_iff.mp (trace_psd_pairing E _ hE (native_leaf_positive s hs ψ T U l m V n σ hσ))).1

theorem scalar_complete_total [DecidableEq γ] {C : Type*} [Fintype C]
    (s : Data) (hs : Protocols.WordPositive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j) (V : Protocol)
    (σ : Density ((A.memory i × B.memory j) × γ))
    (E : (l : LocalMemory.Leaves T) → (m : LocalMemory.Leaves U) → Leaves V → C →
      CMatrix (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ)
        (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ))
    (hE : ∀ l m n, ∑ c, E l m n c = 1) :
    (∑ l, ∑ m, ∑ n, ∑ c, scalarProbability s ψ T U l m V n σ.matrix (E l m n c)) = 1 := by
  have h (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (n : Leaves V) :
      (∑ c, scalarProbability s ψ T U l m V n σ.matrix (E l m n c)) =
        (Matrix.trace (nativeLeaf s ψ T U l m V n σ.matrix)).re := by
    simp only [scalarProbability,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,hE,Matrix.one_mul]
  simp_rw [h,← Complex.re_sum]
  rw [native_complete_trace s hs hn ψ hψ T U V σ]
  rfl

theorem scalar_probability_law [DecidableEq γ] {C : Type*} [Fintype C]
    (s : Data) (hs : Protocols.WordPositive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j) (V : Protocol)
    (σ : Density ((A.memory i × B.memory j) × γ))
    (E : (l : LocalMemory.Leaves T) → (m : LocalMemory.Leaves U) → Leaves V → C →
      CMatrix (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ)
        (Out (A.memory (LocalMemory.terminal T l)) (B.memory (LocalMemory.terminal U m)) γ))
    (hpE : ∀ l m n c, (E l m n c).PosSemidef) (hE : ∀ l m n, ∑ c, E l m n c = 1) :
    (∑ l, ∑ m, ∑ n, ∑ c, scalarProbability s ψ T U l m V n σ.matrix (E l m n c)) = 1 ∧
    ∀ l m n c, 0 ≤ scalarProbability s ψ T U l m V n σ.matrix (E l m n c) ∧
      scalarProbability s ψ T U l m V n σ.matrix (E l m n c) ≤ 1 := by
  have hp (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (n : Leaves V) (c : C) :
      0 ≤ scalarProbability s ψ T U l m V n σ.matrix (E l m n c) :=
    scalar_probability_nonnegative s hs ψ T U l m V n σ.matrix σ.positive (E l m n c) (hpE l m n c)
  have ht := scalar_complete_total s hs hn ψ hψ T U V σ E hE
  refine ⟨ht,?_⟩
  intro l m n c
  refine ⟨hp l m n c,?_⟩
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun r : LocalMemory.Leaves T × LocalMemory.Leaves U × Leaves V × C =>
      scalarProbability s ψ T U r.1 r.2.1 V r.2.2.1 σ.matrix (E r.1 r.2.1 r.2.2.1 r.2.2.2))
    (fun r _ => hp r.1 r.2.1 r.2.2.1 r.2.2.2) (Finset.mem_univ (l,m,n,c))
  simpa only [Fintype.sum_prod_type,ht] using h

theorem zero_leaf_full_output (s : Data) (hs : Protocols.WordPositive s) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (V : Protocol) (n : Leaves V)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef) (hz : Matrix.trace (nativeLeaf s ψ T U l m V n σ) = 0) :
    nativeLeaf s ψ T U l m V n σ = 0 := by
  apply History.Limits.zero_mass_output _ (native_leaf_positive s hs ψ T U l m V n σ hσ)
  simp [History.Limits.outputMass,hz]

theorem zero_local_report_retained (s : Data) (ψ : Qubit → ℂ)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (V : Protocol) (n : Leaves V)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hz : LocalMemory.Exported.output s ψ T U l m σ = 0) :
    nativeLeaf s ψ T U l m V n σ = 0 := by
  rw [nativeLeaf,hz,treeLeaf,right_action_zero]

end SixBirdsQGGR.Operational.History.ExportedFuture
