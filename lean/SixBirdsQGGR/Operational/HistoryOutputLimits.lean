import SixBirdsQGGR.Operational.LocalMemoryMassControls

/-! Continuous full outputs of the original lawful Cauchy preparation rule.
 All finite trusted words, selected reports and final trees are fixed while the
 actual preparation sequence varies. Matrix convergence uses the finite product
 topology, retaining every entry, not only trace or present probabilities. -/
noncomputable section
open scoped BigOperators ComplexOrder
open Filter
namespace SixBirdsQGGR.Operational.History.Limits
open Process TrustedLab InstrumentTrees

@[fun_prop]
theorem weight_continuous (c d : Qubit) : Continuous (fun s : Data => Wiring.weight s c d) := by
  unfold Wiring.weight
  split_ifs <;> fun_prop

@[fun_prop]
theorem coefficient_continuous (ψ : Qubit → ℂ) : Continuous (fun s : Data => Ancillary.coefficient s ψ) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  unfold Ancillary.coefficient
  fun_prop

@[fun_prop]
theorem word_output_continuous (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) : Continuous (fun s : Data => Output.word s ψ P Q w v) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  unfold Output.word Output.family Output.single
  fun_prop

@[fun_prop]
theorem evolve_continuous {α : Type*} [Fintype α] (K : α → CMatrix Final Final) :
    Continuous (Output.evolve K) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  unfold Output.evolve
  fun_prop

@[fun_prop]
theorem tree_word_output_continuous (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (T : Protocol) (l : Leaves T) :
    Continuous (fun s : Data => Output.treeLeaf T l (Output.word s ψ P Q w v)) :=
  (evolve_continuous (operator T l)).comp (word_output_continuous ψ P Q w v)

theorem limit_word_output (p : CauchyPreparation) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) :
    Tendsto (fun n => Output.word (evaluate (p.code n)) ψ P Q w v) atTop
      (nhds (Output.word (evaluateLimit p) ψ P Q w v)) :=
  (word_output_continuous ψ P Q w v).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_tree_word_output (p : CauchyPreparation) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (T : Protocol) (l : Leaves T) :
    Tendsto (fun n => Output.treeLeaf T l (Output.word (evaluate (p.code n)) ψ P Q w v)) atTop
      (nhds (Output.treeLeaf T l (Output.word (evaluateLimit p) ψ P Q w v))) :=
  (tree_word_output_continuous ψ P Q w v T l).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_word_process_output (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    Tendsto (fun n => Output.processOutput (wordChoi P w) (wordChoi Q v)
      (switch ψ (matrix (evaluate (p.code n))))) atTop
      (nhds (Output.processOutput (wordChoi P w) (wordChoi Q v)
        (switch ψ (matrix (evaluateLimit p))))) := by
  simp_rw [Output.process_output_word]
  exact limit_word_output p ψ P Q w v

theorem limit_tree_process_output (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (T : Protocol) (l : Leaves T) :
    Tendsto (fun n => Output.processOutput (wordChoi P w) (wordChoi Q v)
      (branch T l (switch ψ (matrix (evaluate (p.code n)))))) atTop
      (nhds (Output.processOutput (wordChoi P w) (wordChoi Q v)
        (branch T l (switch ψ (matrix (evaluateLimit p)))))) := by
  simp_rw [Output.tree_word_return]
  exact limit_tree_word_output p ψ P Q w v T l

/-- Normalization uses the actual output trace, not a process's global trace/4. -/
def outputMass {ι : Type*} [Fintype ι] (X : CMatrix ι ι) : ℝ := (Matrix.trace X).re

def posterior {ι : Type*} [Fintype ι] (X : CMatrix ι ι) : CMatrix ι ι :=
  (outputMass X)⁻¹ • X

@[fun_prop]
theorem output_mass_continuous {ι : Type*} [Fintype ι] :
    Continuous (outputMass (ι := ι)) := by
  unfold outputMass Matrix.trace
  fun_prop

theorem posterior_continuousAt {ι : Type*} [Fintype ι] (X : CMatrix ι ι)
    (hm : outputMass X ≠ 0) : ContinuousAt posterior X :=
  ((output_mass_continuous.continuousAt).inv₀ hm).smul continuousAt_id

theorem limit_posterior {ι : Type*} [Fintype ι] (X : ℕ → CMatrix ι ι) (Y : CMatrix ι ι)
    (h : Tendsto X atTop (nhds Y)) (hm : 0 < outputMass Y) :
    Tendsto (fun n => posterior (X n)) atTop (nhds (posterior Y)) :=
  (posterior_continuousAt Y hm.ne').tendsto.comp h

theorem eventually_positive_mass {ι : Type*} [Fintype ι]
    (X : ℕ → CMatrix ι ι) (Y : CMatrix ι ι)
    (h : Tendsto X atTop (nhds Y)) (hm : 0 < outputMass Y) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < outputMass (X n) :=
  eventually_atTop.mp ((output_mass_continuous.continuousAt.tendsto.comp h).eventually (lt_mem_nhds hm))

theorem posterior_trace_one {ι : Type*} [Fintype ι] (X : CMatrix ι ι)
    (hX : X.PosSemidef) (hm : 0 < outputMass X) : Matrix.trace (posterior X) = 1 := by
  classical
  rw [posterior,Matrix.trace_smul,hermitian_trace_real X hX.isHermitian]
  simp only [Complex.real_smul,outputMass,← Complex.ofReal_mul]
  change (((outputMass X)⁻¹ * outputMass X : ℝ) : ℂ) = 1
  rw [inv_mul_cancel₀ hm.ne']
  rfl

theorem posterior_positive {ι : Type*} [Fintype ι] (X : CMatrix ι ι)
    (hX : X.PosSemidef) (hm : 0 < outputMass X) : (posterior X).PosSemidef :=
  hX.smul (inv_nonneg.mpr hm.le)

theorem zero_mass_output {ι : Type*} [Fintype ι] (X : CMatrix ι ι)
    (hX : X.PosSemidef) (hm : outputMass X = 0) : X = 0 := by
  classical
  exact (psd_real_trace_zero_iff X hX).mp hm

theorem limit_tree_word_posterior (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (T : Protocol) (l : Leaves T)
    (hm : 0 < outputMass (Output.treeLeaf T l (Output.word (evaluateLimit p) ψ P Q w v))) :
    Tendsto (fun n => posterior (Output.treeLeaf T l (Output.word (evaluate (p.code n)) ψ P Q w v))) atTop
      (nhds (posterior (Output.treeLeaf T l (Output.word (evaluateLimit p) ψ P Q w v)))) :=
  limit_posterior _ _ (limit_tree_word_output p ψ P Q w v T l) hm

end SixBirdsQGGR.Operational.History.Limits
