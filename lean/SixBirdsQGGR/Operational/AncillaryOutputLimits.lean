import SixBirdsQGGR.Operational.AncillaryOutput

/-! Full shared-ancilla outputs and responses along the actual Cauchy procedure
 sequence. Fixed testers/programs are quantified over arbitrary finite carriers.
 There is no uniform-limit claim for a tester varying with the sequence. -/
noncomputable section
open scoped BigOperators ComplexOrder
open Filter
namespace SixBirdsQGGR.Operational.History.Limits
open Process InstrumentTrees

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[fun_prop]
theorem raw_output_continuous (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Continuous (fun K : CMatrix Wire Wire => Ancillary.rawOutput K M N σ) := by
  apply continuous_pi; intro f
  apply continuous_pi; intro g
  unfold Ancillary.rawOutput WeightedOutput.output extendedProcess
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  fun_prop

@[fun_prop]
theorem ancillary_output_continuous (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Continuous (fun s : Data => Ancillary.output s ψ M N σ) :=
  (raw_output_continuous M N σ).comp (coefficient_continuous ψ)

@[fun_prop]
theorem trace_pairing_continuous {ι : Type*} [Fintype ι] (E : CMatrix ι ι) :
    Continuous (fun X : CMatrix ι ι => Matrix.trace (E * X)) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  fun_prop

@[fun_prop]
theorem ancillary_response_continuous (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Continuous (fun s : Data => Ancillary.response s ψ M N E σ) := by
  simpa only [Function.comp_def,Ancillary.output_pairing] using
    (trace_pairing_continuous E).comp (ancillary_output_continuous ψ M N σ)

@[fun_prop]
theorem evolve_kernel_continuous {δ : Type*} [Fintype δ] (L : δ → CMatrix Final Final) :
    Continuous (Ancillary.evolveKernel L) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  unfold Ancillary.evolveKernel
  fun_prop

@[fun_prop]
theorem leaf_kernel_continuous (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T) :
    Continuous (fun s : Data => Ancillary.leafKernel s ψ T l) :=
  (evolve_kernel_continuous (operator T l)).comp (coefficient_continuous ψ)

@[fun_prop]
theorem leaf_output_continuous (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Continuous (fun s : Data => Ancillary.leafOutput s ψ T l M N σ) :=
  (raw_output_continuous M N σ).comp (leaf_kernel_continuous ψ T l)

@[fun_prop]
theorem leaf_response_continuous (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Continuous (fun s : Data => Ancillary.leafResponse s ψ T l M N E σ) := by
  simpa only [Function.comp_def,Ancillary.leaf_output_pairing] using
    (trace_pairing_continuous E).comp (leaf_output_continuous ψ T l M N σ)

@[fun_prop]
theorem total_output_continuous (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Continuous (fun s : Data => Ancillary.totalOutput s ψ T M N σ) :=
  (raw_output_continuous M N σ).comp
    ((evolve_kernel_continuous (InstrumentTrees.family T)).comp (coefficient_continuous ψ))

theorem limit_total_output (p : CauchyPreparation) (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Tendsto (fun n => Ancillary.totalOutput (evaluate (p.code n)) ψ T M N σ) atTop
      (nhds (Ancillary.totalOutput (evaluateLimit p) ψ T M N σ)) :=
  (total_output_continuous ψ T M N σ).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_ancillary_output (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Tendsto (fun n => Ancillary.output (evaluate (p.code n)) ψ M N σ) atTop
      (nhds (Ancillary.output (evaluateLimit p) ψ M N σ)) :=
  (ancillary_output_continuous ψ M N σ).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_ancillary_response (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Tendsto (fun n => Ancillary.response (evaluate (p.code n)) ψ M N E σ) atTop
      (nhds (Ancillary.response (evaluateLimit p) ψ M N E σ)) :=
  (ancillary_response_continuous ψ M N E σ).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_ancillary_born (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Tendsto (fun n => Ancillary.response (evaluate (p.code n)) ψ M N E σ) atTop
      (nhds (outcomeProbability M N E σ (switch ψ (matrix (evaluateLimit p))))) := by
  rw [← Ancillary.response_return]
  exact limit_ancillary_response p ψ M N E σ

theorem limit_leaf_output (p : CauchyPreparation) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Tendsto (fun n => Ancillary.leafOutput (evaluate (p.code n)) ψ T l M N σ) atTop
      (nhds (Ancillary.leafOutput (evaluateLimit p) ψ T l M N σ)) :=
  (leaf_output_continuous ψ T l M N σ).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_leaf_response (p : CauchyPreparation) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Tendsto (fun n => Ancillary.leafResponse (evaluate (p.code n)) ψ T l M N E σ) atTop
      (nhds (outcomeProbability M N E σ
        (branch T l (switch ψ (matrix (evaluateLimit p)))))) := by
  rw [← Ancillary.leaf_response_return]
  exact (leaf_response_continuous ψ T l M N E σ).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_leaf_posterior (p : CauchyPreparation) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hm : 0 < outputMass (Ancillary.leafOutput (evaluateLimit p) ψ T l M N σ)) :
    Tendsto (fun n => posterior (Ancillary.leafOutput (evaluate (p.code n)) ψ T l M N σ)) atTop
      (nhds (posterior (Ancillary.leafOutput (evaluateLimit p) ψ T l M N σ))) :=
  limit_posterior _ _ (limit_leaf_output p ψ T l M N σ) hm

theorem eventual_leaf_mass (p : CauchyPreparation) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hm : 0 < outputMass (Ancillary.leafOutput (evaluateLimit p) ψ T l M N σ)) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, 0 < outputMass (Ancillary.leafOutput (evaluate (p.code n)) ψ T l M N σ) :=
  eventually_positive_mass _ _ (limit_leaf_output p ψ T l M N σ) hm

theorem completed_leaf_posterior_density (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (T : Protocol) (l : Leaves T) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hσ : σ.PosSemidef)
    (hm : 0 < outputMass (Ancillary.leafOutput (evaluateLimit p) ψ T l M N σ)) :
    (posterior (Ancillary.leafOutput (evaluateLimit p) ψ T l M N σ)).PosSemidef ∧
    Matrix.trace (posterior (Ancillary.leafOutput (evaluateLimit p) ψ T l M N σ)) = 1 := by
  have hp := Ancillary.leaf_output_positive _ (evaluate_limit_positive p) ψ T l M N σ hM hN hσ
  exact ⟨posterior_positive _ hp hm,posterior_trace_one _ hp hm⟩

theorem compiled_memory_output_limit {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
    (p : CauchyPreparation) (ψ : Qubit → ℂ) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    Tendsto (fun n => Ancillary.output (evaluate (p.code n)) ψ (LocalMemory.choi T l) (LocalMemory.choi U m) σ)
      atTop (nhds (Ancillary.output (evaluateLimit p) ψ (LocalMemory.choi T l) (LocalMemory.choi U m) σ)) :=
  limit_ancillary_output p ψ _ _ σ

theorem compiled_memory_response_limit {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
    (p : CauchyPreparation) (ψ : Qubit → ℂ) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    Tendsto (fun n => LocalMemory.nativeResponse (evaluate (p.code n)) ψ T U l m E σ) atTop
      (nhds (outcomeProbability (LocalMemory.choi T l) (LocalMemory.choi U m) E σ
        (switch ψ (matrix (evaluateLimit p))))) :=
  limit_ancillary_born p ψ _ _ E σ

theorem completed_memory_normalized {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
    {C : Type*} [Fintype C] [DecidableEq γ] (p : CauchyPreparation)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (T : LocalMemory.Program A i)
    (U : LocalMemory.Program B j) (σ : Density ((A.memory i × B.memory j) × γ))
    (E : C → CMatrix (γ × Final) (γ × Final)) (hE : ∑ c, E c = 1) :
    (∑ l, ∑ m, ∑ c, LocalMemory.nativeResponse (evaluateLimit p) ψ T U l m (E c) σ.matrix) = 1 :=
  LocalMemory.native_normalized _ (evaluate_limit_positive p) (evaluate_limit_normalized p)
    ψ hψ T U σ E hE

end SixBirdsQGGR.Operational.History.Limits
