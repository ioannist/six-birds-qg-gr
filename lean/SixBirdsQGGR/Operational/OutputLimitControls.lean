import SixBirdsQGGR.Operational.AncillaryOutputLimits

/-! A nonconstant lawful preparation sequence reaches a zero-success boundary.
 Its actual selected output converges to zero, while its normalized posterior
 stays a nonzero pure state. Positivity of limiting mass cannot be dropped. -/
noncomputable section
open scoped BigOperators ComplexOrder
open Filter
namespace SixBirdsQGGR.Operational.History.Limits.Controls
open Process Wiring

def epsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem epsilon_positive (n : ℕ) : 0 < epsilon n := by unfold epsilon; positivity

theorem epsilon_le_one (n : ℕ) : epsilon n ≤ 1 := by
  unfold epsilon
  apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ)+1)).mpr
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

def coin (n : ℕ) : Coin := ⟨epsilon n,(epsilon_positive n).le,epsilon_le_one n⟩

def code (n : ℕ) : Preparation := .randomize (coin n) (endpointPreparation 0) (endpointPreparation 1)

theorem code_lawful (n : ℕ) : Lawful (code n) :=
  .randomize _ _ _ (endpoint_preparation_lawful 0) (endpoint_preparation_lawful 1)

def values (n : ℕ) : Data := evaluate (code n)

theorem values_return (n : ℕ) : values n = epsilon n • endpoint 0 + (1-epsilon n) • endpoint 1 := by
  simp only [values,code,evaluate,endpoint_preparation_return,coin]

theorem epsilon_tendsto : Tendsto epsilon atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem values_tendsto : Tendsto values atTop (nhds (endpoint 1)) := by
  have h0 := epsilon_tendsto.smul (tendsto_const_nhds (x := endpoint 0))
  have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub epsilon_tendsto).smul
    (tendsto_const_nhds (x := endpoint 1))
  rw [show values = (fun n => epsilon n • endpoint 0 + (1-epsilon n) • endpoint 1) from funext values_return]
  simpa only [zero_smul,sub_zero,one_smul,zero_add] using h0.add h1

def preparation : CauchyPreparation where
  code := code
  lawful := code_lawful
  cauchy := values_tendsto.cauchySeq

theorem preparation_endpoint : evaluateLimit preparation = endpoint 1 :=
  evaluate_limit_unique preparation _ values_tendsto

/-- Actual computational report0 of the complete final flag instrument. -/
def selected (s : Data) : CMatrix Final Final :=
  Output.evolve (fun _ : Unit => sectorEffect 0) (Output.single s WitnessModel.target 1 1)

def projector : CMatrix Final Final := Matrix.single (0,0) (0,0) 1

theorem selected_actual_tree (s : Data) : selected s =
    Output.treeLeaf InstrumentBranchObservability.computationalTree ⟨(0 : Qubit),()⟩
      (Output.single s WitnessModel.target 1 1) := by
  ext p q
  simp [selected,Output.treeLeaf,InstrumentBranchObservability.computationalTree,
    InstrumentTrees.operator,InstrumentTrees.Hidden,InstrumentTrees.hiddenFintype,
    Fintype.sum_prod_type,FinalOperations.computationalInstrument,Output.evolve]

theorem selected_values (n : ℕ) : selected (values n) = epsilon n • projector := by
  rw [values_return]
  ext ⟨t,c⟩ ⟨u,d⟩
  fin_cases t <;> fin_cases c <;> fin_cases u <;> fin_cases d <;>
    simp [selected,Output.evolve,Output.single,Wiring.pathAmplitude,Wiring.localAmplitude,Wiring.route,sectorEffect,
      WitnessModel.target,Wiring.weight,endpoint,projector,Matrix.diagonal_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,
      Fintype.sum_prod_type,Complex.real_smul]

theorem selected_endpoint_zero : selected (endpoint 1) = 0 := by
  ext ⟨t,c⟩ ⟨u,d⟩
  fin_cases t <;> fin_cases c <;> fin_cases u <;> fin_cases d <;>
    simp [selected,Output.evolve,Output.single,Wiring.pathAmplitude,Wiring.localAmplitude,Wiring.route,sectorEffect,
      WitnessModel.target,Wiring.weight,endpoint,Matrix.diagonal_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]

theorem selected_mass (n : ℕ) : outputMass (selected (values n)) = epsilon n := by
  rw [selected_values]
  simp [outputMass,projector,Matrix.trace_smul,Complex.real_smul]

theorem selected_tendsto_zero : Tendsto (fun n => selected (values n)) atTop (nhds 0) := by
  simpa only [selected_values,zero_smul] using
    epsilon_tendsto.smul (tendsto_const_nhds (x := projector))

theorem selected_posterior (n : ℕ) : posterior (selected (values n)) = projector := by
  unfold posterior
  rw [selected_mass,selected_values,smul_smul]
  rw [inv_mul_cancel₀ (epsilon_positive n).ne',one_smul]

theorem posterior_zero : posterior (0 : CMatrix Final Final) = 0 := by
  simp [posterior]

theorem posterior_does_not_return :
    ¬ Tendsto (fun n => posterior (selected (evaluate (preparation.code n)))) atTop
      (nhds (posterior (selected (evaluateLimit preparation)))) := by
  simp only [preparation_endpoint,selected_endpoint_zero,posterior_zero]
  change ¬ Tendsto (fun n => posterior (selected (values n))) atTop (nhds 0)
  simp_rw [selected_posterior]
  intro h
  have he : projector = 0 := tendsto_nhds_unique tendsto_const_nhds h
  have hc := congrArg (fun X : CMatrix Final Final => X (0,0) (0,0)) he
  norm_num [projector] at hc

theorem balanced_output_coherence :
    Output.single balancedSource WitnessModel.target 1 1 (0,0) (0,1) = 1/2 := by
  simp [Output.single,Wiring.pathAmplitude,Wiring.localAmplitude,Wiring.route,
    Wiring.weight,balancedSource,WitnessModel.target,Fintype.sum_prod_type]

end SixBirdsQGGR.Operational.History.Limits.Controls
