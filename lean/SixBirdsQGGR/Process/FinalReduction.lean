import SixBirdsQGGR.Process.ProbabilityValidity

/-! The actual final-traced process is a valid bipartite ordered convex mixture.
This is a trace/causal return, not merely equality of a sampled final readout. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

theorem discardFinal_partialTrace (W : CMatrix Wire Wire) :
    discardFinal W = partialTraceRight (W.submatrix splitWire.symm splitWire.symm) := by
  ext i j
  simp [partialTraceRight,Matrix.submatrix_apply,splitWire,Fintype.sum_prod_type,discardFinal,attach]

theorem discardFinal_positive (W : CMatrix Wire Wire) (hW : W.PosSemidef) :
    (discardFinal W).PosSemidef := by
  rw [discardFinal_partialTrace]
  exact partialTraceRight_positive _ (hW.submatrix splitWire.symm)

theorem discardFinal_trace (W : CMatrix Wire Wire) : Matrix.trace (discardFinal W) = Matrix.trace W := by
  rw [discardFinal_partialTrace,trace_partialTraceRight]
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply] using
    splitWire.symm.sum_comp (fun i => W i i)

theorem discardFinal_real_mixture (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    discardFinal (switch ψ ρ.matrix) =
      (ρ.matrix 0 0).re • labAB ψ + (1-(ρ.matrix 0 0).re) • labBA ψ := by
  rw [discardFinal_switch]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,
    control_weight_real,control_other_weight,smul_eq_mul]

/-- Bipartite causal separability with ordinary trace4 and all source constraints. -/
def ReducedCausalSeparable (L : CMatrix Lab Lab) : Prop :=
  ∃ p : ℝ, ∃ U V : CMatrix Lab Lab, 0 ≤ p ∧ p ≤ 1 ∧
    U.PosSemidef ∧ V.PosSemidef ∧ Matrix.trace U = 4 ∧ Matrix.trace V = 4 ∧
    LabConstraints U ∧ LabConstraints V ∧ replaceBO U = U ∧ replaceAO V = V ∧
    L = p • U + (1-p) • V

theorem discarded_switch_causal_decomposition (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ReducedCausalSeparable (discardFinal (switch ψ ρ.matrix)) := by
  have hpa : (labAB ψ).PosSemidef := by
    rw [← branchAB_reduction]
    exact discardFinal_positive _ (branchAB_positive ψ)
  have hpb : (labBA ψ).PosSemidef := by
    rw [← branchBA_reduction]
    exact discardFinal_positive _ (branchBA_positive ψ)
  have hta : Matrix.trace (labAB ψ) = 4 := by
    rw [← branchAB_reduction,discardFinal_trace]
    exact branchAB_trace ψ hψ
  have htb : Matrix.trace (labBA ψ) = 4 := by
    rw [← branchBA_reduction,discardFinal_trace]
    exact branchBA_trace ψ hψ
  exact ⟨(ρ.matrix 0 0).re,labAB ψ,labBA ψ,(control_weight_interval ρ).1,(control_weight_interval ρ).2,
    hpa,hpb,hta,htb,labAB_constraints ψ,labBA_constraints ψ,labAB_replaceBO ψ,labBA_replaceAO ψ,
    discardFinal_real_mixture ψ ρ⟩

end SixBirdsQGGR.Process
