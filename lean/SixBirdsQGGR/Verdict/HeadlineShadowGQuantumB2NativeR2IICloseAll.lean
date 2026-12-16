import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12SingleOrderClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedCloseAll

/-!
# Strict B2 for low-rank Type II preparations

The native comparison excludes a strict phase on one bus label and
confines two-bus edges to the opposite-order, opposite-bus pairs.
For an equal mixture of orthonormal matter rays, strictness allows
exactly one of those two pairs. The comparison and edge results use
the literal terminal kernel and apply to arbitrary admitted alphabets.
-/

noncomputable section
set_option autoImplicit false

open scoped Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICloseAll

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR1MixedUncond HeadlineShadowGQuantumB2NativeR1MixedFinish

open private strict_phase_not_diagonal
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

/-- At every bus size and preparation rank, a phase edge joins equal
reached comparison signs. Distinct signs give zero matter and population
readouts for the corresponding matrix unit at every admitted word. -/
theorem strict_b2_ii_reached_sign_edges
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ f : Qubit × Fin rest → ℂ,
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      (∀ a : Qubit, ∃ b c : Fin rest, f (a,b) ≠ f (a,c)) ∧
      (∀ i j, H i j ≠ 0 → f i = f j) ∧
      ∀ W ∈ ctx.G, ∀ i j, f i ≠ f j →
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ) = 0 ∧
        ∀ k, compressedEffect ctx.ω.matrix W k i j = 0 := by
  obtain ⟨f,hf,hOpp,hMixed,hEdges⟩ :=
    ctx_strict_reached_comparison_mixed_order_signs kappa m hB hG hBg e hOrder ctx hω hT
      H hDiag hNe hKer
  have hComm : Commute (Matrix.diagonal f) H := by
    show Matrix.diagonal f * H = H * Matrix.diagonal f
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : H i j = 0
    · simp [h]
    · rw [hEdges i j h, mul_comm]
  exact ⟨f,hf,hOpp,hMixed,hEdges,ctx_cross_sign_annihilation ctx H f hComm hKer⟩

/-- There is no literal one-bus strict Type II phase, irrespective of
the clock or the local alphabet. -/
theorem strict_b2_ii_one_bus_false
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 1) (hOrder : m.core.order = .shared 1 e)
    (ctx : QuantumContext (Fin 1)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin 1) (Qubit × Fin 1)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) : False := by
  obtain ⟨f,_,_,hMixed,_,_⟩ :=
    strict_b2_ii_reached_sign_edges kappa m hB hG hBg e hOrder ctx hω hT H hDiag hNe hKer
  obtain ⟨b,c,hbc⟩ := hMixed 0
  exact hbc (congrArg (fun t => f (0,t)) (Subsingleton.elim b c))

/-- The literal two-bus strict phase is supported on a nonempty
submatching of the two opposite-order, opposite-bus pairs. -/
theorem strict_b2_ii_two_bus_phase_submatching
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∃ t : Fin 2, H (0,t) (1,1-t) ≠ 0) ∧ ∀ i j,
      H i j ≠ 0 ↔ ∃ t : Fin 2, H (0,t) (1,1-t) ≠ 0 ∧
        ((i = (0,t) ∧ j = (1,1-t)) ∨ (j = (0,t) ∧ i = (1,1-t))) :=
  quantum_model_two_bus_strict_phase_submatching kappa m hB hG hBg e hOrder ctx hω hT
    H hH hDiag hNe hKer

private theorem equal_mixture_mul_self (u v : Path → ℂ)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    let M : CMatrix Path Path :=
      (1 / 2 : ℂ) • (Matrix.vecMulVec u (star u) + Matrix.vecMulVec v (star v))
    M * M = (1 / 2 : ℂ) • M := by
  have hvu : star v ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct, huv, star_zero]
  let P := Matrix.vecMulVec u (star u)
  let Q := Matrix.vecMulVec v (star v)
  have hPP : P * P = P := by simp [P, Matrix.vecMulVec_mul_vecMulVec, hu]
  have hQQ : Q * Q = Q := by simp [Q, Matrix.vecMulVec_mul_vecMulVec, hv]
  have hPQ : P * Q = 0 := by simp [P, Q, Matrix.vecMulVec_mul_vecMulVec, huv]
  have hQP : Q * P = 0 := by simp [P, Q, Matrix.vecMulVec_mul_vecMulVec, hvu]
  change ((1 / 2 : ℂ) • (P + Q)) * ((1 / 2 : ℂ) • (P + Q)) =
    (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (P + Q))
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add P,
    Matrix.mul_add Q, hPP, hQQ, hPQ, hQP, add_zero, zero_add]

/-- Equal weights on orthonormal product rays force a uniform weighted
matter sign. On two buses exactly one opposite-bus edge can remain. -/
theorem strict_b2_ii_equal_weight_orthogonal_two_bus_single_edge
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (u v : Path → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = 0)
    (hPrep : ctx.ω.matrix =
      (1 / 2 : ℂ) • (Matrix.vecMulVec u (star u) + Matrix.vecMulVec v (star v)))
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ t : Fin 2, ∀ i j, H i j ≠ 0 ↔
      (i = (0,t) ∧ j = (1,1-t)) ∨ (j = (0,t) ∧ i = (1,1-t)) := by
  have hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix := by
    rw [hPrep]
    exact equal_mixture_mul_self u v hu hv huv
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hUniform := ctx_flat_rank_two_comparison_uniform_all_bus ctx hFlat K f hK hComm hSq
    hCompare (strict_phase_not_diagonal ctx H hDiag hNe hKer)
  exact quantum_model_two_bus_scalar_comparison_has_one_opposite_bus_edge
    kappa m hB hG hBg e hOrder ctx hω hT K hK hComm hSq f hf hOpp hCompare hUniform
    H hH hDiag hNe hKer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICloseAll
