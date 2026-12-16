import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSector

/-! Population contrast and signed cross-fiber annihilation for the exact
native shadow. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossContrast

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponentsClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A nonconstant real population contrast in the order-diagonal span
excludes the strict shadow alternative. -/
theorem ctx_isDiagonalB1_of_nonconst_weighted_effects_in_span (ctx : QuantumContext B)
    (w : Qubit × B → ℝ) (hw : ∃ i j, w i ≠ w j)
    (hSpan : (∑ k, w k • compressedEffect ctx.ω.matrix ctx.T k) ∈
      Submodule.span ℝ ({1, orderProj (B := B) 0} :
        Set (CMatrix (Qubit × B) (Qubit × B)))) :
    IsDiagonalB1 ctx := by
  rcases quantum_shadow_dichotomy ctx with h | ⟨_, _, _, _, _, _, hInd⟩
  · exact h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hSpan
  let M := Qubit × B
  let E := compressedEffect ctx.ω.matrix ctx.T
  let P := orderProj (B := B) 0
  let c : Option M → ℝ := Option.elim' (-b) (fun k => w k - a)
  have hSum : ∑ k, E k = 1 :=
    sum_compressedEffect_univ _ ctx.ω.trace_one _ (ctx.hG_unit _ ctx.hT_mem).1
  have hc : ∑ k, c k • Option.elim' P E k = 0 := by
    rw [Fintype.sum_option]
    change (-b) • P + ∑ k, (w k - a) • E k = 0
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← Finset.smul_sum, hSum, ← hab]
    module
  have hz := (Fintype.linearIndependent_iff.mp hInd) c hc
  obtain ⟨i, j, hij⟩ := hw
  exact (hij ((sub_eq_zero.mp (hz (some i))).trans
    (sub_eq_zero.mp (hz (some j))).symm)).elim

/-- An exact strict kernel puts every cross-fiber unit in the joint
annihilator. This applies to every admitted signed operation. -/
theorem ctx_strict_cross_fiber_ann (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (f : Qubit × B → ℂ)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G) :
    (∀ k, Commute (Matrix.diagonal f) (compressedEffect ctx.ω.matrix W k)) ∧
    (∀ i j, f i ≠ f j →
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ) = 0) := by
  have hAnn (i j : Qubit × B) (hf : f i ≠ f j) :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ) = 0 ∧
      (∀ k, (compressedEffect ctx.ω.matrix W k * matUnit j i).trace = 0) := by
    apply ctx.hAnn W hW
    refine (hk _).mpr ⟨?_, ?_⟩
    · have hji : j ≠ i := fun h => hf (congrArg f h.symm)
      intro k
      by_cases h : k = j
      · subst k
        simp [matUnit, hji]
      · simp [matUnit, h]
    · rw [trace_mul_matUnit]
      exact not_not.mp (fun h => hf (hEdge i j h))
  refine ⟨?_, fun i j hf => (hAnn i j hf).1⟩
  intro k
  show Matrix.diagonal f * compressedEffect ctx.ω.matrix W k =
    compressedEffect ctx.ω.matrix W k * Matrix.diagonal f
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hf : f i = f j
  · rw [hf, mul_comm]
  · have h := (hAnn i j hf).2 k
    rw [trace_mul_matUnit] at h
    rw [h, mul_zero, zero_mul]

/-- On the strict kernel, the mixed contrast can only have entries within
the joint physical-order and comparison-sign fibers. -/
theorem ctx_strict_sign_contrast_residual_cross_entry_zero (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (f : Qubit × B → ℂ)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0) (r : ℝ)
    (i j : Qubit × B) (hne : f i ≠ f j ∨ i.1 ≠ j.1) :
    ((∑ k, (f k).re • compressedEffect ctx.ω.matrix ctx.T k) -
      r • ((2 : ℝ) • orderProj (B := B) 0 - 1)) i j = 0 := by
  have hij : i ≠ j := by
    rintro rfl
    simp at hne
  let fiber : Qubit × B → ℂ := fun k => if k.1 = 0 then 1 else -1
  have hOrderFiber (x y : Qubit × B) (hxy : H x y ≠ 0) : fiber x = fiber y := by
    have h : x.1 = y.1 := not_not.mp (fun h => hxy (hCross x y h))
    simp [fiber, h]
  have hEntry (g : Qubit × B → ℂ) (hg : ∀ x y, H x y ≠ 0 → g x = g y)
      (hdiff : g i ≠ g j) (k : Qubit × B) :
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    have h := congrFun (congrFun
      ((ctx_strict_cross_fiber_ann ctx H g hk hg ctx.T ctx.hT_mem).1 k).eq i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    by_contra hNZ
    exact hdiff (mul_right_cancel₀ hNZ (h.trans (mul_comm _ _)))
  have hPop (k : Qubit × B) : compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    rcases hne with hf | ho
    · exact hEntry f hEdge hf k
    · have hdiff : fiber i ≠ fiber j := by
        rcases i with ⟨a, b⟩
        rcases j with ⟨c, d⟩
        fin_cases a <;> fin_cases c <;> simp_all [fiber] <;> norm_num
      exact hEntry fiber hOrderFiber hdiff k
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, hPop, orderProj, hij]

/-- The order-paired signs give an actual nonconstant real contrast on
any nonempty bus. -/
theorem ctx_isDiagonalB1_of_sign_contrast_residual_in_span (ctx : QuantumContext B)
    (f : Qubit × B → ℂ) (hf : ∀ k, f k = 1 ∨ f k = -1)
    (hOpp : ∀ b, f (0, b) = -f (1, b)) (r : ℝ)
    (hResidual :
      (∑ k, (f k).re • compressedEffect ctx.ω.matrix ctx.T k) -
        r • ((2 : ℝ) • orderProj (B := B) 0 - 1) ∈
      Submodule.span ℝ ({1, orderProj (B := B) 0} :
        Set (CMatrix (Qubit × B) (Qubit × B)))) :
    IsDiagonalB1 ctx := by
  let b : B := Classical.choice inferInstance
  have hw : (f (0, b)).re ≠ (f (1, b)).re := by
    rw [hOpp b]
    rcases hf (1, b) with h | h <;> norm_num [h]
  apply ctx_isDiagonalB1_of_nonconst_weighted_effects_in_span ctx
    (fun k => (f k).re) ⟨(0,b), (1,b), hw⟩
  have hOrder : ((2 : ℝ) • orderProj (B := B) 0 - 1) ∈
      Submodule.span ℝ ({1, orderProj (B := B) 0} :
        Set (CMatrix (Qubit × B) (Qubit × B))) := by
    apply Submodule.mem_span_pair.mpr
    refine ⟨-1, 2, ?_⟩
    module
  have h := Submodule.add_mem _ hResidual (Submodule.smul_mem _ r hOrder)
  rwa [sub_add_cancel] at h

/-- In a flat rank-two preparation, a common bus label cannot be incident
to phase edges in both orders. The shared label is case data of the phase. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_flat_shared_phase_bus
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hShared : ∃ b c d : Fin rest, H (0,b) (0,c) ≠ 0 ∧ H (1,b) (1,d) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exfalso
  obtain ⟨_, f, s, _, hOpp, _, _, hs, hEdges, _, _⟩ :=
    ctx_reached_flat_rank_two_single_sign_edges kappa m hB hG hBg e hOrder ctx hω hT
      hFlat H hH hd hn hk
  obtain ⟨b, c, d, h0, h1⟩ := hShared
  have he : s = -s := (hEdges _ _ h0).1.symm.trans ((hOpp b).trans
    (congrArg Neg.neg (hEdges _ _ h1).1))
  rcases hs with h | h <;> norm_num [h] at he

/-- On at most three bus labels, phase edges in both orders share a bus
vertex. Hence the flat rank-two two-order case is excluded. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_flat_both_orders_le_three
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)] (hSmall : rest ≤ 3)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBoth : ∀ a : Qubit, ∃ b c : Fin rest, H (a,b) (a,c) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply quantum_strict_b2_r2_iggi_nocross_not_gie_of_flat_shared_phase_bus
    kappa m hB hG hBg e hOrder ctx hω hT hFlat H hH hd hn hk
  obtain ⟨b, c, hbc⟩ := hBoth 0
  obtain ⟨d, g, hdg⟩ := hBoth 1
  have hReverse (i j : Qubit × Fin rest) (h : H i j ≠ 0) : H j i ≠ 0 := by
    intro hz
    apply h
    simpa [Matrix.conjTranspose_apply, hz] using
      (congrFun (congrFun hH.eq i) j).symm
  have hNear (a : Qubit) (i j : Fin rest) (h : H (a,i) (a,j) ≠ 0) : i ≠ j := by
    rintro rfl
    exact h (hd (a,i))
  let U : Finset (Fin rest) := {b, c}
  let V : Finset (Fin rest) := {d, g}
  have hIncident (a : Qubit) (i j : Fin rest) (h : H (a,i) (a,j) ≠ 0)
      (p : Fin rest) (hp : p ∈ ({i,j} : Finset (Fin rest))) :
      ∃ q, H (a,p) (a,q) ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨j, h⟩
    · exact ⟨i, hReverse _ _ h⟩
  by_contra hNo
  have hDisjoint : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro p hp hpV
    obtain ⟨q, hq⟩ := hIncident 0 b c hbc p hp
    obtain ⟨r, hr⟩ := hIncident 1 d g hdg p hpV
    exact hNo ⟨p, q, r, hq, hr⟩
  have hCardU : U.card = 2 := Finset.card_pair (hNear 0 b c hbc)
  have hCardV : V.card = 2 := Finset.card_pair (hNear 1 d g hdg)
  have hCard := Finset.card_le_univ (s := U ∪ V)
  rw [Finset.card_union_of_disjoint hDisjoint, hCardU, hCardV, Fintype.card_fin] at hCard
  omega

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossContrast
