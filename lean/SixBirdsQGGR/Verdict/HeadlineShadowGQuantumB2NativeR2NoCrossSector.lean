import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossComposite

/-! Bus sector compression, PPT reassembly, and a population contrast that
excludes strictness when the literal terminal preserves the bus sectors. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSector

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossComposite

open private componentRestriction_isometry
  comparisonReflection comparison_sign_factor reached_comparison_on_positive_orders
  compressedEffect_commutes_of_reflection diagonal_commute_entry
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Restrict the input and output to both orders over a bus sector.
The support condition gives an isometry and the exact matter marginal. -/
theorem ctx_bus_sector_restriction (ctx : QuantumContext B)
    {C : Type} [DecidableEq C] (sector : B → C) (c : C)
    (hSupport : ∀ (p q : Path) (i j : Qubit × B),
      sector j.2 = c → sector i.2 ≠ c → ctx.T (p,i) (q,j) = 0)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    let e : {i : Qubit × B // sector i.2 = c} ↪ Qubit × B :=
      ⟨Subtype.val, Subtype.val_injective⟩
    let V := componentRestriction e e ctx.T
    Vᴴ * V = 1 ∧ terminalMatter ctx (componentBlock (sector ∘ Prod.snd) c X) =
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ X.submatrix e e) * Vᴴ) := by
  intro e V
  have hRange (i : Qubit × B) : i ∈ Set.range e ↔ sector i.2 = c := by
    constructor
    · rintro ⟨⟨j,hj⟩,rfl⟩
      exact hj
    · intro hi
      exact ⟨⟨i,hi⟩,rfl⟩
  have hT (p q : Path) (i : Qubit × B) (j : {i : Qubit × B // sector i.2 = c})
      (hi : i ∉ Set.range e) : ctx.T (p,i) (q,e j) = 0 :=
    hSupport p q i j.val j.property (fun h => hi ((hRange i).mpr h))
  have hX (i j : Qubit × B) (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
      componentBlock (sector ∘ Prod.snd) c X i j = 0 := by
    rw [componentBlock_apply]
    exact if_neg (fun ⟨hi,hj⟩ => h.elim
      (fun h' => h' ((hRange i).mpr hi)) (fun h' => h' ((hRange j).mpr hj)))
  have hSub : (componentBlock (sector ∘ Prod.snd) c X).submatrix e e = X.submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, componentBlock_apply]
    exact if_pos ⟨i.property,j.property⟩
  refine ⟨componentRestriction_isometry e e ctx.T (ctx.hG_unit _ ctx.hT_mem).1 hT, ?_⟩
  have h := componentRestriction_partialTrace_eq e e ctx.T hT ctx.ω.matrix
    (componentBlock (sector ∘ Prod.snd) c X) hX
  dsimp only at h
  rw [hSub] at h
  exact h

/-- Pinching by whole bus sectors preserves the native matter output.
The PPT hypothesis is on the actual output of each unnormalized block. -/
theorem ctx_terminal_ppt_of_bus_sector_ppt (ctx : QuantumContext B)
    {C : Type} [Fintype C] [DecidableEq C] (sector : B → C)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBlock : ∀ i j, sector i.2 ≠ sector j.2 → H i j = 0)
    (ρ : Density (Qubit × B))
    (hPPT : ∀ c, (Classification.partialTranspose
      (terminalMatter ctx (componentBlock (sector ∘ Prod.snd) c ρ.matrix))).PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hSum : terminalMatter ctx ρ.matrix =
      ∑ c, terminalMatter ctx (componentBlock (sector ∘ Prod.snd) c ρ.matrix) :=
    partialTraceRight_eq_sum_componentPinch ctx H hKer (sector ∘ Prod.snd)
      hBlock ctx.T ctx.hT_mem ρ.matrix
  rw [hSum, Classification.partialTranspose_sum]
  exact Matrix.posSemidef_sum Finset.univ fun c _ => hPPT c

/-- PPT of the supported sector outputs returns to the literal model's
threshold judgment. Each compressed block already carries its input weight. -/
theorem quantum_not_gie_of_restricted_bus_sector_ppt
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    {C : Type} [Fintype C] [DecidableEq C] (sector : B → C)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBlock : ∀ i j, sector i.2 ≠ sector j.2 → H i j = 0)
    (hSupport : ∀ (p q : Path) (i j : Qubit × B),
      sector i.2 ≠ sector j.2 → ctx.T (p,i) (q,j) = 0)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hPPT : ∀ c : C,
      let e : {i : Qubit × B // sector i.2 = c} ↪ Qubit × B :=
        ⟨Subtype.val, Subtype.val_injective⟩
      let V := componentRestriction e e ctx.T
      (Classification.partialTranspose
        (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ.matrix.submatrix e e) * Vᴴ))).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  apply ctx_terminal_ppt_of_bus_sector_ppt ctx sector H hKer hBlock ρ
  intro c
  have h := ctx_bus_sector_restriction ctx sector c
    (fun p q i j hj hi => hSupport p q i j (fun he => hi (he.trans hj))) ρ.matrix
  rw [h.2]
  exact hPPT c

/-- A real diagonal output weight contracts to the corresponding linear
combination of literal population readouts. -/
private theorem trace_weighted_population (ctx : QuantumContext B)
    (w : Qubit × B → ℝ) (X : CMatrix (Qubit × B) (Qubit × B)) :
    (∑ i, (w i : ℂ) * (compressedEffect ctx.ω.matrix ctx.T i * X).trace) =
      (ctx.Tᴴ * Matrix.diagonal (fun x : Whole (Qubit × B) => (w x.2 : ℂ)) *
        ctx.T * (ctx.ω.matrix ⊗ₖ X)).trace := by
  let Q : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
    Matrix.diagonal (fun x => (w x.2 : ℂ))
  calc
    _ = (Q * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
      simp_rw [compressedEffect_trace_eq_diag_sum, Finset.mul_sum]
      simp only [Q, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
      rw [Fintype.sum_prod_type (f := fun x : Whole (Qubit × B) => _)]
      exact Finset.sum_comm
    _ = _ := by
      change _ = (ctx.Tᴴ * Q * ctx.T * (ctx.ω.matrix ⊗ₖ X)).trace
      rw [Matrix.mul_assoc ctx.Tᴴ Q, Matrix.mul_assoc ctx.Tᴴ,
        Matrix.trace_mul_comm ctx.Tᴴ]
      simp only [Matrix.mul_assoc]

/-- Keeping the bus comparison sign on every nonzero terminal entry
forces the actual shadow to be diagonal. No restriction on the internal
matter action, the depth, or the sizes of the two sign fibers is needed. -/
theorem ctx_isDiagonalB1_of_comparison_sign_support (ctx : QuantumContext B)
    (A : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hSupport : ∀ (p q : Path) (i j : Qubit × B),
      f (0,i.2) ≠ f (0,j.2) → ctx.T (p,i) (q,j) = 0) :
    IsDiagonalB1 ctx := by
  rcases quantum_shadow_dichotomy ctx with h | ⟨_,_,_,_,_,_,hInd⟩
  · exact h
  exfalso
  let M := Qubit × B
  let S : CMatrix M M := Matrix.diagonal (fun i => f (0,i.2))
  let S₁ := (1 : CMatrix Path Path) ⊗ₖ S
  let Z := outputOrderSign (M := M) Prod.fst
  let z (i : M) : ℝ := if i.1 = 0 then 1 else -1
  let w (i : M) : ℝ := z i * (f (0,i.2)).re
  let P := orderProj (B := B) 0
  let E := compressedEffect ctx.ω.matrix ctx.T
  let r := A.trace.re
  have hS₁ : S₁ = Matrix.diagonal (fun x : Whole M => f (0,x.2.2)) := by
    dsimp only [S₁, S]
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext x
    simp
  have hWS : Matrix.diagonal (fun x : Whole M => (w x.2 : ℂ)) = Z * S₁ := by
    dsimp only [Z, outputOrderSign]
    rw [hS₁, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    rcases hf (0,x.2.2) with hx | hx <;>
      by_cases ho : x.2.1 = 0 <;> simp [w,z,hx,ho]
  have hST : S₁ * ctx.T = ctx.T * S₁ := by
    rw [hS₁]
    ext ⟨p,i⟩ ⟨q,j⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : f (0,i.2) = f (0,j.2)
    · rw [h, mul_comm]
    · rw [hSupport p q i j h, zero_mul, mul_zero]
  have hFS : Matrix.diagonal f * S = Matrix.diagonal (fun i : M => (z i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext ⟨a,b⟩
    fin_cases a
    · rcases hf (0,b) with hb | hb <;> norm_num [z,hb]
    · have h := hOpp b
      have h' : f (1,b) = -f (0,b) := by rw [h, neg_neg]
      rcases hf (0,b) with hb | hb <;> norm_num [z,h',hb]
  have hTwisted : ∀ X : CMatrix M M,
      ctx.Tᴴ * Matrix.diagonal (fun x : Whole M => (w x.2 : ℂ)) * ctx.T *
        (ctx.ω.matrix ⊗ₖ X) =
      A ⊗ₖ (Matrix.diagonal (fun i : M => (z i : ℂ)) * X) := by
    intro X
    calc
      _ = ctx.Tᴴ * Z * (S₁ * ctx.T) * (ctx.ω.matrix ⊗ₖ X) := by
        rw [hWS]
        simp only [Matrix.mul_assoc]
      _ = (ctx.Tᴴ * Z * ctx.T) * (S₁ * (ctx.ω.matrix ⊗ₖ X)) := by
        rw [hST]
        simp only [Matrix.mul_assoc]
      _ = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M))) *
          ((1 : CMatrix Path Path) ⊗ₖ (S * X)) := by
        dsimp only [S₁]
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        rw [Matrix.mul_assoc (reachedOrderReflection ctx), ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul]
        simp only [reachedOrderReflection, Matrix.mul_assoc, Z]
      _ = _ := by
        rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hFS]
  have hTrace (X : CMatrix M M) :
      ∑ i, (w i : ℂ) * (E i * X).trace =
        A.trace * (Matrix.diagonal (fun i : M => (z i : ℂ)) * X).trace := by
    rw [trace_weighted_population ctx w X, hTwisted X, Matrix.trace_kronecker]
  have hDiag : Matrix.diagonal (fun i : M => (z i : ℂ)) = (2 : ℝ) • P - 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i.1 = 0 <;>
        norm_num [z, P, orderProj, hi, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    · simp [P,orderProj,hij]
  have hWeightedComplex : ∑ i, (w i : ℂ) • E i =
      A.trace • ((2 : ℝ) • P - 1) := by
    ext i j
    have h := hTrace (matUnit j i)
    simp only [hDiag, trace_mul_matUnit] at h
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  let i₀ : M := (0, Classical.choice inferInstance)
  have hReal : (r : ℂ) = A.trace := by
    have h := congrFun (congrFun hWeightedComplex i₀) i₀
    rw [← hDiag, Matrix.smul_apply, Matrix.diagonal_apply_eq] at h
    have hzi : (z i₀ : ℂ) = 1 := by simp [z,i₀]
    rw [hzi, smul_eq_mul, mul_one] at h
    have h' : star A.trace = A.trace := by
      rw [← h]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
      apply Finset.sum_congr rfl
      intro i _
      rw [(compressedEffect_isHermitian _ ctx.ω.positive.isHermitian ctx.T i).apply i₀ i₀]
      simp [E]
    have hIm := congrArg Complex.im h'
    rw [Complex.star_def, Complex.conj_im] at hIm
    exact Complex.ext (by simp [r]) (by simp; linarith)
  have hWeighted : ∑ i, w i • E i = r • ((2 : ℝ) • P - 1) := by
    ext i j
    have h := congrFun (congrFun hWeightedComplex i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul] at h ⊢
    rw [hReal]
    exact h
  have hSum : ∑ i, E i = 1 :=
    sum_compressedEffect_univ _ ctx.ω.trace_one _ (ctx.hG_unit _ ctx.hT_mem).1
  let coeff : Option M → ℝ := Option.elim' (-(r * 2)) (fun i => w i + r)
  have hc : ∑ i, coeff i • Option.elim' P E i = 0 := by
    rw [Fintype.sum_option]
    change (-(r * 2)) • P + ∑ i, (w i + r) • E i = 0
    simp only [add_smul, Finset.sum_add_distrib]
    rw [← Finset.smul_sum, hWeighted, hSum]
    rw [smul_sub, smul_smul, neg_smul, sub_add_cancel, neg_add_cancel]
  have hCoeff := (Fintype.linearIndependent_iff.mp hInd) coeff hc
  have hn := hCoeff none
  change -(r * 2) = 0 at hn
  have hr : r = 0 := by linarith
  have hi := hCoeff (some i₀)
  change w i₀ + r = 0 at hi
  rcases hf (0,i₀.2) with h | h <;> norm_num [hr,w,z,i₀,h] at hi

/-- A literal terminal preserving the connected components of the bus phase
graph cannot have a strict no-cross shadow. This uses the comparison sign
of the same terminal on both orders and permits arbitrary local words. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_bus_phase_sector_preserving
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSupport : ∀ (p q : Path) (i j : Qubit × Fin rest),
      ¬ Relation.ReflTransGen (busPhaseEdge H) i.2 j.2 → ctx.T (p,i) (q,j) = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨f,hf,hOpp,hFactor,A,hCompare,_⟩ := comparison_sign_factor ctx
    (reached_comparison_on_positive_orders kappa m hB hG hBg e hOrder ctx hω hT)
  have hEffects := compressedEffect_commutes_of_reflection ctx f hf hFactor
  have hEdge (i j : Qubit × Fin rest) (hij : H i j ≠ 0) : f i = f j := by
    by_contra hne
    have hij' : j ≠ i := fun e => hne (congrArg f e.symm)
    have hPop (k : Qubit × Fin rest) : (compressedEffect ctx.ω.matrix ctx.T k) i j = 0 :=
      not_not.mp (fun h => hne (diagonal_commute_entry (hEffects k) h))
    have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
      constructor
      · intro k
        rw [trace_mul_matUnit]
        exact hPop k
      · intro a
        rw [trace_mul_matUnit]
        simp [orderProj, Ne.symm hij']
    exact hij (by simpa only [trace_mul_matUnit] using ((hk _).mp hK).2)
  have hPath (b c : Fin rest) (h : Relation.ReflTransGen (busPhaseEdge H) b c) :
      f (0,b) = f (0,c) := by
    induction h with
    | refl => rfl
    | tail _ hNext ih =>
      obtain ⟨a,ha⟩ := hNext
      apply ih.trans
      fin_cases a
      · exact hEdge _ _ ha
      · exact (hOpp _).trans ((congrArg Neg.neg (hEdge _ _ ha)).trans (hOpp _).symm)
  have hDiag := ctx_isDiagonalB1_of_comparison_sign_support ctx A f hf hOpp hCompare
    (fun p q i j hne => hSupport p q i j (fun h => hne (hPath _ _ h)))
  exfalso
  apply hn
  ext i j
  by_cases he : i = j
  · subst j
    exact hd i
  · simpa only [trace_mul_matUnit] using ((hk _).mp (hDiag j i (Ne.symm he))).2

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSector
