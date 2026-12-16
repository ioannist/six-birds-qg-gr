import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CloseAll

/-! Consequences of the exact reached comparison for strict B2. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2FinishAll HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3G16CloseAll
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem matterBlock_mul_input_diagonal
    (Q : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (ω : CMatrix Path Path) (f : Qubit × B → ℂ) (i j : Qubit × B) :
    matterBlock (Q * (ω ⊗ₖ Matrix.diagonal f)) i j =
      f j • (matterBlock Q i j * ω) := by
  rw [matterBlock_mul]
  simp_rw [matterBlock_kronecker, Matrix.mul_smul]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq]
  · intro u _ hu
    rw [Matrix.diagonal_apply_ne _ hu, zero_smul]
  · simp

omit [Nonempty B] in
private theorem compressedEffect_eq_block_trace
    (ω : CMatrix Path Path)
    (T : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (k i j : Qubit × B) :
    compressedEffect ω T k i j =
      (matterBlock (Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * T)
        i j * ω).trace := by
  let Q := Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * T
  change (∑ p, ∑ q, ω p q * Q (q,i) (p,j)) = ∑ p, ∑ q, Q (p,i) (q,j) * ω q p
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_comm _ _

private theorem populationSelector_mul_reached (ctx : QuantumContext B) (k : Qubit × B) :
    let Q := ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T
    Q * reachedOrderReflection ctx = (if k.1 = 0 then (1 : ℂ) else -1) • Q := by
  let P := (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)
  let Z : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := outputOrderSign Prod.fst
  let s : ℂ := if k.1 = 0 then 1 else -1
  have hP : P * Z = s • P := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hj : j = k
    · subst j
      simp [P, Z, s, outputOrderSign, Matrix.mul_diagonal, mul_comm]
    · simp [P, Z, s, outputOrderSign, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
        Ne.symm hj]
  change (ctx.Tᴴ * P * ctx.T) * (ctx.Tᴴ * Z * ctx.T) = s • (ctx.Tᴴ * P * ctx.T)
  calc
    _ = ctx.Tᴴ * (P * (ctx.T * ctx.Tᴴ) * Z) * ctx.T := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [(ctx.hG_unit _ ctx.hT_mem).2, Matrix.mul_one, hP, Matrix.mul_smul, Matrix.smul_mul]

/-- Weighted matter compression of the exact reached comparison at a single
terminal population. The preparation may be singular. -/
theorem reached_population_weighted_sign (ctx : QuantumContext B)
    (A : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) = A ⊗ₖ Matrix.diagonal f)
    (k : Qubit × B) :
    compressedEffect A ctx.T k * Matrix.diagonal f =
      (if k.1 = 0 then (1 : ℂ) else -1) • compressedEffect ctx.ω.matrix ctx.T k := by
  let Q := ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T
  let s : ℂ := if k.1 = 0 then 1 else -1
  have hQ : Q * reachedOrderReflection ctx = s • Q := populationSelector_mul_reached ctx k
  have hMul : Q * (A ⊗ₖ Matrix.diagonal f) =
      s • (Q * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) := by
    rw [← hWeighted, ← Matrix.mul_assoc, hQ, Matrix.smul_mul]
  ext i j
  have he := congrArg (fun W => (matterBlock W i j).trace) hMul
  change (matterBlock (Q * (A ⊗ₖ Matrix.diagonal f)) i j).trace =
    (matterBlock
      (s • (Q * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))))) i j).trace at he
  rw [matterBlock_mul_input_diagonal, Matrix.trace_smul, ← compressedEffect_eq_block_trace] at he
  have hS : matterBlock
      (s • (Q * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))))) i j =
      s • matterBlock (Q * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) i j := rfl
  rw [hS, ← Matrix.diagonal_one, matterBlock_mul_input_diagonal, one_smul,
    Matrix.trace_smul, ← compressedEffect_eq_block_trace] at he
  simpa only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    mul_comm (f j)] using he

/-- A single matter sign confines each population effect to its corresponding
input sign. No hypothesis on the phase or alphabet is required. -/
theorem reached_population_single_matter_sign (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hKω : K * ctx.ω.matrix = ε • ctx.ω.matrix)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (k : Qubit × B) :
    compressedEffect ctx.ω.matrix ctx.T k * Matrix.diagonal f =
      (ε * (if k.1 = 0 then (1 : ℂ) else -1)) • compressedEffect ctx.ω.matrix ctx.T k := by
  have h := reached_population_weighted_sign ctx _ f hWeighted k
  rw [hKω] at h
  have hE : compressedEffect (ε • ctx.ω.matrix) ctx.T k =
      ε • compressedEffect ctx.ω.matrix ctx.T k := by
    ext i j
    simp only [compressedEffect, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  rw [hE, Matrix.smul_mul] at h
  have hh := congrArg (ε • ·) h
  have hSq : ε * ε = 1 := mul_self_eq_one_iff.mpr hε
  simpa only [smul_smul, hSq, one_smul] using hh

/-- If both reached signs carry a strict phase edge, a single matter sign
would force every defining population effect to be diagonal. -/
theorem strict_phase_not_single_matter_sign (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hPlus : ∃ i j, H i j ≠ 0 ∧ f i = 1 ∧ f j = 1)
    (hMinus : ∃ i j, H i j ≠ 0 ∧ f i = -1 ∧ f j = -1)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    K * ctx.ω.matrix ≠ ε • ctx.ω.matrix := by
  intro hKω
  obtain ⟨k,u,v,huv,hRead⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
  obtain ⟨d,c,hE⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKer ctx.T ctx.hT_mem k
  let s : ℂ := if k.1 = 0 then 1 else -1
  have hs : ε * s = 1 ∨ ε * s = -1 := by
    rcases hε with rfl | rfl <;> by_cases hk : k.1 = 0 <;> norm_num [s, hk]
  have hEdge : ∃ i j, H i j ≠ 0 ∧ f j = -(ε * s) := by
    rcases hs with hp | hm
    · obtain ⟨i,j,he,_,hj⟩ := hMinus
      exact ⟨i,j,he,by rwa [hp]⟩
    · obtain ⟨i,j,he,_,hj⟩ := hPlus
      exact ⟨i,j,he,by simpa [hm] using hj⟩
  obtain ⟨i,j,he,hf⟩ := hEdge
  have hij : i ≠ j := fun eq => he (eq ▸ hDiag i)
  have hSign := reached_population_single_matter_sign ctx K f ε hε hKω hWeighted k
  have hEntry := congrFun (congrFun hSign i) j
  change (compressedEffect ctx.ω.matrix ctx.T k * Matrix.diagonal f) i j =
    ((ε * s) • compressedEffect ctx.ω.matrix ctx.T k) i j at hEntry
  rw [Matrix.mul_diagonal, hE, Matrix.smul_apply, smul_eq_mul, hf] at hEntry
  simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
    Matrix.smul_apply, smul_eq_mul] at hEntry
  have hc : (c : ℂ) = 0 := by
    rcases hs with hp | hm
    · rw [hp] at hEntry
      exact (mul_eq_zero.mp (show (c : ℂ) * H i j = 0 by linear_combination -hEntry / 2)).resolve_right he
    · rw [hm] at hEntry
      exact (mul_eq_zero.mp (show (c : ℂ) * H i j = 0 by linear_combination hEntry / 2)).resolve_right he
  exact hRead (by rw [hE, hc, zero_smul, add_zero, Matrix.diagonal_apply_ne _ huv])

/-- When the phase graph has no singleton component, each reached sign must
carry an edge. This gives single-matter-sign exclusion on all-large graphs
without restricting the bus size. -/
theorem strict_phase_not_single_matter_sign_of_nonsingleton_components
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSize : ∀ d : GraphComp H hH, 2 ≤ (compSet H hH d).card)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    K * ctx.ω.matrix ≠ ε • ctx.ω.matrix := by
  have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
  have hEdge := strict_phase_reached_sign_constant_on_edges ctx H hKer f hf hConj
  have hHasEdge (x : Qubit × B) : ∃ y, H x y ≠ 0 := by
    let d := compOf H hH x
    have hNot : ¬ compSet H hH d ⊆ {x} := by
      intro hs
      have hCard := Finset.card_le_card hs
      rw [Finset.card_singleton] at hCard
      have hd := hSize d
      omega
    obtain ⟨y,hy,hyx⟩ := Finset.not_subset.mp hNot
    have hPath := (compOf_eq_iff H hH x y).mp ((Finset.mem_filter.mp hy).2).symm
    cases hPath using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hyx (Finset.mem_singleton_self _)).elim
    | @head u v hv _ _ => exact ⟨v, hv.2⟩
  have hWithSign (a : ℂ) (ha : ∃ i, f i = a) : ∃ i j, H i j ≠ 0 ∧ f i = a ∧ f j = a := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hHasEdge i
    exact ⟨i,j,hj,hi,(hEdge i j hj).symm.trans hi⟩
  let b : B := Classical.choice inferInstance
  have hb : f (1,b) = -f (0,b) := neg_eq_iff_eq_neg.mp (hOpp b).symm
  have hSigns : (∃ i, f i = 1) ∧ (∃ i, f i = -1) := by
    rcases hf (0,b) with h | h
    · exact ⟨⟨(0,b),h⟩,⟨(1,b),by simpa only [h] using hb⟩⟩
    · exact ⟨⟨(1,b),by simpa only [h,neg_neg] using hb⟩,⟨(0,b),h⟩⟩
  exact strict_phase_not_single_matter_sign ctx H hH hDiag hNe hKer K f hWeighted
    (hWithSign 1 hSigns.1) (hWithSign (-1) hSigns.2) ε hε

omit [Nonempty B] in
/-- A reached sign that varies within order zero requires two distinct
large connected components in that same order. -/
theorem all_large_bus_card_of_reached_sign
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (f : Qubit × B → ℂ) (hVar : ∃ b c : B, f (0,b) ≠ f (0,c))
    (hF : ∀ i j, H i j ≠ 0 → f i = f j)
    (hOrder : ∀ i j, H i j ≠ 0 → i.1 = j.1)
    (hLarge : ∀ d : GraphComp H hH, 4 ≤ (compSet H hH d).card) :
    8 ≤ Fintype.card B := by
  have hReach {i j : Qubit × B} (h : graphReach H i j) : i.1 = j.1 ∧ f i = f j := by
    induction h with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ he ih => exact ⟨ih.1.trans (hOrder _ _ he.2), ih.2.trans (hF _ _ he.2)⟩
  obtain ⟨b,c,hbc⟩ := hVar
  let S := compSet H hH (compOf H hH (0,b))
  let U := compSet H hH (compOf H hH (0,c))
  have hS (i : Qubit × B) (hi : i ∈ S) : i.1 = 0 ∧ f i = f (0,b) := by
    have hc := (Finset.mem_filter.mp hi).2
    exact hReach ((compOf_eq_iff H hH _ _).mp hc)
  have hU (i : Qubit × B) (hi : i ∈ U) : i.1 = 0 ∧ f i = f (0,c) := by
    have hc := (Finset.mem_filter.mp hi).2
    exact hReach ((compOf_eq_iff H hH _ _).mp hc)
  have hDisjoint : Disjoint S U := Finset.disjoint_left.mpr fun i hi hj =>
    hbc ((hS i hi).2.symm.trans (hU i hj).2)
  let inOrder : B ↪ Qubit × B := ⟨fun a => (0,a), fun _ _ he => congrArg Prod.snd he⟩
  have hSub : S ∪ U ⊆ Finset.univ.map inOrder := by
    intro i hi
    have hz : i.1 = 0 := (Finset.mem_union.mp hi).elim (fun h => (hS i h).1) (fun h => (hU i h).1)
    exact Finset.mem_map.mpr ⟨i.2, Finset.mem_univ _, Prod.ext hz.symm rfl⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisjoint, Finset.card_map, Finset.card_univ] at hCard
  have h₁ : 4 ≤ S.card := hLarge _
  have h₂ : 4 ≤ U.card := hLarge _
  omega

/-- In the literal all-large G16 branch each order has at least eight labels.
In particular there is no eight-label mediator in this branch. -/
theorem ctx_reached_all_large_g16_bus_card
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
    (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKer (-1) hSlice g hg).1)
    (hLarge : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card) :
    8 ≤ rest := by
  obtain ⟨f,_,_,hF,hVar⟩ :=
    ctx_reached_comparison_strict_phase_all_bus kappa m hBase hShadow hBg
      e hOrder ctx hω hT H hDiag hNe hKer
  let c := compOf H hH (0, Classical.choice ‹Nonempty (Fin rest)›)
  have hSame := r3_ge3_g16_all_edges_same_order ctx H hH hDiag hNe hKer hSlice
    hr c (hLarge c) g hg hG16
  have hFour (d : GraphComp H hH) : 4 ≤ (compSet H hH d).card := by
    rw [(r3_g16_comp_structure ctx hr H hH hDiag hNe hKer hSlice d (hLarge d) g hg hG16).1]
  simpa only [Fintype.card_fin] using
    all_large_bus_card_of_reached_sign H hH f (hVar 0) hF hSame hFour

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish
