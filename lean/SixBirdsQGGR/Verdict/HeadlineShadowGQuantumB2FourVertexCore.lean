import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch

/-! # Universal 4-Vertex `(2, 2)` Involution Core & Non-Bipartite Closure

Foundation module imported by `HeadlineShadowGQuantumB2ConnectedGe3.lean` (strictly standard-3
axioms `[propext, Quot.sound, Classical.choice]`, zero `sorry`/`admit`/`axiom`):

1. **Section 1 — Universal Connected 4-Vertex `(2, 2)` Involution Machinery & `r = 2` Type-I Slice Extraction.**
2. **Section 2A — Exact Polar Two-Projector `ActiveSliceForm`, Nuclear POP Kill & Non-Bipartite No-Zero-Diag.**
3. **Section 2B — Row-Gram Identities, Non-Bipartite Unitary/Involution Dichotomy, Universal
   `structII_caseII_4vertex_false`, Complete Non-Bipartite Possibility `(α)` Elimination
   (`nonbipartite_4vertex_alpha_active_false`), Universal Possibility `(β)` Dual-Diagonal Kill
   (`beta_dual_diag_false`), and Passive-Site `PreservesZ` vs `IsProductLocalA` Dichotomy + PPT.**
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexCore
open FrozenCarrier Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2SignedC4
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Universal Connected 4-Vertex `(2, 2)` Involution Machinery & `r = 2` Type-I Slice Extraction -/

section Universal4VertexInvolutionCore

/-- Helper: two linearly independent `2 × 2` complex matrices admit a `2 × 2` entry submatrix
with nonzero determinant. -/
theorem exists_det_ne_zero_of_linearIndep_qubit
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0) :
    ∃ (p1 q1 p2 q2 : Qubit), B0 p1 q1 * B1 p2 q2 - B0 p2 q2 * B1 p1 q1 ≠ 0 := by
  by_contra hAll
  push_neg at hAll
  have hB0_ne : B0 ≠ 0 := by
    intro h0
    have := (hIndep 1 0 (by simp [h0])).1
    exact one_ne_zero this
  have hEx0 : ∃ p1 q1 : Qubit, B0 p1 q1 ≠ 0 := by
    by_contra h; push_neg at h
    apply hB0_ne; ext p q; exact h p q
  obtain ⟨p1, q1, hp1⟩ := hEx0
  have hDep : (-B1 p1 q1) • B0 + (B0 p1 q1) • B1 = 0 := by
    ext p2 q2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    have h := hAll p1 q1 p2 q2
    linear_combination h
  have := (hIndep (-B1 p1 q1) (B0 p1 q1) hDep).2
  exact hp1 this

/-- **Literal `ctx.hAnn` `r = 2` Type-I Individual Slice-Gram Extraction (Site `A`):**
For ANY `r = 2` Type-I state `ω = |0⟩⟨0|_A ⊗ B_0 + |1⟩⟨1|_A ⊗ B_1` with linearly independent
`B_0, B_1 : CMatrix Qubit Qubit`, literal `ctx.hAnn` extracts **BOTH** individual column-slice
Gram families `(gBlk g a2' 0)ᴴ * gBlk g a1' 0 ∈ InStrictB2L H` and
`(gBlk g a2' 1)ᴴ * gBlk g a1' 1 ∈ InStrictB2L H`! -/
theorem localA_r2_typeI_slice_grams_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (a1' a2' : Qubit) :
    InStrictB2L H ((gBlk g a2' 0)ᴴ * gBlk g a1' 0) ∧
    InStrictB2L H ((gBlk g a2' 1)ᴴ * gBlk g a1' 1) := by
  obtain ⟨p1, q1, p2, q2, hDet⟩ := exists_det_ne_zero_of_linearIndep_qubit B0 B1 hIndep
  let G0 := (gBlk g a2' 0)ᴴ * gBlk g a1' 0
  let G1 := (gBlk g a2' 1)ᴴ * gBlk g a1' 1
  have hCombo : ∀ p q : Qubit, InStrictB2L H (B0 p q • G0 + B1 p q • G1) := by
    intro p q
    have hW := localA_matter_weighted_gram_in_L ctx H hDiag hNe hKern g hg a1' a2' p q
    have hEq : (∑ a1 : Qubit, ∑ a2 : Qubit,
          ctx.ω.matrix (a1, p) (a2, q) • ((gBlk g a2' a2)ᴴ * gBlk g a1' a1)) =
        B0 p q • G0 + B1 p q • G1 := by
      simp only [Fin.sum_univ_two, hω, ↓reduceIte, zero_ne_one, one_ne_zero, zero_smul,
        add_zero, zero_add, G0, G1]
    rwa [hEq] at hW
  have hL1 := hCombo p1 q1
  have hL2 := hCombo p2 q2
  let det : ℂ := B0 p1 q1 * B1 p2 q2 - B0 p2 q2 * B1 p1 q1
  have hG0 : InStrictB2L H G0 := by
    have hComb := inStrictB2L_smul det⁻¹
      (inStrictB2L_add (inStrictB2L_smul (B1 p2 q2) hL1) (inStrictB2L_smul (-B1 p1 q1) hL2))
    have hEq : det⁻¹ • (B1 p2 q2 • (B0 p1 q1 • G0 + B1 p1 q1 • G1) +
        (-B1 p1 q1) • (B0 p2 q2 • G0 + B1 p2 q2 • G1)) = G0 := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have h1 : B1 p2 q2 * (B0 p1 q1 * G0 i j + B1 p1 q1 * G1 i j) +
          -B1 p1 q1 * (B0 p2 q2 * G0 i j + B1 p2 q2 * G1 i j) = det * G0 i j := by
        simp only [det]; ring
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hDet, one_mul]
    rwa [hEq] at hComb
  have hG1 : InStrictB2L H G1 := by
    have hComb := inStrictB2L_smul det⁻¹
      (inStrictB2L_add (inStrictB2L_smul (-B0 p2 q2) hL1) (inStrictB2L_smul (B0 p1 q1) hL2))
    have hEq : det⁻¹ • ((-B0 p2 q2) • (B0 p1 q1 • G0 + B1 p1 q1 • G1) +
        B0 p1 q1 • (B0 p2 q2 • G0 + B1 p2 q2 • G1)) = G1 := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have h1 : -B0 p2 q2 * (B0 p1 q1 * G0 i j + B1 p1 q1 * G1 i j) +
          B0 p1 q1 * (B0 p2 q2 * G0 i j + B1 p2 q2 * G1 i j) = det * G1 i j := by
        simp only [det]; ring
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hDet, one_mul]
    rwa [hEq] at hComb
  exact ⟨hG0, hG1⟩

/-- Adjoint companion of `localA_r2_typeI_slice_grams_in_L` (`B_{a2', a} * B_{a1', a}ᴴ ∈ L_H`
for EVERY `a1', a2', a` via `ctx.hG_adj`!). -/
theorem localA_r2_typeI_adj_slice_grams_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (a1 a2 : Qubit) :
    InStrictB2L H (gBlk g 0 a2 * (gBlk g 0 a1)ᴴ) ∧
    InStrictB2L H (gBlk g 1 a2 * (gBlk g 1 a1)ᴴ) := by
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have h := localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω gᴴ hgAdj a1 a2
  have hBlk : ∀ r s : Qubit, gBlk gᴴ r s = (gBlk g s r)ᴴ := fun r s => by ext i j; rfl
  simpa only [hBlk, Matrix.conjTranspose_conjTranspose] using h

/-- **Universal Off-Diagonal Norm Bound on ANY Connected 4-Vertex Zero-Diagonal Hermitian Involution:**
For EVERY `i ≠ j`, strictly `‖H i j‖ ^ 2 < 1`!
(If `‖H i j‖ ^ 2 = 1`, then `{i, j}` forms a disconnected 2-vertex component, contradicting
connectedness on 4 vertices!) -/
theorem connected_4vertex_involution_offdiag_norm_lt_one {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hCard : 3 ≤ Fintype.card M)
    (hH : H.IsHermitian) (hSq : H * H = 1) (hConn : IsConnectedGraph H) :
    ∀ i j : M, i ≠ j → ‖H i j‖ ^ 2 < 1 := by
  have hSym : ∀ u v : M, H v u = star (H u v) := fun u v => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
  have hRowSum : ∀ u : M, ∑ v : M, ‖H u v‖ ^ 2 = 1 := by
    intro u
    have h := congrArg Complex.re (congrFun (congrFun hSq u) u)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
    have hTerm : ∀ v : M, (H u v * H v u).re = ‖H u v‖ ^ 2 := fun v => by
      rw [hSym u v, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa only [hTerm] using h
  intro i j hij
  have hLe : ‖H i j‖ ^ 2 ≤ 1 := by
    rw [← hRowSum i]
    exact Finset.single_le_sum (f := fun v : M => ‖H i v‖ ^ 2)
      (fun v _ => sq_nonneg _) (Finset.mem_univ j)
  by_contra hNotLt
  have hEq1 : ‖H i j‖ ^ 2 = 1 := le_antisymm hLe (not_lt.mp hNotLt)
  have hZero_i : ∀ l : M, l ≠ j → H i l = 0 := by
    intro l hlj
    have hRest : ∑ v ∈ Finset.univ.erase j, ‖H i v‖ ^ 2 = 0 := by
      have hAdd := Finset.add_sum_erase Finset.univ (fun v : M => ‖H i v‖ ^ 2) (Finset.mem_univ j)
      dsimp only at hAdd
      rw [hRowSum i, hEq1] at hAdd
      linarith
    have hMem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
    have h0 : ‖H i l‖ ^ 2 = 0 :=
      le_antisymm (hRest ▸ Finset.single_le_sum (f := fun v : M => ‖H i v‖ ^ 2)
        (fun v _ => sq_nonneg _) hMem) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hEq1_ji : ‖H j i‖ ^ 2 = 1 := by rw [hSym i j, norm_star]; exact hEq1
  have hZero_j : ∀ l : M, l ≠ i → H j l = 0 := by
    intro l hli
    have hRest : ∑ v ∈ Finset.univ.erase i, ‖H j v‖ ^ 2 = 0 := by
      have hAdd := Finset.add_sum_erase Finset.univ (fun v : M => ‖H j v‖ ^ 2) (Finset.mem_univ i)
      dsimp only at hAdd
      rw [hRowSum j, hEq1_ji] at hAdd
      linarith
    have hMem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩
    have h0 : ‖H j l‖ ^ 2 = 0 :=
      le_antisymm (hRest ▸ Finset.single_le_sum (f := fun v : M => ‖H j v‖ ^ 2)
        (fun v _ => sq_nonneg _) hMem) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  -- Pick a third vertex `k ∉ {i, j}` (exists since `3 ≤ card M`):
  have hCardPair : ({i, j} : Finset M).card ≤ 2 := Finset.card_le_two
  have hExK : ∃ k : M, k ≠ i ∧ k ≠ j := by
    by_contra hNone
    push_neg at hNone
    have hSub : (Finset.univ : Finset M) ⊆ {i, j} := by
      intro x _
      by_cases hxi : x = i
      · simp [hxi]
      · simp [hNone x hxi]
    have hLe2 : Fintype.card M ≤ 2 :=
      le_trans (Finset.card_le_card hSub) hCardPair
    omega
  obtain ⟨k, hki, hkj⟩ := hExK
  -- Any path starting in `{i, j}` stays inside `{i, j}`, contradicting `hConn i k`:
  have hTrap : ∀ {u v : M},
      Relation.ReflTransGen (fun a b : M => a ≠ b ∧ H a b ≠ 0) u v →
      (u = i ∨ u = j) → (v = i ∨ v = j) := by
    intro u v hPath
    induction hPath with
    | refl => exact id
    | tail _ hstep ih =>
      intro hu
      rcases ih hu with rfl | rfl
      · right; by_contra hne; exact hstep.2 (hZero_i _ hne)
      · left; by_contra hne; exact hstep.2 (hZero_j _ hne)
  rcases hTrap (hConn i k) (Or.inl rfl) with rfl | rfl
  · exact hki rfl
  · exact hkj rfl

/-- **3-Line Universal No-2-Sparse-Eigenvector Lemma:**
On ANY connected zero-diagonal Hermitian involution `H` on `|M| ≥ 3` vertices, NO nonzero
eigenvector `H *ᵥ v = ± v` can be supported on a 2-element set `{p, q}`! -/
theorem connected_involution_eigvec_no_2sparse {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hCard : 3 ≤ Fintype.card M)
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (v : M → ℂ) (hv : H.mulVec v = (s : ℂ) • v)
    (p q : M) (hpq : p ≠ q) (hSupp : ∀ r : M, r ≠ p → r ≠ q → v r = 0) :
    v = 0 := by
  have hSym : H q p = star (H p q) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq q) p).symm
  have hNormLt : ‖H p q‖ ^ 2 < 1 :=
    connected_4vertex_involution_offdiag_norm_lt_one H hCard hH hSq hConn p q hpq
  have hp_eq : H p q * v q = (s : ℂ) * v p := by
    have h := congrFun hv p
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    have hSum : ∑ x : M, H p x * v x = H p q * v q := by
      rw [Finset.sum_eq_single q]
      · intro x _ hxq
        by_cases hxp : x = p
        · subst hxp; rw [hDiag x, zero_mul]
        · rw [hSupp x hxp hxq, mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ q)).elim
    rwa [hSum] at h
  have hq_eq : H q p * v p = (s : ℂ) * v q := by
    have h := congrFun hv q
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    have hSum : ∑ x : M, H q x * v x = H q p * v p := by
      rw [Finset.sum_eq_single p]
      · intro x _ hxp
        by_cases hxq : x = q
        · subst hxq; rw [hDiag x, zero_mul]
        · rw [hSupp x hxp hxq, mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ p)).elim
    rwa [hSum] at h
  have hsNorm : ‖(s : ℂ)‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have hnp : ‖H p q‖ * ‖v q‖ = ‖v p‖ := by
    have h := congrArg norm hp_eq
    simpa only [norm_mul, hsNorm, one_mul] using h
  have hnq : ‖H p q‖ * ‖v p‖ = ‖v q‖ := by
    have h := congrArg norm hq_eq
    rw [hSym, norm_mul, norm_star, norm_mul, hsNorm, one_mul] at h
    exact h
  have hvp0 : v p = 0 := by
    have h1 : (1 - ‖H p q‖ ^ 2) * ‖v p‖ = 0 := by
      calc (1 - ‖H p q‖ ^ 2) * ‖v p‖ = ‖v p‖ - ‖H p q‖ * (‖H p q‖ * ‖v p‖) := by ring
        _ = ‖v p‖ - ‖H p q‖ * ‖v q‖ := by rw [hnq]
        _ = 0 := by linarith
    have hPos : 1 - ‖H p q‖ ^ 2 ≠ 0 := by linarith
    exact norm_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hPos)
  have hvq0 : v q = 0 := by
    rw [hvp0, norm_zero, mul_zero] at hnq
    exact norm_eq_zero.mp hnq.symm
  ext r
  by_cases hrp : r = p
  · subst hrp; exact hvp0
  · by_cases hrq : r = q
    · subst hrq; exact hvq0
    · exact hSupp r hrp hrq

/-- **Constructive 4-Vertex Involution Geometry Dichotomy (`connected_4vertex_involution_bipartite_or_triangle`):**
EVERY connected zero-diagonal Hermitian involution `H` on ANY 4-element type `M` either:
1. admits an explicit diagonal-phase `WeightedSignedC4Gauge M H` (for some `(cs, sn) ∈ S¹`, `cs ≠ 0, sn ≠ 0`), OR
2. contains an explicit triangle `a - b - c - a` (`H a b ≠ 0 ∧ H b c ≠ 0 ∧ H c a ≠ 0`)! -/
theorem connected_4vertex_involution_bipartite_or_triangle {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hCard : Fintype.card M = 4)
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H) :
    Nonempty (WeightedSignedC4Gauge M H) ∨
    (∃ a b c : M, H a b ≠ 0 ∧ H b c ≠ 0 ∧ H c a ≠ 0) := by
  by_cases hTri : ∃ a b c : M, H a b ≠ 0 ∧ H b c ≠ 0 ∧ H c a ≠ 0
  · exact Or.inr hTri
  · left
    push_neg at hTri
    have hSym : ∀ u v : M, H v u = star (H u v) := fun u v => by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
    have hSymNe : ∀ {u v : M}, H u v ≠ 0 → H v u ≠ 0 := fun h => by
      rw [hSym]; exact star_ne_zero.mpr h
    -- Every vertex has degree ≥ 2 (if degree ≤ 1, then `(H^2)_{uu} = 1` forces `‖H u w‖^2 = 1`, contradicting `< 1`):
    have hDegGe2 : ∀ u : M, ∃ w1 w2 : M, w1 ≠ w2 ∧ H u w1 ≠ 0 ∧ H u w2 ≠ 0 := by
      intro u
      have hRow : ∑ v : M, ‖H u v‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (congrFun (congrFun hSq u) u)
        simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
        have hTerm : ∀ v : M, (H u v * H v u).re = ‖H u v‖ ^ 2 := fun v => by
          rw [hSym u v, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simpa only [hTerm] using h
      have hEx1 : ∃ w1 : M, H u w1 ≠ 0 := by
        by_contra h0; push_neg at h0
        have hS0 : ∑ v : M, ‖H u v‖ ^ 2 = 0 := Finset.sum_eq_zero fun v _ => by simp [h0 v]
        linarith
      obtain ⟨w1, hw1⟩ := hEx1
      have huw1 : u ≠ w1 := fun h => hw1 (by subst h; exact hDiag u)
      have hLt1 : ‖H u w1‖ ^ 2 < 1 :=
        connected_4vertex_involution_offdiag_norm_lt_one H (by omega) hH hSq hConn u w1 huw1
      have hEx2 : ∃ w2 : M, w2 ≠ w1 ∧ H u w2 ≠ 0 := by
        by_contra h0; push_neg at h0
        have hEq : ∑ v : M, ‖H u v‖ ^ 2 = ‖H u w1‖ ^ 2 := by
          rw [Finset.sum_eq_single w1]
          · intro v _ hvw1; simp [h0 v hvw1]
          · intro h; exact (h (Finset.mem_univ w1)).elim
        linarith
      obtain ⟨w2, hw21, hw2⟩ := hEx2
      exact ⟨w1, w2, hw21.symm, hw1, hw2⟩
    -- Pick a vertex `v0`, two distinct neighbors `v2, v3`, and the unique remaining 4th vertex `v1`:
    haveI : Nonempty M := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := ‹Nonempty M›
    obtain ⟨v2, v3, hv23, h02, h03⟩ := hDegGe2 v0
    have hv02 : v0 ≠ v2 := fun h => h02 (by subst h; exact hDiag v0)
    have hv03 : v0 ≠ v3 := fun h => h03 (by subst h; exact hDiag v0)
    have h23 : H v2 v3 = 0 := hTri v0 v2 v3 h02 |> fun f => by
      by_contra h23'
      exact hSymNe h03 (f h23')
    have h32 : H v3 v2 = 0 := by rw [hSym, h23, star_zero]
    -- Find the 4th vertex `v1 ∉ {v0, v2, v3}`:
    have hExV1 : ∃ v1 : M, v1 ≠ v0 ∧ v1 ≠ v2 ∧ v1 ≠ v3 := by
      by_contra hNone; push_neg at hNone
      have hSub : (Finset.univ : Finset M) ⊆ {v0, v2, v3} := by
        intro x _
        by_cases h0 : x = v0
        · simp [h0]
        · by_cases h2 : x = v2
          · simp [h2]
          · simp [hNone x h0 h2]
      have hLe3 : Fintype.card M ≤ 3 :=
        le_trans (Finset.card_le_card hSub) Finset.card_le_three
      omega
    obtain ⟨v1, hv10, hv12, hv13⟩ := hExV1
    -- `v1` has degree ≥ 2; since `H` is triangle-free, `v1` cannot be adjacent to `v0`, so `v1` is adjacent to BOTH `v2` and `v3`!
    obtain ⟨u1, u2, hu12, h1u1, h1u2⟩ := hDegGe2 v1
    have h01 : H v0 v1 = 0 := by
      by_contra h01'
      have h10' : H v1 v0 ≠ 0 := hSymNe h01'
      have hNot2 : H v1 v2 = 0 := hTri v0 v1 v2 h01' |> fun f => by
        by_contra h12'; exact hSymNe h02 (f h12')
      have hNot3 : H v1 v3 = 0 := hTri v0 v1 v3 h01' |> fun f => by
        by_contra h13'; exact hSymNe h03 (f h13')
      have hOnly0 : ∀ x : M, H v1 x ≠ 0 → x = v0 := by
        intro x hx
        have hSub : ({v0, v1, v2, v3} : Finset M) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          have hC4 : ({v0, v1, v2, v3} : Finset M).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hv10.symm, hv02, hv03]),
                Finset.card_insert_of_notMem (by simp [hv12, hv13]),
                Finset.card_insert_of_notMem (by simp [hv23]),
                Finset.card_singleton]
          rw [Finset.card_univ, hCard, hC4]
        have hxMem : x ∈ ({v0, v1, v2, v3} : Finset M) := hSub.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
        rcases hxMem with h0 | h1 | h2 | h3
        · exact h0
        · subst h1; exact (hx (hDiag x)).elim
        · subst h2; exact (hx hNot2).elim
        · subst h3; exact (hx hNot3).elim
      exact hu12 ((hOnly0 u1 h1u1).trans (hOnly0 u2 h1u2).symm)
    have h10 : H v1 v0 = 0 := by rw [hSym, h01, star_zero]
    have hIn23 : ∀ x : M, H v1 x ≠ 0 → x = v2 ∨ x = v3 := by
      intro x hx
      have hSub : ({v0, v1, v2, v3} : Finset M) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        have hC4 : ({v0, v1, v2, v3} : Finset M).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hv10.symm, hv02, hv03]),
              Finset.card_insert_of_notMem (by simp [hv12, hv13]),
              Finset.card_insert_of_notMem (by simp [hv23]),
              Finset.card_singleton]
        rw [Finset.card_univ, hCard, hC4]
      have hxMem : x ∈ ({v0, v1, v2, v3} : Finset M) := hSub.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
      rcases hxMem with h0 | h1 | h2 | h3
      · subst h0; exact (hx h10).elim
      · subst h1; exact (hx (hDiag x)).elim
      · exact Or.inl h2
      · exact Or.inr h3
    have h12_13 : H v1 v2 ≠ 0 ∧ H v1 v3 ≠ 0 := by
      rcases hIn23 u1 h1u1 with rfl | rfl <;> rcases hIn23 u2 h1u2 with rfl | rfl
      · exact (hu12 rfl).elim
      · exact ⟨h1u1, h1u2⟩
      · exact ⟨h1u2, h1u1⟩
      · exact (hu12 rfl).elim
    -- Build the explicit bijection `e : Fin 4 ≃ M` (`0 ↦ v0, 1 ↦ v1, 2 ↦ v2, 3 ↦ v3`):
    let f : Fin 4 → M := ![v0, v1, v2, v3]
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact (hv10.symm hij).elim
      · exact (hv02 hij).elim
      · exact (hv03 hij).elim
      · exact (hv10 hij).elim
      · exact (hv12 hij).elim
      · exact (hv13 hij).elim
      · exact (hv02.symm hij).elim
      · exact (hv12.symm hij).elim
      · exact (hv23 hij).elim
      · exact (hv03.symm hij).elim
      · exact (hv13.symm hij).elim
      · exact (hv23.symm hij).elim
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hCard]⟩
    let e : Fin 4 ≃ M := Equiv.ofBijective f hf_bij
    exact bipartite_connected_c4_involution_to_weightedGauge H hH hSq e
      ⟨hDiag v0, h01, h10, hDiag v1⟩ ⟨hDiag v2, h23, h32, hDiag v3⟩
      h02 h03 h12_13.1 h12_13.2

/-- **Universal Commutant in `InStrictB2L H` on ANY Connected Hermitian Involution `H`:**
Any `M ∈ InStrictB2L H` commuting with `H` equals `α • P_0 + β • P_1`! -/
theorem connected_involution_commutant_in_L {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (M : CMatrix J J) (hL : InStrictB2L H M) (hComm : M * H = H * M) :
    ∃ α β : ℂ,
      M = α • (((1 / 2 : ℝ) : ℂ) • (1 + H)) + β • (((1 / 2 : ℝ) : ℂ) • (1 - H)) := by
  rcases hL with ⟨d, c, rfl⟩
  have hD : Matrix.diagonal d * H = H * Matrix.diagonal d := by
    have h1 := hComm
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at h1
    exact add_right_cancel h1
  have hD' : Matrix.diagonal d * (Matrix.diagonal (fun _ : J => (0 : ℂ)) + (1 : ℂ) • H) =
      (Matrix.diagonal (fun _ : J => (0 : ℂ)) + (1 : ℂ) • H) * Matrix.diagonal d := by
    simpa [Matrix.diagonal_zero] using hD
  obtain ⟨d0, hd0⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn
    (fun _ => 0) 1 one_ne_zero d hD'
  refine ⟨d0 + c, d0 - c, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, hd0 i]
  by_cases h : i = j <;> (simp [h]; ring)

/-- **Universal 5-Line 4-Vertex Sector-Determinant Identities:**
For ANY zero-diagonal Hermitian involution `H : CMatrix (Fin 4) (Fin 4)` (`Hᴴ = H, H i i = 0, H^2 = 1`),
`P_0 = (1/2)(1 + H)`, `P_1 = (1/2)(1 - H)`, and ANY `M = diag(d) + c • H` (`d : Fin 4 → ℝ`, `c : ℝ`):
1. `Tr(P_0 M) = (1/2) (∑ i, d i) + 2 c` and `Tr(P_1 M) = (1/2) (∑ i, d i) - 2 c`,
2. `(Tr(P_0 M))^2 - Tr((P_0 M)^2) = 2 c^2 + c (∑ i, d i) + (1/4) ∑ i, ∑ j, if i = j then 0 else (1 - ‖H i j‖^2) * d i * d j`,
3. `(Tr(P_1 M))^2 - Tr((P_1 M)^2) = 2 c^2 - c (∑ i, d i) + (1/4) ∑ i, ∑ j, if i = j then 0 else (1 - ‖H i j‖^2) * d i * d j`. -/
theorem universal_4vertex_sector_det_identities
    (H : CMatrix (Fin 4) (Fin 4)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1)
    (d : Fin 4 → ℝ) (c : ℝ) :
    let P0 : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + H)
    let P1 : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 - H)
    let M : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H
    let S : ℝ := ∑ i : Fin 4, d i
    let Q : ℝ := (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
      if i = j then 0 else (1 - ‖H i j‖ ^ 2) * d i * d j
    Matrix.trace (P0 * M) = ((S / 2 + 2 * c : ℝ) : ℂ) ∧
    Matrix.trace (P1 * M) = ((S / 2 - 2 * c : ℝ) : ℂ) ∧
    (Matrix.trace (P0 * M)) ^ 2 - Matrix.trace ((P0 * M) * (P0 * M)) =
      ((2 * c ^ 2 + c * S + Q : ℝ) : ℂ) ∧
    (Matrix.trace (P1 * M)) ^ 2 - Matrix.trace ((P1 * M) * (P1 * M)) =
      ((2 * c ^ 2 - c * S + Q : ℝ) : ℂ) := by
  intro P0 P1 M S Q
  let D : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => (d i : ℂ))
  have hSym : ∀ i j : Fin 4, H j i = star (H i j) := fun i j => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  have hTr1 : Matrix.trace (1 : CMatrix (Fin 4) (Fin 4)) = 4 := by
    simp [Matrix.trace]
  have hTrH : Matrix.trace H = 0 := by
    simp [Matrix.trace, hDiag]
  have hTrD : Matrix.trace D = (S : ℂ) := by
    simp [Matrix.trace, D, S]
  have hTrHD : Matrix.trace (H * D) = 0 := by
    simp [Matrix.trace, D, Matrix.mul_diagonal, hDiag]
  have hTrDH : Matrix.trace (D * H) = 0 := by
    simp [Matrix.trace, D, Matrix.diagonal_mul, hDiag]
  have hTrP0 : Matrix.trace P0 = 2 := by
    simp only [P0, Matrix.trace_smul, Matrix.trace_add, hTr1, hTrH, add_zero, smul_eq_mul]
    push_cast; ring
  have hTrP1 : Matrix.trace P1 = 2 := by
    simp only [P1, Matrix.trace_smul, Matrix.trace_sub, hTr1, hTrH, sub_zero, smul_eq_mul]
    push_cast; ring
  have hP0_idem : P0 * P0 = P0 := by
    simp only [P0, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hP1_idem : P1 * P1 = P1 := by
    simp only [P1, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hP0H : P0 * H = P0 := by
    simp only [P0, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hP1H : P1 * H = -P1 := by
    simp only [P1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hTrP0D : Matrix.trace (P0 * D) = ((S / 2 : ℝ) : ℂ) := by
    simp only [P0, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_add, hTrD, hTrHD, add_zero, smul_eq_mul]
    push_cast; ring
  have hTrP1D : Matrix.trace (P1 * D) = ((S / 2 : ℝ) : ℂ) := by
    simp only [P1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_sub, hTrD, hTrHD, sub_zero, smul_eq_mul]
    push_cast; ring
  have hP0M_eq : P0 * M = P0 * D + (c : ℂ) • P0 := by
    simp only [M, D, Matrix.mul_add, Matrix.mul_smul, hP0H]
  have hP1M_eq : P1 * M = P1 * D - (c : ℂ) • P1 := by
    simp only [M, D, Matrix.mul_add, Matrix.mul_smul, hP1H, smul_neg, sub_eq_add_neg]
  have hTrP0M : Matrix.trace (P0 * M) = ((S / 2 + 2 * c : ℝ) : ℂ) := by
    rw [hP0M_eq, Matrix.trace_add, Matrix.trace_smul, hTrP0D, hTrP0, smul_eq_mul]
    push_cast; ring
  have hTrP1M : Matrix.trace (P1 * M) = ((S / 2 - 2 * c : ℝ) : ℂ) := by
    rw [hP1M_eq, Matrix.trace_sub, Matrix.trace_smul, hTrP1D, hTrP1, smul_eq_mul]
    push_cast; ring
  -- Compute `Tr((P0 * D)^2)` and `Tr((P1 * D)^2)` explicitly:
  have hTrHDHD : Matrix.trace (H * D * H * D) =
      (((∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else ‖H i j‖ ^ 2 * d i * d j : ℝ)) : ℂ) := by
    have hAssoc : H * D * H * D = (H * D) * (H * D) := by simp [Matrix.mul_assoc]
    have hHD : ∀ i j : Fin 4, (H * D) i j = H i j * (d j : ℂ) := fun i j => by
      simp [D, Matrix.mul_diagonal]
    rw [hAssoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hHD]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hDiag i]
    · simp only [hij, ↓reduceIte]
      rw [hSym i j]
      have hMul : H i j * (d j : ℂ) * (star (H i j) * (d i : ℂ)) =
          (H i j * (starRingEnd ℂ) (H i j)) * (d i : ℂ) * (d j : ℂ) := by
        simp only [Complex.star_def]; ring
      rw [hMul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
  have hTrD2 : Matrix.trace (D * D) = (((∑ i : Fin 4, d i ^ 2 : ℝ)) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      ↓reduceIte]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by ring
  have hTrDHD : Matrix.trace (D * H * D) = 0 := by
    simp [Matrix.trace, D, Matrix.diagonal_mul, Matrix.mul_diagonal, hDiag]
  have hTrP0D_sq : Matrix.trace ((P0 * D) * (P0 * D)) =
      (((1 / 4 : ℝ) * (∑ i : Fin 4, d i ^ 2) +
        (1 / 4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else ‖H i j‖ ^ 2 * d i * d j) : ℝ) : ℂ) := by
    have hExp : (P0 * D) * (P0 * D) =
        (((1 / 4 : ℝ) : ℂ)) • (D * D + D * H * D + H * D * D + H * D * H * D) := by
      simp only [P0, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_assoc]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
    have hTrHDD : Matrix.trace (H * D * D) = 0 := by
      have h1 : Matrix.trace (H * D * D) = Matrix.trace (D * H * D) := by
        rw [Matrix.trace_mul_comm (H * D) D]; simp [Matrix.mul_assoc]
      rw [h1, hTrDHD]
    rw [hExp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      hTrD2, hTrDHD, hTrHDD, hTrHDHD, add_zero, add_zero, smul_eq_mul]
    push_cast; ring
  have hTrP1D_sq : Matrix.trace ((P1 * D) * (P1 * D)) =
      (((1 / 4 : ℝ) * (∑ i : Fin 4, d i ^ 2) +
        (1 / 4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else ‖H i j‖ ^ 2 * d i * d j) : ℝ) : ℂ) := by
    have hExp : (P1 * D) * (P1 * D) =
        (((1 / 4 : ℝ) : ℂ)) • (D * D - D * H * D - H * D * D + H * D * H * D) := by
      simp only [P1, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_assoc]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
    have hTrHDD : Matrix.trace (H * D * D) = 0 := by
      have h1 : Matrix.trace (H * D * D) = Matrix.trace (D * H * D) := by
        rw [Matrix.trace_mul_comm (H * D) D]; simp [Matrix.mul_assoc]
      rw [h1, hTrDHD]
    rw [hExp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      hTrD2, hTrDHD, hTrHDD, hTrHDHD, sub_zero, sub_zero, smul_eq_mul]
    push_cast; ring
  have hSsq : S ^ 2 = (∑ i : Fin 4, d i ^ 2) +
      ∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else d i * d j := by
    simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
    have hSplit : ∀ i : Fin 4, (∑ j : Fin 4, d i * d j) =
        d i * d i + ∑ j : Fin 4, if i = j then 0 else d i * d j := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j => d i * d j) (Finset.mem_univ i)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun j => if i = j then (0 : ℝ) else d i * d j)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hne]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hSplit i), Finset.sum_add_distrib]
  have hQ_eq : (1 / 4 : ℝ) * S ^ 2 -
      ((1 / 4 : ℝ) * (∑ i : Fin 4, d i ^ 2) +
        (1 / 4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else ‖H i j‖ ^ 2 * d i * d j)) = Q := by
    rw [hSsq]
    simp only [Q]
    have hDiff : (∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else d i * d j) -
        (∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else ‖H i j‖ ^ 2 * d i * d j) =
        ∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else (1 - ‖H i j‖ ^ 2) * d i * d j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h]; ring
    linarith
  have hTrP0M_sq : Matrix.trace ((P0 * M) * (P0 * M)) =
      Matrix.trace ((P0 * D) * (P0 * D)) + ((c * S + 2 * c ^ 2 : ℝ) : ℂ) := by
    have hEq : (P0 * M) * (P0 * M) =
        (P0 * D) * (P0 * D) + (c : ℂ) • (P0 * D * P0) + (c : ℂ) • (P0 * P0 * D) +
          ((c : ℂ) * (c : ℂ)) • (P0 * P0) := by
      simp only [hP0M_eq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul, Matrix.mul_assoc]
      abel
    have hTrPDP : Matrix.trace (P0 * D * P0) = ((S / 2 : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_cycle, hP0_idem, hTrP0D]
    rw [hEq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, hTrPDP, hP0_idem, hTrP0D, hTrP0]
    simp only [smul_eq_mul]
    push_cast; ring
  have hTrP1M_sq : Matrix.trace ((P1 * M) * (P1 * M)) =
      Matrix.trace ((P1 * D) * (P1 * D)) + ((-c * S + 2 * c ^ 2 : ℝ) : ℂ) := by
    have hEq : (P1 * M) * (P1 * M) =
        (P1 * D) * (P1 * D) - (c : ℂ) • (P1 * D * P1) - (c : ℂ) • (P1 * P1 * D) +
          ((c : ℂ) * (c : ℂ)) • (P1 * P1) := by
      simp only [hP1M_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, smul_smul, Matrix.mul_assoc]
      abel
    have hTrPDP : Matrix.trace (P1 * D * P1) = ((S / 2 : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_cycle, hP1_idem, hTrP1D]
    rw [hEq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, hTrPDP, hP1_idem, hTrP1D, hTrP1]
    simp only [smul_eq_mul]
    push_cast; ring
  refine ⟨hTrP0M, hTrP1M, ?_, ?_⟩
  · rw [hTrP0M, hTrP0M_sq, hTrP0D_sq, ← hQ_eq]
    push_cast; ring
  · rw [hTrP1M, hTrP1M_sq, hTrP1D_sq, ← hQ_eq]
    push_cast; ring

/-- Helper: for any rank-1 matrix `ketBra u u`, `(Tr(ketBra u u))^2 = Tr((ketBra u u)^2)`. -/
theorem trace_ketBra_sq_eq {J : Type*} [Fintype J] [DecidableEq J] (u : J → ℂ) :
    (Matrix.trace (ketBra u u)) ^ 2 - Matrix.trace (ketBra u u * ketBra u u) = 0 := by
  have h1 : Matrix.trace (ketBra u u) = vecIP u u := by
    simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, vecIP]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ketBra u u * ketBra u u = (vecIP u u) • ketBra u u := by
    ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, vecIP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2, Matrix.trace_smul, h1, smul_eq_mul]; ring

/-- Helper: for any idempotent `P` (`P * P = P`), `Tr(P * M) = Tr(P * M * P)` and
`Tr((P * M)^2) = Tr((P * M * P)^2)`. -/
theorem trace_proj_mul_eq {J : Type*} [Fintype J] [DecidableEq J]
    (P M : CMatrix J J) (hIdem : P * P = P) :
    Matrix.trace (P * M) = Matrix.trace (P * M * P) ∧
    Matrix.trace ((P * M) * (P * M)) = Matrix.trace ((P * M * P) * (P * M * P)) := by
  constructor
  · rw [Matrix.trace_mul_cycle, hIdem]
  · calc Matrix.trace ((P * M) * (P * M))
        = Matrix.trace ((P * P) * M * (P * P) * M) := by rw [hIdem]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (P * (P * M * P * (P * M))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((P * M * P) * (P * M * P)) := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- **Universal 5-Line 4-Vertex Rank-1 Sector Kill (`P_0` with `c ≥ 0`):**
On ANY connected 4-vertex zero-diagonal Hermitian involution `H`, if `M = diag(d) + c • H` has
`d i ≥ 0`, `∑ d i = 1`, `c ≥ 0`, AND `P_0 * M * P_0 = ketBra u u` (rank ≤ 1), then
`c = 0`, `M` is a computational-basis rank-1 projector `|e_π⟩⟨e_π|`, and `Tr(M * M) = 1`! -/
theorem universal_4vertex_rank1_sector_kills_c_ge0
    (H : CMatrix (Fin 4) (Fin 4)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i) (hdSum : ∑ i : Fin 4, d i = 1)
    (c : ℝ) (hc : 0 ≤ c) (u : Fin 4 → ℂ)
    (hRank1 : (((1 / 2 : ℝ) : ℂ) • (1 + H)) *
        (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H) *
        (((1 / 2 : ℝ) : ℂ) • (1 + H)) = ketBra u u) :
    c = 0 ∧ (∀ i j : Fin 4, i ≠ j → d i * d j = 0) ∧
    Matrix.trace ((Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H) *
                  (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H)) = 1 := by
  let P0 : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + H)
  let M : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H
  have hP0_idem : P0 * P0 = P0 := by
    simp only [P0, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  obtain ⟨_, _, hDet0, _⟩ := universal_4vertex_sector_det_identities H hH hDiag hSq d c
  obtain ⟨hT1, hT2⟩ := trace_proj_mul_eq P0 M hP0_idem
  have hZeroC : (Matrix.trace (P0 * M)) ^ 2 - Matrix.trace ((P0 * M) * (P0 * M)) = 0 := by
    rw [hT1, hT2, hRank1]; exact trace_ketBra_sq_eq u
  rw [hDet0, hdSum] at hZeroC
  have hZeroR : 2 * c ^ 2 + c * 1 + (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
      (if i = j then 0 else (1 - ‖H i j‖ ^ 2) * d i * d j) = 0 := by exact_mod_cast hZeroC
  have hTermNonneg : ∀ i j : Fin 4,
      0 ≤ (if i = j then (0 : ℝ) else (1 - ‖H i j‖ ^ 2) * d i * d j) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hLt := connected_4vertex_involution_offdiag_norm_lt_one H (by simp) hH hSq hConn i j hij
      have h1 : 0 ≤ 1 - ‖H i j‖ ^ 2 := by linarith
      exact mul_nonneg (mul_nonneg h1 (hd i)) (hd j)
  have hQNonneg : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
      (if i = j then (0 : ℝ) else (1 - ‖H i j‖ ^ 2) * d i * d j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hTermNonneg i j
  have hc0 : c = 0 := by nlinarith [sq_nonneg c]
  have hQ0 : ∑ i : Fin 4, ∑ j : Fin 4,
      (if i = j then (0 : ℝ) else (1 - ‖H i j‖ ^ 2) * d i * d j) = 0 := by nlinarith
  have hdProd0 : ∀ i j : Fin 4, i ≠ j → d i * d j = 0 := by
    intro i j hij
    have hRow0 : ∑ l : Fin 4, (if i = l then (0 : ℝ) else (1 - ‖H i l‖ ^ 2) * d i * d l) = 0 := by
      have hLe := Finset.single_le_sum
        (f := fun r : Fin 4 => ∑ l : Fin 4, if r = l then (0 : ℝ) else (1 - ‖H r l‖ ^ 2) * d r * d l)
        (fun r _ => Finset.sum_nonneg fun l _ => hTermNonneg r l) (Finset.mem_univ i)
      dsimp only at hLe
      have hGe : 0 ≤ ∑ l : Fin 4, (if i = l then (0 : ℝ) else (1 - ‖H i l‖ ^ 2) * d i * d l) :=
        Finset.sum_nonneg fun l _ => hTermNonneg i l
      linarith
    have hCell0 : (1 - ‖H i j‖ ^ 2) * d i * d j = 0 := by
      have hLe := Finset.single_le_sum
        (f := fun l : Fin 4 => if i = l then (0 : ℝ) else (1 - ‖H i l‖ ^ 2) * d i * d l)
        (fun l _ => hTermNonneg i l) (Finset.mem_univ j)
      simp only [hij, ↓reduceIte] at hLe
      have hGe : 0 ≤ (1 - ‖H i j‖ ^ 2) * d i * d j := by simpa [hij] using hTermNonneg i j
      linarith
    have hPos : 1 - ‖H i j‖ ^ 2 ≠ 0 := by
      linarith [connected_4vertex_involution_offdiag_norm_lt_one H (by simp) hH hSq hConn i j hij]
    rw [mul_assoc] at hCell0
    exact (mul_eq_zero.mp hCell0).resolve_left hPos
  have hSumSq : ∑ i : Fin 4, d i ^ 2 = 1 := by
    have h1 : (∑ i : Fin 4, d i) ^ 2 = 1 := by rw [hdSum]; norm_num
    have hExp : (∑ i : Fin 4, d i) ^ 2 = ∑ i : Fin 4, d i ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · ring
      · intro j _ hji; exact hdProd0 i j hji.symm
      · intro h0; exact (h0 (Finset.mem_univ i)).elim
    linarith
  have hTrSq : Matrix.trace (M * M) = 1 := by
    simp only [M, hc0, Complex.ofReal_zero, zero_smul, add_zero, Matrix.diagonal_mul_diagonal,
      Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte]
    have hEq : (∑ i : Fin 4, (d i : ℂ) * (d i : ℂ)) = ((∑ i : Fin 4, d i ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hEq, hSumSq, Complex.ofReal_one]
  exact ⟨hc0, hdProd0, hTrSq⟩

/-- Symmetric `P_1` version with `c ≤ 0`. -/
theorem universal_4vertex_rank1_sector_kills_c_le0
    (H : CMatrix (Fin 4) (Fin 4)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i) (hdSum : ∑ i : Fin 4, d i = 1)
    (c : ℝ) (hc : c ≤ 0) (v : Fin 4 → ℂ)
    (hRank1 : (((1 / 2 : ℝ) : ℂ) • (1 - H)) *
        (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H) *
        (((1 / 2 : ℝ) : ℂ) • (1 - H)) = ketBra v v) :
    c = 0 ∧ (∀ i j : Fin 4, i ≠ j → d i * d j = 0) ∧
    Matrix.trace ((Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H) *
                  (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H)) = 1 := by
  have hNegH : (-H).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH.eq]
  have hNegDiag : ∀ i, (-H) i i = 0 := fun i => by simp [hDiag i]
  have hNegSq : (-H) * (-H) = 1 := by simp [hSq]
  have hNegConn : IsConnectedGraph (-H) := by
    intro a b
    have hPath := hConn a b
    induction hPath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ⟨hstep.1, by simp [hstep.2]⟩
  have hRank1' : (((1 / 2 : ℝ) : ℂ) • (1 + (-H))) *
      (Matrix.diagonal (fun i => (d i : ℂ)) + ((-c : ℝ) : ℂ) • (-H)) *
      (((1 / 2 : ℝ) : ℂ) • (1 + (-H))) = ketBra v v := by
    simpa [sub_eq_add_neg, smul_neg] using hRank1
  obtain ⟨hc0, hProd0, hTr⟩ := universal_4vertex_rank1_sector_kills_c_ge0 (-H) hNegH hNegDiag
    hNegSq hNegConn d hd hdSum (-c) (by linarith) v hRank1'
  have hc0' : c = 0 := by linarith
  refine ⟨hc0', hProd0, ?_⟩
  simpa [hc0, hc0'] using hTr

/-- **Universal Dual Rank-1 Sector Kill (ANY `c ∈ ℝ`!):**
If BOTH `P_0 * M * P_0` and `P_1 * M * P_1` have rank ≤ 1, then regardless of the sign of `c`,
we have `c = 0`, `∀ i ≠ j, d i * d j = 0`, and `Tr(M * M) = 1`! -/
theorem universal_4vertex_dual_rank1_forces_rank1_diag
    (H : CMatrix (Fin 4) (Fin 4)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i) (hdSum : ∑ i : Fin 4, d i = 1)
    (c : ℝ) (u v : Fin 4 → ℂ)
    (hR0 : (((1 / 2 : ℝ) : ℂ) • (1 + H)) *
        (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H) *
        (((1 / 2 : ℝ) : ℂ) • (1 + H)) = ketBra u u)
    (hR1 : (((1 / 2 : ℝ) : ℂ) • (1 - H)) *
        (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H) *
        (((1 / 2 : ℝ) : ℂ) • (1 - H)) = ketBra v v) :
    c = 0 ∧ (∀ i j : Fin 4, i ≠ j → d i * d j = 0) ∧
    Matrix.trace ((Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H) *
                  (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H)) = 1 := by
  by_cases hc : 0 ≤ c
  · exact universal_4vertex_rank1_sector_kills_c_ge0 H hH hDiag hSq hConn d hd hdSum c hc u hR0
  · exact universal_4vertex_rank1_sector_kills_c_le0 H hH hDiag hSq hConn d hd hdSum c (le_of_not_ge hc) v hR1

/-- **Universal `p_0 |u⟩⟨u| + p_1 |w⟩⟨w| = α • P` Rigidity Lemma:**
For any `p0, p1 > 0` (`p0 + p1 = 1`), rank-2 projector `P` (`P * P = P`, `Tr P = 2`), and two
vectors `u, w` of equal positive squared norm `r > 0`, if
`(p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra w w = α • P`, then
**`p0 = 1 / 2 ∧ p1 = 1 / 2 ∧ vecIP u w = 0`**! -/
theorem two_rank1_equal_norm_eq_scalar_P_forces_half_and_orth {J : Type*} [Fintype J] [DecidableEq J]
    (P : CMatrix J J) (hIdem : P * P = P) (hTrP : Matrix.trace P = 2)
    (p0 p1 r : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1) (hr : 0 < r)
    (u w : J → ℂ) (hu : vecIP u u = (r : ℂ)) (hw : vecIP w w = (r : ℂ))
    (α : ℂ)
    (hEq : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra w w = α • P) :
    p0 = 1 / 2 ∧ p1 = 1 / 2 ∧ vecIP u w = 0 := by
  have hTrKB : ∀ x : J → ℂ, Matrix.trace (ketBra x x) = vecIP x x := fun x => by
    simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, vecIP]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hTr1 := congrArg Matrix.trace hEq
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    hTrKB u, hTrKB w, hu, hw, hTrP, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hTr1
  have hα : α = ((r / 2 : ℝ) : ℂ) := by
    have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
    push_cast
    linear_combination (hTr1.symm + (r : ℂ) * hSumC) / 2
  have hMulKB : ∀ x y : J → ℂ, ketBra x x * ketBra y y = vecIP x y • ketBra x y := fun x y => by
    ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, vecIP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hTrXY : ∀ x y : J → ℂ, Matrix.trace (ketBra x y) = vecIP y x := fun x y => by
    simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, vecIP]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hIP_sym : vecIP w u = star (vecIP u w) := by
    simp only [vecIP, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hSqEq : ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra w w) *
      ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra w w) = (α • P) * (α • P) := by rw [hEq]
  have hTr2 := congrArg Matrix.trace hSqEq
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hMulKB, hIdem, Matrix.trace_add, Matrix.trace_smul, hTrXY, hTrP, hu, hw, hα, smul_eq_mul] at hTr2
  rw [hIP_sym] at hTr2
  have hNormSq : vecIP u w * star (vecIP u w) = ((‖vecIP u w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hEqC : ((((p0 ^ 2 + p1 ^ 2 - 1 / 2) * r ^ 2 + 2 * p0 * p1 * ‖vecIP u w‖ ^ 2 : ℝ)) : ℂ) = 0 := by
    push_cast at hTr2 hNormSq ⊢
    linear_combination hTr2 - 2 * (p0 : ℂ) * (p1 : ℂ) * hNormSq
  have hEqR : (1 / 2 : ℝ) * (p0 - p1) ^ 2 * r ^ 2 + 2 * p0 * p1 * ‖vecIP u w‖ ^ 2 = 0 := by
    have hR : (p0 ^ 2 + p1 ^ 2 - 1 / 2) * r ^ 2 + 2 * p0 * p1 * ‖vecIP u w‖ ^ 2 = 0 := by
      exact_mod_cast hEqC
    have hId : p0 ^ 2 + p1 ^ 2 - 1 / 2 = (1 / 2 : ℝ) * (p0 - p1) ^ 2 := by nlinarith
    rw [hId] at hR
    exact hR
  have hT1_nn : 0 ≤ (1 / 2 : ℝ) * (p0 - p1) ^ 2 * r ^ 2 := by positivity
  have hT2_nn : 0 ≤ 2 * p0 * p1 * ‖vecIP u w‖ ^ 2 := by positivity
  have hDiff0 : (p0 - p1) ^ 2 * r ^ 2 = 0 := by linarith
  have hp01 : p0 = p1 := by
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    have h1 : (p0 - p1) ^ 2 = 0 := (mul_eq_zero.mp hDiff0).resolve_right hr2
    linarith [sq_eq_zero_iff.mp h1]
  have hNorm0 : ‖vecIP u w‖ ^ 2 = 0 := by
    have h1 : 2 * p0 * p1 * ‖vecIP u w‖ ^ 2 = 0 := by linarith
    have hPos : 2 * p0 * p1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1).resolve_left hPos
  exact ⟨by linarith, by linarith, norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm0)⟩

end Universal4VertexInvolutionCore

/-! ### Section 2: Active-Slice CS/SVD Normal Form & Complete Non-Bipartite 4-Vertex `(2, 2)` Closure -/

section ActiveSliceAndNonBipartite4Vertex

/-- A column slice `a : Qubit` of a local gate `g` is passive iff all four of its mediator Grams
`(gBlk g r a)ᴴ * gBlk g s a` are purely diagonal (zero off-diagonal shadow). -/
def IsPassiveColSlice {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (a : Qubit) : Prop :=
  ∀ r s : Qubit, ∀ i j : M, i ≠ j → ((gBlk g r a)ᴴ * gBlk g s a) i j = 0

/-- A local gate `g` is passive iff BOTH column slices `0, 1` have purely diagonal mediator Grams. -/
def IsPassiveLocalA {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  IsPassiveColSlice g 0 ∧ IsPassiveColSlice g 1

/-- Orthogonal unit partner of a qubit vector `u : Qubit → ℂ`: `v = (-star (u 1), star (u 0))`. -/
def orthQubitVec (u : Qubit → ℂ) : Qubit → ℂ :=
  ![-(star (u 1)), star (u 0)]

theorem orthQubitVec_norm_eq (u : Qubit → ℂ) :
    vecIP (orthQubitVec u) (orthQubitVec u) = vecIP u u := by
  simp only [vecIP, orthQubitVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_neg, star_star]
  ring

theorem orthQubitVec_ip_self (u : Qubit → ℂ) :
    vecIP u (orthQubitVec u) = 0 := by
  simp only [vecIP, orthQubitVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem orthQubitVec_ip_eq (u w : Qubit → ℂ) :
    vecIP (orthQubitVec u) (orthQubitVec w) = star (vecIP u w) := by
  simp only [vecIP, orthQubitVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_neg, star_star, star_add, star_mul']
  ring

theorem orthQubitVec_proj_add (u : Qubit → ℂ) (hu : vecIP u u = 1) (r s : Qubit) :
    u r * star (u s) + orthQubitVec u r * star (orthQubitVec u s) = if r = s then 1 else 0 := by
  have hu' : (starRingEnd ℂ) (u 0) * u 0 + (starRingEnd ℂ) (u 1) * u 1 = 1 := by
    simpa [vecIP, Fin.sum_univ_two, Complex.star_def] using hu
  fin_cases r <;> fin_cases s <;>
    simp [orthQubitVec]
  · linear_combination hu'
  · ring
  · ring
  · linear_combination hu'

/-- **Exact CS/SVD Two-Projector Normal Form for an Active Column-0 Slice:**
Directly extracted from unitarity `gᴴ * g = 1, g * gᴴ = 1` + column-0 & column-1 Grams in
`InStrictB2L H` + `¬ IsPassiveColSlice g 0`, with ZERO extra assumptions! -/
structure ActiveSliceForm {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) where
  s0 : M → ℝ
  γ0 : ℝ
  ρ0 : ℝ
  hρ0_pos : 0 < ρ0
  hγ0_ne : γ0 ≠ 0
  hAnti : Matrix.diagonal (fun i => (s0 i : ℂ)) * H + H * Matrix.diagonal (fun i => (s0 i : ℂ)) = 0
  Gtilde : CMatrix M M
  hGtilde_def : Gtilde = ((ρ0⁻¹ : ℝ) : ℂ) • (Matrix.diagonal (fun i => (s0 i : ℂ)) + (γ0 : ℂ) • H)
  hGtilde_herm : Gtilde.IsHermitian
  hGtilde_sq : Gtilde * Gtilde = 1
  V0 : CMatrix M M
  hV0_l : V0ᴴ * V0 = 1
  hV0_r : V0 * V0ᴴ = 1
  W : CMatrix M M
  hW_l : Wᴴ * W = 1
  hW_r : W * Wᴴ = 1
  u0p : Qubit → ℂ
  u0m : Qubit → ℂ
  hu0p : vecIP u0p u0p = 1
  hu0m : vecIP u0m u0m = 1
  hip_lt : ‖vecIP u0p u0m‖ < 1
  hBlk0 : ∀ r : Qubit,
    gBlk g r 0 = u0p r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde))) +
                 u0m r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)))
  hBlk1 : ∀ r : Qubit,
    gBlk g r 1 = orthQubitVec u0p r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)) * W) +
                 orthQubitVec u0m r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) * W)
  hQ1_in_L : InStrictB2L H (Wᴴ * Gtilde * W)

/-- Helper: exact two-projector polar factorization of `(A, Cu)` with
`Aᴴ A = (1/2) I + ρ Gtilde`, `Cuᴴ Cu = (1/2) I - ρ Gtilde`, `Aᴴ Cu = c0 • I`,
`ρ > 0`, `ρ^2 + ‖c0‖^2 = 1/4`, `Gtildeᴴ = Gtilde`, `Gtilde^2 = 1`. -/
theorem exact_polar_two_projector {M : Type*} [Fintype M] [DecidableEq M]
    (A Cu Gtilde : CMatrix M M) (ρ : ℝ) (hρ : 0 < ρ)
    (c0 : ℂ) (hCircle : ρ ^ 2 + ‖c0‖ ^ 2 = 1 / 4)
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hAA : Aᴴ * A = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) + (ρ : ℂ) • Gtilde)
    (hCC : Cuᴴ * Cu = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) - (ρ : ℂ) • Gtilde)
    (hAC : Aᴴ * Cu = c0 • (1 : CMatrix M M)) :
    let Pp : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
    let Pm : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
    let mp : ℝ := 1 / 2 + ρ
    let mm : ℝ := 1 / 2 - ρ
    ∃ (V : CMatrix M M) (eφ : ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ eφ * star eφ = 1 ∧
      A = V * (((Real.sqrt mp : ℝ) : ℂ) • Pp + ((Real.sqrt mm : ℝ) : ℂ) • Pm) ∧
      Cu = eφ • (V * (((Real.sqrt mm : ℝ) : ℂ) • Pp + ((Real.sqrt mp : ℝ) : ℂ) • Pm)) := by
  intro Pp Pm mp mm
  have hPp_herm : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hG_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_herm : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hG_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPpAddPm : Pp + Pm = 1 := by
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have hmp_pos : 0 < mp := by dsimp [mp]; linarith
  have hmm_nn : 0 ≤ mm := by
    have hρ_le : ρ ≤ 1 / 2 := by nlinarith [sq_nonneg ‖c0‖]
    dsimp [mm]; linarith
  have hAA_spec : Aᴴ * A = (mp : ℂ) • Pp + (mm : ℂ) • Pm := by
    rw [hAA]; ext i j
    simp only [mp, mm, Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have hCC_spec : Cuᴴ * Cu = (mm : ℂ) • Pp + (mp : ℂ) • Pm := by
    rw [hCC]; ext i j
    simp only [mp, mm, Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have hCA : Cuᴴ * A = star c0 • (1 : CMatrix M M) := by
    have h := congrArg Matrix.conjTranspose hAC
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one] using h
  have hmp_mm : mp * mm = ‖c0‖ ^ 2 := by dsimp [mp, mm]; nlinarith
  by_cases hc0 : c0 = 0
  · have hρ_half : ρ = 1 / 2 := by
      have h1 : ρ ^ 2 = (1 / 2) ^ 2 := by simp [hc0] at hCircle; linarith
      nlinarith
    have hmp1 : mp = 1 := by dsimp [mp]; linarith
    have hmm0 : mm = 0 := by dsimp [mm]; linarith
    let V : CMatrix M M := A * Pp + Cu * Pm
    have hAPm : A * Pm = 0 := by
      apply matrix_eq_zero_of_conjTranspose_mul_self_eq_zero
      calc (A * Pm)ᴴ * (A * Pm) = Pm * (Aᴴ * A) * Pm := by
            rw [Matrix.conjTranspose_mul, hPm_herm]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [hAA_spec, hmp1, hmm0]
            simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
              hPmPp, Matrix.zero_mul]
    have hCuPp : Cu * Pp = 0 := by
      apply matrix_eq_zero_of_conjTranspose_mul_self_eq_zero
      calc (Cu * Pp)ᴴ * (Cu * Pp) = Pp * (Cuᴴ * Cu) * Pp := by
            rw [Matrix.conjTranspose_mul, hPp_herm]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [hCC_spec, hmp1, hmm0]
            simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, zero_add,
              hPpPm, Matrix.zero_mul]
    have hVV : Vᴴ * V = 1 := by
      calc Vᴴ * V = (Pp * Aᴴ + Pm * Cuᴴ) * (A * Pp + Cu * Pm) := by
            simp only [V, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hPp_herm, hPm_herm]
        _ = Pp * (Aᴴ * A) * Pp + Pp * (Aᴴ * Cu) * Pm + Pm * (Cuᴴ * A) * Pp + Pm * (Cuᴴ * Cu) * Pm := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        _ = Pp + Pm := by
            rw [hAA_spec, hCC_spec, hAC, hCA, hc0, star_zero, zero_smul, hmp1, hmm0]
            simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
              zero_add, Matrix.mul_zero, Matrix.zero_mul, hPp2, hPm2]
        _ = 1 := hPpAddPm
    refine ⟨V, 1, hVV, mul_eq_one_comm.mp hVV, by simp, ?_, ?_⟩
    · simp only [hmp1, hmm0, Real.sqrt_one, Real.sqrt_zero, Complex.ofReal_one, Complex.ofReal_zero,
        one_smul, zero_smul, add_zero, V, Matrix.add_mul, Matrix.mul_assoc, hPp2, hPmPp,
        Matrix.mul_zero]
      calc A = A * (Pp + Pm) := by rw [hPpAddPm, Matrix.mul_one]
        _ = A * Pp := by rw [Matrix.mul_add, hAPm, add_zero]
    · simp only [hmp1, hmm0, Real.sqrt_one, Real.sqrt_zero, Complex.ofReal_one, Complex.ofReal_zero,
        one_smul, zero_smul, zero_add, V, Matrix.add_mul, Matrix.mul_assoc, hPpPm, hPm2,
        Matrix.mul_zero]
      calc Cu = Cu * (Pp + Pm) := by rw [hPpAddPm, Matrix.mul_one]
        _ = Cu * Pm := by rw [Matrix.mul_add, hCuPp, zero_add]
  · -- Branch `c0 ≠ 0`: `mm > 0`, `√mp > 0`, `√mm > 0`!
    have hNormPos : 0 < ‖c0‖ := norm_pos_iff.mpr hc0
    have hmm_pos : 0 < mm := by nlinarith
    let α : ℝ := Real.sqrt mp
    let β : ℝ := Real.sqrt mm
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hmp_pos
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr hmm_pos
    have hα_sq : α * α = mp := Real.mul_self_sqrt hmp_pos.le
    have hβ_sq : β * β = mm := Real.mul_self_sqrt hmm_pos.le
    have hαβ : α * β = ‖c0‖ := by
      dsimp [α, β]; rw [← Real.sqrt_mul hmp_pos.le, hmp_mm, Real.sqrt_sq hNormPos.le]
    let eφ : ℂ := c0 / (‖c0‖ : ℂ)
    have heφ : eφ * star eφ = 1 := by
      have hNormNe : (‖c0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNormPos.ne'
      simp only [eφ, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rw [sq]; exact div_self (mul_ne_zero hNormNe hNormNe)
    let Dinv : CMatrix M M := ((α⁻¹ : ℝ) : ℂ) • Pp + ((β⁻¹ : ℝ) : ℂ) • Pm
    let V : CMatrix M M := A * Dinv
    have hDinv_herm : Dinvᴴ = Dinv := by
      simp only [Dinv, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_herm, hPm_herm,
        Complex.star_def, Complex.conj_ofReal]
    have hVV : Vᴴ * V = 1 := by
      have hαC : ((α⁻¹ : ℝ) : ℂ) * (mp : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← hα_sq]; push_cast; field_simp [hα_pos.ne']
      have hβC : ((β⁻¹ : ℝ) : ℂ) * (mm : ℂ) * ((β⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← hβ_sq]; push_cast; field_simp [hβ_pos.ne']
      calc Vᴴ * V = Dinv * (Aᴴ * A) * Dinv := by
            simp only [V, Matrix.conjTranspose_mul, hDinv_herm, Matrix.mul_assoc]
        _ = (((α⁻¹ : ℝ) : ℂ) • Pp + ((β⁻¹ : ℝ) : ℂ) • Pm) *
            ((mp : ℂ) • Pp + (mm : ℂ) • Pm) *
            (((α⁻¹ : ℝ) : ℂ) • Pp + ((β⁻¹ : ℝ) : ℂ) • Pm) := by rw [hAA_spec]
        _ = (((α⁻¹ : ℝ) : ℂ) * (mp : ℂ) * ((α⁻¹ : ℝ) : ℂ)) • Pp +
            (((β⁻¹ : ℝ) : ℂ) * (mm : ℂ) * ((β⁻¹ : ℝ) : ℂ)) • Pm := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add, mul_assoc]
        _ = Pp + Pm := by rw [hαC, hβC, one_smul, one_smul]
        _ = 1 := hPpAddPm
    have hA_eq : A = V * (((α : ℝ) : ℂ) • Pp + ((β : ℝ) : ℂ) • Pm) := by
      have hα1 : (α : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hα_pos.ne']
      have hβ1 : (β : ℂ) * ((β⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hβ_pos.ne']
      symm
      calc V * (((α : ℝ) : ℂ) • Pp + ((β : ℝ) : ℂ) • Pm)
          = A * (Dinv * (((α : ℝ) : ℂ) • Pp + ((β : ℝ) : ℂ) • Pm)) := by
            simp only [V, Matrix.mul_assoc]
        _ = A * (Pp + Pm) := by
            congr 1
            simp only [Dinv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add, hα1, hβ1, one_smul]
        _ = A := by rw [hPpAddPm, Matrix.mul_one]
    have hCu_eq : Cu = eφ • (V * (((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm)) := by
      let Target := eφ • (V * (((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm))
      have hDiff : (Cu - Target)ᴴ * (Cu - Target) = 0 := by
        have hVT : Targetᴴ * Target = (mm : ℂ) • Pp + (mp : ℂ) • Pm := by
          have hS_herm : (((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm)ᴴ =
              (((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm) := by
            simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_herm, hPm_herm,
              Complex.star_def, Complex.conj_ofReal]
          calc Targetᴴ * Target
              = (eφ * star eφ) • ((((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm) * (Vᴴ * V) *
                  (((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm)) := by
                simp only [Target, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hS_herm,
                  Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            _ = (((β : ℝ) : ℂ) * (β : ℂ)) • Pp + (((α : ℝ) : ℂ) * (α : ℂ)) • Pm := by
                rw [heφ, one_smul, hVV, Matrix.mul_one]
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                  smul_smul, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
            _ = (mm : ℂ) • Pp + (mp : ℂ) • Pm := by
                have h1 : ((β : ℝ) : ℂ) * (β : ℂ) = (mm : ℂ) := by exact_mod_cast hβ_sq
                have h2 : ((α : ℝ) : ℂ) * (α : ℂ) = (mp : ℂ) := by exact_mod_cast hα_sq
                rw [h1, h2]
        have hCT : Cuᴴ * Target = (mm : ℂ) • Pp + (mp : ℂ) • Pm := by
          have hc0_eq : star c0 * eφ = (‖c0‖ : ℂ) := by
            have hNormNe : (‖c0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNormPos.ne'
            simp only [eφ]
            rw [mul_div_assoc', mul_comm (star c0) c0, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
            push_cast; rw [sq]; exact mul_div_cancel_right₀ _ hNormNe
          have hP1 : (‖c0‖ : ℂ) * ((β : ℂ) * ((α⁻¹ : ℝ) : ℂ)) = (mm : ℂ) := by
            rw [← hαβ, ← hβ_sq]; push_cast; field_simp [hα_pos.ne']
          have hP2 : (‖c0‖ : ℂ) * ((α : ℂ) * ((β⁻¹ : ℝ) : ℂ)) = (mp : ℂ) := by
            rw [← hαβ, ← hα_sq]; push_cast; field_simp [hβ_pos.ne']
          calc Cuᴴ * Target
              = eφ • ((Cuᴴ * A) * (Dinv * (((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm))) := by
                simp only [Target, V, Matrix.mul_smul, Matrix.mul_assoc]
            _ = (star c0 * eφ) • (Dinv * (((β : ℝ) : ℂ) • Pp + ((α : ℝ) : ℂ) • Pm)) := by
                rw [hCA, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm eφ (star c0)]
            _ = ((‖c0‖ : ℂ) * ((β : ℂ) * ((α⁻¹ : ℝ) : ℂ))) • Pp +
                ((‖c0‖ : ℂ) * ((α : ℂ) * ((β⁻¹ : ℝ) : ℂ))) • Pm := by
                rw [hc0_eq]
                simp only [Dinv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                  smul_add, smul_smul, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
            _ = (mm : ℂ) • Pp + (mp : ℂ) • Pm := by rw [hP1, hP2]
        have hTC : Targetᴴ * Cu = (mm : ℂ) • Pp + (mp : ℂ) • Pm := by
          have h := congrArg Matrix.conjTranspose hCT
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_herm, hPm_herm,
            Complex.star_def, Complex.conj_ofReal] at h
          exact h
        calc (Cu - Target)ᴴ * (Cu - Target)
            = Cuᴴ * Cu - Cuᴴ * Target - Targetᴴ * Cu + Targetᴴ * Target := by
              simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
          _ = 0 := by rw [hCC_spec, hCT, hTC, hVT]; abel
      exact sub_eq_zero.mp (matrix_eq_zero_of_conjTranspose_mul_self_eq_zero _ hDiff)
    exact ⟨V, eφ, hVV, mul_eq_one_comm.mp hVV, heφ, hA_eq, hCu_eq⟩

/-- Helper: given column-0 CS/SVD form `gBlk g r 0 = u0p r • (V0 * Pp) + u0m r • (V0 * Pm)`,
extracts the unitary `W` for column-1 with `gBlk g r 1 = orthQubitVec u0p r • (V0 * Pp * W) + ...`
and `Wᴴ * Gtilde * W ∈ InStrictB2L H`. -/
theorem active_slice_col1_extension {M : Type*} [Fintype M] [DecidableEq M]
    (H Gtilde V0 : CMatrix M M)
    (hGtilde_herm : Gtilde.IsHermitian) (hGtilde_sq : Gtilde * Gtilde = 1)
    (hV0_l : V0ᴴ * V0 = 1) (hV0_r : V0 * V0ᴴ = 1)
    (u0p u0m : Qubit → ℂ) (hu0p : vecIP u0p u0p = 1) (hu0m : vecIP u0m u0m = 1)
    (hip_lt : ‖vecIP u0p u0m‖ < 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hSum1 : (gBlk g 0 1)ᴴ * gBlk g 0 1 + (gBlk g 1 1)ᴴ * gBlk g 1 1 = 1)
    (hOrth01 : (gBlk g 0 0)ᴴ * gBlk g 0 1 + (gBlk g 1 0)ᴴ * gBlk g 1 1 = 0)
    (hGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 1)ᴴ * gBlk g s 1))
    (hBlk0 : ∀ r : Qubit,
      gBlk g r 0 = u0p r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde))) +
                   u0m r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)))) :
    ∃ W : CMatrix M M,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ r : Qubit,
        gBlk g r 1 = orthQubitVec u0p r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)) * W) +
                     orthQubitVec u0m r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) * W)) ∧
      InStrictB2L H (Wᴴ * Gtilde * W) := by
  let Pp : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
  let Pm : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
  have hPp_herm : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_herm : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPpAddPm : Pp + Pm = 1 := by
    ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  let vp := orthQubitVec u0p
  let vm := orthQubitVec u0m
  let W : CMatrix M M :=
    Pp * (star (vp 0) • (V0ᴴ * gBlk g 0 1) + star (vp 1) • (V0ᴴ * gBlk g 1 1)) +
    Pm * (star (vm 0) • (V0ᴴ * gBlk g 0 1) + star (vm 1) • (V0ᴴ * gBlk g 1 1))
  have hOrthPp : Pp * (star (u0p 0) • (V0ᴴ * gBlk g 0 1) + star (u0p 1) • (V0ᴴ * gBlk g 1 1)) = 0 := by
    have h1 := congrArg (fun X => Pp * X) hOrth01
    dsimp only at h1
    rw [hBlk0 0, hBlk0 1, Matrix.mul_zero] at h1
    have hTerm : ∀ r : Qubit,
        Pp * ((u0p r • (V0 * Pp) + u0m r • (V0 * Pm))ᴴ * gBlk g r 1) =
        star (u0p r) • (Pp * (V0ᴴ * gBlk g r 1)) := fun r => by
      calc Pp * ((u0p r • (V0 * Pp) + u0m r • (V0 * Pm))ᴴ * gBlk g r 1)
          = star (u0p r) • ((Pp * Pp) * (V0ᴴ * gBlk g r 1)) +
            star (u0m r) • ((Pp * Pm) * (V0ᴴ * gBlk g r 1)) := by
            simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
              hPp_herm, hPm_herm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_assoc]
        _ = star (u0p r) • (Pp * (V0ᴴ * gBlk g r 1)) := by
            rw [hPp2, hPpPm, Matrix.zero_mul, smul_zero, add_zero]
    rw [Matrix.mul_add, hTerm 0, hTerm 1] at h1
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    exact h1
  have hOrthPm : Pm * (star (u0m 0) • (V0ᴴ * gBlk g 0 1) + star (u0m 1) • (V0ᴴ * gBlk g 1 1)) = 0 := by
    have h1 := congrArg (fun X => Pm * X) hOrth01
    dsimp only at h1
    rw [hBlk0 0, hBlk0 1, Matrix.mul_zero] at h1
    have hTerm : ∀ r : Qubit,
        Pm * ((u0p r • (V0 * Pp) + u0m r • (V0 * Pm))ᴴ * gBlk g r 1) =
        star (u0m r) • (Pm * (V0ᴴ * gBlk g r 1)) := fun r => by
      calc Pm * ((u0p r • (V0 * Pp) + u0m r • (V0 * Pm))ᴴ * gBlk g r 1)
          = star (u0p r) • ((Pm * Pp) * (V0ᴴ * gBlk g r 1)) +
            star (u0m r) • ((Pm * Pm) * (V0ᴴ * gBlk g r 1)) := by
            simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
              hPp_herm, hPm_herm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_assoc]
        _ = star (u0m r) • (Pm * (V0ᴴ * gBlk g r 1)) := by
            rw [hPmPp, hPm2, Matrix.zero_mul, smul_zero, zero_add]
    rw [Matrix.mul_add, hTerm 0, hTerm 1] at h1
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    exact h1
  have hPpW : Pp * W = Pp * (star (vp 0) • (V0ᴴ * gBlk g 0 1) + star (vp 1) • (V0ᴴ * gBlk g 1 1)) := by
    simp only [W, Matrix.mul_add, ← Matrix.mul_assoc, hPp2, hPpPm, Matrix.zero_mul, add_zero]
  have hPmW : Pm * W = Pm * (star (vm 0) • (V0ᴴ * gBlk g 0 1) + star (vm 1) • (V0ᴴ * gBlk g 1 1)) := by
    simp only [W, Matrix.mul_add, ← Matrix.mul_assoc, hPm2, hPmPp, Matrix.zero_mul, zero_add]
  have hBlk1 : ∀ r : Qubit, gBlk g r 1 = vp r • (V0 * Pp * W) + vm r • (V0 * Pm * W) := by
    intro r
    have hP : Pp * (V0ᴴ * gBlk g r 1) = vp r • (Pp * W) := by
      rw [hPpW]
      have hZero : u0p r • (Pp * (star (u0p 0) • (V0ᴴ * gBlk g 0 1) +
          star (u0p 1) • (V0ᴴ * gBlk g 1 1))) = 0 := by rw [hOrthPp, smul_zero]
      ext i j
      have hz := congrFun (congrFun hZero i) j
      simp only [Matrix.smul_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
        Matrix.zero_apply, smul_eq_mul] at hz ⊢
      by_cases hr : r = 0
      · subst hr
        have h0 : u0p 0 * star (u0p 0) + vp 0 * star (vp 0) = 1 := by
          simpa [vp] using orthQubitVec_proj_add u0p hu0p 0 0
        have h1 : u0p 0 * star (u0p 1) + vp 0 * star (vp 1) = 0 := by
          simpa [vp] using orthQubitVec_proj_add u0p hu0p 0 1
        linear_combination -(Pp * (V0ᴴ * gBlk g 0 1)) i j * h0 -
          (Pp * (V0ᴴ * gBlk g 1 1)) i j * h1 + hz
      · have hr1 : r = 1 := by fin_cases r <;> first | contradiction | rfl
        subst hr1
        have h0 : u0p 1 * star (u0p 0) + vp 1 * star (vp 0) = 0 := by
          simpa [vp] using orthQubitVec_proj_add u0p hu0p 1 0
        have h1 : u0p 1 * star (u0p 1) + vp 1 * star (vp 1) = 1 := by
          simpa [vp] using orthQubitVec_proj_add u0p hu0p 1 1
        linear_combination -(Pp * (V0ᴴ * gBlk g 0 1)) i j * h0 -
          (Pp * (V0ᴴ * gBlk g 1 1)) i j * h1 + hz
    have hM : Pm * (V0ᴴ * gBlk g r 1) = vm r • (Pm * W) := by
      rw [hPmW]
      have hZero : u0m r • (Pm * (star (u0m 0) • (V0ᴴ * gBlk g 0 1) +
          star (u0m 1) • (V0ᴴ * gBlk g 1 1))) = 0 := by rw [hOrthPm, smul_zero]
      ext i j
      have hz := congrFun (congrFun hZero i) j
      simp only [Matrix.smul_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
        Matrix.zero_apply, smul_eq_mul] at hz ⊢
      by_cases hr : r = 0
      · subst hr
        have h0 : u0m 0 * star (u0m 0) + vm 0 * star (vm 0) = 1 := by
          simpa [vm] using orthQubitVec_proj_add u0m hu0m 0 0
        have h1 : u0m 0 * star (u0m 1) + vm 0 * star (vm 1) = 0 := by
          simpa [vm] using orthQubitVec_proj_add u0m hu0m 0 1
        linear_combination -(Pm * (V0ᴴ * gBlk g 0 1)) i j * h0 -
          (Pm * (V0ᴴ * gBlk g 1 1)) i j * h1 + hz
      · have hr1 : r = 1 := by fin_cases r <;> first | contradiction | rfl
        subst hr1
        have h0 : u0m 1 * star (u0m 0) + vm 1 * star (vm 0) = 0 := by
          simpa [vm] using orthQubitVec_proj_add u0m hu0m 1 0
        have h1 : u0m 1 * star (u0m 1) + vm 1 * star (vm 1) = 1 := by
          simpa [vm] using orthQubitVec_proj_add u0m hu0m 1 1
        linear_combination -(Pm * (V0ᴴ * gBlk g 0 1)) i j * h0 -
          (Pm * (V0ᴴ * gBlk g 1 1)) i j * h1 + hz
    calc gBlk g r 1 = V0 * ((Pp + Pm) * (V0ᴴ * gBlk g r 1)) := by
          rw [hPpAddPm, Matrix.one_mul, ← Matrix.mul_assoc, hV0_r, Matrix.one_mul]
      _ = V0 * (vp r • (Pp * W) + vm r • (Pm * W)) := by rw [Matrix.add_mul, hP, hM]
      _ = vp r • (V0 * Pp * W) + vm r • (V0 * Pm * W) := by
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  have hvp_norm : vecIP vp vp = 1 := by rw [orthQubitVec_norm_eq, hu0p]
  have hvm_norm : vecIP vm vm = 1 := by rw [orthQubitVec_norm_eq, hu0m]
  have hGram1_eq : ∀ r s : Qubit,
      (gBlk g r 1)ᴴ * gBlk g s 1 =
        (star (vp r) * vp s) • (Wᴴ * Pp * W) + (star (vm r) * vm s) • (Wᴴ * Pm * W) := by
    intro r s
    rw [hBlk1 r, hBlk1 s]
    have hT1 : (V0 * Pp * W)ᴴ * (V0 * Pp * W) = Wᴴ * Pp * W := by
      calc (V0 * Pp * W)ᴴ * (V0 * Pp * W)
          = Wᴴ * (Pp * ((V0ᴴ * V0) * Pp)) * W := by
            simp only [Matrix.conjTranspose_mul, hPp_herm, Matrix.mul_assoc]
        _ = Wᴴ * Pp * W := by rw [hV0_l, Matrix.one_mul, hPp2]
    have hT2 : (V0 * Pp * W)ᴴ * (V0 * Pm * W) = 0 := by
      calc (V0 * Pp * W)ᴴ * (V0 * Pm * W)
          = Wᴴ * (Pp * ((V0ᴴ * V0) * Pm)) * W := by
            simp only [Matrix.conjTranspose_mul, hPp_herm, Matrix.mul_assoc]
        _ = 0 := by rw [hV0_l, Matrix.one_mul, hPpPm, Matrix.mul_zero, Matrix.zero_mul]
    have hT3 : (V0 * Pm * W)ᴴ * (V0 * Pp * W) = 0 := by
      calc (V0 * Pm * W)ᴴ * (V0 * Pp * W)
          = Wᴴ * (Pm * ((V0ᴴ * V0) * Pp)) * W := by
            simp only [Matrix.conjTranspose_mul, hPm_herm, Matrix.mul_assoc]
        _ = 0 := by rw [hV0_l, Matrix.one_mul, hPmPp, Matrix.mul_zero, Matrix.zero_mul]
    have hT4 : (V0 * Pm * W)ᴴ * (V0 * Pm * W) = Wᴴ * Pm * W := by
      calc (V0 * Pm * W)ᴴ * (V0 * Pm * W)
          = Wᴴ * (Pm * ((V0ᴴ * V0) * Pm)) * W := by
            simp only [Matrix.conjTranspose_mul, hPm_herm, Matrix.mul_assoc]
        _ = Wᴴ * Pm * W := by rw [hV0_l, Matrix.one_mul, hPm2]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hT1, hT2, hT3, hT4, smul_zero, add_zero, zero_add, smul_smul,
      mul_comm]
  have hW_l : Wᴴ * W = 1 := by
    have h1 := hSum1
    rw [hGram1_eq 0 0, hGram1_eq 1 1] at h1
    have hvp' : star (vp 0) * vp 0 + star (vp 1) * vp 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using hvp_norm
    have hvm' : star (vm 0) * vm 0 + star (vm 1) * vm 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using hvm_norm
    have hEq : Wᴴ * (Pp + Pm) * W = 1 := by
      rw [Matrix.mul_add Wᴴ Pp Pm, Matrix.add_mul]
      calc Wᴴ * Pp * W + Wᴴ * Pm * W
          = (star (vp 0) * vp 0 + star (vp 1) * vp 1) • (Wᴴ * Pp * W) +
            (star (vm 0) * vm 0 + star (vm 1) * vm 1) • (Wᴴ * Pm * W) := by
            rw [hvp', hvm', one_smul, one_smul]
        _ = ((star (vp 0) * vp 0) • (Wᴴ * Pp * W) + (star (vm 0) * vm 0) • (Wᴴ * Pm * W)) +
            ((star (vp 1) * vp 1) • (Wᴴ * Pp * W) + (star (vm 1) * vm 1) • (Wᴴ * Pm * W)) := by
            simp only [add_smul]; abel
        _ = 1 := h1
    simpa only [hPpAddPm, Matrix.mul_one] using hEq
  have hW_r : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_l
  have hQ1_in_L : InStrictB2L H (Wᴴ * Gtilde * W) := by
    let B0 : CMatrix Qubit Qubit := Matrix.of fun r s => star (vp r) * vp s
    let B1 : CMatrix Qubit Qubit := Matrix.of fun r s => star (vm r) * vm s
    have hIndep : ∀ a b : ℂ, a • B0 + b • B1 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hvp_vm : ‖vecIP vp vm‖ < 1 := by
        rw [orthQubitVec_ip_eq, norm_star]; exact hip_lt
      have hEq1 : a + b * (vecIP vp vm * star (vecIP vp vm)) = 0 := by
        have hSum : ∑ r : Qubit, ∑ s : Qubit, vp r * star (vp s) * (a • B0 + b • B1) r s = 0 :=
          Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by rw [hab]; simp
        have hLHS : (∑ r : Qubit, ∑ s : Qubit, vp r * star (vp s) * (a • B0 + b • B1) r s) =
            a * (vecIP vp vp * vecIP vp vp) + b * (vecIP vp vm * star (vecIP vp vm)) := by
          simp only [B0, B1, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]
          ring
        rw [hLHS, hvp_norm, mul_one, mul_one] at hSum
        exact hSum
      have hEq2 : a * (vecIP vp vm * star (vecIP vp vm)) + b = 0 := by
        have hSum : ∑ r : Qubit, ∑ s : Qubit, vm r * star (vm s) * (a • B0 + b • B1) r s = 0 :=
          Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by rw [hab]; simp
        have hLHS : (∑ r : Qubit, ∑ s : Qubit, vm r * star (vm s) * (a • B0 + b • B1) r s) =
            a * (vecIP vp vm * star (vecIP vp vm)) + b * (vecIP vm vm * vecIP vm vm) := by
          simp only [B0, B1, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]
          ring
        rw [hLHS, hvm_norm, mul_one, mul_one] at hSum
        exact hSum
      let r2 : ℂ := vecIP vp vm * star (vecIP vp vm)
      have hr2_ne : 1 - r2 * r2 ≠ 0 := by
        have hVal : r2 = ((‖vecIP vp vm‖ ^ 2 : ℝ) : ℂ) := by
          simp only [r2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hVal]
        have hReal : 1 - (‖vecIP vp vm‖ ^ 2) * (‖vecIP vp vm‖ ^ 2) ≠ 0 := by
          have h0 : 0 ≤ ‖vecIP vp vm‖ := norm_nonneg _
          have hSqLt : ‖vecIP vp vm‖ ^ 2 < 1 := by nlinarith only [h0, hvp_vm]
          have hSqNn : 0 ≤ ‖vecIP vp vm‖ ^ 2 := sq_nonneg _
          nlinarith only [hSqLt, hSqNn]
        exact_mod_cast hReal
      have ha : (1 - r2 * r2) * a = 0 := by linear_combination hEq1 - r2 * hEq2
      have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left hr2_ne
      exact ⟨ha0, by linear_combination hEq2 - r2 * ha0⟩
    obtain ⟨r1, s1, r2, s2, hDet⟩ := exists_det_ne_zero_of_linearIndep_qubit B0 B1 hIndep
    let det : ℂ := B0 r1 s1 * B1 r2 s2 - B0 r2 s2 * B1 r1 s1
    have hL1 : InStrictB2L H (B0 r1 s1 • (Wᴴ * Pp * W) + B1 r1 s1 • (Wᴴ * Pm * W)) := by
      simpa only [B0, B1, Matrix.of_apply, ← hGram1_eq r1 s1] using hGram1 r1 s1
    have hL2 : InStrictB2L H (B0 r2 s2 • (Wᴴ * Pp * W) + B1 r2 s2 • (Wᴴ * Pm * W)) := by
      simpa only [B0, B1, Matrix.of_apply, ← hGram1_eq r2 s2] using hGram1 r2 s2
    have hWPpW : InStrictB2L H (Wᴴ * Pp * W) := by
      have hComb := inStrictB2L_smul det⁻¹
        (inStrictB2L_add (inStrictB2L_smul (B1 r2 s2) hL1) (inStrictB2L_smul (-B1 r1 s1) hL2))
      have hEq : det⁻¹ • (B1 r2 s2 • (B0 r1 s1 • (Wᴴ * Pp * W) + B1 r1 s1 • (Wᴴ * Pm * W)) +
          (-B1 r1 s1) • (B0 r2 s2 • (Wᴴ * Pp * W) + B1 r2 s2 • (Wᴴ * Pm * W))) = Wᴴ * Pp * W := by
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        have h1 : B1 r2 s2 * (B0 r1 s1 * (Wᴴ * Pp * W) i j + B1 r1 s1 * (Wᴴ * Pm * W) i j) +
            -B1 r1 s1 * (B0 r2 s2 * (Wᴴ * Pp * W) i j + B1 r2 s2 * (Wᴴ * Pm * W) i j) =
            det * (Wᴴ * Pp * W) i j := by simp only [det]; ring
        rw [h1, ← mul_assoc, inv_mul_cancel₀ hDet, one_mul]
      rwa [hEq] at hComb
    have hWPmW : InStrictB2L H (Wᴴ * Pm * W) := by
      have hComb := inStrictB2L_smul det⁻¹
        (inStrictB2L_add (inStrictB2L_smul (-B0 r2 s2) hL1) (inStrictB2L_smul (B0 r1 s1) hL2))
      have hEq : det⁻¹ • ((-B0 r2 s2) • (B0 r1 s1 • (Wᴴ * Pp * W) + B1 r1 s1 • (Wᴴ * Pm * W)) +
          B0 r1 s1 • (B0 r2 s2 • (Wᴴ * Pp * W) + B1 r2 s2 • (Wᴴ * Pm * W))) = Wᴴ * Pm * W := by
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        have h1 : -B0 r2 s2 * (B0 r1 s1 * (Wᴴ * Pp * W) i j + B1 r1 s1 * (Wᴴ * Pm * W) i j) +
            B0 r1 s1 * (B0 r2 s2 * (Wᴴ * Pp * W) i j + B1 r2 s2 * (Wᴴ * Pm * W) i j) =
            det * (Wᴴ * Pm * W) i j := by simp only [det]; ring
        rw [h1, ← mul_assoc, inv_mul_cancel₀ hDet, one_mul]
      rwa [hEq] at hComb
    have hSub : Wᴴ * Pp * W + (-1 : ℂ) • (Wᴴ * Pm * W) = Wᴴ * Gtilde * W := by
      have hPG : Pp - Pm = Gtilde := by
        ext i j; simp only [Pp, Pm, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        push_cast; ring
      rw [neg_one_smul, ← sub_eq_add_neg, ← Matrix.sub_mul, ← Matrix.mul_sub, hPG]
    rw [← hSub]
    exact inStrictB2L_add hWPpW (inStrictB2L_smul (-1) hWPmW)
  exact ⟨W, hW_l, hW_r, hBlk1, hQ1_in_L⟩

/-- **Constructive Extraction of `ActiveSliceForm H g` Directly from Literal Column-Slice Grams!**
Works on ANY connected zero-diagonal Hermitian involution `H` on ANY finite type `M`! -/
theorem active_slice_normal_form {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (_hgr : g * gᴴ = 1)
    (hGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 0)ᴴ * gBlk g s 0))
    (hGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 1)ᴴ * gBlk g s 1))
    (hAct0 : ¬ IsPassiveColSlice g 0) :
    Nonempty (ActiveSliceForm H g) := by
  have hSum0 : (gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 0
  have hSum1 : (gBlk g 0 1)ᴴ * gBlk g 0 1 + (gBlk g 1 1)ᴴ * gBlk g 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 1 1
  have hOrth01 : (gBlk g 0 0)ᴴ * gBlk g 0 1 + (gBlk g 1 0)ᴴ * gBlk g 1 1 = 0 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 1
  obtain ⟨u, Δ, γ, dC, hul, hur, hSum', hAA', hAC', _, hγ0_imp⟩ :=
    localA_pure_canonical_rotation H hH hDiag hNe (fun r => gBlk g r 0) hSum0 hGram0
  have hγ_ne : γ ≠ 0 := fun h0 => hAct0 (hγ0_imp h0)
  let A' : CMatrix M M := u 0 0 • gBlk g 0 0 + u 1 0 • gBlk g 1 0
  let C' : CMatrix M M := u 0 1 • gBlk g 0 0 + u 1 1 • gBlk g 1 0
  have hNorm : (A'ᴴ * C') * (A'ᴴ * C')ᴴ = (A'ᴴ * C')ᴴ * (A'ᴴ * C') := by
    have hDiagCT : (Matrix.diagonal dC)ᴴ = Matrix.diagonal (fun i => star (dC i)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hAC', hDiagCT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, mul_comm]
  obtain ⟨hCommCG, hCC_eq⟩ := unitary_schur_square_commute_of_normal A' C' hSum' hNorm
  -- `dC` commutes with `diag(Δ) + γ • H` (`γ ≠ 0`), so `dC` is constant `c0`!
  rw [hAA', hAC'] at hCommCG
  obtain ⟨c0, hc0⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn
    (fun i => (Δ i : ℂ)) (γ : ℂ) (Complex.ofReal_ne_zero.mpr hγ_ne) dC hCommCG
  have hAC_scalar : A'ᴴ * C' = c0 • (1 : CMatrix M M) := by
    rw [hAC']; ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, hc0 i, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  -- From `C'ᴴ * C' = G * (1 - G)`, extract `s0 i := Δ i - 1/2`, anticommutation, and `ρ0^2 + ‖c0‖^2 = 1/4`:
  have hG1mG : (Matrix.diagonal (fun i => (Δ i : ℂ)) + (γ : ℂ) • H) *
      (1 - (Matrix.diagonal (fun i => (Δ i : ℂ)) + (γ : ℂ) • H)) =
      ((‖c0‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    rw [← hAA', ← hCC_eq, hAC_scalar]
    ext i j
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let s0 : M → ℝ := fun i => Δ i - 1 / 2
  have hDiag_eq : ∀ i : M, Δ i * (1 - Δ i) - γ ^ 2 = ‖c0‖ ^ 2 := by
    intro i
    have h := congrArg Complex.re (congrFun (congrFun hG1mG i) i)
    have hSqii : (H * H) i i = 1 := by rw [hSq]; simp
    have hLHS : ((Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H) *
        (1 - (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H))) i i =
        (((Δ i * (1 - Δ i) - γ ^ 2 : ℝ)) : ℂ) := by
      have hExp : (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H) *
          (1 - (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H)) =
          Matrix.diagonal (fun k => (Δ k : ℂ) * (1 - (Δ k : ℂ))) +
            (γ : ℂ) • (H - Matrix.diagonal (fun k => (Δ k : ℂ)) * H -
              H * Matrix.diagonal (fun k => (Δ k : ℂ))) -
            ((γ : ℂ) * (γ : ℂ)) • (H * H) := by
        simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul]
        ext r s
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        by_cases hrs : r = s <;> (simp [hrs]; ring)
      rw [hExp]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte,
        Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hDiag i, hSqii,
        mul_zero, zero_mul, sub_zero, smul_eq_mul, mul_one]
      push_cast; ring
    rw [hLHS, Complex.ofReal_re] at h
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] using h
  have hAnti : Matrix.diagonal (fun i => (s0 i : ℂ)) * H + H * Matrix.diagonal (fun i => (s0 i : ℂ)) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp [hDiag i]
    · have h := congrFun (congrFun hG1mG i) j
      have hSqij : (H * H) i j = 0 := by rw [hSq]; simp [hij]
      have hLHS : ((Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H) *
          (1 - (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H))) i j =
          ((γ : ℂ) * (1 - (Δ i : ℂ) - (Δ j : ℂ))) * H i j := by
        have hExp : (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H) *
            (1 - (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H)) =
            Matrix.diagonal (fun k => (Δ k : ℂ) * (1 - (Δ k : ℂ))) +
              (γ : ℂ) • (H - Matrix.diagonal (fun k => (Δ k : ℂ)) * H -
                H * Matrix.diagonal (fun k => (Δ k : ℂ))) -
              ((γ : ℂ) * (γ : ℂ)) • (H * H) := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          ext r s
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
            smul_eq_mul]
          by_cases hrs : r = s <;> (simp [hrs]; ring)
        rw [hExp]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, hij, ↓reduceIte,
          Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hSqij, smul_eq_mul,
          zero_add, mul_zero, sub_zero]
        ring
      rw [hLHS] at h
      simp only [Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero] at h
      have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_ne
      have hZero : (1 - (Δ i : ℂ) - (Δ j : ℂ)) * H i j = 0 := by
        rw [mul_assoc] at h
        exact (mul_eq_zero.mp h).resolve_left hγC
      have hEq : ((s0 i : ℂ) * H i j + H i j * (s0 j : ℂ)) =
          -((1 - (Δ i : ℂ) - (Δ j : ℂ)) * H i j) := by
        simp only [s0]; push_cast; ring
      rw [hEq, hZero, neg_zero]
  obtain ⟨m0⟩ := ‹Nonempty M›
  have hS0sq : ∀ i : M, s0 i ^ 2 + γ ^ 2 = 1 / 4 - ‖c0‖ ^ 2 := by
    intro i; dsimp [s0]; linarith [hDiag_eq i]
  have hRhoSqPos : 0 < 1 / 4 - ‖c0‖ ^ 2 := by
    have h1 := hS0sq m0
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ_ne
    nlinarith [sq_nonneg (s0 m0)]
  let ρ0 : ℝ := Real.sqrt (1 / 4 - ‖c0‖ ^ 2)
  have hρ0_pos : 0 < ρ0 := Real.sqrt_pos.mpr hRhoSqPos
  have hρ0_sq : ρ0 ^ 2 = 1 / 4 - ‖c0‖ ^ 2 := Real.sq_sqrt hRhoSqPos.le
  have hCircle : ρ0 ^ 2 + ‖c0‖ ^ 2 = 1 / 4 := by linarith
  let Gtilde : CMatrix M M :=
    ((ρ0⁻¹ : ℝ) : ℂ) • (Matrix.diagonal (fun i => (s0 i : ℂ)) + (γ : ℂ) • H)
  have hGtilde_herm : Gtilde.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hD_herm : (Matrix.diagonal (fun i => (s0 i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s0 i : ℂ)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [Gtilde, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hD_herm, hH.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hGtilde_sq : Gtilde * Gtilde = 1 := by
    let D0 := Matrix.diagonal (fun i => (s0 i : ℂ))
    have hM0_sq : (D0 + (γ : ℂ) • H) * (D0 + (γ : ℂ) • H) = ((ρ0 ^ 2 : ℝ) : ℂ) • (1 : CMatrix M M) := by
      have hExp : (D0 + (γ : ℂ) • H) * (D0 + (γ : ℂ) • H) =
          D0 * D0 + (γ : ℂ) • (D0 * H + H * D0) + ((γ : ℂ) * (γ : ℂ)) • (H * H) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          smul_smul]; abel
      rw [hExp, hAnti, smul_zero, add_zero, hSq]
      ext i j
      simp only [D0, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]
        have h1 : s0 i * s0 i + γ * γ = ρ0 ^ 2 := by nlinarith only [hS0sq i, hρ0_sq]
        exact_mod_cast h1
      · simp [hij]
    calc Gtilde * Gtilde
        = (((ρ0⁻¹ : ℝ) : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ)) • ((D0 + (γ : ℂ) • H) * (D0 + (γ : ℂ) • H)) := by
          simp only [Gtilde, D0, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (((ρ0⁻¹ : ℝ) : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) * ((ρ0 ^ 2 : ℝ) : ℂ)) • (1 : CMatrix M M) := by
          rw [hM0_sq, smul_smul]
      _ = 1 := by
          have h1 : ((ρ0⁻¹ : ℝ) : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) * ((ρ0 ^ 2 : ℝ) : ℂ) = 1 := by
            push_cast; field_simp [hρ0_pos.ne']
          rw [h1, one_smul]
  have hAA_G : A'ᴴ * A' = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) + (ρ0 : ℂ) • Gtilde := by
    rw [hAA']
    have hρC : (ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hρ0_pos.ne']
    ext i j
    simp only [Gtilde, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      s0, smul_eq_mul]
    rw [← mul_assoc, hρC, one_mul]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; push_cast; ring
    · simp only [hij, ↓reduceIte, mul_zero, zero_add]
  have hCC_G : C'ᴴ * C' = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) - (ρ0 : ℂ) • Gtilde := by
    have h1 : C'ᴴ * C' = 1 - A'ᴴ * A' := eq_sub_of_add_eq' hSum'
    rw [h1, hAA_G]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; push_cast; ring
    · simp only [hij, ↓reduceIte, mul_zero, zero_add, zero_sub]
  obtain ⟨V0, eφ, hV0_l, hV0_r, heφ, hA'_eq, hC'_eq⟩ :=
    exact_polar_two_projector A' C' Gtilde ρ0 hρ0_pos c0 hCircle hGtilde_herm hGtilde_sq
      hAA_G hCC_G hAC_scalar
  let Pp : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
  let Pm : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
  have hPp_herm : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_herm : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPpAddPm : Pp + Pm = 1 := by
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  -- Undo `2 × 2` rotation `u` to get unit vectors `u0p, u0m : Qubit → ℂ`:
  let α : ℝ := Real.sqrt (1 / 2 + ρ0)
  let β : ℝ := Real.sqrt (1 / 2 - ρ0)
  have hmp_nn : 0 ≤ 1 / 2 + ρ0 := by linarith only [hρ0_pos]
  have hmm_nn : 0 ≤ 1 / 2 - ρ0 := by nlinarith only [hCircle, hρ0_pos, sq_nonneg ‖c0‖]
  have hα_sq : α * α = 1 / 2 + ρ0 := Real.mul_self_sqrt hmp_nn
  have hβ_sq : β * β = 1 / 2 - ρ0 := Real.mul_self_sqrt hmm_nn
  have hαβ : α * β = ‖c0‖ := by
    dsimp [α, β]
    rw [← Real.sqrt_mul hmp_nn]
    have h1 : (1 / 2 + ρ0) * (1 / 2 - ρ0) = ‖c0‖ ^ 2 := by nlinarith only [hCircle]
    rw [h1, Real.sqrt_sq (norm_nonneg c0)]
  let u0p : Qubit → ℂ := fun r => star (u r 0) * (α : ℂ) + star (u r 1) * (eφ * (β : ℂ))
  let u0m : Qubit → ℂ := fun r => star (u r 0) * (β : ℂ) + star (u r 1) * (eφ * (α : ℂ))
  have hu_c00 : star (u 0 0) * u 0 0 + star (u 1 0) * u 1 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 0) 0
  have hu_c11 : star (u 0 1) * u 0 1 + star (u 1 1) * u 1 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 1) 1
  have hu_c01 : star (u 0 0) * u 0 1 + star (u 1 0) * u 1 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 0) 1
  have hu_c10 : star (u 0 1) * u 0 0 + star (u 1 1) * u 1 0 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 1) 0
  have hu0p : vecIP u0p u0p = 1 := by
    have hα2 : (α : ℂ) * (α : ℂ) = ((1 / 2 + ρ0 : ℝ) : ℂ) := by exact_mod_cast hα_sq
    have hβ2 : (β : ℂ) * (β : ℂ) = ((1 / 2 - ρ0 : ℝ) : ℂ) := by exact_mod_cast hβ_sq
    have hα_star : star (α : ℂ) = (α : ℂ) := by simp
    have hβ_star : star (β : ℂ) = (β : ℂ) := by simp
    simp only [vecIP, u0p, Fin.sum_univ_two, star_add, star_mul', star_star, hα_star, hβ_star]
    have hφ : star eφ * eφ = 1 := by rw [mul_comm]; exact heφ
    push_cast at hα2 hβ2
    linear_combination (α : ℂ) * (α : ℂ) * hu_c00 + (β : ℂ) * (β : ℂ) * (star eφ * eφ) * hu_c11
      + (α : ℂ) * (β : ℂ) * eφ * hu_c10 + (α : ℂ) * (β : ℂ) * star eφ * hu_c01
      + hα2 + (star eφ * eφ) * hβ2 + (1 / 2 - (ρ0 : ℂ)) * hφ
  have hu0m : vecIP u0m u0m = 1 := by
    have hα2 : (α : ℂ) * (α : ℂ) = ((1 / 2 + ρ0 : ℝ) : ℂ) := by exact_mod_cast hα_sq
    have hβ2 : (β : ℂ) * (β : ℂ) = ((1 / 2 - ρ0 : ℝ) : ℂ) := by exact_mod_cast hβ_sq
    have hα_star : star (α : ℂ) = (α : ℂ) := by simp
    have hβ_star : star (β : ℂ) = (β : ℂ) := by simp
    simp only [vecIP, u0m, Fin.sum_univ_two, star_add, star_mul', star_star, hα_star, hβ_star]
    have hφ : star eφ * eφ = 1 := by rw [mul_comm]; exact heφ
    push_cast at hα2 hβ2
    linear_combination (β : ℂ) * (β : ℂ) * hu_c00 + (α : ℂ) * (α : ℂ) * (star eφ * eφ) * hu_c11
      + (α : ℂ) * (β : ℂ) * eφ * hu_c10 + (α : ℂ) * (β : ℂ) * star eφ * hu_c01
      + hβ2 + (star eφ * eφ) * hα2 + (1 / 2 + (ρ0 : ℂ)) * hφ
  have hip_eq : vecIP u0p u0m = ((2 * ‖c0‖ : ℝ) : ℂ) := by
    have hαβC : (α : ℂ) * (β : ℂ) = (‖c0‖ : ℂ) := by exact_mod_cast hαβ
    have hα_star : star (α : ℂ) = (α : ℂ) := by simp
    have hβ_star : star (β : ℂ) = (β : ℂ) := by simp
    simp only [vecIP, u0p, u0m, Fin.sum_univ_two, star_add, star_mul', star_star, hα_star, hβ_star]
    have hφ : star eφ * eφ = 1 := by rw [mul_comm]; exact heφ
    push_cast
    linear_combination (α : ℂ) * (β : ℂ) * hu_c00 + (α : ℂ) * (β : ℂ) * (star eφ * eφ) * hu_c11
      + (α : ℂ) * (α : ℂ) * eφ * hu_c10 + (β : ℂ) * (β : ℂ) * star eφ * hu_c01
      + (1 + star eφ * eφ) * hαβC + (‖c0‖ : ℂ) * hφ
  have hip_lt : ‖vecIP u0p u0m‖ < 1 := by
    rw [hip_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hρ2 : 0 < ρ0 ^ 2 := sq_pos_of_pos hρ0_pos
    have hnn : 0 ≤ ‖c0‖ := norm_nonneg c0
    nlinarith only [hCircle, hρ2, hnn]
  have hBlk0 : ∀ r : Qubit, gBlk g r 0 = u0p r • (V0 * Pp) + u0m r • (V0 * Pm) := by
    intro r
    have hRec : gBlk g r 0 = star (u r 0) • A' + star (u r 1) • C' := by
      have hr0 : u r 0 * star (u 0 0) + u r 1 * star (u 0 1) = if r = 0 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
          congrFun (congrFun hur r) 0
      have hr1 : u r 0 * star (u 1 0) + u r 1 * star (u 1 1) = if r = 1 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
          congrFun (congrFun hur r) 1
      have h0' : star (u r 0) * u 0 0 + star (u r 1) * u 0 1 = if r = 0 then 1 else 0 := by
        have h := congrArg star hr0
        simp only [star_add, star_mul', star_star, apply_ite star, star_one, star_zero] at h
        linear_combination h
      have h1' : star (u r 0) * u 1 0 + star (u r 1) * u 1 1 = if r = 1 then 1 else 0 := by
        have h := congrArg star hr1
        simp only [star_add, star_mul', star_star, apply_ite star, star_one, star_zero] at h
        linear_combination h
      ext i j
      simp only [A', C', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hr : r = 0
      · subst hr
        simp only [↓reduceIte, zero_ne_one] at h0' h1'
        linear_combination -gBlk g 0 0 i j * h0' - gBlk g 1 0 i j * h1'
      · have hr1 : r = 1 := by fin_cases r <;> first | contradiction | rfl
        subst hr1
        simp only [↓reduceIte, one_ne_zero] at h0' h1'
        linear_combination -gBlk g 0 0 i j * h0' - gBlk g 1 0 i j * h1'
    rw [hRec, hA'_eq, hC'_eq]
    change star (u r 0) • (V0 * ((α : ℂ) • Pp + (β : ℂ) • Pm)) +
        star (u r 1) • (eφ • (V0 * ((β : ℂ) • Pp + (α : ℂ) • Pm))) =
      u0p r • (V0 * Pp) + u0m r • (V0 * Pm)
    ext i j
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      u0p, u0m]
    ring
  obtain ⟨W, hW_l, hW_r, hBlk1, hQ1_in_L⟩ :=
    active_slice_col1_extension H Gtilde V0 hGtilde_herm hGtilde_sq hV0_l hV0_r
      u0p u0m hu0p hu0m hip_lt g hSum1 hOrth01 hGram1 hBlk0
  exact ⟨{
    s0 := s0, γ0 := γ, ρ0 := ρ0, hρ0_pos := hρ0_pos, hγ0_ne := hγ_ne, hAnti := hAnti,
    Gtilde := Gtilde, hGtilde_def := rfl, hGtilde_herm := hGtilde_herm, hGtilde_sq := hGtilde_sq,
    V0 := V0, hV0_l := hV0_l, hV0_r := hV0_r, W := W, hW_l := hW_l, hW_r := hW_r,
    u0p := u0p, u0m := u0m, hu0p := hu0p, hu0m := hu0m, hip_lt := hip_lt,
    hBlk0 := hBlk0, hBlk1 := hBlk1, hQ1_in_L := hQ1_in_L
  }⟩

/-- **Exact Population Formula for `ActiveSliceForm H g`:**
For every `k : M`, letting `w := fun m => star (F.V0 k m)`, `u := Pp *ᵥ w`, `z := Pm *ᵥ w`,
`lam := vecIP F.u0p F.u0m`:
- Column-0 slice sum `S0(k) = |u⟩⟨u| + |z⟩⟨z| + lam |u⟩⟨z| + star lam |z⟩⟨u|`,
- Column-1 slice sum `S1(k) = |Wᴴ u⟩⟨Wᴴ u| + |Wᴴ z⟩⟨Wᴴ z| + star lam |Wᴴ u⟩⟨Wᴴ z| + lam |Wᴴ z⟩⟨Wᴴ u|`,
- Both `S0(k)` and `S1(k)` are Hermitian, trace-1, PSD, with
  `Tr(S0(k)^2) = 1 - 2(1 - ‖lam‖^2) * ‖u‖^2 * ‖z‖^2`! -/
theorem activeSliceForm_pop_slices {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : ActiveSliceForm H g) (k : M) :
    let Pp : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + F.Gtilde)
    let Pm : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - F.Gtilde)
    let w : M → ℂ := fun m => star (F.V0 k m)
    let u : M → ℂ := Pp.mulVec w
    let z : M → ℂ := Pm.mulVec w
    let lam : ℂ := vecIP F.u0p F.u0m
    let S0 : CMatrix M M :=
      ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
      ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))
    let S1 : CMatrix M M :=
      ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
      ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))
    S0 = ketBra u u + ketBra z z + lam • ketBra u z + star lam • ketBra z u ∧
    S1 = ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) + ketBra (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec z) +
         star lam • ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec z) +
         lam • ketBra (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec u) ∧
    S0.IsHermitian ∧ S1.IsHermitian ∧
    (Matrix.trace (S0 * S0)).re ≤ 1 ∧ (Matrix.trace (S1 * S1)).re ≤ 1 ∧
    ((Matrix.trace (S0 * S0)).re = 1 → u = 0 ∨ z = 0) := by
  intro Pp Pm w u z lam S0 S1
  have hPp_herm : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      F.hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_herm : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      F.hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPpAddPm : Pp + Pm = 1 := by
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have hRowP : ∀ (B : CMatrix M M) (hB : Bᴴ = B) (m : M),
      star ((F.V0 * B) k m) = B.mulVec w m := by
    intro B hB m
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, star_sum, star_mul']
    refine Finset.sum_congr rfl fun r _ => ?_
    have hBrm : star (B r m) = B m r := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB m) r
    rw [hBrm, mul_comm]
  have hRowPW : ∀ (B : CMatrix M M) (hB : Bᴴ = B) (m : M),
      star ((F.V0 * B * F.W) k m) = (F.Wᴴ.mulVec (B.mulVec w)) m := by
    intro B hB m
    have h1 : star ((F.V0 * B * F.W) k m) = ∑ r : M, star ((F.V0 * B) k r) * star (F.W r m) := by
      simp only [Matrix.mul_apply, star_sum, star_mul']
    rw [h1]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hRowP B hB r]
    simp only [Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hRow0 : ∀ r : Qubit,
      (fun m => star (gBlk g r 0 k m)) = star (F.u0p r) • u + star (F.u0m r) • z := by
    intro r; ext m
    rw [F.hBlk0 r]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul',
      Pi.add_apply, Pi.smul_apply, u, z]
    change star (F.u0p r) * star ((F.V0 * Pp) k m) + star (F.u0m r) * star ((F.V0 * Pm) k m) =
      star (F.u0p r) * (Pp *ᵥ w) m + star (F.u0m r) * (Pm *ᵥ w) m
    rw [hRowP Pp hPp_herm m, hRowP Pm hPm_herm m]
  have hRow1 : ∀ r : Qubit,
      (fun m => star (gBlk g r 1 k m)) =
        star (orthQubitVec F.u0p r) • (F.Wᴴ.mulVec u) +
        star (orthQubitVec F.u0m r) • (F.Wᴴ.mulVec z) := by
    intro r; ext m
    rw [F.hBlk1 r]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul',
      Pi.add_apply, Pi.smul_apply, u, z]
    change star (orthQubitVec F.u0p r) * star ((F.V0 * Pp * F.W) k m) +
        star (orthQubitVec F.u0m r) * star ((F.V0 * Pm * F.W) k m) =
      star (orthQubitVec F.u0p r) * (F.Wᴴ *ᵥ Pp *ᵥ w) m +
        star (orthQubitVec F.u0m r) * (F.Wᴴ *ᵥ Pm *ᵥ w) m
    rw [hRowPW Pp hPp_herm m, hRowPW Pm hPm_herm m]
  have hS0_eq : S0 = ketBra u u + ketBra z z + lam • ketBra u z + star lam • ketBra z u := by
    have hp : star (F.u0p 0) * F.u0p 0 + star (F.u0p 1) * F.u0p 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using F.hu0p
    have hm : star (F.u0m 0) * F.u0m 0 + star (F.u0m 1) * F.u0m 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using F.hu0m
    have hpm : star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1 = lam := by
      simp [lam, vecIP, Fin.sum_univ_two]
    have hmp : star (F.u0m 0) * F.u0p 0 + star (F.u0m 1) * F.u0p 1 = star lam := by
      have h := congrArg star hpm
      simp only [star_add, star_mul', star_star] at h
      linear_combination h
    ext i j
    simp only [S0, hRow0 0, hRow0 1, ketBra, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      star_add, star_mul', star_star]
    linear_combination (u i * star (u j)) * hp + (z i * star (z j)) * hm +
      (u i * star (z j)) * hpm + (z i * star (u j)) * hmp
  have hS1_eq : S1 = ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) +
      ketBra (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec z) +
      star lam • ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec z) +
      lam • ketBra (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec u) := by
    have hp : star (orthQubitVec F.u0p 0) * orthQubitVec F.u0p 0 +
        star (orthQubitVec F.u0p 1) * orthQubitVec F.u0p 1 = 1 := by
      have h := (orthQubitVec_norm_eq F.u0p).trans F.hu0p
      simpa [vecIP, Fin.sum_univ_two] using h
    have hm : star (orthQubitVec F.u0m 0) * orthQubitVec F.u0m 0 +
        star (orthQubitVec F.u0m 1) * orthQubitVec F.u0m 1 = 1 := by
      have h := (orthQubitVec_norm_eq F.u0m).trans F.hu0m
      simpa [vecIP, Fin.sum_univ_two] using h
    have hpm : star (orthQubitVec F.u0p 0) * orthQubitVec F.u0m 0 +
        star (orthQubitVec F.u0p 1) * orthQubitVec F.u0m 1 = star lam := by
      simpa [vecIP, Fin.sum_univ_two, lam] using orthQubitVec_ip_eq F.u0p F.u0m
    have hmp : star (orthQubitVec F.u0m 0) * orthQubitVec F.u0p 0 +
        star (orthQubitVec F.u0m 1) * orthQubitVec F.u0p 1 = lam := by
      have h := congrArg star hpm
      simp only [star_add, star_mul', star_star] at h
      linear_combination h
    let u' := F.Wᴴ.mulVec u
    let z' := F.Wᴴ.mulVec z
    ext i j
    simp only [S1, hRow1 0, hRow1 1, ketBra, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      star_add, star_mul', star_star]
    linear_combination (u' i * star (u' j)) * hp + (z' i * star (z' j)) * hm +
      (u' i * star (z' j)) * hpm + (z' i * star (u' j)) * hmp
  have hHermKB : ∀ x : M → ℂ, (ketBra x x).IsHermitian := fun x => by
    rw [Matrix.IsHermitian]; ext i j
    simp only [ketBra, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', star_star, mul_comm]
  have hS0_herm : S0.IsHermitian := (hHermKB _).add (hHermKB _)
  have hS1_herm : S1.IsHermitian := (hHermKB _).add (hHermKB _)
  -- Orthogonal inner products `vecIP u z = 0`, `vecIP u u + vecIP z z = 1`, and unitary preservation by `F.Wᴴ`:
  have hIP_w : vecIP w w = 1 := by
    have h := congrFun (congrFun F.hV0_r k) k
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, vecIP, w,
      star_star, mul_comm] using h
  have hIP_uz : vecIP u z = 0 := by
    have h : vecIP (Pp.mulVec w) (Pm.mulVec w) = star w ⬝ᵥ (Pp * Pm).mulVec w := by
      calc vecIP (Pp.mulVec w) (Pm.mulVec w)
          = ∑ x : M, (∑ y : M, star (Pp x y) * star (w y)) * (∑ z : M, Pm x z * w z) := by
            simp only [vecIP, Matrix.mulVec, dotProduct, star_sum, star_mul']
        _ = ∑ x : M, ∑ y : M, ∑ z : M, star (Pp x y) * star (w y) * (Pm x z * w z) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
        _ = ∑ y : M, ∑ x : M, ∑ z : M, star (Pp x y) * star (w y) * (Pm x z * w z) :=
            Finset.sum_comm
        _ = ∑ y : M, ∑ z : M, ∑ x : M, star (w y) * (Pp y x * Pm x z * w z) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
            have hPr : star (Pp x y) = Pp y x := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_herm y) x
            rw [hPr]; ring
        _ = star w ⬝ᵥ (Pp * Pm).mulVec w := by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.star_apply, Finset.sum_mul,
              Finset.mul_sum]
    rw [h, hPpPm, Matrix.zero_mulVec, dotProduct_zero]
  have hIP_zu : vecIP z u = 0 := by
    have h := congrArg star hIP_uz
    simp only [vecIP, star_sum, star_mul', star_star, star_zero] at h
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hIP_sum : vecIP u u + vecIP z z = 1 := by
    have hw_eq : u + z = w := by
      dsimp [u, z]; rw [← Matrix.add_mulVec, hPpAddPm, Matrix.one_mulVec]
    have h1 : vecIP (u + z) (u + z) = vecIP u u + vecIP u z + vecIP z u + vecIP z z := by
      simp only [vecIP, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]; ring
    rw [hw_eq, hIP_w, hIP_uz, hIP_zu, add_zero, add_zero] at h1
    exact h1.symm
  have hIP_W : ∀ x y : M → ℂ, vecIP (F.Wᴴ.mulVec x) (F.Wᴴ.mulVec y) = vecIP x y := by
    intro x y
    have h : vecIP (F.Wᴴ.mulVec x) (F.Wᴴ.mulVec y) = star x ⬝ᵥ (F.W * F.Wᴴ).mulVec y := by
      calc vecIP (F.Wᴴ.mulVec x) (F.Wᴴ.mulVec y)
          = ∑ a : M, (∑ b : M, F.W b a * star (x b)) * (∑ c : M, star (F.W c a) * y c) := by
            simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
              star_mul', star_star]
        _ = ∑ a : M, ∑ b : M, ∑ c : M, F.W b a * star (x b) * (star (F.W c a) * y c) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
        _ = ∑ b : M, ∑ a : M, ∑ c : M, F.W b a * star (x b) * (star (F.W c a) * y c) :=
            Finset.sum_comm
        _ = ∑ b : M, ∑ c : M, ∑ a : M, star (x b) * (F.W b a * star (F.W c a) * y c) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
        _ = star x ⬝ᵥ (F.W * F.Wᴴ).mulVec y := by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [h, F.hW_r, Matrix.one_mulVec]; rfl
  -- Compute exact `Tr(X^2)` for ANY `X = |a⟩⟨a| + |b⟩⟨b| + c |a⟩⟨b| + star c |b⟩⟨a|` with `a ⊥ b`:
  have hTrSqGen : ∀ (a b : M → ℂ) (c : ℂ),
      vecIP a b = 0 → vecIP b a = 0 →
      let a2 : ℝ := (vecIP a a).re
      let b2 : ℝ := (vecIP b b).re
      a2 + b2 = 1 →
      (Matrix.trace ((ketBra a a + ketBra b b + c • ketBra a b + star c • ketBra b a) *
                     (ketBra a a + ketBra b b + c • ketBra a b + star c • ketBra b a))).re =
        1 - 2 * (1 - ‖c‖ ^ 2) * a2 * b2 := by
    intro a b c hab hba a2 b2 hSum
    have haR : vecIP a a = (a2 : ℂ) := by
      have h : vecIP a a = ((∑ i : M, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [vecIP]; push_cast
        refine Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
      have hre : a2 = ∑ i : M, ‖a i‖ ^ 2 := by
        dsimp [a2]; rw [h, Complex.ofReal_re]
      rw [h, hre]
    have hbR : vecIP b b = (b2 : ℂ) := by
      have h : vecIP b b = ((∑ i : M, ‖b i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [vecIP]; push_cast
        refine Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
      have hre : b2 = ∑ i : M, ‖b i‖ ^ 2 := by
        dsimp [b2]; rw [h, Complex.ofReal_re]
      rw [h, hre]
    have hKB_mul : ∀ x1 y1 x2 y2 : M → ℂ,
        ketBra x1 y1 * ketBra x2 y2 = vecIP y1 x2 • ketBra x1 y2 := fun x1 y1 x2 y2 => by
      ext i j
      simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.smul_apply, smul_eq_mul, vecIP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hTrKB : ∀ x y : M → ℂ, Matrix.trace (ketBra x y) = vecIP y x := fun x y => by
      simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
        vecIP]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hTrC : Matrix.trace ((ketBra a a + ketBra b b + c • ketBra a b + star c • ketBra b a) *
        (ketBra a a + ketBra b b + c • ketBra a b + star c • ketBra b a)) =
        (((a2 ^ 2 + b2 ^ 2 + 2 * ‖c‖ ^ 2 * a2 * b2 : ℝ)) : ℂ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hKB_mul, hab, hba, zero_smul, smul_zero, add_zero, zero_add, Matrix.trace_add,
        Matrix.trace_smul, hTrKB, haR, hbR, smul_eq_mul]
      have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at hc ⊢
      linear_combination 2 * (a2 : ℂ) * (b2 : ℂ) * hc
    rw [hTrC, Complex.ofReal_re]
    nlinarith [hSum]
  have hu2_nn : 0 ≤ (vecIP u u).re := by
    have h : (vecIP u u).re = ∑ i : M, ‖u i‖ ^ 2 := by
      simp only [vecIP, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz2_nn : 0 ≤ (vecIP z z).re := by
    have h : (vecIP z z).re = ∑ i : M, ‖z i‖ ^ 2 := by
      simp only [vecIP, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSumRe : (vecIP u u).re + (vecIP z z).re = 1 := by
    have h := congrArg Complex.re hIP_sum
    simpa only [Complex.add_re, Complex.one_re] using h
  have hTrS0 : (Matrix.trace (S0 * S0)).re =
      1 - 2 * (1 - ‖lam‖ ^ 2) * (vecIP u u).re * (vecIP z z).re := by
    rw [hS0_eq]
    exact hTrSqGen u z lam hIP_uz hIP_zu hSumRe
  have hTrS1 : (Matrix.trace (S1 * S1)).re =
      1 - 2 * (1 - ‖star lam‖ ^ 2) * (vecIP u u).re * (vecIP z z).re := by
    rw [hS1_eq]
    have h := hTrSqGen (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec z) (star lam)
      (by rw [hIP_W, hIP_uz]) (by rw [hIP_W, hIP_zu]) (by rw [hIP_W, hIP_W]; exact hSumRe)
    simpa only [hIP_W, star_star] using h
  have h1mLam : 0 < 1 - ‖lam‖ ^ 2 := by
    have h := F.hip_lt
    have h0 : 0 ≤ ‖lam‖ := norm_nonneg lam
    nlinarith only [h, h0]
  have hProd_nn : 0 ≤ (1 - ‖lam‖ ^ 2) * (vecIP u u).re * (vecIP z z).re :=
    mul_nonneg (mul_nonneg h1mLam.le hu2_nn) hz2_nn
  refine ⟨hS0_eq, hS1_eq, hS0_herm, hS1_herm, ?_, ?_, ?_⟩
  · rw [hTrS0]; linarith
  · rw [hTrS1, norm_star]; linarith
  · intro hEq1
    rw [hTrS0] at hEq1
    have hProd0 : (vecIP u u).re * (vecIP z z).re = 0 := by nlinarith only [hEq1, h1mLam]
    rcases mul_eq_zero.mp hProd0 with hu0 | hz0
    · left
      have hSum0 : ∑ i : M, ‖u i‖ ^ 2 = 0 := by
        rw [← hu0]; simp only [vecIP, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      ext i
      have hi : ‖u i‖ ^ 2 = 0 :=
        le_antisymm (hSum0 ▸ Finset.single_le_sum (f := fun r : M => ‖u r‖ ^ 2)
          (fun r _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    · right
      have hSum0 : ∑ i : M, ‖z i‖ ^ 2 = 0 := by
        rw [← hz0]; simp only [vecIP, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      ext i
      have hi : ‖z i‖ ^ 2 = 0 :=
        le_antisymm (hSum0 ▸ Finset.single_le_sum (f := fun r : M => ‖z r‖ ^ 2)
          (fun r _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- **10-Line Universal Nuclear POP Kill (`active_slice_not_rank1_diag_pop`):**
For ANY connected zero-diagonal Hermitian involution `H` on `|M| ≥ 2`, ANY `ActiveSliceForm H g`,
and ANY mixed weights `p0, p1 > 0` (`p0 + p1 = 1`), the population matrix `D_k(g) = p0 S_0(k) + p1 S_1(k)`
CAN NEVER be a computational-basis rank-1 projector `diag(d)` with `∑ d i = 1`, `∀ i ≠ j, d i * d j = 0`! -/
theorem active_slice_not_rank1_diag_pop {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hCard : 2 ≤ Fintype.card M)
    (_hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceForm H g)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (k : M) (d : M → ℝ) (_hd : ∀ i, 0 ≤ d i) (hdSum : ∑ i : M, d i = 1)
    (hdProd : ∀ i j : M, i ≠ j → d i * d j = 0)
    (hDk : (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                       ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
           (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                       ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
           Matrix.diagonal (fun i => (d i : ℂ))) :
    False := by
  let S0 : CMatrix M M :=
    ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
    ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))
  let S1 : CMatrix M M :=
    ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
    ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))
  obtain ⟨hS0_eq, _, hS0_herm, hS1_herm, hTrS0_le, hTrS1_le, hTrS0_1⟩ :=
    activeSliceForm_pop_slices F k
  change (p0 : ℂ) • S0 + (p1 : ℂ) • S1 = Matrix.diagonal (fun i => (d i : ℂ)) at hDk
  -- First find the unique vertex `π` with `d π = 1` and `∀ j ≠ π, d j = 0`:
  have hExPi : ∃ π : M, d π = 1 ∧ ∀ j : M, j ≠ π → d j = 0 := by
    have hEx : ∃ π : M, d π ≠ 0 := by
      by_contra h0; push_neg at h0
      have hS0' : ∑ i : M, d i = 0 := Finset.sum_eq_zero fun i _ => h0 i
      linarith
    obtain ⟨π, hπ⟩ := hEx
    have hOthers : ∀ j : M, j ≠ π → d j = 0 := fun j hj =>
      (mul_eq_zero.mp (hdProd π j hj.symm)).resolve_left hπ
    have hVal : d π = 1 := by
      rw [← hdSum, Finset.sum_eq_single π]
      · intro j _ hj; exact hOthers j hj
      · intro h; exact (h (Finset.mem_univ π)).elim
    exact ⟨π, hVal, hOthers⟩
  obtain ⟨π, hdπ, hdOthers⟩ := hExPi
  -- Compute `Tr(D_k^2) = 1`:
  have hTrDk2 : (Matrix.trace (((p0 : ℂ) • S0 + (p1 : ℂ) • S1) *
      ((p0 : ℂ) • S0 + (p1 : ℂ) • S1))).re = 1 := by
    rw [hDk, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte, Complex.re_sum]
    rw [Finset.sum_eq_single π]
    · simp [hdπ]
    · intro j _ hj; simp [hdOthers j hj]
    · intro h; exact (h (Finset.mem_univ π)).elim
  -- Use `0 ≤ Tr((S0 - S1)^2)` to force `Tr(S0^2) = 1` AND `S0 = S1 = D_k`!
  have hDiff_herm : (S0 - S1).IsHermitian := hS0_herm.sub hS1_herm
  have hDiff_sq_nn : 0 ≤ (Matrix.trace ((S0 - S1) * (S0 - S1))).re := by
    have hEq : (Matrix.trace ((S0 - S1) * (S0 - S1))).re =
        ∑ i : M, ∑ j : M, ‖(S0 - S1) i j‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hSym : (S0 - S1) j i = star ((S0 - S1) i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hDiff_herm.eq j) i).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hEq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hConv : (Matrix.trace (((p0 : ℂ) • S0 + (p1 : ℂ) • S1) *
      ((p0 : ℂ) • S0 + (p1 : ℂ) • S1))).re =
      p0 * (Matrix.trace (S0 * S0)).re + p1 * (Matrix.trace (S1 * S1)).re -
      p0 * p1 * (Matrix.trace ((S0 - S1) * (S0 - S1))).re := by
    have h1 : Matrix.trace (((p0 : ℂ) • S0 + (p1 : ℂ) • S1) * ((p0 : ℂ) • S0 + (p1 : ℂ) • S1)) =
        ((p0 ^ 2 : ℝ) : ℂ) * Matrix.trace (S0 * S0) +
        ((p1 ^ 2 : ℝ) : ℂ) * Matrix.trace (S1 * S1) +
        ((2 * p0 * p1 : ℝ) : ℂ) * Matrix.trace (S0 * S1) := by
      have hExp : ((p0 : ℂ) • S0 + (p1 : ℂ) • S1) * ((p0 : ℂ) • S0 + (p1 : ℂ) • S1) =
          ((p0 : ℂ) * (p0 : ℂ)) • (S0 * S0) + ((p0 : ℂ) * (p1 : ℂ)) • (S0 * S1) +
          ((p1 : ℂ) * (p0 : ℂ)) • (S1 * S0) + ((p1 : ℂ) * (p1 : ℂ)) • (S1 * S1) := by
        ext i j; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hExp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm S1 S0]
      simp only [smul_eq_mul]; push_cast; ring
    have h2 : Matrix.trace ((S0 - S1) * (S0 - S1)) =
        Matrix.trace (S0 * S0) + Matrix.trace (S1 * S1) - 2 * Matrix.trace (S0 * S1) := by
      have hExp : (S0 - S1) * (S0 - S1) = S0 * S0 - S0 * S1 - S1 * S0 + S1 * S1 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hExp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm S1 S0]
      ring
    have h1r := congrArg Complex.re h1
    have h2r := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at h1r h2r
    linear_combination h1r + p0 * p1 * h2r +
      (p0 * (Matrix.trace (S0 * S0)).re + p1 * (Matrix.trace (S1 * S1)).re) * hpSum
  have hp01 : 0 < p0 * p1 := mul_pos hp0 hp1
  have hDiffTerm_nn : 0 ≤ p0 * p1 * (Matrix.trace ((S0 - S1) * (S0 - S1))).re :=
    mul_nonneg hp01.le hDiff_sq_nn
  have hTrS0_eq1 : (Matrix.trace (S0 * S0)).re = 1 := by
    nlinarith only [hTrDk2, hConv, hTrS0_le, hTrS1_le, hDiffTerm_nn, hp0, hp1, hpSum]
  have hDiff0 : (Matrix.trace ((S0 - S1) * (S0 - S1))).re = 0 := by
    have hTerm0 : p0 * p1 * (Matrix.trace ((S0 - S1) * (S0 - S1))).re = 0 := by
      nlinarith only [hTrDk2, hConv, hTrS0_le, hTrS1_le, hDiffTerm_nn, hp0, hp1, hpSum]
    exact (mul_eq_zero.mp hTerm0).resolve_left hp01.ne'
  have hS0_eq_S1 : S0 = S1 := by
    have hSum0 : ∑ i : M, ∑ j : M, ‖(S0 - S1) i j‖ ^ 2 = 0 := by
      rw [← hDiff0]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hSym : (S0 - S1) j i = star ((S0 - S1) i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hDiff_herm.eq j) i).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ext i j
    have hRow0 : ∑ l : M, ‖(S0 - S1) i l‖ ^ 2 = 0 := by
      have hLe := Finset.single_le_sum (f := fun r : M => ∑ l : M, ‖(S0 - S1) r l‖ ^ 2)
        (fun r _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
      dsimp only at hLe
      have hGe : 0 ≤ ∑ l : M, ‖(S0 - S1) i l‖ ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
      linarith
    have hCell0 : ‖(S0 - S1) i j‖ ^ 2 = 0 := by
      have hLe := Finset.single_le_sum (f := fun l : M => ‖(S0 - S1) i l‖ ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      dsimp only at hLe
      linarith [sq_nonneg ‖(S0 - S1) i j‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hCell0))
  have hS0_diag : S0 = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← hS0_eq_S1, ← add_smul] at hDk
    have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
    simpa only [hSumC, one_smul] using hDk
  -- Now `S0 = |u⟩⟨u|` or `|z⟩⟨z|` AND `S0 = |e_π⟩⟨e_π|`, forcing `Gtilde *ᵥ e_π = ± e_π`!
  let Pp : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + F.Gtilde)
  let Pm : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - F.Gtilde)
  let w : M → ℂ := fun m => star (F.V0 k m)
  let u : M → ℂ := Pp.mulVec w
  let z : M → ℂ := Pm.mulVec w
  have hG_Pp : F.Gtilde * Pp = Pp := by
    simp only [Pp, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hG_Pm : F.Gtilde * Pm = -Pm := by
    simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hCol0 : ∀ j : M, j ≠ π → F.Gtilde j π = 0 := by
    intro j hj
    rcases hTrS0_1 hTrS0_eq1 with hu0 | hz0
    · -- `u = 0`, so `S0 = ketBra z z` and `F.Gtilde *ᵥ z = -z`!
      have hS0_z : ketBra z z = Matrix.diagonal (fun i => (d i : ℂ)) := by
        have hS0_eq' : S0 = ketBra u u + ketBra z z + vecIP F.u0p F.u0m • ketBra u z +
            star (vecIP F.u0p F.u0m) • ketBra z u := hS0_eq
        have hu0' : u = 0 := hu0
        rw [← hS0_diag, hS0_eq', hu0']
        ext a b; simp [ketBra]
      have hz_π_ne : z π ≠ 0 := by
        intro h0
        have h := congrFun (congrFun hS0_z π) π
        simp [ketBra, Matrix.vecMulVec_apply, h0, hdπ] at h
      have hz_other : ∀ l : M, l ≠ π → z l = 0 := by
        intro l hl
        have h := congrFun (congrFun hS0_z l) π
        simp [ketBra, Matrix.vecMulVec_apply, hl] at h
        exact h.resolve_right hz_π_ne
      have hGz : F.Gtilde.mulVec z = -z := by
        dsimp [z]; rw [Matrix.mulVec_mulVec, hG_Pm, Matrix.neg_mulVec]
      have hj_eq := congrFun hGz j
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hz_other j hj, neg_zero] at hj_eq
      rw [Finset.sum_eq_single π] at hj_eq
      · exact (mul_eq_zero.mp hj_eq).resolve_right hz_π_ne
      · intro l _ hl; rw [hz_other l hl, mul_zero]
      · intro h; exact (h (Finset.mem_univ π)).elim
    · -- `z = 0`, so `S0 = ketBra u u` and `F.Gtilde *ᵥ u = u`!
      have hS0_u : ketBra u u = Matrix.diagonal (fun i => (d i : ℂ)) := by
        have hS0_eq' : S0 = ketBra u u + ketBra z z + vecIP F.u0p F.u0m • ketBra u z +
            star (vecIP F.u0p F.u0m) • ketBra z u := hS0_eq
        have hz0' : z = 0 := hz0
        rw [← hS0_diag, hS0_eq', hz0']
        ext a b; simp [ketBra]
      have hu_π_ne : u π ≠ 0 := by
        intro h0
        have h := congrFun (congrFun hS0_u π) π
        simp [ketBra, Matrix.vecMulVec_apply, h0, hdπ] at h
      have hu_other : ∀ l : M, l ≠ π → u l = 0 := by
        intro l hl
        have h := congrFun (congrFun hS0_u l) π
        simp [ketBra, Matrix.vecMulVec_apply, hl] at h
        exact h.resolve_right hu_π_ne
      have hGu : F.Gtilde.mulVec u = u := by
        dsimp [u]; rw [Matrix.mulVec_mulVec, hG_Pp]
      have hj_eq := congrFun hGu j
      simp only [Matrix.mulVec, dotProduct, hu_other j hj] at hj_eq
      rw [Finset.sum_eq_single π] at hj_eq
      · exact (mul_eq_zero.mp hj_eq).resolve_right hu_π_ne
      · intro l _ hl; rw [hu_other l hl, mul_zero]
      · intro h; exact (h (Finset.mem_univ π)).elim
  -- Since `F.Gtilde j π = ρ0⁻¹ * γ0 * H j π` for `j ≠ π` with `ρ0⁻¹ * γ0 ≠ 0`, `H j π = 0` for all `j ≠ π`,
  -- contradicting connectedness on `|M| ≥ 2`!
  have hHCol0 : ∀ j : M, j ≠ π → H j π = 0 := by
    intro j hj
    have h := hCol0 j hj
    rw [F.hGtilde_def] at h
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hj, ↓reduceIte,
      zero_add, smul_eq_mul] at h
    have hPref : ((F.ρ0⁻¹ : ℝ) : ℂ) * (F.γ0 : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero F.hρ0_pos.ne'))
        (Complex.ofReal_ne_zero.mpr F.hγ0_ne)
    rw [← mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_left hPref
  have hExOther : ∃ j : M, j ≠ π := by
    by_contra h; push_neg at h
    have hSub : (Finset.univ : Finset M) ⊆ {π} := fun x _ => Finset.mem_singleton.mpr (h x)
    have hLe1 : Fintype.card M ≤ 1 := le_trans (Finset.card_le_card hSub) (by simp)
    omega
  obtain ⟨j, hj⟩ := hExOther
  have hPath := hConn j π
  have hTrap : ∀ {a b : M},
      Relation.ReflTransGen (fun u v : M => u ≠ v ∧ H u v ≠ 0) a b → b = π → a = π := by
    intro a b hp
    induction hp with
    | refl => exact id
    | tail _ hstep ih =>
      intro hb
      subst hb
      exact (hstep.2 (hHCol0 _ hstep.1)).elim
  exact hj (hTrap hPath rfl)

/-- **4-Line Universal Cross-Block Rank-2 Theorem (`connected_4vertex_involution_crossblock_det_ne_zero`):**
On ANY connected 4-vertex zero-diagonal Hermitian involution `H : CMatrix (Fin 4) (Fin 4)` and ANY
2+2 partition `{q1, q2} ⊔ {r1, r2} = Fin 4`, the `2 × 2` cross-block has NONZERO determinant:
`H q1 r1 * H q2 r2 - H q1 r2 * H q2 r1 ≠ 0`! -/
theorem connected_4vertex_involution_crossblock_det_ne_zero
    (H : CMatrix (Fin 4) (Fin 4)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (q1 q2 r1 r2 : Fin 4)
    (hq12 : q1 ≠ q2) (hq1r1 : q1 ≠ r1) (hq1r2 : q1 ≠ r2)
    (hq2r1 : q2 ≠ r1) (hq2r2 : q2 ≠ r2) (hr12 : r1 ≠ r2) :
    H q1 r1 * H q2 r2 - H q1 r2 * H q2 r1 ≠ 0 := by
  have hSym : ∀ u v : Fin 4, H v u = star (H u v) := fun u v => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
  have hAll : ({q1, q2, r1, r2} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hC : ({q1, q2, r1, r2} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hq12, hq1r1, hq1r2]),
          Finset.card_insert_of_notMem (by simp [hq2r1, hq2r2]),
          Finset.card_insert_of_notMem (by simp [hr12]),
          Finset.card_singleton]
    rw [Finset.card_univ, Fintype.card_fin, hC]
  have hSum4 : ∀ f : Fin 4 → ℂ, ∑ x : Fin 4, f x = f q1 + f q2 + f r1 + f r2 := by
    intro f
    rw [← hAll,
      Finset.sum_insert (by simp [hq12, hq1r1, hq1r2]),
      Finset.sum_insert (by simp [hq2r1, hq2r2]),
      Finset.sum_insert (by simp [hr12]),
      Finset.sum_singleton]
    ring
  have hSq11 : H q1 r1 * star (H q1 r1) + H q1 r2 * star (H q1 r2) =
      ((1 - ‖H q1 q2‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hSq q1) q1
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [hSum4] at h
    rw [hDiag q1, zero_mul, zero_add, hSym q1 q2, hSym q1 r1, hSym q1 r2] at h
    have h12 : H q1 q2 * star (H q1 q2) = ((‖H q1 q2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at h12 ⊢
    linear_combination h - h12
  have hSq22 : H q2 r1 * star (H q2 r1) + H q2 r2 * star (H q2 r2) =
      ((1 - ‖H q1 q2‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hSq q2) q2
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [hSum4] at h
    rw [hDiag q2, zero_mul, add_zero, hSym q2 q1, hSym q2 r1, hSym q2 r2] at h
    have h21 : H q2 q1 * star (H q2 q1) = ((‖H q1 q2‖ ^ 2 : ℝ) : ℂ) := by
      rw [hSym q1 q2, star_star, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    push_cast at h21 ⊢
    linear_combination h - h21
  have hSq12 : H q1 r1 * star (H q2 r1) + H q1 r2 * star (H q2 r2) = 0 := by
    have h := congrFun (congrFun hSq q1) q2
    simp only [Matrix.mul_apply, Matrix.one_apply, hq12, ↓reduceIte] at h
    rw [hSum4] at h
    rw [hDiag q1, hDiag q2, zero_mul, mul_zero, zero_add, zero_add,
      hSym q2 r1, hSym q2 r2] at h
    exact h
  have hSq21 : star (H q1 r1) * H q2 r1 + star (H q1 r2) * H q2 r2 = 0 := by
    have h := congrArg star hSq12
    simp only [star_add, star_mul', star_star, star_zero] at h
    linear_combination h
  let det : ℂ := H q1 r1 * H q2 r2 - H q1 r2 * H q2 r1
  have hDetSq : det * star det = (((1 - ‖H q1 q2‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hId : det * star det =
        (H q1 r1 * star (H q1 r1) + H q1 r2 * star (H q1 r2)) *
        (H q2 r1 * star (H q2 r1) + H q2 r2 * star (H q2 r2)) -
        (H q1 r1 * star (H q2 r1) + H q1 r2 * star (H q2 r2)) *
        (star (H q1 r1) * H q2 r1 + star (H q1 r2) * H q2 r2) := by
      simp only [det, star_sub, star_mul']; ring
    rw [hId, hSq11, hSq22, hSq12, hSq21, zero_mul, sub_zero]
    push_cast; ring
  intro h0
  have hdet0 : det = 0 := h0
  rw [hdet0, zero_mul] at hDetSq
  have hR : (1 - ‖H q1 q2‖ ^ 2) ^ 2 = 0 := by exact_mod_cast hDetSq.symm
  have hLt := connected_4vertex_involution_offdiag_norm_lt_one H (by simp) hH hSq hConn q1 q2 hq12
  nlinarith

/-- **10-Line Maximum-Modulus + Triangle Theorem (`nonbipartite_4vertex_P0_diag_zero_forces_zero`):**
On ANY connected zero-diagonal Hermitian involution `H` containing a triangle `a - b - c - a`,
if `P_0 * diag(α) * P_0 = 0` (`α : M → ℝ`), then `α = 0`! -/
theorem nonbipartite_4vertex_P0_diag_zero_forces_zero {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (α : M → ℝ)
    (hZero : (((1 / 2 : ℝ) : ℂ) • (1 + H)) * Matrix.diagonal (fun i => (α i : ℂ)) *
             (((1 / 2 : ℝ) : ℂ) • (1 + H)) = 0) :
    α = 0 := by
  have hSym : ∀ u v : M, H v u = star (H u v) := fun u v => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
  have hRowSum : ∀ u : M, ∑ v : M, ‖H u v‖ ^ 2 = 1 := by
    intro u
    have h := congrArg Complex.re (congrFun (congrFun hSq u) u)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
    have hTerm : ∀ v : M, (H u v * H v u).re = ‖H u v‖ ^ 2 := fun v => by
      rw [hSym u v, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa only [hTerm] using h
  -- Diagonal `(u, u)` of `4 * P_0 * diag(α) * P_0 = 0` gives `α u + ∑_v ‖H u v‖^2 * α v = 0`!
  have hDiagEq : ∀ u : M, α u + ∑ v : M, ‖H u v‖ ^ 2 * α v = 0 := by
    intro u
    have h := congrArg Complex.re (congrFun (congrFun hZero u) u)
    have hLHS : ((((1 / 2 : ℝ) : ℂ) • (1 + H)) * Matrix.diagonal (fun i => (α i : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • (1 + H))) u u =
        (((1 / 4 : ℝ) * (α u + ∑ v : M, ‖H u v‖ ^ 2 * α v) : ℝ) : ℂ) := by
      have h4 : (((1 / 2 : ℝ) : ℂ) • (1 + H)) * Matrix.diagonal (fun i => (α i : ℂ)) *
          (((1 / 2 : ℝ) : ℂ) • (1 + H)) =
          (((1 / 4 : ℝ) : ℂ)) • ((1 + H) * Matrix.diagonal (fun i => (α i : ℂ)) * (1 + H)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; push_cast; ring
      rw [h4, Matrix.smul_apply, smul_eq_mul]
      have hM : ((1 + H) * Matrix.diagonal (fun i => (α i : ℂ)) * (1 + H)) u u =
          ((α u + ∑ v : M, ‖H u v‖ ^ 2 * α v : ℝ) : ℂ) := by
        have hLHS' : ((1 + H) * Matrix.diagonal (fun i => (α i : ℂ)) * (1 + H)) u u =
            ∑ v : M, ((if u = v then (1 : ℂ) else 0) + H u v) * (α v : ℂ) *
              ((if v = u then (1 : ℂ) else 0) + H v u) := by
          have h1D : ∀ r s : M, ((1 + H) * Matrix.diagonal (fun i => (α i : ℂ))) r s =
              ((if r = s then (1 : ℂ) else 0) + H r s) * (α s : ℂ) := fun r s => by
            simp [Matrix.mul_diagonal, Matrix.one_apply]
          simp only [Matrix.mul_apply, h1D, Matrix.add_apply, Matrix.one_apply]
        rw [hLHS']
        have h1 : (∑ v : M, (if u = v then (1 : ℂ) else 0) * (α v : ℂ) * (if v = u then 1 else 0)) = (α u : ℂ) := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hvu; simp [hvu.symm]
          · intro h0; exact (h0 (Finset.mem_univ u)).elim
        have h2 : (∑ v : M, (if u = v then (1 : ℂ) else 0) * (α v : ℂ) * H v u) = 0 := by
          rw [Finset.sum_eq_single u]
          · simp [hDiag u]
          · intro v _ hvu; simp [hvu.symm]
          · intro h0; exact (h0 (Finset.mem_univ u)).elim
        have h3 : (∑ v : M, H u v * (α v : ℂ) * (if v = u then 1 else 0)) = 0 := by
          rw [Finset.sum_eq_single u]
          · simp [hDiag u]
          · intro v _ hvu; simp [hvu]
          · intro h0; exact (h0 (Finset.mem_univ u)).elim
        have h4' : (∑ v : M, H u v * (α v : ℂ) * H v u) = ((∑ v : M, ‖H u v‖ ^ 2 * α v : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hSym u v]
          have hMul : H u v * (α v : ℂ) * star (H u v) = (H u v * (starRingEnd ℂ) (H u v)) * (α v : ℂ) := by
            simp only [Complex.star_def]; ring
          rw [hMul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; ring
        have hExpand : ∀ v : M,
            ((if u = v then (1 : ℂ) else 0) + H u v) * (α v : ℂ) * ((if v = u then 1 else 0) + H v u) =
            (if u = v then (1 : ℂ) else 0) * (α v : ℂ) * (if v = u then 1 else 0) +
            (if u = v then (1 : ℂ) else 0) * (α v : ℂ) * H v u +
            H u v * (α v : ℂ) * (if v = u then 1 else 0) +
            H u v * (α v : ℂ) * H v u := fun v => by ring
        calc ∑ v : M, ((if u = v then (1 : ℂ) else 0) + H u v) * (α v : ℂ) * ((if v = u then 1 else 0) + H v u)
            = (∑ v : M, (if u = v then (1 : ℂ) else 0) * (α v : ℂ) * (if v = u then 1 else 0)) +
              (∑ v : M, (if u = v then (1 : ℂ) else 0) * (α v : ℂ) * H v u) +
              (∑ v : M, H u v * (α v : ℂ) * (if v = u then 1 else 0)) +
              (∑ v : M, H u v * (α v : ℂ) * H v u) := by
                simp_rw [hExpand, Finset.sum_add_distrib]
          _ = ((α u + ∑ v : M, ‖H u v‖ ^ 2 * α v : ℝ) : ℂ) := by
                rw [h1, h2, h3, h4']; push_cast; ring
      rw [hM]; push_cast; ring
    rw [hLHS, Complex.ofReal_re, Matrix.zero_apply, Complex.zero_re] at h
    linarith
  -- Let `mVal = max_u |α u|`. If `mVal > 0`, show `α u + α v = 0` on every edge, contradicting triangle `a-b-c`!
  obtain ⟨u0, _, hu0_max⟩ := Finset.exists_max_image (Finset.univ : Finset M) (fun u => |α u|)
    Finset.univ_nonempty
  let mVal : ℝ := |α u0|
  have hBound : ∀ v : M, -mVal ≤ α v ∧ α v ≤ mVal := fun v =>
    abs_le.mp (hu0_max v (Finset.mem_univ v))
  have hPropagate : ∀ u v : M, H u v ≠ 0 →
      (α u = mVal → α v = -mVal) ∧ (α u = -mVal → α v = mVal) := by
    intro u v huv
    constructor
    · intro hu
      have hSum : ∑ x : M, ‖H u x‖ ^ 2 * (α x + mVal) = 0 := by
        have h1 : ∑ x : M, ‖H u x‖ ^ 2 * (α x + mVal) =
            (∑ x : M, ‖H u x‖ ^ 2 * α x) + mVal * (∑ x : M, ‖H u x‖ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [h1, hRowSum u, mul_one]
        linarith [hDiagEq u, hu]
      have hTermNN : ∀ x : M, 0 ≤ ‖H u x‖ ^ 2 * (α x + mVal) := fun x =>
        mul_nonneg (sq_nonneg _) (by linarith [(hBound x).1])
      have hCell0 : ‖H u v‖ ^ 2 * (α v + mVal) = 0 := by
        have hLe := Finset.single_le_sum (f := fun x : M => ‖H u x‖ ^ 2 * (α x + mVal))
          (fun x _ => hTermNN x) (Finset.mem_univ v)
        dsimp only at hLe
        linarith [hTermNN v]
      have hPos : ‖H u v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr huv)
      linarith [(mul_eq_zero.mp hCell0).resolve_left hPos]
    · intro hu
      have hSum : ∑ x : M, ‖H u x‖ ^ 2 * (mVal - α x) = 0 := by
        have h1 : ∑ x : M, ‖H u x‖ ^ 2 * (mVal - α x) =
            mVal * (∑ x : M, ‖H u x‖ ^ 2) - (∑ x : M, ‖H u x‖ ^ 2 * α x) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [h1, hRowSum u, mul_one]
        linarith [hDiagEq u, hu]
      have hTermNN : ∀ x : M, 0 ≤ ‖H u x‖ ^ 2 * (mVal - α x) := fun x =>
        mul_nonneg (sq_nonneg _) (by linarith [(hBound x).2])
      have hCell0 : ‖H u v‖ ^ 2 * (mVal - α v) = 0 := by
        have hLe := Finset.single_le_sum (f := fun x : M => ‖H u x‖ ^ 2 * (mVal - α x))
          (fun x _ => hTermNN x) (Finset.mem_univ v)
        dsimp only at hLe
        linarith [hTermNN v]
      have hPos : ‖H u v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr huv)
      linarith [(mul_eq_zero.mp hCell0).resolve_left hPos]
  -- Every vertex `v` satisfies `α v = mVal ∨ α v = -mVal`:
  have hAllPM : ∀ v : M, α v = mVal ∨ α v = -mVal := by
    intro v
    have hStart : α u0 = mVal ∨ α u0 = -mVal := eq_or_eq_neg_of_abs_eq rfl
    have hPath := hConn u0 v
    induction hPath with
    | refl => exact hStart
    | tail _ hstep ih =>
      rcases ih with hP | hM
      · exact Or.inr ((hPropagate _ _ hstep.2).1 hP)
      · exact Or.inl ((hPropagate _ _ hstep.2).2 hM)
  -- On the triangle `a - b - c - a`, `α a = ± mVal` flips 3 times, forcing `mVal = 0`!
  have hm0 : mVal = 0 := by
    rcases hAllPM a with ha | ha
    · have hb : α b = -mVal := (hPropagate a b hab).1 ha
      have hc : α c = mVal := (hPropagate b c hbc).2 hb
      have ha' : α a = -mVal := (hPropagate c a hca).1 hc
      linarith
    · have hb : α b = mVal := (hPropagate a b hab).2 ha
      have hc : α c = -mVal := (hPropagate b c hbc).1 hb
      have ha' : α a = mVal := (hPropagate c a hca).2 hc
      linarith
  ext v
  simp only [Pi.zero_apply]
  have h := hBound v
  rw [hm0] at h
  linarith

/-- **Zero-Diagonal Operator Vanishing in `P_0` on Non-Bipartite 4-Vertex `(2, 2)` Involutions:**
On ANY connected 4-vertex zero-diagonal Hermitian involution `H` containing a triangle `a - b - c - a`,
NO nonzero matrix `W0` supported in `P_0` (`P_0 * W0 * P_0 = W0`) can have zero diagonal (`∀ k, W0 k k = 0`)!
(Proof: `{Q0ᴴ |e_k⟩⟨e_k| Q0 : k ∈ Fin 4}` is linearly independent in the 4D space `M_2(ℂ)`, hence spans `M_2(ℂ)`!) -/
theorem nonbipartite_4vertex_no_zero_diag_in_P0
    (H : CMatrix (Fin 4) (Fin 4)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (a b c : Fin 4) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (W0 : CMatrix (Fin 4) (Fin 4))
    (hInP0 : (((1 / 2 : ℝ) : ℂ) • (1 + H)) * W0 * (((1 / 2 : ℝ) : ℂ) • (1 + H)) = W0)
    (hDiag0 : ∀ k : Fin 4, W0 k k = 0) :
    W0 = 0 := by
  let P0 : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + H)
  have hP0_herm : P0ᴴ = P0 := by
    simp only [P0, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hH.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hP0_idem : P0 * P0 = P0 := by
    simp only [P0, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  -- Complex version of `nonbipartite_4vertex_P0_diag_zero_forces_zero`:
  have hP0_diag_zero_C : ∀ α : Fin 4 → ℂ,
      P0 * Matrix.diagonal α * P0 = 0 → α = 0 := by
    intro α hZ
    have hDiagCT : (Matrix.diagonal α)ᴴ = Matrix.diagonal (fun i => star (α i)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    have hZ_adj : P0 * Matrix.diagonal (fun i => star (α i)) * P0 = 0 := by
      have h := congrArg Matrix.conjTranspose hZ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP0_herm, hDiagCT,
        Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at h
      exact h
    have hRe0 : P0 * Matrix.diagonal (fun i => ((α i).re : ℂ)) * P0 = 0 := by
      have hEq : Matrix.diagonal (fun i => ((α i).re : ℂ)) =
          (((1 / 2 : ℝ) : ℂ)) • (Matrix.diagonal α + Matrix.diagonal (fun i => star (α i))) := by
        ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, Complex.star_def, Complex.add_conj]
          push_cast; ring
        · simp [h]
      rw [hEq]
      calc P0 * (((1 / 2 : ℝ) : ℂ) • (Matrix.diagonal α + Matrix.diagonal (fun i => star (α i)))) * P0
          = (((1 / 2 : ℝ) : ℂ)) • (P0 * Matrix.diagonal α * P0 +
              P0 * Matrix.diagonal (fun i => star (α i)) * P0) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
        _ = 0 := by rw [hZ, hZ_adj, add_zero, smul_zero]
    have hIm0 : P0 * Matrix.diagonal (fun i => ((α i).im : ℂ)) * P0 = 0 := by
      have hEq : Matrix.diagonal (fun i => ((α i).im : ℂ)) =
          (-(Complex.I / 2)) • (Matrix.diagonal α - Matrix.diagonal (fun i => star (α i))) := by
        ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, Complex.star_def, Complex.sub_conj]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          push_cast
          linear_combination ((α i).im : ℂ) * hI2
        · simp [h]
      rw [hEq]
      calc P0 * ((-(Complex.I / 2)) • (Matrix.diagonal α - Matrix.diagonal (fun i => star (α i)))) * P0
          = (-(Complex.I / 2)) • (P0 * Matrix.diagonal α * P0 -
              P0 * Matrix.diagonal (fun i => star (α i)) * P0) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
        _ = 0 := by rw [hZ, hZ_adj, sub_zero, smul_zero]
    have hRe := nonbipartite_4vertex_P0_diag_zero_forces_zero H hH hDiag hSq hConn a b c hab hbc hca
      (fun i => (α i).re) hRe0
    have hIm := nonbipartite_4vertex_P0_diag_zero_forces_zero H hH hDiag hSq hConn a b c hab hbc hca
      (fun i => (α i).im) hIm0
    ext i
    apply Complex.ext
    · exact congrFun hRe i
    · exact congrFun hIm i
  -- Build a `4 × 2` isometric basis `Q0` of `P0` (`Q0ᴴ * Q0 = 1`, `Q0 * Q0ᴴ = P0`) from `hH.eigenvectorUnitary`!
  let U : CMatrix (Fin 4) (Fin 4) := (hH.eigenvectorUnitary : CMatrix (Fin 4) (Fin 4))
  let ev : Fin 4 → ℝ := hH.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hSpec : H = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hev_pm : ∀ i : Fin 4, ev i = 1 ∨ ev i = -1 := by
    intro i
    have hEq : Uᴴ * (H * H) * U = Matrix.diagonal (fun j => ((ev j ^ 2 : ℝ) : ℂ)) := by
      calc Uᴴ * (H * H) * U
          = (Uᴴ * U) * Matrix.diagonal (fun j => (ev j : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun j => (ev j : ℂ)) * (Uᴴ * U) := by
              rw [hSpec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (ev j : ℂ)) * Matrix.diagonal (fun j => (ev j : ℂ)) := by
              rw [hUl, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        _ = Matrix.diagonal (fun j => ((ev j ^ 2 : ℝ) : ℂ)) := by
              rw [Matrix.diagonal_mul_diagonal]; ext r s
              simp only [Matrix.diagonal_apply]; by_cases h : r = s <;> simp [h, sq]
    rw [hSq, Matrix.mul_one, hUl] at hEq
    have hi := congrArg Complex.re (congrFun (congrFun hEq i) i)
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.diagonal_apply, ↓reduceIte,
      Complex.ofReal_re] at hi
    have hFact : (ev i - 1) * (ev i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hFact with h1 | h1
    · left; linarith
    · right; linarith
  let S_pos : Finset (Fin 4) := Finset.univ.filter (fun i => ev i = 1)
  have hCardPos : S_pos.card = 2 := by
    have hTrH : Matrix.trace H = 0 := by simp [Matrix.trace, hDiag]
    have hTrSpec : Matrix.trace H = ((∑ i : Fin 4, ev i : ℝ) : ℂ) := by
      rw [hSpec, Matrix.trace_mul_cycle, hUl, Matrix.one_mul]
      simp [Matrix.trace]
    rw [hTrH] at hTrSpec
    have hSum0 : ∑ i : Fin 4, ev i = 0 := by exact_mod_cast hTrSpec.symm
    have hSplit : ∑ i : Fin 4, ev i = (S_pos.card : ℝ) - ((4 - S_pos.card : ℕ) : ℝ) := by
      have h1 : ∀ i : Fin 4, ev i = if i ∈ S_pos then (1 : ℝ) else -1 := by
        intro i
        by_cases hi : ev i = 1
        · simp [S_pos, hi]
        · have hm : ev i = -1 := (hev_pm i).resolve_left hi
          simp [S_pos, hm]
      simp_rw [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
      have hFilt1 : Finset.univ.filter (fun x : Fin 4 => x ∈ S_pos) = S_pos := by
        ext x; simp
      have hFilt2 : (Finset.univ.filter (fun x : Fin 4 => x ∉ S_pos)).card = 4 - S_pos.card := by
        have hAdd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
          (p := fun x => x ∈ S_pos)
        rw [hFilt1, Finset.card_univ, Fintype.card_fin] at hAdd
        omega
      rw [hFilt1, hFilt2]; ring
    have hLe : S_pos.card ≤ 4 := le_trans (Finset.card_le_univ S_pos) (by simp)
    rw [hSplit] at hSum0
    have hNat : S_pos.card + S_pos.card = 4 := by
      have hCast : ((S_pos.card : ℝ)) = ((4 - S_pos.card : ℕ) : ℝ) := by linarith
      have hEq : S_pos.card = 4 - S_pos.card := Nat.cast_injective hCast
      omega
    omega
  -- Pick the bijection `ι : Fin 2 ≃ S_pos` and form `Q0 : CMatrix (Fin 4) (Fin 2)`!
  let ι : Fin 2 ≃ {x : Fin 4 // x ∈ S_pos} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCardPos])).symm
  let Q0 : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i j => U i (ι j).1
  have hQ0_l : Q0ᴴ * Q0 = 1 := by
    ext j1 j2
    have h := congrFun (congrFun hUl (ι j1).1) (ι j2).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Q0, Matrix.of_apply] at h ⊢
    rw [h]
    have hIff : j1 = j2 ↔ (ι j1).1 = (ι j2).1 := by
      constructor
      · intro he; subst he; rfl
      · intro he; exact ι.injective (Subtype.ext he)
    by_cases hj : j1 = j2
    · rw [if_pos hj, if_pos (hIff.mp hj)]
    · rw [if_neg hj, if_neg (fun he => hj (hIff.mpr he))]
  have hQ0_r : Q0 * Q0ᴴ = P0 := by
    have hP0_spec : P0 = U * Matrix.diagonal (fun i : Fin 4 => if i ∈ S_pos then (1 : ℂ) else 0) * Uᴴ := by
      calc P0 = U * (((1 / 2 : ℝ) : ℂ) • (1 + Matrix.diagonal (fun i => (ev i : ℂ)))) * Uᴴ := by
            change ((1 / 2 : ℝ) : ℂ) • (1 + H) = _
            rw [hSpec]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_one, Matrix.mul_assoc, hUr]
        _ = U * Matrix.diagonal (fun i : Fin 4 => if i ∈ S_pos then (1 : ℂ) else 0) * Uᴴ := by
            congr 2; ext i j
            simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
              smul_eq_mul]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]
              by_cases hi : ev i = 1
              · simp [S_pos, hi]; ring
              · have hm : ev i = -1 := (hev_pm i).resolve_left hi
                have hnot : i ∉ S_pos := by simp [S_pos, hi]
                simp [hnot, hm]
            · simp [hij]
    rw [hP0_spec]
    ext r s
    have hUD : ∀ x : Fin 4,
        (U * Matrix.diagonal (fun i : Fin 4 => if i ∈ S_pos then (1 : ℂ) else 0)) r x =
          U r x * (if x ∈ S_pos then (1 : ℂ) else 0) := fun x => by
      simp [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, hUD, Matrix.conjTranspose_apply, Q0, Matrix.of_apply]
    have hSum : ∑ x : Fin 4, U r x * (if x ∈ S_pos then (1 : ℂ) else 0) * star (U s x) =
        ∑ x ∈ S_pos, U r x * star (U s x) := by
      have hRew : ∀ x : Fin 4,
          U r x * (if x ∈ S_pos then (1 : ℂ) else 0) * star (U s x) =
          if x ∈ S_pos then U r x * star (U s x) else 0 := fun x => by
        by_cases hx : x ∈ S_pos <;> simp [hx]
      simp_rw [hRew, ← Finset.sum_filter]
      have hF : Finset.univ.filter (fun x : Fin 4 => x ∈ S_pos) = S_pos := by ext x; simp
      rw [hF]
    rw [hSum, ← Finset.sum_coe_sort S_pos]
    exact Equiv.sum_comp ι (fun x : {x : Fin 4 // x ∈ S_pos} => U r x.1 * star (U s x.1))
  -- Now the 4 matrices `R k := Q0ᴴ * E_{kk} * Q0 : CMatrix (Fin 2) (Fin 2)` are `ℂ`-linearly independent!
  let R : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    Matrix.of fun a b => star (Q0 k a) * Q0 k b
  have hLinIndep : LinearIndependent ℂ R := by
    rw [Fintype.linearIndependent_iff]
    intro α hSum
    have hQdiag : Q0ᴴ * Matrix.diagonal α * Q0 = 0 := by
      ext a b
      have h := congrFun (congrFun hSum a) b
      simp only [Matrix.sum_apply, Matrix.smul_apply, R, Matrix.of_apply, smul_eq_mul,
        Matrix.zero_apply] at h
      have hQD : ∀ k : Fin 4, (Q0ᴴ * Matrix.diagonal α) a k = star (Q0 k a) * α k := fun k => by
        simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp only [Matrix.mul_apply, hQD, Matrix.zero_apply]
      convert h using 1
      refine Finset.sum_congr rfl fun k _ => by ring
    have hP0diag : P0 * Matrix.diagonal α * P0 = 0 := by
      calc P0 * Matrix.diagonal α * P0
          = Q0 * (Q0ᴴ * Matrix.diagonal α * Q0) * Q0ᴴ := by rw [← hQ0_r]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQdiag, Matrix.mul_zero, Matrix.zero_mul]
    exact fun i => congrFun (hP0_diag_zero_C α hP0diag) i
  -- Since `finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4 = Fintype.card (Fin 4)`, `R` spans ALL of `M_2(ℂ)`!
  have hSpanTop : Submodule.span ℂ (Set.range R) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hLinIndep, Fintype.card_fin]
    simp [Module.finrank_matrix]
  -- Let `M0 := Q0ᴴ * W0 * Q0`. For every `k`, `Tr(M0 * R k) = W0 k k = 0`!
  let M0 : Matrix (Fin 2) (Fin 2) ℂ := Q0ᴴ * W0 * Q0
  have hTrR : ∀ k : Fin 4, Matrix.trace (M0 * R k) = 0 := by
    intro k
    have hEq : Matrix.trace (M0 * R k) = W0 k k := by
      have h1 : Matrix.trace (M0 * R k) =
          (Q0 * M0 * Q0ᴴ) k k := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          R, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have h2 : Q0 * M0 * Q0ᴴ = W0 := by
        calc Q0 * M0 * Q0ᴴ = (Q0 * Q0ᴴ) * W0 * (Q0 * Q0ᴴ) := by simp only [M0, Matrix.mul_assoc]
          _ = P0 * W0 * P0 := by rw [hQ0_r]
          _ = W0 := hInP0
      rw [h1, h2]
    rw [hEq, hDiag0 k]
  -- By spanning, `Tr(M0 * X) = 0` for EVERY `X : Matrix (Fin 2) (Fin 2) ℂ`, in particular `X = M0ᴴ`!
  have hTrAll : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (M0 * X) = 0 := by
    intro X
    have hMem : X ∈ Submodule.span ℂ (Set.range R) := by rw [hSpanTop]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hMem
    · rintro _ ⟨k, rfl⟩; exact hTrR k
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
  have hM0_zero : M0 = 0 := by
    have h0 := congrArg Complex.re (hTrAll M0ᴴ)
    have hSum : (Matrix.trace (M0 * M0ᴴ)).re = ∑ a : Fin 2, ∑ b : Fin 2, ‖M0 a b‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hSum, Complex.zero_re] at h0
    ext a b
    have hRow0 : ∑ l : Fin 2, ‖M0 a l‖ ^ 2 = 0 := by
      have hLe := Finset.single_le_sum (f := fun r : Fin 2 => ∑ l : Fin 2, ‖M0 r l‖ ^ 2)
        (fun r _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ a)
      dsimp only at hLe
      have hGe : 0 ≤ ∑ l : Fin 2, ‖M0 a l‖ ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
      linarith
    have hCell0 : ‖M0 a b‖ ^ 2 = 0 := by
      have hLe := Finset.single_le_sum (f := fun l : Fin 2 => ‖M0 a l‖ ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ b)
      dsimp only at hLe
      linarith [sq_nonneg ‖M0 a b‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hCell0)
  calc W0 = P0 * W0 * P0 := hInP0.symm
    _ = Q0 * M0 * Q0ᴴ := by rw [← hQ0_r]; simp only [M0, Matrix.mul_assoc]
    _ = 0 := by rw [hM0_zero, Matrix.mul_zero, Matrix.zero_mul]

end ActiveSliceAndNonBipartite4Vertex

/-! ### Section 2B: Row-Gram Identities, Non-Bipartite Possibility `(α)` Closure, Universal Dual-Diag `(β)` Kill & Passive Dichotomy -/

section NonBipartite4VertexAndPassiveCore

/-- Lagrange identity for two unit qubit vectors `u, v : Qubit → ℂ`:
`‖vecIP u v‖ < 1 → u 1 * v 0 - u 0 * v 1 ≠ 0`. -/
theorem qubit_det_ne_zero_of_ip_lt_one (u v : Qubit → ℂ)
    (hu : vecIP u u = 1) (hv : vecIP v v = 1) (hip : ‖vecIP u v‖ < 1) :
    u 1 * v 0 - u 0 * v 1 ≠ 0 := by
  intro hZero
  have hDet : u 1 * v 0 = u 0 * v 1 := sub_eq_zero.mp hZero
  have hEq : vecIP u v = star (u 0) * v 0 + star (u 1) * v 1 := by
    simp [vecIP, Fin.sum_univ_two]
  have hMul : ((Complex.normSq (vecIP u v) : ℝ) : ℂ) =
      (star (u 0) * v 0 + star (u 1) * v 1) * star (star (u 0) * v 0 + star (u 1) * v 1) := by
    rw [hEq, Complex.star_def, Complex.mul_conj]
  have hns : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  have hCross : (star (u 0) * v 0 + star (u 1) * v 1) *
      star (star (u 0) * v 0 + star (u 1) * v 1) =
      ((Complex.normSq (u 0) * Complex.normSq (v 0) +
        Complex.normSq (u 1) * Complex.normSq (v 1) +
        Complex.normSq (u 0) * Complex.normSq (v 1) +
        Complex.normSq (u 1) * Complex.normSq (v 0) : ℝ) : ℂ) := by
    have hA : star (u 0) * v 0 * (u 1 * star (v 1)) = (u 0 * star (u 0)) * (v 1 * star (v 1)) := by
      calc star (u 0) * v 0 * (u 1 * star (v 1))
          = (u 1 * v 0) * (star (u 0) * star (v 1)) := by ring
        _ = (u 0 * v 1) * (star (u 0) * star (v 1)) := by rw [hDet]
        _ = (u 0 * star (u 0)) * (v 1 * star (v 1)) := by ring
    have hB : star (u 1) * v 1 * (u 0 * star (v 0)) = (u 1 * star (u 1)) * (v 0 * star (v 0)) := by
      calc star (u 1) * v 1 * (u 0 * star (v 0))
          = (u 0 * v 1) * (star (u 1) * star (v 0)) := by ring
        _ = (u 1 * v 0) * (star (u 1) * star (v 0)) := by rw [← hDet]
        _ = (u 1 * star (u 1)) * (v 0 * star (v 0)) := by ring
    simp only [star_add, star_mul', star_star, Complex.ofReal_add, Complex.ofReal_mul]
    calc (star (u 0) * v 0 + star (u 1) * v 1) * (u 0 * star (v 0) + u 1 * star (v 1))
        = (u 0 * star (u 0)) * (v 0 * star (v 0)) + (u 1 * star (u 1)) * (v 1 * star (v 1)) +
          star (u 0) * v 0 * (u 1 * star (v 1)) + star (u 1) * v 1 * (u 0 * star (v 0)) := by ring
      _ = (u 0 * star (u 0)) * (v 0 * star (v 0)) + (u 1 * star (u 1)) * (v 1 * star (v 1)) +
          (u 0 * star (u 0)) * (v 1 * star (v 1)) + (u 1 * star (u 1)) * (v 0 * star (v 0)) := by
            rw [hA, hB]
      _ = _ := by rw [hns (u 0), hns (v 0), hns (u 1), hns (v 1)]
  have hC := congrArg Complex.re (hMul.trans hCross)
  simp only [Complex.ofReal_re] at hC
  have huR : Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
    have h := congrArg Complex.re hu
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
    have hr : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      rw [mul_comm, hns, Complex.ofReal_re]
    rwa [hr, hr] at h
  have hvR : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
    have h := congrArg Complex.re hv
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
    have hr : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      rw [mul_comm, hns, Complex.ofReal_re]
    rwa [hr, hr] at h
  have hNorm1 : ‖vecIP u v‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hC]
    nlinarith [huR, hvR]
  nlinarith [norm_nonneg (vecIP u v)]

/-- **Row-Gram Identities for `ActiveSliceForm H g`:**
1. `B_{0,0} B_{0,0}ᴴ = ‖u0p 0‖^2 V0 Pp V0ᴴ + ‖u0m 0‖^2 V0 Pm V0ᴴ`
2. `B_{0,0} B_{0,1}ᴴ = V0 (-(u0p 0 u0p 1) Pp Wᴴ Pp - (u0p 0 u0m 1) Pp Wᴴ Pm - (u0m 0 u0p 1) Pm Wᴴ Pp - (u0m 0 u0m 1) Pm Wᴴ Pm) V0ᴴ`
3. `B_{0,0} B_{0,1}ᴴ + B_{1,0} B_{1,1}ᴴ = (u0p 1 u0m 0 - u0p 0 u0m 1) • V0 (Pp Wᴴ Pm - Pm Wᴴ Pp) V0ᴴ`! -/
theorem activeSliceForm_row_grams {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : ActiveSliceForm H g) :
    let Pp : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + F.Gtilde)
    let Pm : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - F.Gtilde)
    gBlk g 0 0 * (gBlk g 0 0)ᴴ =
      ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • (F.V0 * Pp * F.V0ᴴ) +
      ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) • (F.V0 * Pm * F.V0ᴴ) ∧
    gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      F.V0 * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
              (-(F.u0p 0 * F.u0m 1)) • (Pp * F.Wᴴ * Pm) +
              (-(F.u0m 0 * F.u0p 1)) • (Pm * F.Wᴴ * Pp) +
              (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * F.V0ᴴ ∧
    gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ =
      (F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1) •
        (F.V0 * (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) * F.V0ᴴ) := by
  intro Pp Pm
  have hPp_herm : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      F.hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_herm : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      F.hGtilde_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simpa [hPp_herm, hPm_herm] using congrArg Matrix.conjTranspose hPpPm
  have hRow00 : gBlk g 0 0 * (gBlk g 0 0)ᴴ =
      ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • (F.V0 * Pp * F.V0ᴴ) +
      ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) • (F.V0 * Pm * F.V0ᴴ) := by
    rw [F.hBlk0 0]
    change (F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm)) *
      (F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm))ᴴ = _
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_herm, hPm_herm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    have h1 : F.V0 * (Pp * (Pp * F.V0ᴴ)) = F.V0 * Pp * F.V0ᴴ := by
      rw [← Matrix.mul_assoc Pp, hPp2, Matrix.mul_assoc]
    have h2 : F.V0 * (Pp * (Pm * F.V0ᴴ)) = 0 := by
      rw [← Matrix.mul_assoc Pp, hPpPm, Matrix.zero_mul, Matrix.mul_zero]
    have h3 : F.V0 * (Pm * (Pp * F.V0ᴴ)) = 0 := by
      rw [← Matrix.mul_assoc Pm, hPmPp, Matrix.zero_mul, Matrix.mul_zero]
    have h4 : F.V0 * (Pm * (Pm * F.V0ᴴ)) = F.V0 * Pm * F.V0ᴴ := by
      rw [← Matrix.mul_assoc Pm, hPm2, Matrix.mul_assoc]
    rw [h1, h2, h3, h4, smul_zero, smul_zero, add_zero, zero_add]
    have hns : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [smul_smul, hns, Matrix.mul_assoc]
  have hRowCross : ∀ r : Qubit,
      gBlk g r 0 * (gBlk g r 1)ᴴ =
        F.V0 * ((F.u0p r * star (orthQubitVec F.u0p r)) • (Pp * F.Wᴴ * Pp) +
                (F.u0p r * star (orthQubitVec F.u0m r)) • (Pp * F.Wᴴ * Pm) +
                (F.u0m r * star (orthQubitVec F.u0p r)) • (Pm * F.Wᴴ * Pp) +
                (F.u0m r * star (orthQubitVec F.u0m r)) • (Pm * F.Wᴴ * Pm)) * F.V0ᴴ := by
    intro r
    rw [F.hBlk0 r, F.hBlk1 r]
    change (F.u0p r • (F.V0 * Pp) + F.u0m r • (F.V0 * Pm)) *
      (orthQubitVec F.u0p r • (F.V0 * Pp * F.W) + orthQubitVec F.u0m r • (F.V0 * Pm * F.W))ᴴ = _
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_herm, hPm_herm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hRow01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      F.V0 * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
              (-(F.u0p 0 * F.u0m 1)) • (Pp * F.Wᴴ * Pm) +
              (-(F.u0m 0 * F.u0p 1)) • (Pm * F.Wᴴ * Pp) +
              (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * F.V0ᴴ := by
    have h0 := hRowCross 0
    have hO : ∀ u : Qubit → ℂ, orthQubitVec u 0 = - star (u 1) := fun u => rfl
    simpa only [hO, star_neg, star_star, mul_neg] using h0
  have hRow11 : gBlk g 1 0 * (gBlk g 1 1)ᴴ =
      F.V0 * ((F.u0p 1 * F.u0p 0) • (Pp * F.Wᴴ * Pp) +
              (F.u0p 1 * F.u0m 0) • (Pp * F.Wᴴ * Pm) +
              (F.u0m 1 * F.u0p 0) • (Pm * F.Wᴴ * Pp) +
              (F.u0m 1 * F.u0m 0) • (Pm * F.Wᴴ * Pm)) * F.V0ᴴ := by
    have h1 := hRowCross 1
    have hO : ∀ u : Qubit → ℂ, orthQubitVec u 1 = star (u 0) := fun u => rfl
    simpa only [hO, star_star] using h1
  have hSum : gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ =
      (F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1) •
        (F.V0 * (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) * F.V0ᴴ) := by
    rw [hRow01, hRow11, ← Matrix.add_mul, ← Matrix.mul_add]
    have hMid :
        ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
          (-(F.u0p 0 * F.u0m 1)) • (Pp * F.Wᴴ * Pm) +
          (-(F.u0m 0 * F.u0p 1)) • (Pm * F.Wᴴ * Pp) +
          (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) +
        ((F.u0p 1 * F.u0p 0) • (Pp * F.Wᴴ * Pp) +
          (F.u0p 1 * F.u0m 0) • (Pp * F.Wᴴ * Pm) +
          (F.u0m 1 * F.u0p 0) • (Pm * F.Wᴴ * Pp) +
          (F.u0m 1 * F.u0m 0) • (Pm * F.Wᴴ * Pm)) =
        (F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1) • (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hMid, Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨hRow00, hRow01, hSum⟩

/-- **Non-Bipartite Unitary-in-`L_H` Dichotomy:**
On any connected 4-vertex zero-diagonal Hermitian involution `H` containing a triangle `(a, b, c)`,
every unitary matrix `U ∈ InStrictB2L H` (`U = diag(d) + γ • H`, `Uᴴ * U = 1`) satisfies EITHER
`γ = 0` (purely diagonal) OR `∀ i j, d i = d j` (scalar diagonal, hence `U` commutes with `H`)! -/
theorem nonbipartite_unitary_in_L_dichotomy {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1)
    (hConn : ∀ i j : M, graphReach H i j)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : M → ℂ) (γ : ℂ)
    (hUnit : (Matrix.diagonal d + γ • H)ᴴ * (Matrix.diagonal d + γ • H) = 1) :
    γ = 0 ∨ ∀ i j : M, d i = d j := by
  by_cases hγ : γ = 0
  · exact Or.inl hγ
  · right
    have hExp : (Matrix.diagonal d + γ • H)ᴴ * (Matrix.diagonal d + γ • H) =
        Matrix.diagonal (fun i => star (d i) * d i + star γ * γ) +
        Matrix.of (fun u v => (star (d u) * γ + star γ * d v) * H u v) := by
      have h1 : (Matrix.diagonal d + γ • H)ᴴ * (Matrix.diagonal d + γ • H) =
          (Matrix.diagonal d)ᴴ * Matrix.diagonal d +
          (Matrix.diagonal d)ᴴ * (γ • H) +
          (γ • H)ᴴ * Matrix.diagonal d +
          (star γ * γ) • (Hᴴ * H) := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
          Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hDadj : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
        ext u v
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, Ne.symm huv]
      rw [h1, hDadj, hHerm.eq, hSq]
      ext u v
      have hHvu : (starRingEnd ℂ) (H v u) = H u v := by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hHerm.eq u) v
      simp only [Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      by_cases huv : u = v
      · subst huv; simp [hDiag u]
      · simp [huv, hHvu]; ring
    rw [hExp] at hUnit
    have hEdge : ∀ u v : M, H u v ≠ 0 → star (star γ * d u) + (star γ * d v) = 0 := by
      intro u v huv
      have hne : u ≠ v := by intro heq; subst heq; exact huv (hDiag u)
      have hU := congrFun (congrFun hUnit u) v
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply,
        if_neg hne, zero_add] at hU
      have hCoef : star (d u) * γ + star γ * d v = 0 := (mul_eq_zero.mp hU).resolve_right huv
      simpa only [star_mul', star_star, mul_comm (star (d u)) γ] using hCoef
    let w : M → ℂ := fun u => star γ * d u
    have hw_edge : ∀ u v : M, H u v ≠ 0 → w v = - star (w u) := fun u v huv => by
      have h := hEdge u v huv
      exact eq_neg_of_add_eq_zero_right h
    have hwb : w b = - star (w a) := hw_edge a b hab
    have hwc : w c = w a := by
      calc w c = - star (w b) := hw_edge b c hbc
        _ = - star (- star (w a)) := by rw [hwb]
        _ = w a := by simp
    have hwa_self : w a = - star (w a) := by
      calc w a = - star (w c) := hw_edge c a hca
        _ = - star (w a) := by rw [hwc]
    have hReach_eq : ∀ u v : M, graphReach H u v → w u = w a → w v = w a := by
      intro u v hR
      induction hR with
      | refl => intro hu; exact hu
      | tail _ hstep ih =>
        intro hu
        have hmid := ih hu
        rw [hw_edge _ _ hstep.2, hmid, ← hwa_self]
    have hAllW : ∀ u : M, w u = w a := fun u => hReach_eq a u (hConn a u) rfl
    have hStarNe : star γ ≠ 0 := by simpa using hγ
    intro i j
    have hij : star γ * d i = star γ * d j := (hAllW i).trans (hAllW j).symm
    exact mul_left_cancel₀ hStarNe hij

/-- **Non-Bipartite Hermitian Involution-in-`L_H` Dichotomy:**
On any connected 4-vertex zero-diagonal Hermitian involution `H` containing a triangle `(a, b, c)`,
every Hermitian involution `G = diag(d) + γ • H ∈ InStrictB2L H` (`Gᴴ = G`, `G * G = 1`) satisfies
EITHER `γ = 0` (diagonal `±1`) OR `G = H ∨ G = -H`! -/
theorem nonbipartite_involution_in_L_dichotomy {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1)
    (hConn : ∀ i j : M, graphReach H i j)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (G : CMatrix M M) (hG_L : InStrictB2L H G) (hG_herm : G.IsHermitian) (hG_sq : G * G = 1) :
    (∃ s : M → ℂ, (∀ i, s i = 1 ∨ s i = -1) ∧ G = Matrix.diagonal s) ∨
    G = H ∨ G = -H := by
  obtain ⟨d, γ, hG_eq⟩ := hG_L
  by_cases hγ0 : γ = 0
  · left
    refine ⟨d, fun i => ?_, by rw [hG_eq, hγ0, zero_smul, add_zero]⟩
    have hsqi := congrFun (congrFun hG_sq i) i
    rw [hG_eq, hγ0, zero_smul, add_zero] at hsqi
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte] at hsqi
    exact sq_eq_one_iff.mp (by simpa [sq] using hsqi)
  · right
    have hUnit : (Matrix.diagonal d + γ • H)ᴴ * (Matrix.diagonal d + γ • H) = 1 := by
      rw [← hG_eq, hG_herm.eq, hG_sq]
    have hConst : ∀ i j : M, d i = d j :=
      (nonbipartite_unitary_in_L_dichotomy H hHerm hDiag hSq hConn a b c hab hbc hca d γ hUnit).resolve_left hγ0
    have hDiagEq : Matrix.diagonal d = (d a) • (1 : CMatrix M M) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp [hConst i a]
      · simp [hij]
    have hExp : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) =
        ((d a * d a + γ * γ) : ℂ) • (1 : CMatrix M M) + (2 * d a * γ) • H := by
      rw [hDiagEq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hSq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have hSq' : ((d a * d a + γ * γ) : ℂ) • (1 : CMatrix M M) + (2 * d a * γ) • H = 1 := by
      rw [← hExp, ← hG_eq, hG_sq]
    have hab_ne : a ≠ b := by intro h; subst h; exact hab (hDiag a)
    have hOff := congrFun (congrFun hSq' a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hab_ne, smul_eq_mul,
      mul_zero, zero_add] at hOff
    have h2daγ : 2 * d a * γ = 0 := (mul_eq_zero.mp hOff).resolve_right hab
    have hda0 : d a = 0 := by
      have h1 : 2 * d a = 0 := (mul_eq_zero.mp h2daγ).resolve_right hγ0
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    have hDiag0 : Matrix.diagonal d = 0 := by rw [hDiagEq, hda0, zero_smul]
    have hG_smul : G = γ • H := by rw [hG_eq, hDiag0, zero_add]
    have hγsq : γ ^ 2 = 1 := by
      have hDia := congrFun (congrFun hSq' a) a
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        hDiag a, mul_zero, add_zero, hda0, zero_mul, zero_add, mul_one] at hDia
      simpa [sq] using hDia
    rcases sq_eq_one_iff.mp hγsq with h1 | hm1
    · left; rw [hG_smul, h1, one_smul]
    · right; rw [hG_smul, hm1, neg_one_smul]

/-- On ANY non-bipartite connected zero-diagonal Hermitian involution `H` (with a triangle),
every `F : ActiveSliceForm H g` automatically has `F.Gtilde = H ∨ F.Gtilde = -H`! -/
theorem activeSliceForm_Gtilde_eq_pm_H_of_triangle {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1)
    (hConn : ∀ i j : M, graphReach H i j)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (F : ActiveSliceForm H g) :
    F.Gtilde = H ∨ F.Gtilde = -H := by
  have hL : InStrictB2L H F.Gtilde := by
    refine ⟨fun i => ((F.ρ0⁻¹ : ℝ) : ℂ) * (F.s0 i : ℂ), ((F.ρ0⁻¹ : ℝ) : ℂ) * (F.γ0 : ℂ), ?_⟩
    rw [F.hGtilde_def, smul_add, smul_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero]
  rcases nonbipartite_involution_in_L_dichotomy H hHerm hDiag hSq hConn a b c hab hbc hca
      F.Gtilde hL F.hGtilde_herm F.hGtilde_sq with ⟨s, _, hGdiag⟩ | hpm
  · exfalso
    have hab_ne : a ≠ b := by intro h; subst h; exact hab (hDiag a)
    have hOff := congrFun (congrFun hGdiag a) b
    rw [F.hGtilde_def] at hOff
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, if_neg hab_ne,
      zero_add, smul_eq_mul] at hOff
    have hρne : ((F.ρ0⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (ne_of_gt F.hρ0_pos)
    have hγne : (F.γ0 : ℂ) ≠ 0 := by exact_mod_cast F.hγ0_ne
    have h0 : ((F.ρ0⁻¹ : ℝ) : ℂ) * ((F.γ0 : ℂ) * H a b) = 0 := hOff
    exact hab ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hρne)).resolve_left hγne)
  · exact hpm

/-- **Universal 4-Vertex `Struct II + Case II` Elimination (`V0 H V0ᴴ = diag(s)` ∧ `Wᴴ H W = diag(t)`):**
Valid on EVERY connected 4-vertex zero-diagonal Hermitian involution `H` (BOTH bipartite and
non-bipartite!) and EVERY `p0, p1 > 0` (`p0 + p1 = 1`). -/
theorem structII_caseII_4vertex_false {M : Type*} [Fintype M] [DecidableEq M]
    (hCard : Fintype.card M = 4)
    {H : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1)
    (hConn : IsConnectedGraph H)
    (F : ActiveSliceForm H g) (hGt : F.Gtilde = H)
    (s : M → ℂ) (hs_pm : ∀ i, s i = 1 ∨ s i = -1) (hV0 : F.V0 * H * F.V0ᴴ = Matrix.diagonal s)
    (t : M → ℂ) (ht_pm : ∀ i, t i = 1 ∨ t i = -1) (hW : F.Wᴴ * H * F.W = Matrix.diagonal t)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (_hp1 : 0 < p1) (_hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  -- Step 1: `∑ s i = Tr(V0 H V0ᴴ) = Tr(H) = 0`, so `∃ k, s k = 1`!
  have hTr0 : Matrix.trace H = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hDiag, Finset.sum_const_zero]
  have hSumS : ∑ i : M, s i = 0 := by
    have h1 : Matrix.trace (Matrix.diagonal s) = Matrix.trace H := by
      rw [← hV0, Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]
    simpa [Matrix.trace_diagonal, hTr0] using h1
  have hExK : ∃ k : M, s k = 1 := by
    by_contra hNo
    push_neg at hNo
    have hAllM : ∀ i : M, s i = -1 := fun i => (hs_pm i).resolve_left (hNo i)
    simp only [hAllM, Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul] at hSumS
    norm_num at hSumS
  obtain ⟨k, hsk⟩ := hExK
  -- Step 2: `∑ t i = Tr(Wᴴ H W) = Tr(H) = 0`, so `t` has 2 `+1`s and 2 `-1`s!
  have hSumT : ∑ i : M, t i = 0 := by
    have h1 : Matrix.trace (Matrix.diagonal t) = Matrix.trace H := by
      rw [← hW, Matrix.trace_mul_cycle, F.hW_r, Matrix.one_mul]
    simpa [Matrix.trace_diagonal, hTr0] using h1
  let Kpos : Finset M := Finset.univ.filter (fun i => t i = 1)
  let Kneg : Finset M := Finset.univ.filter (fun i => t i = -1)
  have hCardPos : Kpos.card = 2 := by
    have hRe := congrArg Complex.re hSumT
    simp only [Complex.re_sum, Complex.zero_re] at hRe
    have hSplit : ∀ i : M, (t i).re = if t i = 1 then (1 : ℝ) else -1 := fun i => by
      rcases ht_pm i with h1 | hm1
      · simp [h1]
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp [hm1, hne]
    simp_rw [hSplit, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one] at hRe
    have hComp : (Finset.univ.filter (fun i : M => ¬ t i = 1)).card = 4 - Kpos.card := by
      have hAdd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M))
        (p := fun i => t i = 1)
      rw [Finset.card_univ, hCard] at hAdd
      change Kpos.card + (Finset.univ.filter (fun i : M => ¬ t i = 1)).card = 4 at hAdd
      omega
    have hLe : Kpos.card ≤ 4 := le_trans (Finset.card_le_univ Kpos) (by simp [hCard])
    rw [hComp] at hRe
    have hNat : (Kpos.card : ℝ) = ((4 - Kpos.card : ℕ) : ℝ) := by
      change (Kpos.card : ℝ) - ((4 - Kpos.card : ℕ) : ℝ) = 0 at hRe
      linarith
    have hEq : Kpos.card = 4 - Kpos.card := Nat.cast_injective hNat
    omega
  have hCardNeg : Kneg.card = 2 := by
    have hEq : Kneg = Finset.univ.filter (fun i : M => ¬ t i = 1) := by
      ext i; simp only [Kneg, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hm1 h1; rw [hm1] at h1; norm_num at h1
      · intro hne; exact (ht_pm i).resolve_left hne
    have hAdd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M))
      (p := fun i => t i = 1)
    rw [Finset.card_univ, hCard] at hAdd
    change Kpos.card + (Finset.univ.filter (fun i : M => ¬ t i = 1)).card = 4 at hAdd
    rw [hEq]; omega
  obtain ⟨q1, q2, hq_ne, hKpos_eq⟩ := Finset.card_eq_two.mp hCardPos
  obtain ⟨r1, r2, hr_ne, hKneg_eq⟩ := Finset.card_eq_two.mp hCardNeg
  have hq1_t : t q1 = 1 := (Finset.mem_filter.mp (show q1 ∈ Kpos by rw [hKpos_eq]; simp)).2
  have hq2_t : t q2 = 1 := (Finset.mem_filter.mp (show q2 ∈ Kpos by rw [hKpos_eq]; simp)).2
  have hr1_t : t r1 = -1 := (Finset.mem_filter.mp (show r1 ∈ Kneg by rw [hKneg_eq]; simp)).2
  have hr2_t : t r2 = -1 := (Finset.mem_filter.mp (show r2 ∈ Kneg by rw [hKneg_eq]; simp)).2
  have hDisj : ∀ a b, t a = 1 → t b = -1 → a ≠ b := fun a b ha hb heq => by
    subst heq; rw [ha] at hb; norm_num at hb
  have hq1r1 : q1 ≠ r1 := hDisj _ _ hq1_t hr1_t
  have hq1r2 : q1 ≠ r2 := hDisj _ _ hq1_t hr2_t
  have hq2r1 : q2 ≠ r1 := hDisj _ _ hq2_t hr1_t
  have hq2r2 : q2 ≠ r2 := hDisj _ _ hq2_t hr2_t
  -- Step 3: For `k`, `w := fun m => star (F.V0 k m)` is a unit `+1`-eigenvector of `H`!
  let w : M → ℂ := fun m => star (F.V0 k m)
  have hw_eig : H.mulVec w = w := by
    have hVH : F.V0 * H = Matrix.diagonal s * F.V0 := by
      calc F.V0 * H = (F.V0 * H * F.V0ᴴ) * F.V0 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
        _ = Matrix.diagonal s * F.V0 := by rw [hV0]
    ext m
    have hEntry := congrArg star (congrFun (congrFun hVH k) m)
    have hDiagM : (Matrix.diagonal s * F.V0) k m = F.V0 k m := by
      rw [Matrix.diagonal_mul, hsk, one_mul]
    rw [hDiagM] at hEntry
    simp only [Matrix.mul_apply, star_sum, star_mul'] at hEntry
    simp only [Matrix.mulVec, dotProduct, w]
    rw [← hEntry]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hHmj : H m j = star (H j m) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq m) j).symm
    rw [hHmj, mul_comm]
  have hw_norm : vecIP w w = 1 := by
    have h := congrFun (congrFun F.hV0_r k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h
    simpa [vecIP, w, star_star] using h
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0] at hw_norm; simp [vecIP] at hw_norm
  have hPop_k := activeSliceForm_pop_slices F k
  dsimp only at hPop_k
  rcases hPop_k with ⟨hS0_eq, hS1_eq, _⟩
  let Pp : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + F.Gtilde)
  let Pm : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - F.Gtilde)
  have hu_eq : Pp.mulVec w = w := by
    ext m
    simp only [Pp, hGt, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hw_eig,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast; ring
  have hz_eq : Pm.mulVec w = 0 := by
    ext m
    simp only [Pm, hGt, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hw_eig,
      Pi.smul_apply, Pi.zero_apply, sub_self, smul_zero]
  -- Step 4: `Wᴴ *ᵥ w` vanishes on `Kneg` (`t j = -1`)!
  have hWw_eig : (Matrix.diagonal t).mulVec (F.Wᴴ.mulVec w) = F.Wᴴ.mulVec w := by
    calc (Matrix.diagonal t).mulVec (F.Wᴴ.mulVec w)
        = (F.Wᴴ * H * F.W).mulVec (F.Wᴴ.mulVec w) := by rw [hW]
      _ = (F.Wᴴ * H * (F.W * F.Wᴴ)).mulVec w := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = F.Wᴴ.mulVec (H.mulVec w) := by rw [F.hW_r, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = F.Wᴴ.mulVec w := by rw [hw_eig]
  have hWw_neg : ∀ j : M, t j = -1 → (F.Wᴴ.mulVec w) j = 0 := by
    intro j htj
    have hj := congrFun hWw_eig j
    simp only [Matrix.mulVec_diagonal, htj, neg_one_mul] at hj
    have h2 : (2 : ℂ) * (F.Wᴴ.mulVec w) j = 0 := by linear_combination -hj
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Step 5: On `Kpos × Kneg`, `D_k(g) = diag(d) + c • H` equals `p0 • |w⟩⟨w|` (det = 0), forcing `c = 0`!
  obtain ⟨d, c, hDk_eq⟩ := hPop k
  have hOff_eq : ∀ i j : M, t i = 1 → t j = -1 →
      c * H i j = (p0 : ℂ) * (w i * star (w j)) := by
    intro i j hti htj
    have hne : i ≠ j := hDisj i j hti htj
    have hEntry := congrFun (congrFun hDk_eq i) j
    rw [hS0_eq, hS1_eq, hu_eq, hz_eq] at hEntry
    have hkb0 : ∀ v : M → ℂ, ketBra (0 : M → ℂ) v = 0 := fun v => by
      ext a b; simp [ketBra, Matrix.vecMulVec_apply]
    have hkb0' : ∀ v : M → ℂ, ketBra v (0 : M → ℂ) = 0 := fun v => by
      ext a b; simp [ketBra, Matrix.vecMulVec_apply]
    simp only [Matrix.mulVec_zero, hkb0, smul_zero, add_zero, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, if_neg hne, zero_add, smul_eq_mul, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, Pi.zero_apply, hWw_neg j htj, star_zero, mul_zero] at hEntry
    exact hEntry.symm
  -- Transport `H` along `e : M ≃ Fin 4` to apply `connected_4vertex_involution_crossblock_det_ne_zero`!
  let e : M ≃ Fin 4 := Fintype.equivFinOfCardEq hCard
  let H4 : CMatrix (Fin 4) (Fin 4) := Matrix.of fun a b => H (e.symm a) (e.symm b)
  have hH4_herm : H4.IsHermitian := by
    ext a b; simp only [H4, Matrix.conjTranspose_apply, Matrix.of_apply]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq (e.symm a)) (e.symm b)
  have hH4_diag : ∀ a, H4 a a = 0 := fun a => hDiag (e.symm a)
  have hH4_sq : H4 * H4 = 1 := by
    ext a b
    simp only [Matrix.mul_apply, H4, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun x : M => H (e.symm a) x * H x (e.symm b))]
    have h := congrFun (congrFun hSq (e.symm a)) (e.symm b)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, e.symm.injective.ne hab]
  have hH4_conn : IsConnectedGraph H4 := by
    intro a b
    have hR := hConn (e.symm a) (e.symm b)
    have hLift : ∀ u v : M, Relation.ReflTransGen (fun x y => x ≠ y ∧ H x y ≠ 0) u v →
        Relation.ReflTransGen (fun x y : Fin 4 => x ≠ y ∧ H4 x y ≠ 0) (e u) (e v) := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ⟨e.injective.ne hstep.1, ?_⟩
        simpa [H4] using hstep.2
    simpa using hLift _ _ hR
  have hDetH4 := connected_4vertex_involution_crossblock_det_ne_zero H4 hH4_herm hH4_diag hH4_sq
    hH4_conn (e q1) (e q2) (e r1) (e r2)
    (e.injective.ne hq_ne) (e.injective.ne hq1r1) (e.injective.ne hq1r2)
    (e.injective.ne hq2r1) (e.injective.ne hq2r2) (e.injective.ne hr_ne)
  have hDetH : H q1 r1 * H q2 r2 - H q1 r2 * H q2 r1 ≠ 0 := by
    simpa [H4] using hDetH4
  have hDetZero : c ^ 2 * (H q1 r1 * H q2 r2 - H q1 r2 * H q2 r1) = 0 := by
    have h1 := hOff_eq q1 r1 hq1_t hr1_t
    have h2 := hOff_eq q2 r2 hq2_t hr2_t
    have h3 := hOff_eq q1 r2 hq1_t hr2_t
    have h4 := hOff_eq q2 r1 hq2_t hr1_t
    calc c ^ 2 * (H q1 r1 * H q2 r2 - H q1 r2 * H q2 r1)
        = (c * H q1 r1) * (c * H q2 r2) - (c * H q1 r2) * (c * H q2 r1) := by ring
      _ = ((p0 : ℂ) * (w q1 * star (w r1))) * ((p0 : ℂ) * (w q2 * star (w r2))) -
          ((p0 : ℂ) * (w q1 * star (w r2))) * ((p0 : ℂ) * (w q2 * star (w r1))) := by rw [h1, h2, h3, h4]
      _ = 0 := by ring
  have hc0 : c = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hDetZero).resolve_right hDetH)
  have hp0_ne : (p0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hp0
  have hProd0 : ∀ i j : M, t i = 1 → t j = -1 → w i = 0 ∨ w j = 0 := by
    intro i j hti htj
    have h := hOff_eq i j hti htj
    rw [hc0, zero_mul] at h
    have h1 : w i * star (w j) = 0 := (mul_eq_zero.mp h.symm).resolve_left hp0_ne
    rcases mul_eq_zero.mp h1 with hi | hj
    · exact Or.inl hi
    · exact Or.inr (star_eq_zero.mp hj)
  have hCard3 : 3 ≤ Fintype.card M := by omega
  have hAll : ∀ x : M, x = q1 ∨ x = q2 ∨ x = r1 ∨ x = r2 := fun x => by
    rcases ht_pm x with h1 | hm1
    · have hx : x ∈ Kpos := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩
      rw [hKpos_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hx : x ∈ Kneg := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm1⟩
      rw [hKneg_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hEig1 : H.mulVec w = ((1 : ℝ) : ℂ) • w := by simp [hw_eig]
  by_cases hq10 : w q1 = 0
  · by_cases hq20 : w q2 = 0
    · exact hw_ne (connected_involution_eigvec_no_2sparse H hCard3 hHerm hDiag hSq hConn
        1 (Or.inl rfl) w hEig1 r1 r2 hr_ne (fun r hr1 hr2 => by
          rcases hAll r with rfl | rfl | rfl | rfl
          · exact hq10
          · exact hq20
          · exact (hr1 rfl).elim
          · exact (hr2 rfl).elim))
    · have hr10 : w r1 = 0 := (hProd0 q2 r1 hq2_t hr1_t).resolve_left hq20
      have hr20 : w r2 = 0 := (hProd0 q2 r2 hq2_t hr2_t).resolve_left hq20
      exact hw_ne (connected_involution_eigvec_no_2sparse H hCard3 hHerm hDiag hSq hConn
        1 (Or.inl rfl) w hEig1 q1 q2 hq_ne (fun r hq1 hq2 => by
          rcases hAll r with rfl | rfl | rfl | rfl
          · exact (hq1 rfl).elim
          · exact (hq2 rfl).elim
          · exact hr10
          · exact hr20))
  · have hr10 : w r1 = 0 := (hProd0 q1 r1 hq1_t hr1_t).resolve_left hq10
    have hr20 : w r2 = 0 := (hProd0 q1 r2 hq1_t hr2_t).resolve_left hq10
    exact hw_ne (connected_involution_eigvec_no_2sparse H hCard3 hHerm hDiag hSq hConn
      1 (Or.inl rfl) w hEig1 q1 q2 hq_ne (fun r hq1 hq2 => by
        rcases hAll r with rfl | rfl | rfl | rfl
        · exact (hq1 rfl).elim
        · exact (hq2 rfl).elim
        · exact hr10
        · exact hr20))

/-- **Universal Real POP Coefficient Extraction (`activeSliceForm_pop_real_coeffs`):**
For ANY `F : ActiveSliceForm H g` on a connected zero-diagonal Hermitian involution `H` on `Fin 4`
with `p0, p1 > 0`, `p0 + p1 = 1` and `hPop : ∀ k, InStrictB2L H (D_k g)`, extracts real
nonnegative diagonals `d k : Fin 4 → ℝ` (`∑ i, d k i = 1`) and real `H`-coefficients `c : Fin 4 → ℝ`
with `∑ k, c k = 0` such that `D_k g = Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • H`! -/
theorem activeSliceForm_pop_real_coeffs
    {H : CMatrix (Fin 4) (Fin 4)} {g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)}
    (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1)
    (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm H g)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    ∃ (d : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ),
      (∀ k i, 0 ≤ d k i) ∧
      (∀ k, ∑ i : Fin 4, d k i = 1) ∧
      (∑ k : Fin 4, c k = 0) ∧
      (∀ k,
        (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                    ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
        (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                    ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • H) := by
  let Dk : Fin 4 → CMatrix (Fin 4) (Fin 4) := fun k =>
    (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
    (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))
  have hDk_herm : ∀ k, (Dk k).IsHermitian := fun k => by
    obtain ⟨_, _, hS0h, hS1h, _⟩ := activeSliceForm_pop_slices F k
    change ((p0 : ℂ) • _ + (p1 : ℂ) • _)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hS0h.eq, hS1h.eq]
    have hsp0 : star (p0 : ℂ) = (p0 : ℂ) := by simp
    have hsp1 : star (p1 : ℂ) = (p1 : ℂ) := by simp
    rw [hsp0, hsp1]
  have hEx : ∀ k : Fin 4, ∃ (dk : Fin 4 → ℝ) (ck : ℝ),
      (∀ i, 0 ≤ dk i) ∧ (∑ i : Fin 4, dk i = 1) ∧
      Dk k = Matrix.diagonal (fun i => (dk i : ℂ)) + (ck : ℂ) • H := by
    intro k
    obtain ⟨dC, cC, hEq⟩ := hPop k
    change Dk k = Matrix.diagonal dC + cC • H at hEq
    -- Diagonal entries of `Dk k` are real and nonnegative!
    have hDiagReal : ∀ i, dC i = ((Dk k i i).re : ℂ) ∧ 0 ≤ (Dk k i i).re := by
      intro i
      have hi := congrFun (congrFun hEq i) i
      simp only [Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply,
        smul_eq_mul, hDiag i, mul_zero, add_zero] at hi
      have hNonneg : Dk k i i = ((p0 * (‖gBlk g 0 0 k i‖ ^ 2 + ‖gBlk g 1 0 k i‖ ^ 2) +
          p1 * (‖gBlk g 0 1 k i‖ ^ 2 + ‖gBlk g 1 1 k i‖ ^ 2) : ℝ) : ℂ) := by
        simp only [Dk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra,
          Matrix.vecMulVec_apply, Pi.star_apply, star_star]
        have hns : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hns, hns, hns, hns]
        push_cast; ring
      rw [← hi, hNonneg, Complex.ofReal_re]
      refine ⟨rfl, by positivity⟩
    -- `cC` is real since `Dk k` and `H` are Hermitian and `H ≠ 0` (from `H * H = 1`)!
    have hH_off : ∃ a b : Fin 4, a ≠ b ∧ H a b ≠ 0 := by
      by_contra h0; push_neg at h0
      have hH0 : H = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij; exact hDiag i
        · exact h0 i j hij
      have h1 := congrFun (congrFun hSq 0) 0
      rw [hH0, Matrix.zero_mul] at h1
      simp at h1
    obtain ⟨a, b, hab_ne, hab⟩ := hH_off
    have hcReal : cC = (cC.re : ℂ) := by
      have h1 := congrFun (congrFun (hDk_herm k).eq a) b
      have h2 := congrFun (congrFun hEq a) b
      have h3 := congrFun (congrFun hEq b) a
      have hHba : star (H b a) = H a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq a) b
      simp only [Matrix.conjTranspose_apply] at h1
      rw [h3, Matrix.add_apply, Matrix.diagonal_apply, if_neg hab_ne.symm, zero_add,
        Matrix.smul_apply, smul_eq_mul, star_mul', hHba] at h1
      rw [h2, Matrix.add_apply, Matrix.diagonal_apply, if_neg hab_ne, zero_add,
        Matrix.smul_apply, smul_eq_mul] at h1
      have hStar : star cC = cC := mul_right_cancel₀ hab h1
      apply Complex.ext
      · simp
      · have him := congrArg Complex.im hStar
        simp only [Complex.star_def, Complex.conj_im] at him
        simp; linarith
    -- Sum of diagonals `∑ i, (Dk k i i).re = 1`!
    have hSum1 : ∑ i : Fin 4, (Dk k i i).re = 1 := by
      have hRowSum : ∀ c_idx : Qubit,
          ∑ i : Fin 4, (‖gBlk g 0 c_idx k i‖ ^ 2 + ‖gBlk g 1 c_idx k i‖ ^ 2) = 1 := by
        intro c_idx
        have hPopS := activeSliceForm_pop_slices F k
        dsimp only at hPopS
        -- Direct from `gBlk g 0 c_idx * (gBlk g 0 c_idx)ᴴ + gBlk g 1 c_idx * (gBlk g 1 c_idx)ᴴ`?
        -- Wait: `g * gᴴ = 1` gives `B_{0,0} B_{0,0}ᴴ + B_{0,1} B_{0,1}ᴴ = 1`, NOT col-0 sum!
        -- For col-0 sum, use `F.hBlk0` + `F.hu0p` + `F.hu0m` + `F.hV0_r`!
        let Pp : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + F.Gtilde)
        let Pm : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 - F.Gtilde)
        have hPp_h : Ppᴴ = Pp := by
          simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
            F.hGtilde_herm.eq]; simp
        have hPm_h : Pmᴴ = Pm := by
          simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            F.hGtilde_herm.eq]; simp
        have hPp2 : Pp * Pp = Pp := by
          simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
        have hPm2 : Pm * Pm = Pm := by
          simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
        have hPpPm : Pp * Pm = 0 := by
          simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, F.hGtilde_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
            smul_eq_mul]; ring
        have hPmPp : Pm * Pp = 0 := by simpa [hPp_h, hPm_h] using congrArg Matrix.conjTranspose hPpPm
        have hSumP : Pp + Pm = 1 := by
          ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
            smul_eq_mul]; push_cast; ring
        have hCol1 : gBlk g 0 c_idx * (gBlk g 0 c_idx)ᴴ + gBlk g 1 c_idx * (gBlk g 1 c_idx)ᴴ = 1 := by
          by_cases hc0 : c_idx = 0
          · subst hc0
            rw [F.hBlk0 0, F.hBlk0 1]
            change (F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm)) *
                   (F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm))ᴴ +
                   (F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm)) *
                   (F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm))ᴴ = 1
            have hTerm : ∀ r : Qubit,
                (F.u0p r • (F.V0 * Pp) + F.u0m r • (F.V0 * Pm)) *
                (F.u0p r • (F.V0 * Pp) + F.u0m r • (F.V0 * Pm))ᴴ =
                (star (F.u0p r) * F.u0p r) • (F.V0 * Pp * F.V0ᴴ) +
                (star (F.u0m r) * F.u0m r) • (F.V0 * Pm * F.V0ᴴ) := by
              intro r
              simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
                hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.mul_assoc]
              have h1 : F.V0 * (Pp * (Pp * F.V0ᴴ)) = F.V0 * Pp * F.V0ᴴ := by
                rw [← Matrix.mul_assoc Pp, hPp2, Matrix.mul_assoc]
              have h2 : F.V0 * (Pp * (Pm * F.V0ᴴ)) = 0 := by
                rw [← Matrix.mul_assoc Pp, hPpPm, Matrix.zero_mul, Matrix.mul_zero]
              have h3 : F.V0 * (Pm * (Pp * F.V0ᴴ)) = 0 := by
                rw [← Matrix.mul_assoc Pm, hPmPp, Matrix.zero_mul, Matrix.mul_zero]
              have h4 : F.V0 * (Pm * (Pm * F.V0ᴴ)) = F.V0 * Pm * F.V0ᴴ := by
                rw [← Matrix.mul_assoc Pm, hPm2, Matrix.mul_assoc]
              rw [h1, h2, h3, h4, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul,
                Matrix.mul_assoc, Matrix.mul_assoc]
            rw [hTerm 0, hTerm 1]
            have hAdd : ((star (F.u0p 0) * F.u0p 0) • (F.V0 * Pp * F.V0ᴴ) +
                  (star (F.u0m 0) * F.u0m 0) • (F.V0 * Pm * F.V0ᴴ)) +
                ((star (F.u0p 1) * F.u0p 1) • (F.V0 * Pp * F.V0ᴴ) +
                  (star (F.u0m 1) * F.u0m 1) • (F.V0 * Pm * F.V0ᴴ)) =
                vecIP F.u0p F.u0p • (F.V0 * Pp * F.V0ᴴ) +
                vecIP F.u0m F.u0m • (F.V0 * Pm * F.V0ᴴ) := by
              simp only [vecIP, Fin.sum_univ_two, add_smul]; abel
            rw [hAdd, F.hu0p, F.hu0m, one_smul, one_smul, ← Matrix.add_mul, ← Matrix.mul_add,
              hSumP, Matrix.mul_one, F.hV0_r]
          · -- Column 1:
            have hc1 : c_idx = 1 := by fin_cases c_idx <;> first | contradiction | rfl
            subst hc1
            rw [F.hBlk1 0, F.hBlk1 1]
            change (orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W)) *
                   (orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W))ᴴ +
                   (orthQubitVec F.u0p 1 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 1 • (F.V0 * Pm * F.W)) *
                   (orthQubitVec F.u0p 1 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 1 • (F.V0 * Pm * F.W))ᴴ = 1
            have hTerm : ∀ r : Qubit,
                (orthQubitVec F.u0p r • (F.V0 * Pp * F.W) + orthQubitVec F.u0m r • (F.V0 * Pm * F.W)) *
                (orthQubitVec F.u0p r • (F.V0 * Pp * F.W) + orthQubitVec F.u0m r • (F.V0 * Pm * F.W))ᴴ =
                (star (orthQubitVec F.u0p r) * orthQubitVec F.u0p r) • (F.V0 * Pp * F.V0ᴴ) +
                (star (orthQubitVec F.u0m r) * orthQubitVec F.u0m r) • (F.V0 * Pm * F.V0ᴴ) := by
              intro r
              simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
                hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.mul_assoc]
              have hW1 : F.W * (F.Wᴴ * (Pp * F.V0ᴴ)) = Pp * F.V0ᴴ := by
                rw [← Matrix.mul_assoc F.W, F.hW_r, Matrix.one_mul]
              have hW2 : F.W * (F.Wᴴ * (Pm * F.V0ᴴ)) = Pm * F.V0ᴴ := by
                rw [← Matrix.mul_assoc F.W, F.hW_r, Matrix.one_mul]
              rw [hW1, hW2]
              have h1 : F.V0 * (Pp * (Pp * F.V0ᴴ)) = F.V0 * Pp * F.V0ᴴ := by
                rw [← Matrix.mul_assoc Pp, hPp2, Matrix.mul_assoc]
              have h2 : F.V0 * (Pp * (Pm * F.V0ᴴ)) = 0 := by
                rw [← Matrix.mul_assoc Pp, hPpPm, Matrix.zero_mul, Matrix.mul_zero]
              have h3 : F.V0 * (Pm * (Pp * F.V0ᴴ)) = 0 := by
                rw [← Matrix.mul_assoc Pm, hPmPp, Matrix.zero_mul, Matrix.mul_zero]
              have h4 : F.V0 * (Pm * (Pm * F.V0ᴴ)) = F.V0 * Pm * F.V0ᴴ := by
                rw [← Matrix.mul_assoc Pm, hPm2, Matrix.mul_assoc]
              rw [h1, h2, h3, h4, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul,
                Matrix.mul_assoc, Matrix.mul_assoc]
            rw [hTerm 0, hTerm 1]
            have hAdd : ((star (orthQubitVec F.u0p 0) * orthQubitVec F.u0p 0) • (F.V0 * Pp * F.V0ᴴ) +
                  (star (orthQubitVec F.u0m 0) * orthQubitVec F.u0m 0) • (F.V0 * Pm * F.V0ᴴ)) +
                ((star (orthQubitVec F.u0p 1) * orthQubitVec F.u0p 1) • (F.V0 * Pp * F.V0ᴴ) +
                  (star (orthQubitVec F.u0m 1) * orthQubitVec F.u0m 1) • (F.V0 * Pm * F.V0ᴴ)) =
                vecIP (orthQubitVec F.u0p) (orthQubitVec F.u0p) • (F.V0 * Pp * F.V0ᴴ) +
                vecIP (orthQubitVec F.u0m) (orthQubitVec F.u0m) • (F.V0 * Pm * F.V0ᴴ) := by
              simp only [vecIP, Fin.sum_univ_two, add_smul]; abel
            rw [hAdd, orthQubitVec_norm_eq, orthQubitVec_norm_eq, F.hu0p, F.hu0m, one_smul,
              one_smul, ← Matrix.add_mul, ← Matrix.mul_add, hSumP, Matrix.mul_one, F.hV0_r]
        have hkk := congrArg Complex.re (congrFun (congrFun hCol1 k) k)
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.add_re, Complex.re_sum, Complex.one_re] at hkk
        have hns : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simp_rw [hns] at hkk
        rw [Finset.sum_add_distrib]
        exact hkk
      have hEval : ∀ i, (Dk k i i).re =
          p0 * (‖gBlk g 0 0 k i‖ ^ 2 + ‖gBlk g 1 0 k i‖ ^ 2) +
          p1 * (‖gBlk g 0 1 k i‖ ^ 2 + ‖gBlk g 1 1 k i‖ ^ 2) := fun i => by
        have h := (hDiagReal i).1
        simp only [Dk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra,
          Matrix.vecMulVec_apply, Pi.star_apply, star_star]
        have hns : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hns, hns, hns, hns]
        norm_cast
      simp_rw [hEval, Finset.sum_add_distrib, ← Finset.mul_sum, hRowSum 0, hRowSum 1]
      linarith
    refine ⟨fun i => (Dk k i i).re, cC.re, fun i => (hDiagReal i).2, hSum1, ?_⟩
    calc Dk k = Matrix.diagonal dC + cC • H := hEq
      _ = Matrix.diagonal (fun i => ((Dk k i i).re : ℂ)) + (cC.re : ℂ) • H := by
          rw [← hcReal]
          congr 1; ext i j
          simp only [Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, (hDiagReal i).1]
          · simp only [if_neg hij]
  choose d c hd_nn hd_sum hDk_eq using hEx
  -- Finally prove `∑ k, c k = 0` from `∑ k, Dk k = 1`!
  have hSumDk : ∑ k : Fin 4, Dk k = 1 := by
    have hSumBlk : ∀ a c_idx : Qubit,
        ∑ k : Fin 4, ketBra (fun m => star (gBlk g a c_idx k m)) (fun m => star (gBlk g a c_idx k m)) =
          (gBlk g a c_idx)ᴴ * gBlk g a c_idx := fun a c_idx => by
      ext i j
      simp only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hColGram : ∀ c_idx : Qubit,
        (gBlk g 0 c_idx)ᴴ * gBlk g 0 c_idx + (gBlk g 1 c_idx)ᴴ * gBlk g 1 c_idx = 1 := by
      intro c_idx
      have hg_l : gᴴ * g = 1 := mul_eq_one_comm.mp hUnit_r
      ext i j
      have h := congrFun (congrFun hg_l (c_idx, i)) (c_idx, j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Prod.mk.injEq, true_and] at h
      simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk,
        Matrix.one_apply] using h
    calc ∑ k : Fin 4, Dk k
        = (p0 : ℂ) • ((gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0) +
          (p1 : ℂ) • ((gBlk g 0 1)ᴴ * gBlk g 0 1 + (gBlk g 1 1)ᴴ * gBlk g 1 1) := by
            simp only [Dk, Finset.sum_add_distrib, ← Finset.smul_sum, hSumBlk]
      _ = ((p0 + p1 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) := by
            rw [hColGram 0, hColGram 1, Complex.ofReal_add, add_smul]
      _ = 1 := by rw [hpSum, Complex.ofReal_one, one_smul]
  have hSumC : ∑ k : Fin 4, c k = 0 := by
    have hH_off : ∃ a b : Fin 4, a ≠ b ∧ H a b ≠ 0 := by
      by_contra h0; push_neg at h0
      have hH0 : H = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij; exact hDiag i
        · exact h0 i j hij
      have h1 := congrFun (congrFun hSq 0) 0; rw [hH0, Matrix.zero_mul] at h1; simp at h1
    obtain ⟨a, b, hab_ne, hab⟩ := hH_off
    have hEq := congrFun (congrFun hSumDk a) b
    simp_rw [hDk_eq] at hEq
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply, if_neg hab_ne, zero_add,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← Finset.sum_mul] at hEq
    have hC0 : (∑ k : Fin 4, (c k : ℂ)) = 0 := (mul_eq_zero.mp hEq).resolve_right hab
    exact_mod_cast hC0
  exact ⟨d, c, hd_nn, hd_sum, hSumC, hDk_eq⟩

/-- **Non-Bipartite 4-Vertex Possibility `(α)` Structure I Elimination:**
On any connected 4-vertex zero-diagonal Hermitian involution `H` containing a triangle `(a, b, c)`,
NO `ActiveSliceForm H g` with `F.Gtilde = H`, `‖u0p 0‖^2 ≠ ‖u0m 0‖^2`, and `V0 * H * V0ᴴ = ± H`
can satisfy row cross-Grams `B_{0,0} B_{0,1}ᴴ, B_{1,0} B_{1,1}ᴴ ∈ L_H` and `POP(g)`! -/
theorem nonbipartite_4vertex_alpha_structI_false
    {H : CMatrix (Fin 4) (Fin 4)} {g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)}
    (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1)
    (hConn : IsConnectedGraph H) (hUnit_r : g * gᴴ = 1)
    (a b c : Fin 4) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (F : ActiveSliceForm H g) (hGt : F.Gtilde = H)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hStructI : F.V0 * H * F.V0ᴴ = H ∨ F.V0 * H * F.V0ᴴ = -H)
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let Pp : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + H)
  let Pm : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 - H)
  have hPp_h : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hHerm.eq]; simp
  have hPm_h : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHerm.eq]; simp
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by simpa [hPp_h, hPm_h] using congrArg Matrix.conjTranspose hPpPm
  have hSumP : Pp + Pm = 1 := by
    ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hHPp : H * Pp = Pp := by
    simp only [Pp, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hSq, add_comm]
  have hPpH : Pp * H = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hSq, add_comm]
  have hHPm : H * Pm = -Pm := by
    simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hPmH : Pm * H = -Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  -- Step 1: Magic sum `B00 B01ᴴ + B10 B11ᴴ ∈ L_H` anticommutes with `H` → vanishes by `nonbipartite_connected_involution_anticommutant_zero`!
  obtain ⟨_, hRow01, hSum⟩ := activeSliceForm_row_grams F
  rw [hGt] at hRow01 hSum
  have hDetNe : F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1 ≠ 0 :=
    qubit_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m F.hip_lt
  let K : CMatrix (Fin 4) (Fin 4) := F.V0 * (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) * F.V0ᴴ
  have hK_L : InStrictB2L H K := by
    have hS_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ) :=
      inStrictB2L_add hRow01_L hRow11_L
    have hK_eq : K = (F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1)⁻¹ •
        (gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ) := by
      rw [hSum, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]
    rw [hK_eq]; exact inStrictB2L_smul _ hS_L
  have hK_anti : H * K + K * H = 0 := by
    have hV0H : F.V0ᴴ * H * F.V0 = H ∨ F.V0ᴴ * H * F.V0 = -H := by
      rcases hStructI with hP | hM
      · left; calc F.V0ᴴ * H * F.V0 = F.V0ᴴ * (F.V0 * H * F.V0ᴴ) * F.V0 := by rw [hP]
          _ = (F.V0ᴴ * F.V0) * H * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = H := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      · right; calc F.V0ᴴ * H * F.V0 = F.V0ᴴ * (-(F.V0 * H * F.V0ᴴ)) * F.V0 := by rw [hM, neg_neg]
          _ = -((F.V0ᴴ * F.V0) * H * (F.V0ᴴ * F.V0)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -H := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    have hInner : ∀ ε : ℂ, (ε • H) * (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) +
        (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) * (ε • H) = 0 := fun ε => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc H Pp, hHPp, ← Matrix.mul_assoc H Pm, hHPm, hPmH, hPpH]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.zero_apply, smul_eq_mul]; ring
    have hV0_conj : ∀ M : CMatrix (Fin 4) (Fin 4),
        H * (F.V0 * M * F.V0ᴴ) + (F.V0 * M * F.V0ᴴ) * H =
        F.V0 * ((F.V0ᴴ * H * F.V0) * M + M * (F.V0ᴴ * H * F.V0)) * F.V0ᴴ := fun M => by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have h1 : F.V0 * (F.V0ᴴ * (H * (F.V0 * (M * F.V0ᴴ)))) = H * (F.V0 * (M * F.V0ᴴ)) := by
        rw [← Matrix.mul_assoc F.V0, F.hV0_r, Matrix.one_mul]
      have h2 : F.V0 * (M * (F.V0ᴴ * (H * (F.V0 * F.V0ᴴ)))) = F.V0 * (M * (F.V0ᴴ * H)) := by
        rw [F.hV0_r, Matrix.mul_one]
      rw [h1, h2]
    rw [hV0_conj]
    rcases hV0H with hP | hM
    · rw [hP]; have h := hInner 1; simp only [one_smul] at h; rw [h, Matrix.mul_zero, Matrix.zero_mul]
    · rw [hM]; have h := hInner (-1); simp only [neg_one_smul] at h; rw [h, Matrix.mul_zero, Matrix.zero_mul]
  have hK0 : K = 0 := by
    obtain ⟨dK, cK, hK_eq⟩ := hK_L
    -- `K = diag(dK) + cK • H` with `H K + K H = 0`:
    -- Note `H (diag dK + cK H) + (diag dK + cK H) H = H diag dK + diag dK H + 2 cK I = 0`!
    -- On diagonal: `2 cK = 0` (since `H i i = 0`), so `cK = 0`, and `H diag dK + diag dK H = 0`,
    -- which forces `dK = 0` by `nonbipartite_connected_involution_anticommutant_zero`!
    have hDiagK := congrFun (congrFun hK_anti a) a
    rw [hK_eq] at hDiagK
    have hAntiExp : H * (Matrix.diagonal dK + cK • H) + (Matrix.diagonal dK + cK • H) * H =
        (H * Matrix.diagonal dK + Matrix.diagonal dK * H) + (2 * cK) • (1 : CMatrix (Fin 4) (Fin 4)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
    rw [hAntiExp] at hDiagK
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.zero_apply, hDiag a, mul_zero, zero_mul, add_zero, zero_add,
      smul_eq_mul, mul_one] at hDiagK
    have hcK0 : cK = 0 := (mul_eq_zero.mp hDiagK).resolve_left (by norm_num)
    have hDAnti : H * Matrix.diagonal dK + Matrix.diagonal dK * H = 0 := by
      rw [hK_eq, hcK0, zero_smul, add_zero] at hK_anti; exact hK_anti
    have hdK0 : ∀ i : Fin 4, dK i = 0 := by
      have hEdge : ∀ u v : Fin 4, H u v ≠ 0 → dK u + dK v = 0 := fun u v huv => by
        have h := congrFun (congrFun hDAnti u) v
        simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply] at h
        have h1 : (dK u + dK v) * H u v = 0 := by linear_combination h
        exact (mul_eq_zero.mp h1).resolve_right huv
      have hab' := hEdge a b hab
      have hbc' := hEdge b c hbc
      have hca' := hEdge c a hca
      have hda0 : dK a = 0 := by linear_combination (hab' - hbc' + hca') / 2
      have hReach0 : ∀ u v : Fin 4, Relation.ReflTransGen (fun x y => x ≠ y ∧ H x y ≠ 0) u v →
          dK u = 0 → dK v = 0 := by
        intro u v hR
        induction hR with
        | refl => intro hu; exact hu
        | tail _ hstep ih =>
          intro hu
          have hmid := ih hu
          have hs := hEdge _ _ hstep.2
          linear_combination hs - hmid
      exact fun i => hReach0 a i (hConn a i) hda0
    rw [hK_eq, hcK0, zero_smul, add_zero]
    ext i j; simp [Matrix.diagonal_apply, hdK0]
  -- Extract `Pp * Wᴴ * Pm = 0` and `Pm * Wᴴ * Pp = 0`, hence `Wᴴ` commutes with `H`!
  have hDiff0 : Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp = 0 := by
    calc Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp
        = F.V0ᴴ * K * F.V0 := by
          simp only [K, Matrix.mul_assoc]
          rw [F.hV0_l, Matrix.mul_one, ← Matrix.mul_assoc F.V0ᴴ, F.hV0_l, Matrix.one_mul]
      _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
  have hPpWPm : Pp * F.Wᴴ * Pm = 0 := by
    calc Pp * F.Wᴴ * Pm = Pp * (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) := by
          simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hPp2, hPpPm, Matrix.zero_mul, sub_zero]
      _ = 0 := by rw [hDiff0, Matrix.mul_zero]
  have hPmWPp : Pm * F.Wᴴ * Pp = 0 := by
    calc Pm * F.Wᴴ * Pp = Pp * F.Wᴴ * Pm - (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) := by abel
      _ = 0 := by rw [hDiff0, hPpWPm, sub_zero]
  have hW_comm_Pp : F.Wᴴ * Pp = Pp * F.Wᴴ := by
    calc F.Wᴴ * Pp = (Pp + Pm) * F.Wᴴ * Pp := by rw [hSumP, Matrix.one_mul]
      _ = Pp * F.Wᴴ * Pp + Pm * F.Wᴴ * Pp := by rw [Matrix.add_mul, Matrix.add_mul]
      _ = Pp * F.Wᴴ * Pp + Pp * F.Wᴴ * Pm := by rw [hPmWPp, hPpWPm]
      _ = Pp * F.Wᴴ * (Pp + Pm) := by rw [Matrix.mul_add]
      _ = Pp * F.Wᴴ := by rw [hSumP, Matrix.mul_one]
  have hW_comm_Pm : F.Wᴴ * Pm = Pm * F.Wᴴ := by
    calc F.Wᴴ * Pm = F.Wᴴ * (1 - Pp) := by rw [← hSumP]; simp
      _ = F.Wᴴ - F.Wᴴ * Pp := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = F.Wᴴ - Pp * F.Wᴴ := by rw [hW_comm_Pp]
      _ = (1 - Pp) * F.Wᴴ := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = Pm * F.Wᴴ := by rw [← hSumP]; simp
  -- Step 2: `B00 B01ᴴ` commutes with `H` → by `connected_involution_commutant_in_L`, equals `α Pp + β Pm`!
  -- If `u0p 0 * u0p 1 ≠ 0`, `Pp * Wᴴ * Pp` is scalar → `Pp * Dk * Pp` rank ≤ 1 ∀ k → killed by `c_k ≥ 0`!
  -- If `u0m 0 * u0m 1 ≠ 0`, `Pm * Wᴴ * Pm` is scalar → `Pm * Dk * Pm` rank ≤ 1 ∀ k → killed by `c_k ≤ 0`!
  obtain ⟨dR, cR, hdR_nn, hdR_sum, hcR_sum, hDk_eq⟩ :=
    activeSliceForm_pop_real_coeffs hHerm hDiag hSq hUnit_r F p0 p1 hp0 hp1 hpSum hPop
  have hV0P_cases : (F.V0 * Pp * F.V0ᴴ = Pp ∧ F.V0 * Pm * F.V0ᴴ = Pm) ∨
      (F.V0 * Pp * F.V0ᴴ = Pm ∧ F.V0 * Pm * F.V0ᴴ = Pp) := by
    rcases hStructI with hP | hM
    · left; constructor
      · calc F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * H * F.V0ᴴ) := by
              simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_one]
          _ = Pp := by rw [F.hV0_r, hP]
      · calc F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * H * F.V0ᴴ) := by
              simp only [Pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
                Matrix.mul_one]
          _ = Pm := by rw [F.hV0_r, hP]
    · right; constructor
      · calc F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * H * F.V0ᴴ) := by
              simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_one]
          _ = Pm := by rw [F.hV0_r, hM, ← sub_eq_add_neg]
      · calc F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * H * F.V0ᴴ) := by
              simp only [Pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
                Matrix.mul_one]
          _ = Pp := by rw [F.hV0_r, hM, sub_neg_eq_add]
  have hRow01_simp : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) +
      (-(F.u0m 0 * F.u0m 1)) • (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ) := by
    rw [hRow01]
    change F.V0 * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
        (-(F.u0p 0 * F.u0m 1)) • (Pp * F.Wᴴ * Pm) +
        (-(F.u0m 0 * F.u0p 1)) • (Pm * F.Wᴴ * Pp) +
        (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * F.V0ᴴ = _
    rw [hPpWPm, hPmWPp, smul_zero, smul_zero, add_zero, add_zero,
      Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hRow01_comm : H * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) = (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * H := by
    have hV0H : ∀ M : CMatrix (Fin 4) (Fin 4), H * M = M * H →
        H * (F.V0 * M * F.V0ᴴ) = (F.V0 * M * F.V0ᴴ) * H := by
      intro M hMC
      rcases hStructI with hP | hM
      · calc H * (F.V0 * M * F.V0ᴴ) = (F.V0 * H * F.V0ᴴ) * (F.V0 * M * F.V0ᴴ) := by rw [hP]
          _ = F.V0 * (H * M) * F.V0ᴴ := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
          _ = F.V0 * (M * H) * F.V0ᴴ := by rw [hMC]
          _ = (F.V0 * M * F.V0ᴴ) * (F.V0 * H * F.V0ᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
          _ = (F.V0 * M * F.V0ᴴ) * H := by rw [hP]
      · calc H * (F.V0 * M * F.V0ᴴ) = (-(F.V0 * H * F.V0ᴴ)) * (F.V0 * M * F.V0ᴴ) := by rw [hM, neg_neg]
          _ = -(F.V0 * (H * M) * F.V0ᴴ) := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
          _ = -(F.V0 * (M * H) * F.V0ᴴ) := by rw [hMC]
          _ = (F.V0 * M * F.V0ᴴ) * (-(F.V0 * H * F.V0ᴴ)) := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
          _ = (F.V0 * M * F.V0ᴴ) * H := by rw [hM, neg_neg]
    rw [hRow01_simp]
    have hC1 : H * (Pp * F.Wᴴ * Pp) = (Pp * F.Wᴴ * Pp) * H := by
      calc H * (Pp * F.Wᴴ * Pp) = (H * Pp) * F.Wᴴ * Pp := by simp only [Matrix.mul_assoc]
        _ = Pp * F.Wᴴ * Pp := by rw [hHPp]
        _ = Pp * F.Wᴴ * (Pp * H) := by rw [hPpH]
        _ = (Pp * F.Wᴴ * Pp) * H := by simp only [Matrix.mul_assoc]
    have hC2 : H * (Pm * F.Wᴴ * Pm) = (Pm * F.Wᴴ * Pm) * H := by
      calc H * (Pm * F.Wᴴ * Pm) = (H * Pm) * F.Wᴴ * Pm := by simp only [Matrix.mul_assoc]
        _ = -(Pm * F.Wᴴ * Pm) := by rw [hHPm, Matrix.neg_mul, Matrix.neg_mul]
        _ = Pm * F.Wᴴ * (-Pm) := by simp only [Matrix.mul_neg]
        _ = Pm * F.Wᴴ * (Pm * H) := by rw [hPmH]
        _ = (Pm * F.Wᴴ * Pm) * H := by simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hV0H _ hC1, hV0H _ hC2]
  obtain ⟨αR, βR, hRow01_scal⟩ :=
    connected_involution_commutant_in_L H hConn (gBlk g 0 0 * (gBlk g 0 1)ᴴ) hRow01_L hRow01_comm.symm
  -- Helper: if `Pp * Wᴴ * Pp = μ • Pp`, then `False`!
  have hTrPp : Matrix.trace Pp = 2 := by
    have hTrH0 : Matrix.trace H = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, hDiag, Finset.sum_const_zero]
    rw [show Pp = ((1 / 2 : ℝ) : ℂ) • (1 + H) from rfl, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin, hTrH0, add_zero, smul_eq_mul]
    norm_num
  have hTrPm : Matrix.trace Pm = 2 := by
    have hTrH0 : Matrix.trace H = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, hDiag, Finset.sum_const_zero]
    rw [show Pm = ((1 / 2 : ℝ) : ℂ) • (1 - H) from rfl, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_fin, hTrH0, sub_zero, smul_eq_mul]
    norm_num
  have hNoScalP : ∀ μ : ℂ, Pp * F.Wᴴ * Pp = μ • Pp → False := by
    intro μ hμ
    have hExGe0 : ∃ k : Fin 4, 0 ≤ cR k := by
      by_contra hNeg; push_neg at hNeg
      have hLt : ∑ k : Fin 4, cR k < 0 :=
        Finset.sum_neg (fun k _ => hNeg k) (by simp)
      linarith
    obtain ⟨k, hck⟩ := hExGe0
    obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0_eq hS1_eq
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    let u : Fin 4 → ℂ := Pp.mulVec w
    have hWu : F.Wᴴ.mulVec u = μ • u := by
      have hWPP : F.Wᴴ * Pp = Pp * F.Wᴴ * Pp := by
        calc F.Wᴴ * Pp = F.Wᴴ * (Pp * Pp) := by rw [hPp2]
          _ = (F.Wᴴ * Pp) * Pp := by rw [Matrix.mul_assoc]
          _ = Pp * F.Wᴴ * Pp := by rw [hW_comm_Pp]
      calc F.Wᴴ.mulVec u = (F.Wᴴ * Pp).mulVec w := by simp [u, Matrix.mulVec_mulVec]
        _ = (Pp * F.Wᴴ * Pp).mulVec w := by rw [hWPP]
        _ = (μ • Pp).mulVec w := by rw [hμ]
        _ = μ • u := by simp [u, Matrix.smul_mulVec]
    have hμ_norm : star μ * μ = 1 := by
      have hW_id : (Pp * F.Wᴴ * Pp)ᴴ * (Pp * F.Wᴴ * Pp) = Pp := by
        have hAdj : (Pp * F.Wᴴ * Pp)ᴴ = Pp * F.W * Pp := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPp_h,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hAdj]
        calc (Pp * F.W * Pp) * (Pp * F.Wᴴ * Pp)
            = Pp * F.W * (Pp * Pp) * F.Wᴴ * Pp := by simp only [Matrix.mul_assoc]
          _ = Pp * F.W * (Pp * F.Wᴴ) * Pp := by rw [hPp2]; simp only [Matrix.mul_assoc]
          _ = Pp * F.W * (F.Wᴴ * Pp) * Pp := by rw [← hW_comm_Pp]
          _ = Pp * (F.W * F.Wᴴ) * (Pp * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pp := by rw [F.hW_r, Matrix.mul_one, hPp2, hPp2]
      rw [hμ, Matrix.conjTranspose_smul, hPp_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPp2] at hW_id
      have hTr := congrArg Matrix.trace hW_id
      rw [Matrix.trace_smul, hTrPp, smul_eq_mul] at hTr
      linear_combination hTr / 2
    have hRank1 : Pp * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pp = ketBra u u := by
      rw [← hDk_eq k, hS0_eq, hS1_eq]
      change Pp * ((p0 : ℂ) • (ketBra (Pp.mulVec w) (Pp.mulVec w) + ketBra (Pm.mulVec w) (Pm.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec w) (Pm.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec w) (Pp.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)))) * Pp = ketBra u u
      have hPkb : ∀ (x y : Fin 4 → ℂ), Pp * ketBra x y * Pp = ketBra (Pp.mulVec x) (Pp.mulVec y) := by
        intro x y; ext i j
        simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
          dotProduct, star_sum, star_mul']
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
        have hPjl : star (Pp j l) = Pp l j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h l) j
        rw [hPjl]; ring
      have hPu : Pp.mulVec (Pp.mulVec w) = u := by simp [u, Matrix.mulVec_mulVec, hPp2]
      have hPz : Pp.mulVec (Pm.mulVec w) = 0 := by simp [Matrix.mulVec_mulVec, hPpPm]
      have hPWz : Pp.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = 0 := by
        calc Pp.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = (Pp * F.Wᴴ * Pm).mulVec w := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hPpWPm, Matrix.zero_mulVec]
      have hPWu : Pp.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = μ • u := by
        change Pp.mulVec (F.Wᴴ.mulVec u) = μ • u
        rw [hWu, Matrix.mulVec_smul]; simp [u, Matrix.mulVec_mulVec, hPp2]
      have hkb0l : ∀ v : Fin 4 → ℂ, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by
        ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      have hkb0r : ∀ v : Fin 4 → ℂ, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by
        ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      have hkb_smul : ketBra (μ • u) (μ • u) = ketBra u u := by
        ext i j
        simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
          star_mul']
        calc μ * u i * (star μ * star (u j)) = (star μ * μ) * (u i * star (u j)) := by ring
          _ = u i * star (u j) := by rw [hμ_norm, one_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPkb,
        hPu, hPz, hPWu, hPWz, hkb0l, hkb0r, hkb_smul, smul_zero, add_zero]
      rw [← add_smul]
      have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      rw [hSumC, one_smul]
    obtain ⟨hc0, hdProd, _⟩ := universal_4vertex_rank1_sector_kills_c_ge0 H hHerm hDiag hSq hConn
      (dR k) (hdR_nn k) (hdR_sum k) (cR k) hck u hRank1
    have hDk_diag := hDk_eq k
    rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd hDk_diag
  -- Symmetrically, if `Pm * Wᴴ * Pm = μ • Pm`, then `False`!
  have hNoScalM : ∀ μ : ℂ, Pm * F.Wᴴ * Pm = μ • Pm → False := by
    intro μ hμ
    have hExLe0 : ∃ k : Fin 4, cR k ≤ 0 := by
      by_contra hPos; push_neg at hPos
      have hGt0 : 0 < ∑ k : Fin 4, cR k :=
        Finset.sum_pos (fun k _ => hPos k) (by simp)
      linarith
    obtain ⟨k, hck⟩ := hExLe0
    obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0_eq hS1_eq
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    let z : Fin 4 → ℂ := Pm.mulVec w
    have hWz : F.Wᴴ.mulVec z = μ • z := by
      have hWMM : F.Wᴴ * Pm = Pm * F.Wᴴ * Pm := by
        calc F.Wᴴ * Pm = F.Wᴴ * (Pm * Pm) := by rw [hPm2]
          _ = (F.Wᴴ * Pm) * Pm := by rw [Matrix.mul_assoc]
          _ = Pm * F.Wᴴ * Pm := by rw [hW_comm_Pm]
      calc F.Wᴴ.mulVec z = (F.Wᴴ * Pm).mulVec w := by simp [z, Matrix.mulVec_mulVec]
        _ = (Pm * F.Wᴴ * Pm).mulVec w := by rw [hWMM]
        _ = (μ • Pm).mulVec w := by rw [hμ]
        _ = μ • z := by simp [z, Matrix.smul_mulVec]
    have hμ_norm : star μ * μ = 1 := by
      have hW_id : (Pm * F.Wᴴ * Pm)ᴴ * (Pm * F.Wᴴ * Pm) = Pm := by
        have hAdj : (Pm * F.Wᴴ * Pm)ᴴ = Pm * F.W * Pm := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPm_h,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hAdj]
        calc (Pm * F.W * Pm) * (Pm * F.Wᴴ * Pm)
            = Pm * F.W * (Pm * Pm) * F.Wᴴ * Pm := by simp only [Matrix.mul_assoc]
          _ = Pm * F.W * (Pm * F.Wᴴ) * Pm := by rw [hPm2]; simp only [Matrix.mul_assoc]
          _ = Pm * F.W * (F.Wᴴ * Pm) * Pm := by rw [← hW_comm_Pm]
          _ = Pm * (F.W * F.Wᴴ) * (Pm * Pm) := by simp only [Matrix.mul_assoc]
          _ = Pm := by rw [F.hW_r, Matrix.mul_one, hPm2, hPm2]
      rw [hμ, Matrix.conjTranspose_smul, hPm_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPm2] at hW_id
      have hTr := congrArg Matrix.trace hW_id
      rw [Matrix.trace_smul, hTrPm, smul_eq_mul] at hTr
      linear_combination hTr / 2
    have hRank1 : Pm * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pm = ketBra z z := by
      rw [← hDk_eq k, hS0_eq, hS1_eq]
      change Pm * ((p0 : ℂ) • (ketBra (Pp.mulVec w) (Pp.mulVec w) + ketBra (Pm.mulVec w) (Pm.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec w) (Pm.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec w) (Pp.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)))) * Pm = ketBra z z
      have hPkb : ∀ (x y : Fin 4 → ℂ), Pm * ketBra x y * Pm = ketBra (Pm.mulVec x) (Pm.mulVec y) := by
        intro x y; ext i j
        simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
          dotProduct, star_sum, star_mul']
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
        have hPjl : star (Pm j l) = Pm l j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h l) j
        rw [hPjl]; ring
      have hPz : Pm.mulVec (Pm.mulVec w) = z := by simp [z, Matrix.mulVec_mulVec, hPm2]
      have hPu : Pm.mulVec (Pp.mulVec w) = 0 := by simp [Matrix.mulVec_mulVec, hPmPp]
      have hPWu : Pm.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = 0 := by
        calc Pm.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = (Pm * F.Wᴴ * Pp).mulVec w := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hPmWPp, Matrix.zero_mulVec]
      have hPWz : Pm.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = μ • z := by
        change Pm.mulVec (F.Wᴴ.mulVec z) = μ • z
        rw [hWz, Matrix.mulVec_smul]; simp [z, Matrix.mulVec_mulVec, hPm2]
      have hkb0l : ∀ v : Fin 4 → ℂ, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by
        ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      have hkb0r : ∀ v : Fin 4 → ℂ, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by
        ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      have hkb_smul : ketBra (μ • z) (μ • z) = ketBra z z := by
        ext i j
        simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
          star_mul']
        calc μ * z i * (star μ * star (z j)) = (star μ * μ) * (z i * star (z j)) := by ring
          _ = z i * star (z j) := by rw [hμ_norm, one_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPkb,
        hPu, hPz, hPWu, hPWz, hkb0l, hkb0r, hkb_smul, smul_zero, add_zero, zero_add]
      rw [← add_smul]
      have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      rw [hSumC, one_smul]
    obtain ⟨hc0, hdProd, _⟩ := universal_4vertex_rank1_sector_kills_c_le0 H hHerm hDiag hSq hConn
      (dR k) (hdR_nn k) (hdR_sum k) (cR k) hck z hRank1
    have hDk_diag := hDk_eq k
    rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd hDk_diag
  -- Step 3: Deduce `u0p 0 * u0p 1 = 0 ∧ u0m 0 * u0m 1 = 0`, hence `vecIP u0p u0m = 0`!
  have hRow_conj : (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
      (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) =
      (if F.V0 * H * F.V0ᴴ = H then αR else βR) • Pp +
      (if F.V0 * H * F.V0ᴴ = H then βR else αR) • Pm := by
    have hRow01_scal' : gBlk g 0 0 * (gBlk g 0 1)ᴴ = αR • Pp + βR • Pm := hRow01_scal
    have hC : (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
        (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) = F.V0ᴴ * (αR • Pp + βR • Pm) * F.V0 := by
      have hC0 := congrArg (fun M => F.V0ᴴ * M * F.V0) (hRow01_simp.symm.trans hRow01_scal')
      have hUnitMid : ∀ M : CMatrix (Fin 4) (Fin 4), F.V0ᴴ * (F.V0 * M * F.V0ᴴ) * F.V0 = M := fun M => by
        calc F.V0ᴴ * (F.V0 * M * F.V0ᴴ) * F.V0
            = (F.V0ᴴ * F.V0) * M * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUnitMid] using hC0
    rcases hV0P_cases with ⟨hVPp, hVPm⟩ | ⟨hVPp, hVPm⟩
    · have hEqH : F.V0 * H * F.V0ᴴ = H := by
        rcases hStructI with hP | hM
        · exact hP
        · exfalso
          have h1 : Pp = Pm := by
            calc Pp = F.V0 * Pp * F.V0ᴴ := hVPp.symm
              _ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * H * F.V0ᴴ) := by
                  simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
              _ = Pm := by rw [F.hV0_r, hM, ← sub_eq_add_neg]
          have h2 : H = 0 := by
            have := congrFun (congrFun h1 a) b
            simp only [Pp, Pm, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at this
            push_cast at this
            have : H a b = 0 := by linear_combination this
            exact absurd this hab
          exact hab (by simp [h2])
      simp only [hEqH, ↓reduceIte]
      have hPp' : F.V0ᴴ * Pp * F.V0 = Pp := by
        calc F.V0ᴴ * Pp * F.V0 = F.V0ᴴ * (F.V0 * Pp * F.V0ᴴ) * F.V0 := by rw [hVPp]
          _ = (F.V0ᴴ * F.V0) * Pp * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = Pp := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      have hPm' : F.V0ᴴ * Pm * F.V0 = Pm := by
        calc F.V0ᴴ * Pm * F.V0 = F.V0ᴴ * (F.V0 * Pm * F.V0ᴴ) * F.V0 := by rw [hVPm]
          _ = (F.V0ᴴ * F.V0) * Pm * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = Pm := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPp', hPm'] using hC
    · have hNeH : F.V0 * H * F.V0ᴴ ≠ H := by
        intro hP
        have h1 : Pp = Pm := by
          calc Pp = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * H * F.V0ᴴ) := by rw [F.hV0_r, hP]
            _ = F.V0 * Pp * F.V0ᴴ := by
                simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
            _ = Pm := hVPp
        have := congrFun (congrFun h1 a) b
        simp only [Pp, Pm, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at this
        push_cast at this
        exact hab (by linear_combination this)
      simp only [hNeH, ↓reduceIte]
      have hPp' : F.V0ᴴ * Pp * F.V0 = Pm := by
        calc F.V0ᴴ * Pp * F.V0 = F.V0ᴴ * (F.V0 * Pm * F.V0ᴴ) * F.V0 := by rw [hVPm]
          _ = (F.V0ᴴ * F.V0) * Pm * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = Pm := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      have hPm' : F.V0ᴴ * Pm * F.V0 = Pp := by
        calc F.V0ᴴ * Pm * F.V0 = F.V0ᴴ * (F.V0 * Pp * F.V0ᴴ) * F.V0 := by rw [hVPp]
          _ = (F.V0ᴴ * F.V0) * Pp * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = Pp := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      have hC' : (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
          (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) = αR • Pm + βR • Pp := by
        simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPp', hPm'] using hC
      rw [hC', add_comm]
  have hu0p_prod : F.u0p 0 * F.u0p 1 = 0 := by
    by_contra hne
    have hP_proj := congrArg (fun M => Pp * M * Pp) hRow_conj
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      hPp2, ← Matrix.mul_assoc Pp Pp, ← Matrix.mul_assoc Pp Pm, hPpPm, Matrix.zero_mul,
      smul_zero, add_zero] at hP_proj
    have hScal : Pp * F.Wᴴ * Pp = ((-(F.u0p 0 * F.u0p 1))⁻¹ *
        (if F.V0 * H * F.V0ᴴ = H then αR else βR)) • Pp := by
      have h1 := congrArg (fun M => (-(F.u0p 0 * F.u0p 1))⁻¹ • M) hP_proj
      simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul] at h1
      simpa only [Matrix.mul_assoc] using h1
    exact hNoScalP _ hScal
  have hu0m_prod : F.u0m 0 * F.u0m 1 = 0 := by
    by_contra hne
    have hM_proj := congrArg (fun M => Pm * M * Pm) hRow_conj
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      hPm2, ← Matrix.mul_assoc Pm Pm, ← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul,
      smul_zero, zero_add] at hM_proj
    have hScal : Pm * F.Wᴴ * Pm = ((-(F.u0m 0 * F.u0m 1))⁻¹ *
        (if F.V0 * H * F.V0ᴴ = H then βR else αR)) • Pm := by
      have h1 := congrArg (fun M => (-(F.u0m 0 * F.u0m 1))⁻¹ • M) hM_proj
      simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul] at h1
      simpa only [Matrix.mul_assoc] using h1
    exact hNoScalM _ hScal
  -- Since `‖u0p 0‖^2 ≠ ‖u0m 0‖^2` and both are unit vectors with `u 0 * u 1 = 0`, `vecIP u0p u0m = 0`!
  have hip0 : vecIP F.u0p F.u0m = 0 := by
    have huR : ∀ u : Qubit → ℂ, vecIP u u = 1 → ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := fun u hu => by
      have h := congrArg Complex.re hu
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
      have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rwa [hr, hr] at h
    have hpR := huR F.u0p F.hu0p
    have hmR := huR F.u0m F.hu0m
    rcases mul_eq_zero.mp hu0p_prod with hp0z | hp1z
    · rcases mul_eq_zero.mp hu0m_prod with hm0z | hm1z
      · exfalso; exact hAlpha (by simp [hp0z, hm0z])
      · simp [vecIP, Fin.sum_univ_two, hp0z, hm1z]
    · rcases mul_eq_zero.mp hu0m_prod with hm0z | hm1z
      · simp [vecIP, Fin.sum_univ_two, hp1z, hm0z]
      · exfalso
        have hp1 : ‖F.u0p 0‖ ^ 2 = 1 := by
          rw [hp1z, norm_zero, zero_pow (by norm_num), add_zero] at hpR; exact hpR
        have hm1 : ‖F.u0m 0‖ ^ 2 = 1 := by
          rw [hm1z, norm_zero, zero_pow (by norm_num), add_zero] at hmR; exact hmR
        exact hAlpha (by linarith)
  -- Step 4: Now `D_k(g)` commutes with `H` ∀ k → `Pp * D_k * Pp = α_k • Pp` → `vecIP u_k (Wᴴ u_k) = 0` ∀ k →
  -- `(V0 Pp Wᴴ Pp V0ᴴ) k k = 0` ∀ k → contradicts `nonbipartite_4vertex_no_zero_diag_in_P0`!
  have hOrthAll : ∀ k : Fin 4, (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) k k = 0 := by
    intro k
    obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt, hip0] at hS0_eq hS1_eq
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    let u : Fin 4 → ℂ := Pp.mulVec w
    let z : Fin 4 → ℂ := Pm.mulVec w
    have hS0' : ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
        ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m)) =
        ketBra u u + ketBra z z := by
      simpa only [u, z, w, Pp, Pm, star_zero, zero_smul, add_zero] using hS0_eq
    have hS1' : ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
        ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)) =
        ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) + ketBra (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec z) := by
      simpa only [u, z, w, Pp, Pm, star_zero, zero_smul, add_zero] using hS1_eq
    have hDk_comm : H * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) =
        (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * H := by
      rw [← hDk_eq k, hS0', hS1']
      have hCommKB : ∀ x : Fin 4 → ℂ, (H.mulVec x = x ∨ H.mulVec x = -x) →
          H * ketBra x x = ketBra x x * H := by
        intro x hx
        have hHkb : H * ketBra x x = ketBra (H.mulVec x) x := by
          ext i j; simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        have hkbH : ketBra x x * H = ketBra x (H.mulVec x) := by
          ext i j; simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul']
          refine Finset.sum_congr rfl fun r _ => ?_
          have hHrj : star (H j r) = H r j := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq r) j
          rw [hHrj]; ring
        rw [hHkb, hkbH]
        rcases hx with h1 | hm1
        · rw [h1]
        · rw [hm1]; ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      have huE : H.mulVec u = u := by simp [u, Matrix.mulVec_mulVec, hHPp]
      have hzE : H.mulVec z = -z := by
        ext i; simp [z, Matrix.mulVec_mulVec, hHPm, Matrix.neg_mulVec]
      have hWuE : H.mulVec (F.Wᴴ.mulVec u) = F.Wᴴ.mulVec u := by
        calc H.mulVec (F.Wᴴ.mulVec u) = (H * Pp * F.Wᴴ).mulVec w := by
              simp only [u, Matrix.mulVec_mulVec, hW_comm_Pp, Matrix.mul_assoc]
          _ = (Pp * F.Wᴴ).mulVec w := by rw [hHPp]
          _ = F.Wᴴ.mulVec u := by simp [u, Matrix.mulVec_mulVec, hW_comm_Pp]
      have hWzE : H.mulVec (F.Wᴴ.mulVec z) = -(F.Wᴴ.mulVec z) := by
        calc H.mulVec (F.Wᴴ.mulVec z) = (H * Pm * F.Wᴴ).mulVec w := by
              simp only [z, Matrix.mulVec_mulVec, hW_comm_Pm, Matrix.mul_assoc]
          _ = (-(Pm * F.Wᴴ)).mulVec w := by rw [hHPm, Matrix.neg_mul]
          _ = -(F.Wᴴ.mulVec z) := by simp [z, Matrix.mulVec_mulVec, hW_comm_Pm, Matrix.neg_mulVec]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hCommKB u (Or.inl huE), hCommKB z (Or.inr hzE),
        hCommKB (F.Wᴴ.mulVec u) (Or.inl hWuE), hCommKB (F.Wᴴ.mulVec z) (Or.inr hWzE)]
    have hDk_L : InStrictB2L H (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) :=
      ⟨fun i => (dR k i : ℂ), (cR k : ℂ), rfl⟩
    obtain ⟨αk, βk, hDk_scal⟩ :=
      connected_involution_commutant_in_L H hConn _ hDk_L hDk_comm.symm
    have hProjP : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) = αk • Pp := by
      have h1 := congrArg (fun M => Pp * M * Pp) ((hDk_eq k).trans hDk_scal)
      rw [hS0', hS1'] at h1
      have hPkb : ∀ (x y : Fin 4 → ℂ), Pp * ketBra x y * Pp = ketBra (Pp.mulVec x) (Pp.mulVec y) := by
        intro x y; ext i j
        simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
          dotProduct, star_sum, star_mul']
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
        have hPjl : star (Pp j l) = Pp l j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h l) j
        rw [hPjl]; ring
      have hPu : Pp.mulVec u = u := by simp [u, Matrix.mulVec_mulVec, hPp2]
      have hPz : Pp.mulVec z = 0 := by simp [z, Matrix.mulVec_mulVec, hPpPm]
      have hPWu : Pp.mulVec (F.Wᴴ.mulVec u) = F.Wᴴ.mulVec u := by
        calc Pp.mulVec (F.Wᴴ.mulVec u) = (Pp * Pp * F.Wᴴ).mulVec w := by
              simp [u, Matrix.mulVec_mulVec, hW_comm_Pp, Matrix.mul_assoc]
          _ = F.Wᴴ.mulVec u := by rw [hPp2]; simp [u, Matrix.mulVec_mulVec, hW_comm_Pp]
      have hPWz : Pp.mulVec (F.Wᴴ.mulVec z) = 0 := by
        calc Pp.mulVec (F.Wᴴ.mulVec z) = (Pp * F.Wᴴ * Pm).mulVec w := by
              simp [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hPpWPm, Matrix.zero_mulVec]
      have hkb0 : ketBra (0 : Fin 4 → ℂ) (0 : Fin 4 → ℂ) = 0 := by
        ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      have hRHS : Pp * (αk • Pp + βk • Pm) * Pp = αk • Pp := by
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hPp2,
          hPpPm, smul_zero, add_zero]
      change Pp * ((p0 : ℂ) • (ketBra u u + ketBra z z) +
          (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) +
                      ketBra (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec z))) * Pp =
          Pp * (αk • Pp + βk • Pm) * Pp at h1
      rw [hRHS] at h1
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPkb,
        hPu, hPz, hPWu, hPWz, hkb0, add_zero] using h1
    have hStep1 : ∀ a' : Fin 4, (F.V0 * Pp) k a' = star (u a') := fun a' => by
      simp only [u, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hSym : star (Pp a' x) = Pp x a' := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h x) a'
      rw [hSym, mul_comm]
    have hu_norm : vecIP u u = ((1 / 2 : ℝ) : ℂ) := by
      have h1 : vecIP u u = (F.V0 * Pp * F.V0ᴴ) k k := by
        have hEntry : (F.V0 * Pp * F.V0ᴴ) k k = ((F.V0 * Pp) * (Pp * F.V0ᴴ)) k k := by
          have hA : F.V0 * Pp * F.V0ᴴ = (F.V0 * Pp) * (Pp * F.V0ᴴ) := by
            calc F.V0 * Pp * F.V0ᴴ = F.V0 * (Pp * Pp) * F.V0ᴴ := by rw [hPp2]
              _ = (F.V0 * Pp) * (Pp * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
          rw [hA]
        rw [hEntry]
        have hStep1' : ∀ a' : Fin 4, (Pp * F.V0ᴴ) a' k = u a' := fun a' => by
          simp only [u, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp only [Matrix.mul_apply, vecIP, hStep1, hStep1']
      rw [h1]
      rcases hV0P_cases with ⟨hVPp, _⟩ | ⟨hVPp, _⟩
      · rw [hVPp]; simp only [Pp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
          hDiag k, add_zero, smul_eq_mul, mul_one]
      · rw [hVPp]; simp only [Pm, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          hDiag k, sub_zero, smul_eq_mul, mul_one]
    have hWu_norm : vecIP (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) = ((1 / 2 : ℝ) : ℂ) := by
      have hIso : vecIP (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) = vecIP u u := by
        have h : vecIP (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) = star u ⬝ᵥ (F.W * F.Wᴴ).mulVec u := by
          calc vecIP (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u)
              = ∑ a' : Fin 4, (∑ b' : Fin 4, F.W b' a' * star (u b')) *
                  (∑ c' : Fin 4, star (F.W c' a') * u c') := by
                simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
                  star_mul', star_star]
            _ = ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4,
                  F.W b' a' * star (u b') * (star (F.W c' a') * u c') := by
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b' _ => Finset.mul_sum _ _ _
            _ = ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ c' : Fin 4,
                  F.W b' a' * star (u b') * (star (F.W c' a') * u c') :=
                Finset.sum_comm
            _ = ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ a' : Fin 4,
                  star (u b') * (F.W b' a' * star (F.W c' a') * u c') := by
                refine Finset.sum_congr rfl fun b' _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a' _ => by ring
            _ = star u ⬝ᵥ (F.W * F.Wᴴ).mulVec u := by
                simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [h, F.hW_r, Matrix.one_mulVec]; rfl
      rw [hIso, hu_norm]
    obtain ⟨_, _, hIP0⟩ := two_rank1_equal_norm_eq_scalar_P_forces_half_and_orth Pp hPp2 hTrPp
      p0 p1 (1 / 2) hp0 hp1 hpSum (by norm_num) u (F.Wᴴ.mulVec u) hu_norm hWu_norm αk hProjP
    have hEqDiag : (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) k k = vecIP u (F.Wᴴ.mulVec u) := by
      have hStep2 : ∀ a' : Fin 4, ((F.Wᴴ * Pp) * F.V0ᴴ) a' k = (F.Wᴴ.mulVec u) a' := fun a' => by
        simp only [u, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
      have hAssoc : F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ = (F.V0 * Pp) * ((F.Wᴴ * Pp) * F.V0ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hAssoc]
      simp only [Matrix.mul_apply, vecIP, hStep1, hStep2]
    rw [hEqDiag, hIP0]
  -- Apply `nonbipartite_4vertex_no_zero_diag_in_P0` (on `H` if `V0 H V0ᴴ = H`, or on `-H` if `-H`)!
  have hZeroMat : F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ = 0 := by
    rcases hV0P_cases with ⟨hVPp, _⟩ | ⟨hVPp, _⟩
    · refine nonbipartite_4vertex_no_zero_diag_in_P0 H hHerm hDiag hSq hConn a b c hab hbc hca _ ?_ hOrthAll
      calc Pp * (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) * Pp
          = (F.V0 * Pp * F.V0ᴴ) * (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) * (F.V0 * Pp * F.V0ᴴ) := by
              rw [hVPp]
        _ = F.V0 * (Pp * (Pp * F.Wᴴ * Pp) * Pp) * F.V0ᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
                  ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        _ = F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pp Pp, hPp2]
    · have hNegH : (-H).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hHerm.eq]
      have hNegDiag : ∀ i, (-H) i i = 0 := fun i => by simp [hDiag i]
      have hNegSq : (-H) * (-H) = 1 := by simp [hSq]
      have hNegConn : IsConnectedGraph (-H) := fun x y => by
        have hR := hConn x y
        induction hR with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ⟨hstep.1, by simp [hstep.2]⟩
      refine nonbipartite_4vertex_no_zero_diag_in_P0 (-H) hNegH hNegDiag hNegSq hNegConn a b c
        (by simp [hab]) (by simp [hbc]) (by simp [hca]) _ ?_ hOrthAll
      have hPm_eq : (((1 / 2 : ℝ) : ℂ) • (1 + (-H))) = Pm := by
        ext i j; simp only [Pm, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, smul_eq_mul]; ring
      rw [hPm_eq]
      calc Pm * (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) * Pm
          = (F.V0 * Pp * F.V0ᴴ) * (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) * (F.V0 * Pp * F.V0ᴴ) := by
              rw [hVPp]
        _ = F.V0 * (Pp * (Pp * F.Wᴴ * Pp) * Pp) * F.V0ᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
                  ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        _ = F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pp Pp, hPp2]
  -- Contradiction: `Pp * Wᴴ * Pp = 0` contradicts `W` unitary (`(Pp Wᴴ Pp)ᴴ (Pp Wᴴ Pp) = Pp ≠ 0`)!
  have hPpW0 : Pp * F.Wᴴ * Pp = 0 := by
    calc Pp * F.Wᴴ * Pp = F.V0ᴴ * (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) * F.V0 := by
          simp only [Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
          rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      _ = 0 := by rw [hZeroMat, Matrix.mul_zero, Matrix.zero_mul]
  have hPp0 : Pp = 0 := by
    have hWPP : F.Wᴴ * Pp = Pp * F.Wᴴ * Pp := by
      calc F.Wᴴ * Pp = F.Wᴴ * (Pp * Pp) := by rw [hPp2]
        _ = (F.Wᴴ * Pp) * Pp := by rw [Matrix.mul_assoc]
        _ = Pp * F.Wᴴ * Pp := by rw [hW_comm_Pp]
    calc Pp = Pp * (F.W * F.Wᴴ) * Pp := by rw [F.hW_r, Matrix.mul_one, hPp2]
      _ = Pp * F.W * (F.Wᴴ * Pp) := by simp only [Matrix.mul_assoc]
      _ = Pp * F.W * (Pp * F.Wᴴ * Pp) := by rw [hWPP]
      _ = 0 := by rw [hPpW0, Matrix.mul_zero]
  have h00 := congrFun (congrFun hPp0 0) 0
  simp [Pp, hDiag 0] at h00

/-- Flip the sign of `F.Gtilde` (`Gtilde ↦ -Gtilde`) by swapping `u0p ↔ u0m` and negating `(s0, γ0)`. -/
def ActiveSliceForm.flip {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : ActiveSliceForm H g) : ActiveSliceForm H g where
  s0 := fun i => -F.s0 i
  γ0 := -F.γ0
  ρ0 := F.ρ0
  hρ0_pos := F.hρ0_pos
  hγ0_ne := neg_ne_zero.mpr F.hγ0_ne
  hAnti := by
    have hD : Matrix.diagonal (fun i => ((-F.s0 i : ℝ) : ℂ)) =
        -Matrix.diagonal (fun i => (F.s0 i : ℂ)) := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.neg_apply]
      by_cases h : i = j <;> simp [h]
    rw [hD, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, F.hAnti, neg_zero]
  Gtilde := -F.Gtilde
  hGtilde_def := by
    rw [F.hGtilde_def]
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      smul_eq_mul, Complex.ofReal_neg]
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]
  hGtilde_herm := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, F.hGtilde_herm.eq]
  hGtilde_sq := by simp [F.hGtilde_sq]
  V0 := F.V0
  hV0_l := F.hV0_l
  hV0_r := F.hV0_r
  W := F.W
  hW_l := F.hW_l
  hW_r := F.hW_r
  u0p := F.u0m
  u0m := F.u0p
  hu0p := F.hu0m
  hu0m := F.hu0p
  hip_lt := by
    have hSym : vecIP F.u0m F.u0p = star (vecIP F.u0p F.u0m) := by
      simp only [vecIP, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hSym, norm_star]
    exact F.hip_lt
  hBlk0 := fun r => by
    have h1 : (((1 / 2 : ℝ) : ℂ) • (1 + (-F.Gtilde))) = ((1 / 2 : ℝ) : ℂ) • (1 - F.Gtilde) := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        smul_eq_mul]; ring
    have h2 : (((1 / 2 : ℝ) : ℂ) • (1 - (-F.Gtilde))) = ((1 / 2 : ℝ) : ℂ) • (1 + F.Gtilde) := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        smul_eq_mul]; ring
    rw [h1, h2, add_comm]
    exact F.hBlk0 r
  hBlk1 := fun r => by
    have h1 : (((1 / 2 : ℝ) : ℂ) • (1 + (-F.Gtilde))) = ((1 / 2 : ℝ) : ℂ) • (1 - F.Gtilde) := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        smul_eq_mul]; ring
    have h2 : (((1 / 2 : ℝ) : ℂ) • (1 - (-F.Gtilde))) = ((1 / 2 : ℝ) : ℂ) • (1 + F.Gtilde) := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        smul_eq_mul]; ring
    rw [h1, h2, add_comm]
    exact F.hBlk1 r
  hQ1_in_L := by
    rcases F.hQ1_in_L with ⟨d, γ, hEq⟩
    refine ⟨fun i => -d i, -γ, ?_⟩
    rw [Matrix.mul_neg, Matrix.neg_mul, hEq]
    ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]

/-- **Universal 4-Vertex Kill of Structure II + `Wᴴ * H * W = -H` (`structII_anticomm_4vertex_false`):**
Works on EVERY connected 4-vertex zero-diagonal Hermitian involution `H` (bipartite AND non-bipartite!):
If `V0 * H * V0ᴴ = diag(s)` (`s i ∈ {±1}`) and `Wᴴ * H * W = -H`, then for any `k` with `s k = 1`,
`D_k(g) = p0 |u⟩⟨u| + p1 |Wᴴ u⟩⟨Wᴴ u|` has rank `≤ 1` in BOTH `Pp` and `Pm`, contradicting
`universal_4vertex_dual_rank1_forces_rank1_diag` + `active_slice_not_rank1_diag_pop`! -/
theorem structII_anticomm_4vertex_false
    (H : CMatrix (Fin 4) (Fin 4)) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm H g) (hGt : F.Gtilde = H)
    (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hV0 : F.V0 * H * F.V0ᴴ = Matrix.diagonal (fun i => (s i : ℂ)))
    (hW_anti : F.Wᴴ * H * F.W = -H)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let Pp : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + H)
  let Pm : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 - H)
  have hPp_h : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hHerm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_h : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hHerm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hW_swapP : F.Wᴴ * Pp = Pm * F.Wᴴ := by
    have h1 : F.Wᴴ * Pp * F.W = Pm := by
      calc F.Wᴴ * Pp * F.W = ((1 / 2 : ℝ) : ℂ) • (F.Wᴴ * F.W + F.Wᴴ * H * F.W) := by
            simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = Pm := by rw [F.hW_l, hW_anti, ← sub_eq_add_neg]
    calc F.Wᴴ * Pp = F.Wᴴ * Pp * (F.W * F.Wᴴ) := by rw [F.hW_r, Matrix.mul_one]
      _ = (F.Wᴴ * Pp * F.W) * F.Wᴴ := by simp only [Matrix.mul_assoc]
      _ = Pm * F.Wᴴ := by rw [h1]
  -- Pick `k : Fin 4` with `s k = 1` (exists since `∑ s i = Tr(H) = 0`)!
  have hExPos : ∃ k : Fin 4, s k = 1 := by
    have hTr : Matrix.trace (F.V0 * H * F.V0ᴴ) = 0 := by
      rw [Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]; simp [Matrix.trace, hDiag]
    rw [hV0] at hTr
    have hSum0 : ∑ i : Fin 4, s i = 0 := by
      have h1 := congrArg Complex.re hTr
      simpa [Matrix.trace, Complex.re_sum] using h1
    by_contra hAllNeg; push_neg at hAllNeg
    have hNeg : ∀ i : Fin 4, s i = -1 := fun i => (hs i).resolve_left (hAllNeg i)
    simp [hNeg] at hSum0
  obtain ⟨k, hsk⟩ := hExPos
  obtain ⟨dR, cR, hdR_nn, hdR_sum, _, hDk_eq⟩ := activeSliceForm_pop_real_coeffs hHerm hDiag hSq
    hUnit_r F p0 p1 hp0 hp1 hpSum hPop
  obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
  rw [hGt] at hS0_eq hS1_eq
  let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
  let u : Fin 4 → ℂ := Pp.mulVec w
  -- Since `V0 * H * V0ᴴ = diag(s)` and `s k = 1`, `Pm *ᵥ w = 0` and `Pp *ᵥ w = w`!
  have hPmW0 : Pm.mulVec w = 0 := by
    have hVPm : F.V0 * Pm * F.V0ᴴ = Matrix.diagonal (fun i => if s i = 1 then (0 : ℂ) else 1) := by
      calc F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * H * F.V0ᴴ) := by
            simp only [Pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.diagonal (fun i => (s i : ℂ))) := by rw [F.hV0_r, hV0]
        _ = Matrix.diagonal (fun i => if s i = 1 then (0 : ℂ) else 1) := by
            ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
              Matrix.diagonal_apply, smul_eq_mul]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]
              rcases hs i with h1 | hm1
              · rw [if_pos h1, h1]; push_cast; ring
              · have hne : s i ≠ 1 := by linarith
                rw [if_neg hne, hm1]; push_cast; ring
            · simp [hij]
    have hNorm0 : vecIP (Pm.mulVec w) (Pm.mulVec w) = 0 := by
      have h1 : vecIP (Pm.mulVec w) (Pm.mulVec w) = (F.V0 * Pm * F.V0ᴴ) k k := by
        have hEq : F.V0 * Pm * F.V0ᴴ = (F.V0 * Pm) * (Pm * F.V0ᴴ) := by
          calc F.V0 * Pm * F.V0ᴴ = F.V0 * (Pm * Pm) * F.V0ᴴ := by rw [hPm2]
            _ = (F.V0 * Pm) * (Pm * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        rw [hEq]
        have hStep1 : ∀ a' : Fin 4, (F.V0 * Pm) k a' = star (Pm.mulVec w a') := fun a' => by
          simp only [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hSym : star (Pm a' x) = Pm x a' := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h x) a'
          rw [hSym, mul_comm]
        have hStep1' : ∀ a' : Fin 4, (Pm * F.V0ᴴ) a' k = Pm.mulVec w a' := fun a' => by
          simp only [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp only [Matrix.mul_apply, vecIP, hStep1, hStep1']
      rw [h1, hVPm, Matrix.diagonal_apply_eq, if_pos hsk]
    have hRe0 := congrArg Complex.re hNorm0
    have hSum : (vecIP (Pm.mulVec w) (Pm.mulVec w)).re = ∑ i : Fin 4, ‖Pm.mulVec w i‖ ^ 2 := by
      simp only [vecIP, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hSum, Complex.zero_re] at hRe0
    ext i
    have hi : ‖Pm.mulVec w i‖ ^ 2 = 0 :=
      le_antisymm (hRe0 ▸ Finset.single_le_sum (f := fun r : Fin 4 => ‖Pm.mulVec w r‖ ^ 2)
        (fun r _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hkb0l : ∀ v : Fin 4 → ℂ, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by
    ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hkb0r : ∀ v : Fin 4 → ℂ, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by
    ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hS0' : (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
      ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) = ketBra u u := by
    simpa only [u, w, Pp, Pm, hPmW0, hkb0l, hkb0r, smul_zero, add_zero] using hS0_eq
  have hS1' : (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
      ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
      ketBra (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) := by
    simpa only [u, w, Pp, Pm, hPmW0, Matrix.mulVec_zero, hkb0l, hkb0r, smul_zero, add_zero] using hS1_eq
  have hMulKB : ∀ (Q : CMatrix (Fin 4) (Fin 4)) (_hQ : Qᴴ = Q) (x : Fin 4 → ℂ),
      Q * ketBra x x * Q = ketBra (Q.mulVec x) (Q.mulVec x) := by
    intro Q hQ x; ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
      dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    have hQjl : star (Q j l) = Q l j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ l) j
    rw [hQjl]; ring
  have hPpWu : Pp.mulVec (F.Wᴴ.mulVec u) = 0 := by
    calc Pp.mulVec (F.Wᴴ.mulVec u) = (Pp * (F.Wᴴ * Pp)).mulVec w := by
          simp [u, Matrix.mulVec_mulVec]
      _ = (Pp * Pm * F.Wᴴ).mulVec w := by rw [hW_swapP, Matrix.mul_assoc]
      _ = 0 := by rw [hPpPm, Matrix.zero_mul, Matrix.zero_mulVec]
  have hPmWu : Pm.mulVec (F.Wᴴ.mulVec u) = F.Wᴴ.mulVec u := by
    calc Pm.mulVec (F.Wᴴ.mulVec u) = (Pm * (F.Wᴴ * Pp)).mulVec w := by
          simp [u, Matrix.mulVec_mulVec]
      _ = ((Pm * Pm) * F.Wᴴ).mulVec w := by rw [hW_swapP, Matrix.mul_assoc]
      _ = (Pm * F.Wᴴ).mulVec w := by rw [hPm2]
      _ = F.Wᴴ.mulVec u := by rw [← hW_swapP]; simp [u, Matrix.mulVec_mulVec]
  have hRank1P : Pp * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pp =
      ketBra ((Real.sqrt p0 : ℂ) • u) ((Real.sqrt p0 : ℂ) • u) := by
    rw [← hDk_eq k, hS0', hS1']
    have hPu : Pp.mulVec u = u := by simp [u, Matrix.mulVec_mulVec, hPp2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pp hPp_h,
      hPu, hPpWu, hkb0l, smul_zero, add_zero]
    ext i j
    simp only [Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul']
    have hsr : (Real.sqrt p0 : ℂ) * star (Real.sqrt p0 : ℂ) = (p0 : ℂ) := by
      have hs1 : star (Real.sqrt p0 : ℂ) = (Real.sqrt p0 : ℂ) := by simp
      rw [hs1]; exact_mod_cast Real.mul_self_sqrt hp0.le
    calc (p0 : ℂ) * (u i * star (u j))
        = ((Real.sqrt p0 : ℂ) * star (Real.sqrt p0 : ℂ)) * (u i * star (u j)) := by rw [hsr]
      _ = (Real.sqrt p0 : ℂ) * u i * (star (Real.sqrt p0 : ℂ) * star (u j)) := by ring
  have hRank1M : Pm * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pm =
      ketBra ((Real.sqrt p1 : ℂ) • F.Wᴴ.mulVec u) ((Real.sqrt p1 : ℂ) • F.Wᴴ.mulVec u) := by
    rw [← hDk_eq k, hS0', hS1']
    have hPmu : Pm.mulVec u = 0 := by simp [u, Matrix.mulVec_mulVec, hPmPp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pm hPm_h,
      hPmu, hPmWu, hkb0l, smul_zero, zero_add]
    ext i j
    simp only [Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul']
    have hsr : (Real.sqrt p1 : ℂ) * star (Real.sqrt p1 : ℂ) = (p1 : ℂ) := by
      have hs1 : star (Real.sqrt p1 : ℂ) = (Real.sqrt p1 : ℂ) := by simp
      rw [hs1]; exact_mod_cast Real.mul_self_sqrt hp1.le
    calc (p1 : ℂ) * ((F.Wᴴ.mulVec u) i * star ((F.Wᴴ.mulVec u) j))
        = ((Real.sqrt p1 : ℂ) * star (Real.sqrt p1 : ℂ)) * ((F.Wᴴ.mulVec u) i * star ((F.Wᴴ.mulVec u) j)) := by rw [hsr]
      _ = (Real.sqrt p1 : ℂ) * (F.Wᴴ.mulVec u) i * (star (Real.sqrt p1 : ℂ) * star ((F.Wᴴ.mulVec u) j)) := by ring
  obtain ⟨hc0, hdProd⟩ := universal_4vertex_dual_rank1_forces_rank1_diag H hHerm hDiag hSq hConn
    (dR k) (hdR_nn k) (hdR_sum k) (cR k) _ _ hRank1P hRank1M
  have hDk_diag := hDk_eq k
  rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
  exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
    (dR k) (hdR_nn k) (hdR_sum k) hdProd.1 hDk_diag

set_option maxHeartbeats 400000 in
/-- **Non-Bipartite 4-Vertex Possibility `(α)` Structure II + `Wᴴ * H * W = +H` Kill
(`nonbipartite_4vertex_alpha_structII_comm_false`):**
1. Row-Gram `B00 B01ᴴ ∈ L_H` vanishes across `(K_+, K_-)`, so connectivity forces `B00 B01ᴴ` diagonal;
   nonzero `u0p 0 * u0p 1` (or `u0m 0 * u0m 1`) makes `V0 Pp Wᴴ Pp V0ᴴ` (or `Pm`) diagonal, giving
   rank-1 `D_k(g)` at `k ∈ K_+` (or `K_-`), killed by `dual_rank1` + `not_rank1_diag_pop`!
2. Hence `g` is monomial (`u0p 0 * u0p 1 = u0m 0 * u0m 1 = 0`), so
   `(g^2)_{00}ᴴ * (g^2)_{00} = Pp (V0ᴴ Pp V0) Pp + Pm (V0ᴴ Pm V0) Pm ∈ L_H` commutes with `H`,
   forcing `E_+ Pp E_+ = α E_+` and `E_- Pm E_- = β E_-`, so `H i j = 0` inside `K_+` AND inside `K_-`,
   contradicting the triangle `a - b - c - a` by pigeonhole! -/
theorem nonbipartite_4vertex_alpha_structII_comm_false
    (H : CMatrix (Fin 4) (Fin 4)) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (a b c : Fin 4) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (F : ActiveSliceForm H g) (hGt : F.Gtilde = H)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hV0 : F.V0 * H * F.V0ᴴ = Matrix.diagonal (fun i => (s i : ℂ)))
    (hW_comm : F.Wᴴ * H * F.W = H)
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hMatG2 : InStrictB2L H ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let Pp : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + H)
  let Pm : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 - H)
  let Ep : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => if s i = 1 then (1 : ℂ) else 0)
  let Em : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => if s i = 1 then (0 : ℂ) else 1)
  have hPp_h : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hHerm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_h : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hHerm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hVPp : F.V0 * Pp * F.V0ᴴ = Ep := by
    calc F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * H * F.V0ᴴ) := by
          simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 + Matrix.diagonal (fun i => (s i : ℂ))) := by rw [F.hV0_r, hV0]
      _ = Ep := by
          ext i j; simp only [Ep, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
            Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            rcases hs i with h1 | hm1
            · rw [if_pos h1, h1]; push_cast; ring
            · have hne : s i ≠ 1 := by linarith
              rw [if_neg hne, hm1]; push_cast; ring
          · simp [hij]
  have hVPm : F.V0 * Pm * F.V0ᴴ = Em := by
    calc F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * H * F.V0ᴴ) := by
          simp only [Pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.diagonal (fun i => (s i : ℂ))) := by rw [F.hV0_r, hV0]
      _ = Em := by
          ext i j; simp only [Em, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
            Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            rcases hs i with h1 | hm1
            · rw [if_pos h1, h1]; push_cast; ring
            · have hne : s i ≠ 1 := by linarith
              rw [if_neg hne, hm1]; push_cast; ring
          · simp [hij]
  have hW_comm_Pp : F.Wᴴ * Pp = Pp * F.Wᴴ := by
    have h1 : F.Wᴴ * Pp * F.W = Pp := by
      calc F.Wᴴ * Pp * F.W = ((1 / 2 : ℝ) : ℂ) • (F.Wᴴ * F.W + F.Wᴴ * H * F.W) := by
            simp only [Pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = Pp := by rw [F.hW_l, hW_comm]
    calc F.Wᴴ * Pp = F.Wᴴ * Pp * (F.W * F.Wᴴ) := by rw [F.hW_r, Matrix.mul_one]
      _ = (F.Wᴴ * Pp * F.W) * F.Wᴴ := by simp only [Matrix.mul_assoc]
      _ = Pp * F.Wᴴ := by rw [h1]
  have hW_comm_Pm : F.Wᴴ * Pm = Pm * F.Wᴴ := by
    have h1 : F.Wᴴ * Pm * F.W = Pm := by
      calc F.Wᴴ * Pm * F.W = ((1 / 2 : ℝ) : ℂ) • (F.Wᴴ * F.W - F.Wᴴ * H * F.W) := by
            simp only [Pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = Pm := by rw [F.hW_l, hW_comm]
    calc F.Wᴴ * Pm = F.Wᴴ * Pm * (F.W * F.Wᴴ) := by rw [F.hW_r, Matrix.mul_one]
      _ = (F.Wᴴ * Pm * F.W) * F.Wᴴ := by simp only [Matrix.mul_assoc]
      _ = Pm * F.Wᴴ := by rw [h1]
  have hPpWPm : Pp * F.Wᴴ * Pm = 0 := by
    rw [← hW_comm_Pp, Matrix.mul_assoc, hPpPm, Matrix.mul_zero]
  have hPmWPp : Pm * F.Wᴴ * Pp = 0 := by
    rw [← hW_comm_Pm, Matrix.mul_assoc, hPmPp, Matrix.mul_zero]
  have hV_W_Pp : F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ = Ep * (F.V0 * F.Wᴴ * F.V0ᴴ) * Ep := by
    rw [← hVPp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
        ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
  have hV_W_Pm : F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ = Em * (F.V0 * F.Wᴴ * F.V0ᴴ) * Em := by
    rw [← hVPm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
        ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
  -- `K_+` and `K_-` are both nonempty (since `∑ s i = Tr(H) = 0`), so connectivity yields a cross-edge!
  have hSumS0 : ∑ i : Fin 4, s i = 0 := by
    have hTr : Matrix.trace (F.V0 * H * F.V0ᴴ) = 0 := by
      rw [Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]; simp [Matrix.trace, hDiag]
    rw [hV0] at hTr
    have h1 := congrArg Complex.re hTr
    simpa [Matrix.trace, Complex.re_sum] using h1
  have hExPos : ∃ i : Fin 4, s i = 1 := by
    by_contra hAll; push_neg at hAll
    have hNeg : ∀ i, s i = -1 := fun i => (hs i).resolve_left (hAll i)
    simp [hNeg] at hSumS0
  have hExNeg : ∃ i : Fin 4, s i = -1 := by
    by_contra hAll; push_neg at hAll
    have hPos : ∀ i, s i = 1 := fun i => (hs i).resolve_right (hAll i)
    simp [hPos] at hSumS0
  have hCrossEdge : ∃ u v : Fin 4, s u = 1 ∧ s v = -1 ∧ H u v ≠ 0 := by
    obtain ⟨u0, hu0⟩ := hExPos
    obtain ⟨v0, hv0⟩ := hExNeg
    have hPath := hConn u0 v0
    have hFind : ∀ (y : Fin 4), Relation.ReflTransGen (fun x z => x ≠ z ∧ H x z ≠ 0) u0 y →
        s y = -1 → ∃ u v : Fin 4, s u = 1 ∧ s v = -1 ∧ H u v ≠ 0 := by
      intro y hp
      induction hp with
      | refl => intro hNeg; linarith
      | @tail x z _ hstep ih =>
        intro hyNeg
        rcases hs x with hxP | hxN
        · exact ⟨x, z, hxP, hyNeg, hstep.2⟩
        · exact ih hxN
    exact hFind v0 hPath hv0
  -- Step 1: `B00 B01ᴴ` is diagonal!
  obtain ⟨_, hRow01, _⟩ := activeSliceForm_row_grams F
  rw [hGt] at hRow01
  have hRow01_simp : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (Ep * (F.V0 * F.Wᴴ * F.V0ᴴ) * Ep) +
      (-(F.u0m 0 * F.u0m 1)) • (Em * (F.V0 * F.Wᴴ * F.V0ᴴ) * Em) := by
    have h1 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
        F.V0 * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
                (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * F.V0ᴴ := by
      simpa only [Pp, Pm, hPpWPm, hPmWPp, smul_zero, add_zero] using hRow01
    rw [h1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hV_W_Pp, hV_W_Pm]
  rcases hRow01_L with ⟨dR0, γR0, hR0_eq⟩
  have hγR0 : γR0 = 0 := by
    obtain ⟨u, v, hu, hv, huv⟩ := hCrossEdge
    have hne : u ≠ v := fun he => by rw [he] at hu; linarith
    have hEntry := congrFun (congrFun (hRow01_simp.symm.trans hR0_eq) u) v
    have hEp_v : ∀ r, (Ep * (F.V0 * F.Wᴴ * F.V0ᴴ) * Ep) r v = 0 := fun r => by
      have hv1 : s v ≠ 1 := by linarith
      simp [Ep, Matrix.mul_diagonal, hv1]
    have hEm_u : ∀ r, (Em * (F.V0 * F.Wᴴ * F.V0ᴴ) * Em) u r = 0 := fun r => by
      simp [Em, Matrix.diagonal_mul, hu]
    simp only [Matrix.add_apply, Matrix.smul_apply, hEp_v u, hEm_u v,
      Matrix.diagonal_apply, if_neg hne, zero_add, smul_eq_mul, mul_zero] at hEntry
    exact (mul_eq_zero.mp hEntry.symm).resolve_right huv
  have hRow01_diag : gBlk g 0 0 * (gBlk g 0 1)ᴴ = Matrix.diagonal dR0 := by
    rw [hR0_eq, hγR0, zero_smul, add_zero]
  -- Step 2: Prove `u0p 0 * u0p 1 = 0 ∧ u0m 0 * u0m 1 = 0` via rank-1 POP kill!
  obtain ⟨dR, cR, hdR_nn, hdR_sum, _, hDk_eq⟩ := activeSliceForm_pop_real_coeffs hHerm hDiag hSq
    hUnit_r F p0 p1 hp0 hp1 hpSum hPop
  have hMulKB : ∀ (Q : CMatrix (Fin 4) (Fin 4)) (_hQ : Qᴴ = Q) (x : Fin 4 → ℂ),
      Q * ketBra x x * Q = ketBra (Q.mulVec x) (Q.mulVec x) := by
    intro Q hQ x; ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
      dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    have hQjl : star (Q j l) = Q l j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ l) j
    rw [hQjl]; ring
  have hkb0l : ∀ v : Fin 4 → ℂ, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by
    ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hkb0r : ∀ v : Fin 4 → ℂ, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by
    ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hu0p_prod : F.u0p 0 * F.u0p 1 = 0 := by
    by_contra hne
    obtain ⟨k, hsk⟩ := hExPos
    -- `Ep * (V0 Wᴴ V0ᴴ) * Ep` is diagonal!
    have hDiagP : Ep * (F.V0 * F.Wᴴ * F.V0ᴴ) * Ep =
        (-(F.u0p 0 * F.u0p 1))⁻¹ • (Ep * Matrix.diagonal dR0 * Ep) := by
      have h1 := congrArg (fun M => Ep * M * Ep) (hRow01_simp.symm.trans hRow01_diag)
      have hEp2 : Ep * Ep = Ep := by
        ext i j; simp only [Ep, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte]; split_ifs <;> simp
        · simp [h]
      have hEpEm : Ep * Em = 0 := by
        ext i j; simp only [Ep, Em, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte]; split_ifs <;> simp
        · simp [h]
      have h1' : (-(F.u0p 0 * F.u0p 1)) • (Ep * (F.V0 * F.Wᴴ * F.V0ᴴ) * Ep) =
          Ep * Matrix.diagonal dR0 * Ep := by
        simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Ep Ep, hEp2, ← Matrix.mul_assoc Ep Em, hEpEm, Matrix.zero_mul,
          smul_zero, add_zero] using h1
      have h2 := congrArg (fun M => (-(F.u0p 0 * F.u0p 1))⁻¹ • M) h1'
      simpa only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul] using h2
    -- At `k` (`s k = 1`): `Pm *ᵥ w = 0`, `Pp *ᵥ w = w`, AND `Wᴴ *ᵥ w = lam_k • w`!
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    let u : Fin 4 → ℂ := Pp.mulVec w
    have hPmW0 : Pm.mulVec w = 0 := by
      have hNorm0 : vecIP (Pm.mulVec w) (Pm.mulVec w) = 0 := by
        have h1 : vecIP (Pm.mulVec w) (Pm.mulVec w) = (F.V0 * Pm * F.V0ᴴ) k k := by
          have hEq : F.V0 * Pm * F.V0ᴴ = (F.V0 * Pm) * (Pm * F.V0ᴴ) := by
            calc F.V0 * Pm * F.V0ᴴ = F.V0 * (Pm * Pm) * F.V0ᴴ := by rw [hPm2]
              _ = (F.V0 * Pm) * (Pm * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
          rw [hEq]
          have hStep1 : ∀ a' : Fin 4, (F.V0 * Pm) k a' = star (Pm.mulVec w a') := fun a' => by
            simp only [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hSym : star (Pm a' x) = Pm x a' := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h x) a'
            rw [hSym, mul_comm]
          have hStep1' : ∀ a' : Fin 4, (Pm * F.V0ᴴ) a' k = Pm.mulVec w a' := fun a' => by
            simp only [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp only [Matrix.mul_apply, vecIP, hStep1, hStep1']
        rw [h1, hVPm]; simp [Em, hsk]
      have hRe0 := congrArg Complex.re hNorm0
      have hSum : (vecIP (Pm.mulVec w) (Pm.mulVec w)).re = ∑ i : Fin 4, ‖Pm.mulVec w i‖ ^ 2 := by
        simp only [vecIP, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hSum, Complex.zero_re] at hRe0
      ext i
      have hi : ‖Pm.mulVec w i‖ ^ 2 = 0 :=
        le_antisymm (hRe0 ▸ Finset.single_le_sum (f := fun r : Fin 4 => ‖Pm.mulVec w r‖ ^ 2)
          (fun r _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hWu_col : ∃ μ : ℂ, F.Wᴴ.mulVec u = μ • u ∧ star μ * μ = 1 := by
      let μ : ℂ := (-(F.u0p 0 * F.u0p 1))⁻¹ * dR0 k
      have hMulE : F.Wᴴ.mulVec u = μ • u := by
        have hVeq : F.V0.mulVec (F.Wᴴ.mulVec u) = μ • F.V0.mulVec u := by
          have hL : F.V0.mulVec (F.Wᴴ.mulVec u) =
              ((F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ).mulVec (fun j => if j = k then 1 else 0)) := by
            have hwV : w = F.V0ᴴ.mulVec (fun j => if j = k then 1 else 0) := by
              ext m; simp [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
            have hWPP : F.Wᴴ * Pp = Pp * F.Wᴴ * Pp := by
              calc F.Wᴴ * Pp = F.Wᴴ * (Pp * Pp) := by rw [hPp2]
                _ = (F.Wᴴ * Pp) * Pp := by rw [Matrix.mul_assoc]
                _ = Pp * F.Wᴴ * Pp := by rw [hW_comm_Pp]
            calc F.V0.mulVec (F.Wᴴ.mulVec u)
                = (F.V0 * (F.Wᴴ * Pp)).mulVec w := by simp [u, Matrix.mulVec_mulVec]
              _ = (F.V0 * (Pp * F.Wᴴ * Pp)).mulVec (F.V0ᴴ.mulVec (fun j => if j = k then 1 else 0)) := by
                    rw [hWPP, hwV]
              _ = (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ).mulVec (fun j => if j = k then 1 else 0) := by
                    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          have hR : F.V0.mulVec u = (fun j => if j = k then 1 else 0) := by
            have hwV : w = F.V0ᴴ.mulVec (fun j => if j = k then 1 else 0) := by
              ext m; simp [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
            calc F.V0.mulVec u = (F.V0 * Pp).mulVec w := by simp [u, Matrix.mulVec_mulVec]
              _ = (F.V0 * Pp * F.V0ᴴ).mulVec (fun j => if j = k then 1 else 0) := by
                    rw [hwV, Matrix.mulVec_mulVec]
              _ = Ep.mulVec (fun j => if j = k then 1 else 0) := by rw [hVPp]
              _ = (fun j => if j = k then 1 else 0) := by
                  ext j; simp [Ep, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
                  by_cases hjk : j = k
                  · subst hjk; simp [hsk]
                  · simp [hjk]
          rw [hL, hR, hV_W_Pp, hDiagP]
          ext j
          by_cases hjk : j = k
          · subst hjk; simp [Ep, hsk, μ, Matrix.mulVec, dotProduct]
          · simp [Ep, hjk, Matrix.mulVec, dotProduct]
        calc F.Wᴴ.mulVec u = (F.V0ᴴ * F.V0).mulVec (F.Wᴴ.mulVec u) := by rw [F.hV0_l, Matrix.one_mulVec]
          _ = F.V0ᴴ.mulVec (F.V0.mulVec (F.Wᴴ.mulVec u)) := by rw [← Matrix.mulVec_mulVec]
          _ = F.V0ᴴ.mulVec (μ • F.V0.mulVec u) := by rw [hVeq]
          _ = μ • (F.V0ᴴ * F.V0).mulVec u := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          _ = μ • u := by rw [F.hV0_l, Matrix.one_mulVec]
      -- Norm `star μ * μ = 1` from `‖F.Wᴴ *ᵥ u‖^2 = ‖u‖^2 = 1`:
      have huNorm : vecIP u u = 1 := by
        have h1 : vecIP u u = (F.V0 * Pp * F.V0ᴴ) k k := by
          have hEq : F.V0 * Pp * F.V0ᴴ = (F.V0 * Pp) * (Pp * F.V0ᴴ) := by
            calc F.V0 * Pp * F.V0ᴴ = F.V0 * (Pp * Pp) * F.V0ᴴ := by rw [hPp2]
              _ = (F.V0 * Pp) * (Pp * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
          rw [hEq]
          have hStep1 : ∀ a' : Fin 4, (F.V0 * Pp) k a' = star (u a') := fun a' => by
            simp only [u, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hSym : star (Pp a' x) = Pp x a' := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h x) a'
            rw [hSym, mul_comm]
          have hStep1' : ∀ a' : Fin 4, (Pp * F.V0ᴴ) a' k = u a' := fun a' => by
            simp only [u, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp only [Matrix.mul_apply, vecIP, hStep1, hStep1']
        rw [h1, hVPp]; simp [Ep, hsk]
      have hIso : vecIP (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) = vecIP u u := by
        have h : vecIP (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u) = star u ⬝ᵥ (F.W * F.Wᴴ).mulVec u := by
          calc vecIP (F.Wᴴ.mulVec u) (F.Wᴴ.mulVec u)
              = ∑ a' : Fin 4, (∑ b' : Fin 4, F.W b' a' * star (u b')) *
                  (∑ c' : Fin 4, star (F.W c' a') * u c') := by
                simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
                  star_mul', star_star]
            _ = ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4,
                  F.W b' a' * star (u b') * (star (F.W c' a') * u c') := by
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b' _ => Finset.mul_sum _ _ _
            _ = ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ c' : Fin 4,
                  F.W b' a' * star (u b') * (star (F.W c' a') * u c') :=
                Finset.sum_comm
            _ = ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ a' : Fin 4,
                  star (u b') * (F.W b' a' * star (F.W c' a') * u c') := by
                refine Finset.sum_congr rfl fun b' _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a' _ => by ring
            _ = star u ⬝ᵥ (F.W * F.Wᴴ).mulVec u := by
                simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [h, F.hW_r, Matrix.one_mulVec]; rfl
      have hμ2 : star μ * μ = 1 := by
        have h1 : vecIP (μ • u) (μ • u) = (star μ * μ) * vecIP u u := by
          simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [← hMulE, hIso, huNorm, mul_one] at h1
        exact h1.symm
      exact ⟨μ, hMulE, hμ2⟩
    obtain ⟨μ, hWu, hμ2⟩ := hWu_col
    obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0_eq hS1_eq
    have hS0' : (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
        ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) = ketBra u u := by
      simpa only [u, w, Pp, Pm, hPmW0, hkb0l, hkb0r, smul_zero, add_zero] using hS0_eq
    have hS1' : (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
        ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) = ketBra u u := by
      have h1 : (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
          ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
          ketBra (μ • u) (μ • u) := by
        simpa only [u, w, Pp, Pm, hPmW0, Matrix.mulVec_zero, hkb0l, hkb0r, smul_zero, add_zero, hWu] using hS1_eq
      rw [h1]; ext i j
      simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
      calc μ * u i * (star μ * star (u j)) = (star μ * μ) * (u i * star (u j)) := by ring
        _ = u i * star (u j) := by rw [hμ2, one_mul]
    have hDk_uu : Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H = ketBra u u := by
      rw [← hDk_eq k, hS0', hS1', ← add_smul]
      have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      rw [hSumC, one_smul]
    have hRank1P : Pp * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pp = ketBra u u := by
      rw [hDk_uu, hMulKB Pp hPp_h]; simp [u, Matrix.mulVec_mulVec, hPp2]
    have hRank1M : Pm * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pm = ketBra 0 0 := by
      rw [hDk_uu, hMulKB Pm hPm_h]; simp [u, Matrix.mulVec_mulVec, hPmPp]
    obtain ⟨hc0, hdProd⟩ := universal_4vertex_dual_rank1_forces_rank1_diag H hHerm hDiag hSq hConn
      (dR k) (hdR_nn k) (hdR_sum k) (cR k) u 0 hRank1P hRank1M
    have hDk_diag := hDk_eq k
    rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd.1 hDk_diag
  have hu0m_prod : F.u0m 0 * F.u0m 1 = 0 := by
    by_contra hne
    obtain ⟨k, hsk⟩ := hExNeg
    have hsk1 : s k ≠ 1 := by linarith
    have hDiagM : Em * (F.V0 * F.Wᴴ * F.V0ᴴ) * Em =
        (-(F.u0m 0 * F.u0m 1))⁻¹ • (Em * Matrix.diagonal dR0 * Em) := by
      have h1 := congrArg (fun M => Em * M * Em) (hRow01_simp.symm.trans hRow01_diag)
      have hEm2 : Em * Em = Em := by
        ext i j; simp only [Em, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte]; split_ifs <;> simp
        · simp [h]
      have hEmEp : Em * Ep = 0 := by
        ext i j; simp only [Ep, Em, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte]; split_ifs <;> simp
        · simp [h]
      have h1' : (-(F.u0m 0 * F.u0m 1)) • (Em * (F.V0 * F.Wᴴ * F.V0ᴴ) * Em) =
          Em * Matrix.diagonal dR0 * Em := by
        simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Em Em, hEm2, ← Matrix.mul_assoc Em Ep, hEmEp, Matrix.zero_mul,
          smul_zero, zero_add] using h1
      have h2 := congrArg (fun M => (-(F.u0m 0 * F.u0m 1))⁻¹ • M) h1'
      simpa only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul] using h2
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    let z : Fin 4 → ℂ := Pm.mulVec w
    have hPpW0 : Pp.mulVec w = 0 := by
      have hNorm0 : vecIP (Pp.mulVec w) (Pp.mulVec w) = 0 := by
        have h1 : vecIP (Pp.mulVec w) (Pp.mulVec w) = (F.V0 * Pp * F.V0ᴴ) k k := by
          have hEq : F.V0 * Pp * F.V0ᴴ = (F.V0 * Pp) * (Pp * F.V0ᴴ) := by
            calc F.V0 * Pp * F.V0ᴴ = F.V0 * (Pp * Pp) * F.V0ᴴ := by rw [hPp2]
              _ = (F.V0 * Pp) * (Pp * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
          rw [hEq]
          have hStep1 : ∀ a' : Fin 4, (F.V0 * Pp) k a' = star (Pp.mulVec w a') := fun a' => by
            simp only [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hSym : star (Pp a' x) = Pp x a' := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h x) a'
            rw [hSym, mul_comm]
          have hStep1' : ∀ a' : Fin 4, (Pp * F.V0ᴴ) a' k = Pp.mulVec w a' := fun a' => by
            simp only [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp only [Matrix.mul_apply, vecIP, hStep1, hStep1']
        rw [h1, hVPp]; simp [Ep, hsk1]
      have hRe0 := congrArg Complex.re hNorm0
      have hSum : (vecIP (Pp.mulVec w) (Pp.mulVec w)).re = ∑ i : Fin 4, ‖Pp.mulVec w i‖ ^ 2 := by
        simp only [vecIP, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hSum, Complex.zero_re] at hRe0
      ext i
      have hi : ‖Pp.mulVec w i‖ ^ 2 = 0 :=
        le_antisymm (hRe0 ▸ Finset.single_le_sum (f := fun r : Fin 4 => ‖Pp.mulVec w r‖ ^ 2)
          (fun r _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hWz_col : ∃ μ : ℂ, F.Wᴴ.mulVec z = μ • z ∧ star μ * μ = 1 := by
      let μ : ℂ := (-(F.u0m 0 * F.u0m 1))⁻¹ * dR0 k
      have hMulE : F.Wᴴ.mulVec z = μ • z := by
        have hVeq : F.V0.mulVec (F.Wᴴ.mulVec z) = μ • F.V0.mulVec z := by
          have hL : F.V0.mulVec (F.Wᴴ.mulVec z) =
              ((F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ).mulVec (fun j => if j = k then 1 else 0)) := by
            have hwV : w = F.V0ᴴ.mulVec (fun j => if j = k then 1 else 0) := by
              ext m; simp [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
            have hWMM : F.Wᴴ * Pm = Pm * F.Wᴴ * Pm := by
              calc F.Wᴴ * Pm = F.Wᴴ * (Pm * Pm) := by rw [hPm2]
                _ = (F.Wᴴ * Pm) * Pm := by rw [Matrix.mul_assoc]
                _ = Pm * F.Wᴴ * Pm := by rw [hW_comm_Pm]
            calc F.V0.mulVec (F.Wᴴ.mulVec z)
                = (F.V0 * (F.Wᴴ * Pm)).mulVec w := by simp [z, Matrix.mulVec_mulVec]
              _ = (F.V0 * (Pm * F.Wᴴ * Pm)).mulVec (F.V0ᴴ.mulVec (fun j => if j = k then 1 else 0)) := by
                    rw [hWMM, hwV]
              _ = (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ).mulVec (fun j => if j = k then 1 else 0) := by
                    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          have hR : F.V0.mulVec z = (fun j => if j = k then 1 else 0) := by
            have hwV : w = F.V0ᴴ.mulVec (fun j => if j = k then 1 else 0) := by
              ext m; simp [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
            calc F.V0.mulVec z = (F.V0 * Pm).mulVec w := by simp [z, Matrix.mulVec_mulVec]
              _ = (F.V0 * Pm * F.V0ᴴ).mulVec (fun j => if j = k then 1 else 0) := by
                    rw [hwV, Matrix.mulVec_mulVec]
              _ = Em.mulVec (fun j => if j = k then 1 else 0) := by rw [hVPm]
              _ = (fun j => if j = k then 1 else 0) := by
                  ext j; simp [Em, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
                  by_cases hjk : j = k
                  · subst hjk; simp [hsk1]
                  · simp [hjk]
          rw [hL, hR, hV_W_Pm, hDiagM]
          ext j
          by_cases hjk : j = k
          · subst hjk; simp [Em, hsk1, μ, Matrix.mulVec, dotProduct]
          · simp [Em, hjk, Matrix.mulVec, dotProduct]
        calc F.Wᴴ.mulVec z = (F.V0ᴴ * F.V0).mulVec (F.Wᴴ.mulVec z) := by rw [F.hV0_l, Matrix.one_mulVec]
          _ = F.V0ᴴ.mulVec (F.V0.mulVec (F.Wᴴ.mulVec z)) := by rw [← Matrix.mulVec_mulVec]
          _ = F.V0ᴴ.mulVec (μ • F.V0.mulVec z) := by rw [hVeq]
          _ = μ • (F.V0ᴴ * F.V0).mulVec z := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          _ = μ • z := by rw [F.hV0_l, Matrix.one_mulVec]
      have hzNorm : vecIP z z = 1 := by
        have h1 : vecIP z z = (F.V0 * Pm * F.V0ᴴ) k k := by
          have hEq : F.V0 * Pm * F.V0ᴴ = (F.V0 * Pm) * (Pm * F.V0ᴴ) := by
            calc F.V0 * Pm * F.V0ᴴ = F.V0 * (Pm * Pm) * F.V0ᴴ := by rw [hPm2]
              _ = (F.V0 * Pm) * (Pm * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
          rw [hEq]
          have hStep1 : ∀ a' : Fin 4, (F.V0 * Pm) k a' = star (z a') := fun a' => by
            simp only [z, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hSym : star (Pm a' x) = Pm x a' := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h x) a'
            rw [hSym, mul_comm]
          have hStep1' : ∀ a' : Fin 4, (Pm * F.V0ᴴ) a' k = z a' := fun a' => by
            simp only [z, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp only [Matrix.mul_apply, vecIP, hStep1, hStep1']
        rw [h1, hVPm]; simp [Em, hsk1]
      have hIso : vecIP (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec z) = vecIP z z := by
        have h : vecIP (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec z) = star z ⬝ᵥ (F.W * F.Wᴴ).mulVec z := by
          calc vecIP (F.Wᴴ.mulVec z) (F.Wᴴ.mulVec z)
              = ∑ a' : Fin 4, (∑ b' : Fin 4, F.W b' a' * star (z b')) *
                  (∑ c' : Fin 4, star (F.W c' a') * z c') := by
                simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
                  star_mul', star_star]
            _ = ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4,
                  F.W b' a' * star (z b') * (star (F.W c' a') * z c') := by
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b' _ => Finset.mul_sum _ _ _
            _ = ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ c' : Fin 4,
                  F.W b' a' * star (z b') * (star (F.W c' a') * z c') :=
                Finset.sum_comm
            _ = ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ a' : Fin 4,
                  star (z b') * (F.W b' a' * star (F.W c' a') * z c') := by
                refine Finset.sum_congr rfl fun b' _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a' _ => by ring
            _ = star z ⬝ᵥ (F.W * F.Wᴴ).mulVec z := by
                simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [h, F.hW_r, Matrix.one_mulVec]; rfl
      have hμ2 : star μ * μ = 1 := by
        have h1 : vecIP (μ • z) (μ • z) = (star μ * μ) * vecIP z z := by
          simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [← hMulE, hIso, hzNorm, mul_one] at h1
        exact h1.symm
      exact ⟨μ, hMulE, hμ2⟩
    obtain ⟨μ, hWz, hμ2⟩ := hWz_col
    obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0_eq hS1_eq
    have hS0' : (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
        ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) = ketBra z z := by
      simpa only [z, w, Pp, Pm, hPpW0, hkb0l, hkb0r, smul_zero, zero_add, add_zero] using hS0_eq
    have hS1' : (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
        ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) = ketBra z z := by
      have h1 : (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
          ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
          ketBra (μ • z) (μ • z) := by
        simpa only [z, w, Pp, Pm, hPpW0, Matrix.mulVec_zero, hkb0l, hkb0r, smul_zero, zero_add, add_zero, hWz] using hS1_eq
      rw [h1]; ext i j
      simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
      calc μ * z i * (star μ * star (z j)) = (star μ * μ) * (z i * star (z j)) := by ring
        _ = z i * star (z j) := by rw [hμ2, one_mul]
    have hDk_zz : Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H = ketBra z z := by
      rw [← hDk_eq k, hS0', hS1', ← add_smul]
      have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      rw [hSumC, one_smul]
    have hRank1P : Pp * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pp = ketBra 0 0 := by
      rw [hDk_zz, hMulKB Pp hPp_h]; simp [z, Matrix.mulVec_mulVec, hPpPm]
    have hRank1M : Pm * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pm = ketBra z z := by
      rw [hDk_zz, hMulKB Pm hPm_h]; simp [z, Matrix.mulVec_mulVec, hPm2]
    obtain ⟨hc0, hdProd⟩ := universal_4vertex_dual_rank1_forces_rank1_diag H hHerm hDiag hSq hConn
      (dR k) (hdR_nn k) (hdR_sum k) (cR k) 0 z hRank1P hRank1M
    have hDk_diag := hDk_eq k
    rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd.1 hDk_diag
  -- Step 3: Monomial `(g^2)_{00}ᴴ * (g^2)_{00} = Pp (V0ᴴ Pp V0) Pp + Pm (V0ᴴ Pm V0) Pm`!
  have hG2_00 : gBlk (g * g) 0 0 = gBlk g 0 0 * gBlk g 0 0 + gBlk g 0 1 * gBlk g 1 0 := by
    ext i j
    simp only [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.add_apply]
  have hG2_gram : (gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0 =
      Pp * (F.V0ᴴ * Pp * F.V0) * Pp + Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by
    have huR : ∀ u : Qubit → ℂ, vecIP u u = 1 → ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := fun u hu => by
      have h := congrArg Complex.re hu
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
      have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rwa [hr, hr] at h
    have hW_Pm_W : F.Wᴴ * Pm * F.W = Pm := by
      calc F.Wᴴ * Pm * F.W = (Pm * F.Wᴴ) * F.W := by rw [hW_comm_Pm]
        _ = Pm := by rw [Matrix.mul_assoc, F.hW_l, Matrix.mul_one]
    have hW_Pp_W : F.Wᴴ * Pp * F.W = Pp := by
      calc F.Wᴴ * Pp * F.W = (Pp * F.Wᴴ) * F.W := by rw [hW_comm_Pp]
        _ = Pp := by rw [Matrix.mul_assoc, F.hW_l, Matrix.mul_one]
    have hB00 := F.hBlk0 0; have hB10 := F.hBlk0 1; have hB01 := F.hBlk1 0
    rw [hGt] at hB00 hB10 hB01
    rcases mul_eq_zero.mp hu0p_prod with hp0z | hp1z
    · rcases mul_eq_zero.mp hu0m_prod with hm0z | hm1z
      · exact absurd (by simp [hp0z, hm0z]) hAlpha
      · have hp1 : star (F.u0p 1) * F.u0p 1 = 1 := by
          simpa [vecIP, Fin.sum_univ_two, hp0z] using F.hu0p
        have hm0 : star (F.u0m 0) * F.u0m 0 = 1 := by
          simpa [vecIP, Fin.sum_univ_two, hm1z] using F.hu0m
        have h00 : gBlk g 0 0 = F.u0m 0 • (F.V0 * Pm) := by
          change gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) at hB00
          simpa [hp0z] using hB00
        have h10 : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) := by
          change gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) at hB10
          simpa [hm1z] using hB10
        have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) := by
          change gBlk g 0 1 = orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) +
            orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W) at hB01
          simpa [orthQubitVec, hm1z] using hB01
        have hProd : gBlk (g * g) 0 0 =
            (F.u0m 0 * F.u0m 0) • (F.V0 * Pm * F.V0 * Pm) +
            (-1 : ℂ) • (F.V0 * Pp * F.W * F.V0 * Pp) := by
          rw [hG2_00, h00, h10, h01]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          have hNeg : F.u0p 1 * -(star (F.u0p 1)) = -1 := by
            rw [mul_neg, mul_comm, hp1]
          simp only [hNeg]
        rw [hProd]
        simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul]
        have hAdjM : (F.V0 * Pm * F.V0 * Pm)ᴴ = Pm * F.V0ᴴ * Pm * F.V0ᴴ := by
          simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
        have hAdjP : (F.V0 * Pp * F.W * F.V0 * Pp)ᴴ = Pp * F.V0ᴴ * F.Wᴴ * Pp * F.V0ᴴ := by
          simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
        rw [hAdjM, hAdjP]
        have hMM : (Pm * F.V0ᴴ * Pm * F.V0ᴴ) * (F.V0 * Pm * F.V0 * Pm) = Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by
          calc (Pm * F.V0ᴴ * Pm * F.V0ᴴ) * (F.V0 * Pm * F.V0 * Pm)
              = Pm * F.V0ᴴ * Pm * (F.V0ᴴ * F.V0) * Pm * F.V0 * Pm := by simp only [Matrix.mul_assoc]
            _ = Pm * F.V0ᴴ * (Pm * Pm) * F.V0 * Pm := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by rw [hPm2]; simp only [Matrix.mul_assoc]
        have hPP : (Pp * F.V0ᴴ * F.Wᴴ * Pp * F.V0ᴴ) * (F.V0 * Pp * F.W * F.V0 * Pp) = Pp * (F.V0ᴴ * Pp * F.V0) * Pp := by
          calc (Pp * F.V0ᴴ * F.Wᴴ * Pp * F.V0ᴴ) * (F.V0 * Pp * F.W * F.V0 * Pp)
              = Pp * F.V0ᴴ * F.Wᴴ * Pp * (F.V0ᴴ * F.V0) * Pp * F.W * F.V0 * Pp := by simp only [Matrix.mul_assoc]
            _ = Pp * F.V0ᴴ * (F.Wᴴ * (Pp * Pp) * F.W) * F.V0 * Pp := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Pp * (F.V0ᴴ * Pp * F.V0) * Pp := by rw [hPp2, hW_Pp_W]; simp only [Matrix.mul_assoc]
        have hMP : (Pm * F.V0ᴴ * Pm * F.V0ᴴ) * (F.V0 * Pp * F.W * F.V0 * Pp) = 0 := by
          calc (Pm * F.V0ᴴ * Pm * F.V0ᴴ) * (F.V0 * Pp * F.W * F.V0 * Pp)
              = Pm * F.V0ᴴ * Pm * (F.V0ᴴ * F.V0) * Pp * F.W * F.V0 * Pp := by simp only [Matrix.mul_assoc]
            _ = Pm * F.V0ᴴ * (Pm * Pp) * F.W * F.V0 * Pp := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPmPp, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        have hPM : (Pp * F.V0ᴴ * F.Wᴴ * Pp * F.V0ᴴ) * (F.V0 * Pm * F.V0 * Pm) = 0 := by
          calc (Pp * F.V0ᴴ * F.Wᴴ * Pp * F.V0ᴴ) * (F.V0 * Pm * F.V0 * Pm)
              = Pp * F.V0ᴴ * F.Wᴴ * Pp * (F.V0ᴴ * F.V0) * Pm * F.V0 * Pm := by simp only [Matrix.mul_assoc]
            _ = Pp * F.V0ᴴ * F.Wᴴ * (Pp * Pm) * F.V0 * Pm := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPpPm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [hMM, hPP, hMP, hPM, smul_zero, smul_zero, add_zero, zero_add]
        have hc1' : (F.u0m 0 * F.u0m 0) * star (F.u0m 0 * F.u0m 0) = 1 := by
          rw [star_mul']; calc (F.u0m 0 * F.u0m 0) * (star (F.u0m 0) * star (F.u0m 0))
              = (star (F.u0m 0) * F.u0m 0) * (star (F.u0m 0) * F.u0m 0) := by ring
            _ = 1 := by rw [hm0, mul_one]
        have hc2' : (-1 : ℂ) * star (-1 : ℂ) = 1 := by simp
        simp only [smul_smul, hc1', hc2', one_smul, add_comm]
    · rcases mul_eq_zero.mp hu0m_prod with hm0z | hm1z
      · have hp0' : star (F.u0p 0) * F.u0p 0 = 1 := by
          simpa [vecIP, Fin.sum_univ_two, hp1z] using F.hu0p
        have hm1' : star (F.u0m 1) * F.u0m 1 = 1 := by
          simpa [vecIP, Fin.sum_univ_two, hm0z] using F.hu0m
        have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) := by
          change gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) at hB00
          simpa [hm0z] using hB00
        have h10 : gBlk g 1 0 = F.u0m 1 • (F.V0 * Pm) := by
          change gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) at hB10
          simpa [hp1z] using hB10
        have h01 : gBlk g 0 1 = (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
          change gBlk g 0 1 = orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) +
            orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W) at hB01
          simpa [orthQubitVec, hp1z] using hB01
        have hProd : gBlk (g * g) 0 0 =
            (F.u0p 0 * F.u0p 0) • (F.V0 * Pp * F.V0 * Pp) +
            (-1 : ℂ) • (F.V0 * Pm * F.W * F.V0 * Pm) := by
          rw [hG2_00, h00, h10, h01]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          have hNeg : F.u0m 1 * -(star (F.u0m 1)) = -1 := by
            rw [mul_neg, mul_comm, hm1']
          simp only [hNeg]
        rw [hProd]
        simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul]
        have hAdjP : (F.V0 * Pp * F.V0 * Pp)ᴴ = Pp * F.V0ᴴ * Pp * F.V0ᴴ := by
          simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
        have hAdjM : (F.V0 * Pm * F.W * F.V0 * Pm)ᴴ = Pm * F.V0ᴴ * F.Wᴴ * Pm * F.V0ᴴ := by
          simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
        rw [hAdjP, hAdjM]
        have hPP : (Pp * F.V0ᴴ * Pp * F.V0ᴴ) * (F.V0 * Pp * F.V0 * Pp) = Pp * (F.V0ᴴ * Pp * F.V0) * Pp := by
          calc (Pp * F.V0ᴴ * Pp * F.V0ᴴ) * (F.V0 * Pp * F.V0 * Pp)
              = Pp * F.V0ᴴ * Pp * (F.V0ᴴ * F.V0) * Pp * F.V0 * Pp := by simp only [Matrix.mul_assoc]
            _ = Pp * F.V0ᴴ * (Pp * Pp) * F.V0 * Pp := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Pp * (F.V0ᴴ * Pp * F.V0) * Pp := by rw [hPp2]; simp only [Matrix.mul_assoc]
        have hMM : (Pm * F.V0ᴴ * F.Wᴴ * Pm * F.V0ᴴ) * (F.V0 * Pm * F.W * F.V0 * Pm) = Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by
          calc (Pm * F.V0ᴴ * F.Wᴴ * Pm * F.V0ᴴ) * (F.V0 * Pm * F.W * F.V0 * Pm)
              = Pm * F.V0ᴴ * F.Wᴴ * Pm * (F.V0ᴴ * F.V0) * Pm * F.W * F.V0 * Pm := by simp only [Matrix.mul_assoc]
            _ = Pm * F.V0ᴴ * (F.Wᴴ * (Pm * Pm) * F.W) * F.V0 * Pm := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by rw [hPm2, hW_Pm_W]; simp only [Matrix.mul_assoc]
        have hPM : (Pp * F.V0ᴴ * Pp * F.V0ᴴ) * (F.V0 * Pm * F.W * F.V0 * Pm) = 0 := by
          calc (Pp * F.V0ᴴ * Pp * F.V0ᴴ) * (F.V0 * Pm * F.W * F.V0 * Pm)
              = Pp * F.V0ᴴ * Pp * (F.V0ᴴ * F.V0) * Pm * F.W * F.V0 * Pm := by simp only [Matrix.mul_assoc]
            _ = Pp * F.V0ᴴ * (Pp * Pm) * F.W * F.V0 * Pm := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPpPm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        have hMP : (Pm * F.V0ᴴ * F.Wᴴ * Pm * F.V0ᴴ) * (F.V0 * Pp * F.V0 * Pp) = 0 := by
          calc (Pm * F.V0ᴴ * F.Wᴴ * Pm * F.V0ᴴ) * (F.V0 * Pp * F.V0 * Pp)
              = Pm * F.V0ᴴ * F.Wᴴ * Pm * (F.V0ᴴ * F.V0) * Pp * F.V0 * Pp := by simp only [Matrix.mul_assoc]
            _ = Pm * F.V0ᴴ * F.Wᴴ * (Pm * Pp) * F.V0 * Pp := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPmPp, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [hPP, hMM, hPM, hMP, smul_zero, smul_zero, add_zero, zero_add]
        have hc1' : (F.u0p 0 * F.u0p 0) * star (F.u0p 0 * F.u0p 0) = 1 := by
          rw [star_mul']; calc (F.u0p 0 * F.u0p 0) * (star (F.u0p 0) * star (F.u0p 0))
              = (star (F.u0p 0) * F.u0p 0) * (star (F.u0p 0) * F.u0p 0) := by ring
            _ = 1 := by rw [hp0', mul_one]
        have hc2' : (-1 : ℂ) * star (-1 : ℂ) = 1 := by simp
        simp only [smul_smul, hc1', hc2', one_smul]
      · exfalso
        have hpR := huR F.u0p F.hu0p
        have hmR := huR F.u0m F.hu0m
        rw [hp1z, norm_zero, zero_pow (by norm_num), add_zero] at hpR
        rw [hm1z, norm_zero, zero_pow (by norm_num), add_zero] at hmR
        exact hAlpha (by linarith)
  -- Step 4: `M := (g^2)_{00}ᴴ (g^2)_{00} ∈ L_H` commutes with `H` → `E_+ Pp E_+ = α E_+` & `E_- Pm E_- = β E_-`!
  let M : CMatrix (Fin 4) (Fin 4) := Pp * (F.V0ᴴ * Pp * F.V0) * Pp + Pm * (F.V0ᴴ * Pm * F.V0) * Pm
  have hM_L : InStrictB2L H M := by
    change InStrictB2L H (Pp * (F.V0ᴴ * Pp * F.V0) * Pp + Pm * (F.V0ᴴ * Pm * F.V0) * Pm)
    rwa [← hG2_gram]
  have hHPp : H * Pp = Pp := by
    simp only [Pp, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hSq]; rw [add_comm]
  have hPpH : Pp * H = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hSq]; rw [add_comm]
  have hHPm : H * Pm = -Pm := by
    simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hPmH : Pm * H = -Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hM_comm : M * H = H * M := by
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hPpH, hPmH,
      ← Matrix.mul_assoc H Pp, hHPp, ← Matrix.mul_assoc H Pm, hHPm, Matrix.mul_neg, Matrix.neg_mul]
  obtain ⟨α, β, hM_scal⟩ := connected_involution_commutant_in_L H hConn M hM_L hM_comm
  have hM_scal' : M = α • Pp + β • Pm := hM_scal
  have hEpPp : Ep * Pp * Ep = α • Ep := by
    have h1 := congrArg (fun X => Pp * X * Pp) hM_scal'
    have h1' : Pp * (F.V0ᴴ * Pp * F.V0) * Pp = α • Pp := by
      simpa only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pp Pm, hPpPm, Matrix.zero_mul,
        smul_zero, add_zero] using h1
    have h2 := congrArg (fun X => F.V0 * X * F.V0ᴴ) h1'
    have hL : F.V0 * (Pp * (F.V0ᴴ * Pp * F.V0) * Pp) * F.V0ᴴ = Ep * Pp * Ep := by
      calc F.V0 * (Pp * (F.V0ᴴ * Pp * F.V0) * Pp) * F.V0ᴴ
          = (F.V0 * Pp * F.V0ᴴ) * Pp * (F.V0 * Pp * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Ep * Pp * Ep := by rw [hVPp]
    have hR : F.V0 * (α • Pp) * F.V0ᴴ = α • Ep := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hVPp]
    rw [← hL, ← hR]; exact h2
  have hEmPm : Em * Pm * Em = β • Em := by
    have h1 := congrArg (fun X => Pm * X * Pm) hM_scal'
    have h1' : Pm * (F.V0ᴴ * Pm * F.V0) * Pm = β • Pm := by
      simpa only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Pm Pm, hPm2, ← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul,
        smul_zero, zero_add] using h1
    have h2 := congrArg (fun X => F.V0 * X * F.V0ᴴ) h1'
    have hL : F.V0 * (Pm * (F.V0ᴴ * Pm * F.V0) * Pm) * F.V0ᴴ = Em * Pm * Em := by
      calc F.V0 * (Pm * (F.V0ᴴ * Pm * F.V0) * Pm) * F.V0ᴴ
          = (F.V0 * Pm * F.V0ᴴ) * Pm * (F.V0 * Pm * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Em * Pm * Em := by rw [hVPm]
    have hR : F.V0 * (β • Pm) * F.V0ᴴ = β • Em := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hVPm]
    rw [← hL, ← hR]; exact h2
  -- Step 5: `H x y = 0` whenever `s x = s y` and `x ≠ y`, contradicting triangle `(a, b, c)`!
  have hNoSame : ∀ x y : Fin 4, s x = s y → H x y = 0 := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq; exact hDiag x
    · rcases hs x with hxP | hxN
      · have hyP : s y = 1 := hxy.symm.trans hxP
        have hE := congrFun (congrFun hEpPp x) y
        simp only [Ep, Matrix.diagonal_mul, Matrix.mul_diagonal, if_pos hxP, if_pos hyP,
          one_mul, mul_one, Matrix.smul_apply, Matrix.diagonal_apply, if_neg heq,
          Pp, Matrix.add_apply, Matrix.one_apply, zero_add, smul_eq_mul, mul_zero] at hE
        push_cast at hE
        linear_combination 2 * hE
      · have hyN : s y = -1 := hxy.symm.trans hxN
        have hx1 : s x ≠ 1 := by linarith
        have hy1 : s y ≠ 1 := by linarith
        have hE := congrFun (congrFun hEmPm x) y
        simp only [Em, Matrix.diagonal_mul, Matrix.mul_diagonal, if_neg hx1, if_neg hy1,
          one_mul, mul_one, Matrix.smul_apply, Matrix.diagonal_apply, if_neg heq,
          Pm, Matrix.sub_apply, Matrix.one_apply, zero_sub, smul_eq_mul, mul_zero] at hE
        push_cast at hE
        linear_combination -2 * hE
  rcases hs a with ha | ha <;> rcases hs b with hb | hb <;> rcases hs c with hc | hc
  · exact hab (hNoSame a b (by linarith))
  · exact hab (hNoSame a b (by linarith))
  · exact hca (hNoSame c a (by linarith))
  · exact hbc (hNoSame b c (by linarith))
  · exact hbc (hNoSame b c (by linarith))
  · exact hca (hNoSame c a (by linarith))
  · exact hab (hNoSame a b (by linarith))
  · exact hab (hNoSame a b (by linarith))

/-- **100% Unconditional Kill of Possibility `(α)` on ANY Non-Bipartite 4-Vertex `(2, 2)` Involution
(`nonbipartite_4vertex_alpha_active_false`):**
Assembles `activeSliceForm_Gtilde_eq_pm_H_of_triangle`, `nonbipartite_involution_in_L_dichotomy`,
`nonbipartite_4vertex_alpha_structI_false`, `structII_caseII_4vertex_false`,
`structII_anticomm_4vertex_false`, and `nonbipartite_4vertex_alpha_structII_comm_false`! -/
theorem nonbipartite_4vertex_alpha_active_false
    (H : CMatrix (Fin 4) (Fin 4)) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (a b c : Fin 4) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (F : ActiveSliceForm H g)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hRow00_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 0)ᴴ))
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (hMatG2 : InStrictB2L H ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  have hMain : ∀ (F' : ActiveSliceForm H g), F'.Gtilde = H →
      ‖F'.u0p 0‖ ^ 2 ≠ ‖F'.u0m 0‖ ^ 2 → False := by
    intro F' hGt hAlp
    -- Extract `V0 * H * V0ᴴ ∈ L_H` from `B00 B00ᴴ ∈ L_H`!
    obtain ⟨hRow00, _, _⟩ := activeSliceForm_row_grams F'
    rw [hGt] at hRow00
    have hV0H_L : InStrictB2L H (F'.V0 * H * F'.V0ᴴ) := by
      have hDiff_ne : (((‖F'.u0p 0‖ ^ 2 - ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) ≠ 0 := by
        have hR : (‖F'.u0p 0‖ ^ 2 - ‖F'.u0m 0‖ ^ 2) / 2 ≠ 0 := by
          intro h0; exact hAlp (by linarith)
        exact_mod_cast hR
      have hRel : gBlk g 0 0 * (gBlk g 0 0)ᴴ =
          (((‖F'.u0p 0‖ ^ 2 + ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) +
          (((‖F'.u0p 0‖ ^ 2 - ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (F'.V0 * H * F'.V0ᴴ) := by
        rw [hRow00]
        have hV1 : F'.V0 * (((1 / 2 : ℝ) : ℂ) • (1 + H)) * F'.V0ᴴ =
            ((1 / 2 : ℝ) : ℂ) • ((1 : CMatrix (Fin 4) (Fin 4)) + F'.V0 * H * F'.V0ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, F'.hV0_r]
        have hV2 : F'.V0 * (((1 / 2 : ℝ) : ℂ) • (1 - H)) * F'.V0ᴴ =
            ((1 / 2 : ℝ) : ℂ) • ((1 : CMatrix (Fin 4) (Fin 4)) - F'.V0 * H * F'.V0ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, F'.hV0_r]
        rw [hV1, hV2]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rcases hRow00_L with ⟨d0, γ0, hEq0⟩
      let c0 : ℂ := (((‖F'.u0p 0‖ ^ 2 - ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)⁻¹
      refine ⟨fun i => c0 * (d0 i - (((‖F'.u0p 0‖ ^ 2 + ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)), c0 * γ0, ?_⟩
      have hSub : (((‖F'.u0p 0‖ ^ 2 - ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (F'.V0 * H * F'.V0ᴴ) =
          (Matrix.diagonal d0 + γ0 • H) -
          (((‖F'.u0p 0‖ ^ 2 + ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) := by
        rw [← hEq0, hRel]; abel
      have hMul := congrArg (fun M => c0 • M) hSub
      simp only [c0, smul_smul, inv_mul_cancel₀ hDiff_ne, one_smul] at hMul
      have hMul' : F'.V0 * H * F'.V0ᴴ =
          c0 • (Matrix.diagonal d0 + γ0 • H -
          (((‖F'.u0p 0‖ ^ 2 + ‖F'.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4))) := hMul
      rw [hMul']; ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]; ring
    have hV0H_herm : (F'.V0 * H * F'.V0ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hHerm.eq, Matrix.mul_assoc]
    have hV0H_sq : (F'.V0 * H * F'.V0ᴴ) * (F'.V0 * H * F'.V0ᴴ) = 1 := by
      calc (F'.V0 * H * F'.V0ᴴ) * (F'.V0 * H * F'.V0ᴴ)
          = F'.V0 * H * (F'.V0ᴴ * F'.V0) * H * F'.V0ᴴ := by simp only [Matrix.mul_assoc]
        _ = F'.V0 * (H * H) * F'.V0ᴴ := by rw [F'.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSq, Matrix.mul_one, F'.hV0_r]
    rcases nonbipartite_involution_in_L_dichotomy H hHerm hDiag hSq hConn a b c hab hbc hca
        (F'.V0 * H * F'.V0ᴴ) hV0H_L hV0H_herm hV0H_sq with
      ⟨s, hs, hV0_diag⟩ | hV0_pm
    · -- Structure II (`V0 * H * V0ᴴ = diag(s)`): split `Wᴴ * H * W ∈ L_H`!
      let sR : Fin 4 → ℝ := fun i => (s i).re
      have hsR : ∀ i, sR i = 1 ∨ sR i = -1 := fun i => by
        rcases hs i with h1 | hm1
        · left; simp [sR, h1]
        · right; simp [sR, hm1]
      have hV0_diagR : F'.V0 * H * F'.V0ᴴ = Matrix.diagonal (fun i => (sR i : ℂ)) := by
        rw [hV0_diag]; congr 1; ext i
        rcases hs i with h1 | hm1
        · simp [sR, h1]
        · simp [sR, hm1]
      have hWHW_L : InStrictB2L H (F'.Wᴴ * H * F'.W) := by simpa only [hGt] using F'.hQ1_in_L
      have hWHW_herm : (F'.Wᴴ * H * F'.W).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hHerm.eq, Matrix.mul_assoc]
      have hWHW_sq : (F'.Wᴴ * H * F'.W) * (F'.Wᴴ * H * F'.W) = 1 := by
        calc (F'.Wᴴ * H * F'.W) * (F'.Wᴴ * H * F'.W)
            = F'.Wᴴ * H * (F'.W * F'.Wᴴ) * H * F'.W := by simp only [Matrix.mul_assoc]
          _ = F'.Wᴴ * (H * H) * F'.W := by rw [F'.hW_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSq, Matrix.mul_one, F'.hW_l]
      rcases nonbipartite_involution_in_L_dichotomy H hHerm hDiag hSq hConn a b c hab hbc hca
          (F'.Wᴴ * H * F'.W) hWHW_L hWHW_herm hWHW_sq with
        ⟨t, ht, hW_diag⟩ | hW_pm
      · exact structII_caseII_4vertex_false (Fintype.card_fin 4) hHerm hDiag hSq hConn F' hGt s hs hV0_diag
          t ht hW_diag p0 p1 hp0 hp1 hpSum hPop
      · rcases hW_pm with hW_p | hW_m
        · exact nonbipartite_4vertex_alpha_structII_comm_false H hHerm hDiag hSq hConn g hUnit_r a b c
            hab hbc hca F' hGt hAlp sR hsR hV0_diagR hW_p hRow01_L hMatG2 p0 p1 hp0 hp1 hpSum hPop
        · exact structII_anticomm_4vertex_false H hHerm hDiag hSq hConn g hUnit_r F' hGt sR hsR hV0_diagR
            hW_m p0 p1 hp0 hp1 hpSum hPop
    · exact nonbipartite_4vertex_alpha_structI_false hHerm hDiag hSq hConn hUnit_r a b c
        hab hbc hca F' hGt hAlp hV0_pm hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop
  rcases activeSliceForm_Gtilde_eq_pm_H_of_triangle hHerm hDiag hSq hConn a b c hab hbc hca F with
    hPos | hNeg
  · exact hMain F hPos hAlpha
  · exact hMain F.flip (by change -F.Gtilde = H; rw [hNeg, neg_neg]) (Ne.symm hAlpha)

/-- **Universal 4-Vertex Dual-Diag Possibility `(β)` Kill (`beta_dual_diag_false`):**
On ANY connected 4-vertex zero-diagonal Hermitian involution `H` (bipartite OR non-bipartite!),
if `F : ActiveSliceForm H g` has `F.Gtilde = H`, `‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`, AND BOTH
`B00 * B01ᴴ` and `B10 * B11ᴴ` are purely diagonal, then `B01 = diag(α) * B00` and `B11 = diag(β) * B10`,
so every `D_k(g)` has rank `≤ 1` in BOTH `Pp` and `Pm`, contradicting `dual_rank1` + `not_rank1_diag_pop`! -/
theorem beta_dual_diag_false
    (H : CMatrix (Fin 4) (Fin 4)) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm H g) (hGt : F.Gtilde = H)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (dX dY : Fin 4 → ℂ)
    (hX_diag : gBlk g 0 0 * (gBlk g 0 1)ᴴ = Matrix.diagonal dX)
    (hY_diag : gBlk g 1 0 * (gBlk g 1 1)ᴴ = Matrix.diagonal dY)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let Pp : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 + H)
  let Pm : CMatrix (Fin 4) (Fin 4) := ((1 / 2 : ℝ) : ℂ) • (1 - H)
  have hPp_h : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hHerm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_h : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hHerm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hSumP : Pp + Pm = 1 := by
    ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  -- `r := ‖u0p 0‖^2 = ‖u0m 0‖^2` satisfies `0 < r < 1` (since `‖vecIP u0p u0m‖ < 1`)!
  let r : ℝ := ‖F.u0p 0‖ ^ 2
  have huR : ∀ u : Qubit → ℂ, vecIP u u = 1 → ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := fun u hu => by
    have h := congrArg Complex.re hu
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
    have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [hr, hr] at h
  have hpR := huR F.u0p F.hu0p
  have hmR := huR F.u0m F.hu0m
  have hDetNe := qubit_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m F.hip_lt
  have hr_pos : 0 < r := by
    have hnn : 0 ≤ r := sq_nonneg _
    by_contra hle
    have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hnn
    have hp0z : F.u0p 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)
    have hm0z : F.u0m 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hBeta.symm.trans hr0))
    exact hDetNe (by simp [hp0z, hm0z])
  have hr_lt1 : r < 1 := by
    have hle1 : r ≤ 1 := by nlinarith [hpR, sq_nonneg ‖F.u0p 1‖]
    by_contra hge
    have hr1 : r = 1 := le_antisymm hle1 (not_lt.mp hge)
    have hp1z : F.u0p 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖F.u0p 1‖ ^ 2 = 0))
    have hm1z : F.u0m 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖F.u0m 1‖ ^ 2 = 0))
    exact hDetNe (by simp [hp1z, hm1z])
  -- Row Grams: `B00 * B00ᴴ = r • 1` and `B10 * B10ᴴ = (1 - r) • 1`!
  have hB00_gram : gBlk g 0 0 * (gBlk g 0 0)ᴴ = (r : ℂ) • 1 := by
    obtain ⟨h00, _, _⟩ := activeSliceForm_row_grams F
    rw [h00, hGt, ← hBeta]
    calc ((r : ℂ) • (F.V0 * Pp * F.V0ᴴ) + (r : ℂ) • (F.V0 * Pm * F.V0ᴴ))
        = (r : ℂ) • (F.V0 * (Pp + Pm) * F.V0ᴴ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
      _ = (r : ℂ) • 1 := by rw [hSumP, Matrix.mul_one, F.hV0_r]
  have hB10_gram : gBlk g 1 0 * (gBlk g 1 0)ᴴ = ((1 - r : ℝ) : ℂ) • 1 := by
    have hB10 := F.hBlk0 1
    rw [hGt] at hB10
    have hp1_eq : ‖F.u0p 1‖ ^ 2 = 1 - r := by linarith
    have hm1_eq : ‖F.u0m 1‖ ^ 2 = 1 - r := by linarith
    have hMul : gBlk g 1 0 * (gBlk g 1 0)ᴴ =
        ((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) • (F.V0 * Pp * F.V0ᴴ) +
        ((‖F.u0m 1‖ ^ 2 : ℝ) : ℂ) • (F.V0 * Pm * F.V0ᴴ) := by
      have hAdj : (gBlk g 1 0)ᴴ = star (F.u0p 1) • (Pp * F.V0ᴴ) + star (F.u0m 1) • (Pm * F.V0ᴴ) := by
        rw [hB10, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPp_h, hPm_h]
      rw [hAdj, hB10]
      change (F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm)) *
        (star (F.u0p 1) • (Pp * F.V0ᴴ) + star (F.u0m 1) • (Pm * F.V0ᴴ)) = _
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pm Pm, hPm2,
        ← Matrix.mul_assoc Pp Pm, hPpPm, ← Matrix.mul_assoc Pm Pp, hPmPp,
        Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add]
      have hN : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hN, hN]
    rw [hMul, hp1_eq, hm1_eq]
    calc (((1 - r : ℝ) : ℂ) • (F.V0 * Pp * F.V0ᴴ) + ((1 - r : ℝ) : ℂ) • (F.V0 * Pm * F.V0ᴴ))
        = ((1 - r : ℝ) : ℂ) • (F.V0 * (Pp + Pm) * F.V0ᴴ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
      _ = ((1 - r : ℝ) : ℂ) • 1 := by rw [hSumP, Matrix.mul_one, F.hV0_r]
  -- Deduce `B01 = diag(r⁻¹ * star dX) * B00` and `B11 = diag((1 - r)⁻¹ * star dY) * B10`!
  have hB01_eq : gBlk g 0 1 = Matrix.diagonal (fun k => ((r⁻¹ : ℝ) : ℂ) * star (dX k)) * gBlk g 0 0 := by
    have hInv : gBlk g 0 0 * (((r⁻¹ : ℝ) : ℂ) • (gBlk g 0 0)ᴴ) = 1 := by
      rw [Matrix.mul_smul, hB00_gram, smul_smul]
      have h1 : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hr_pos.ne'
      rw [h1, one_smul]
    have hInv_l : (((r⁻¹ : ℝ) : ℂ) • (gBlk g 0 0)ᴴ) * gBlk g 0 0 = 1 := mul_eq_one_comm.mp hInv
    have hAdjX : gBlk g 0 1 * (gBlk g 0 0)ᴴ = Matrix.diagonal (fun k => star (dX k)) := by
      have h := congrArg Matrix.conjTranspose hX_diag
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
      rw [h]; ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    calc gBlk g 0 1 = gBlk g 0 1 * ((((r⁻¹ : ℝ) : ℂ) • (gBlk g 0 0)ᴴ) * gBlk g 0 0) := by
          rw [hInv_l, Matrix.mul_one]
      _ = ((r⁻¹ : ℝ) : ℂ) • ((gBlk g 0 1 * (gBlk g 0 0)ᴴ) * gBlk g 0 0) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((r⁻¹ : ℝ) : ℂ) • (Matrix.diagonal (fun k => star (dX k)) * gBlk g 0 0) := by rw [hAdjX]
      _ = Matrix.diagonal (fun k => ((r⁻¹ : ℝ) : ℂ) * star (dX k)) * gBlk g 0 0 := by
          ext i j; simp [Matrix.diagonal_mul, mul_assoc]
  have hB11_eq : gBlk g 1 1 =
      Matrix.diagonal (fun k => (((1 - r)⁻¹ : ℝ) : ℂ) * star (dY k)) * gBlk g 1 0 := by
    have h1mr_ne : (1 - r : ℝ) ≠ 0 := by linarith
    have hInv : gBlk g 1 0 * ((((1 - r)⁻¹ : ℝ) : ℂ) • (gBlk g 1 0)ᴴ) = 1 := by
      rw [Matrix.mul_smul, hB10_gram, smul_smul]
      have h1 : (((1 - r)⁻¹ : ℝ) : ℂ) * ((1 - r : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ h1mr_ne
      rw [h1, one_smul]
    have hInv_l : ((((1 - r)⁻¹ : ℝ) : ℂ) • (gBlk g 1 0)ᴴ) * gBlk g 1 0 = 1 := mul_eq_one_comm.mp hInv
    have hAdjY : gBlk g 1 1 * (gBlk g 1 0)ᴴ = Matrix.diagonal (fun k => star (dY k)) := by
      have h := congrArg Matrix.conjTranspose hY_diag
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
      rw [h]; ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    calc gBlk g 1 1 = gBlk g 1 1 * (((((1 - r)⁻¹ : ℝ) : ℂ) • (gBlk g 1 0)ᴴ) * gBlk g 1 0) := by
          rw [hInv_l, Matrix.mul_one]
      _ = (((1 - r)⁻¹ : ℝ) : ℂ) • ((gBlk g 1 1 * (gBlk g 1 0)ᴴ) * gBlk g 1 0) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (((1 - r)⁻¹ : ℝ) : ℂ) • (Matrix.diagonal (fun k => star (dY k)) * gBlk g 1 0) := by rw [hAdjY]
      _ = Matrix.diagonal (fun k => (((1 - r)⁻¹ : ℝ) : ℂ) * star (dY k)) * gBlk g 1 0 := by
          ext i j; simp [Matrix.diagonal_mul, mul_assoc]
  -- Pick `k = 0`: ALL FOUR row vectors of `B00, B10, B01, B11` project to multiples of `u` in `Pp`
  -- and multiples of `z` in `Pm`, giving dual rank `≤ 1` in `Pp` and `Pm`!
  obtain ⟨dR, cR, hdR_nn, hdR_sum, _, hDk_eq⟩ := activeSliceForm_pop_real_coeffs hHerm hDiag hSq
    hUnit_r F p0 p1 hp0 hp1 hpSum hPop
  let k : Fin 4 := 0
  let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
  let u : Fin 4 → ℂ := Pp.mulVec w
  let z : Fin 4 → ℂ := Pm.mulVec w
  have hRowP : ∀ (B : CMatrix (Fin 4) (Fin 4)) (_hB : Bᴴ = B) (m : Fin 4),
      star ((F.V0 * B) k m) = B.mulVec w m := by
    intro B hB m
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, star_sum, star_mul']
    refine Finset.sum_congr rfl fun x _ => ?_
    have hBxm : star (B x m) = B m x := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB m) x
    rw [hBxm, mul_comm]
  have hRow0 : ∀ r0 : Qubit,
      (fun m => star (gBlk g r0 0 k m)) = star (F.u0p r0) • u + star (F.u0m r0) • z := by
    intro r0; ext m
    have hB := F.hBlk0 r0; rw [hGt] at hB
    rw [hB]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul',
      Pi.add_apply, Pi.smul_apply, u, z]
    change star (F.u0p r0) * star ((F.V0 * Pp) k m) + star (F.u0m r0) * star ((F.V0 * Pm) k m) =
      star (F.u0p r0) * (Pp *ᵥ w) m + star (F.u0m r0) * (Pm *ᵥ w) m
    rw [hRowP Pp hPp_h m, hRowP Pm hPm_h m]
  let α0 : ℂ := star (((r⁻¹ : ℝ) : ℂ) * star (dX k))
  let β0 : ℂ := star ((((1 - r)⁻¹ : ℝ) : ℂ) * star (dY k))
  have hRow01 : (fun m => star (gBlk g 0 1 k m)) = α0 • (fun m => star (gBlk g 0 0 k m)) := by
    ext m; rw [hB01_eq]; simp [Matrix.diagonal_mul, star_mul', α0]
  have hRow11 : (fun m => star (gBlk g 1 1 k m)) = β0 • (fun m => star (gBlk g 1 0 k m)) := by
    ext m; rw [hB11_eq]; simp [Matrix.diagonal_mul, star_mul', β0]
  have hMulKB : ∀ (Q : CMatrix (Fin 4) (Fin 4)) (_hQ : Qᴴ = Q) (x : Fin 4 → ℂ),
      Q * ketBra x x * Q = ketBra (Q.mulVec x) (Q.mulVec x) := by
    intro Q hQ x; ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
      dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun l _ => ?_
    have hQjl : star (Q j l) = Q l j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ l) j
    rw [hQjl]; ring
  have hKB_smul : ∀ (a0 : ℂ) (x : Fin 4 → ℂ),
      ketBra (a0 • x) (a0 • x) = ((‖a0‖ ^ 2 : ℝ) : ℂ) • ketBra x x := fun a0 x => by
    ext i j
    simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, star_mul']
    have hN : a0 * star a0 = ((‖a0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc a0 * x i * (star a0 * star (x j)) = (a0 * star a0) * (x i * star (x j)) := by ring
      _ = ((‖a0‖ ^ 2 : ℝ) : ℂ) * (x i * star (x j)) := by rw [hN]
  have hPp_r0 : ∀ r0 : Qubit, Pp.mulVec (fun m => star (gBlk g r0 0 k m)) = star (F.u0p r0) • u := by
    intro r0
    rw [hRow0 r0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [u, z, Matrix.mulVec_mulVec, hPp2, hPpPm]
  have hPm_r0 : ∀ r0 : Qubit, Pm.mulVec (fun m => star (gBlk g r0 0 k m)) = star (F.u0m r0) • z := by
    intro r0
    rw [hRow0 r0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [u, z, Matrix.mulVec_mulVec, hPm2, hPmPp]
  let cP : ℝ := p0 * (‖star (F.u0p 0)‖ ^ 2 + ‖star (F.u0p 1)‖ ^ 2) +
    p1 * (‖α0 * star (F.u0p 0)‖ ^ 2 + ‖β0 * star (F.u0p 1)‖ ^ 2)
  let cM : ℝ := p0 * (‖star (F.u0m 0)‖ ^ 2 + ‖star (F.u0m 1)‖ ^ 2) +
    p1 * (‖α0 * star (F.u0m 0)‖ ^ 2 + ‖β0 * star (F.u0m 1)‖ ^ 2)
  have hcP_nn : 0 ≤ cP := by positivity
  have hcM_nn : 0 ≤ cM := by positivity
  have hRank1P : Pp * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pp =
      ketBra ((Real.sqrt cP : ℂ) • u) ((Real.sqrt cP : ℂ) • u) := by
    rw [← hDk_eq k]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pp hPp_h]
    rw [hRow01, hRow11, Matrix.mulVec_smul, Matrix.mulVec_smul, hPp_r0 0, hPp_r0 1,
      smul_smul, smul_smul, hKB_smul, hKB_smul, hKB_smul, hKB_smul, hKB_smul]
    have hSqrt : ‖(Real.sqrt cP : ℂ)‖ ^ 2 = cP := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hcP_nn]
    rw [hSqrt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cP]; push_cast; ring
  have hRank1M : Pm * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pm =
      ketBra ((Real.sqrt cM : ℂ) • z) ((Real.sqrt cM : ℂ) • z) := by
    rw [← hDk_eq k]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pm hPm_h]
    rw [hRow01, hRow11, Matrix.mulVec_smul, Matrix.mulVec_smul, hPm_r0 0, hPm_r0 1,
      smul_smul, smul_smul, hKB_smul, hKB_smul, hKB_smul, hKB_smul, hKB_smul]
    have hSqrt : ‖(Real.sqrt cM : ℂ)‖ ^ 2 = cM := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hcM_nn]
    rw [hSqrt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cM]; push_cast; ring
  obtain ⟨hc0, hdProd⟩ := universal_4vertex_dual_rank1_forces_rank1_diag H hHerm hDiag hSq hConn
    (dR k) (hdR_nn k) (hdR_sum k) (cR k) _ _ hRank1P hRank1M
  have hDk_diag := hDk_eq k
  rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
  exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
    (dR k) (hdR_nn k) (hdR_sum k) hdProd.1 hDk_diag

end NonBipartite4VertexAndPassiveCore

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexCore
