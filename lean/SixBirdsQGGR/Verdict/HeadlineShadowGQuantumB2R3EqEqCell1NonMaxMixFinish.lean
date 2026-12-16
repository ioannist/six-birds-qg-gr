import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell1NonMaxMixClose

/-!
# `V2.V.ROWS.Q.3.EQ_EQ` — Structural Closure Laws & Strengthened Cell-1 Dispatcher
(`EQEQ_C1_NONMAXMIX_MARGINAL_V2`, Launch `2/3`)

Strictly additive child module importing frozen verified Module `#247`
(`HeadlineShadowGQuantumB2R3EqEqCell1NonMaxMixClose.lean`, SHA-256 `585466c4…`) with ZERO edits
to any frozen file and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Unconditional Structural Theorems Proved Across 100% of `EquatorialMatchingContext`
(Valid across ALL `rest ≥ 2`, singular or faithful `ω`, arbitrary clocks, arbitrary `K'`,
and reusable across BOTH Cell 1 `EQEQ_C1_NONMAXMIX_MARGINAL_V2` and Cell 2
`EQEQ_C2_BOTH_MAXMIX_MARGINAL_V2`):

1. **Equatorial PPT & Single-Site Circuit Closure (`eq_eq_equatorial_partialTranspose`,
   `eq_eq_all_siteA_circuit_ppt`, `eq_eq_all_siteB_circuit_ppt`):**
   Every equatorial state satisfies `Classification.partialTranspose ω = (1 ⊗ₖ X) * ω * (1 ⊗ₖ X) ≥ 0`.
   Consequently, any all-Alice or all-Bob `localCircuit wordLetters'` produces a PPT output
   unconditionally, forcing BOTH an Alice letter and a Bob letter in `wordLetters'`.
2. **Universal Strict-B2 Cross-Order Mixing (`eq_eq_cross_order_effect_exists`):**
   From `NAT-1` (`LinearIndependent ℝ (Option.elim' (orderProj 0) (compressedEffect ω T))`),
   there always exists an output `k` and opposite-order inputs `u.1 = 0, v.1 = 1` with
   `(D_k(T)) u u ≠ 0 ∧ (D_k(T)) v v ≠ 0`.
3. **Universal Component-Permuting Terminal Kill (`eq_eq_component_permuting_false`,
   `eq_eq_exists_non_comp_perm_letter`):**
   No component-permuting terminal `T` can satisfy `EquatorialMatchingContext` + `hComparePack`:
   - Cross-order image of a 2-vertex `H`-component kills its `H`-edge (`(Aᴴ B ± Cᴴ E) ω = 0 ⇒ Aᴴ B ω = 0`),
   - Bijection `π` on 2-vertex components forces every 2-vertex `H`-component to be same-order,
   - Zero cross-order `H`-components + component-permuting `T` contradicts `eq_eq_cross_order_effect_exists`.
   Since `IsComponentPermuting` is closed under multiplication, `wordLetters'` MUST contain a
   non-component-permuting letter.
4. **Dual-Site `mgMat` Strict-B2 Algebra (`eq_eq_mgMat_in_L_A`, `eq_eq_mgMat_in_L_B`,
   `eq_eq_delta_mul_cross_comp`):**
   For EVERY `localLiftA g ∈ ctx.G` (and by `ctx.swap`, EVERY `localLiftB hL ∈ ctx.G`) and EVERY
   `O : QMat`, the three blocks `eqSg g O`, `M₀₁(O)`, `M₁₀(O)` of `gᴴ (O ⊗ₖ 1) g` lie in
   `InStrictB2L h.H`, and `eqΔg g (O₁ * O₂)` satisfies the cross-component derivation law.
5. **Universal Nilpotent `orderSliceRight` Kill (`eq_eq_nilpotent_orderSlice_A_false`,
   `eq_eq_nilpotent_orderSlice_B_false`):**
   Any `W ∈ ctx.G` and `X ∈ ker` with `orderSliceRight ctx W X 1 = |sA⟩⟨sB| ⊗ₖ M` (`sA ≠ sB`,
   `M.trace ≠ 0`, or Bob mirror) forces the relative clock `U_A` (or `U_B`) to fix a rank-1
   nilpotent matrix, hence be scalar — contradicting `ctx.hTO_not_prop`.
6. **Honest Strengthened Cell-1 Dispatcher (`eq_eq_cell1_finish_dispatch`):**
   Wires directly into frozen `eq_eq_marginal_2cell_partition`'s `hC1` slot, absorbing 100% of
   single-site circuits, 100% of component-permuting terminals, all `#247` exits, and all
   nilpotent `orderSliceRight` violations, leaving an explicit residual callback `hFinishExit`
   (honestly reflecting the exact `Q(i)` single-letter `<l, D>` survivors `g_01`, `g_inv`,
   `R03_pure` documented in `phase0a_eqeq_c1_finish.py`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqFinitePartition
open HeadlineShadowGQuantumB2R3EqEqCell1Close
open HeadlineShadowGQuantumB2R3EqEqCell3Close
open HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose
open EqEqCell1NonMaxMix

open private orderSliceRight_apply from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell1Close
open private strict_not_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

section EqEqCell1Finish

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix FixedMediatorWords.Path FixedMediatorWords.Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

private def pauliX : QMat :=
  Matrix.of ![![0, 1], ![1, 0]]

private lemma pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

private lemma pauliX_apply (a b : Qubit) :
    pauliX a b = if a ≠ b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliX]

private lemma fin2_cases (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj]

private lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj]

private lemma localLiftA_apply_eq {B : Type} [DecidableEq B]
    (g : SiteGate B) (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B) :
    localLiftA g ((a1, b1), m1) ((a2, b2), m2) =
      if b1 = b2 then g (a1, m1) (a2, m2) else 0 := by
  simp [localLiftA, agLayout, Matrix.one_apply]

private lemma localLiftB_apply_eq {B : Type} [DecidableEq B]
    (hL : SiteGate B) (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B) :
    localLiftB hL ((a1, b1), m1) ((a2, b2), m2) =
      if a1 = a2 then hL (b1, m1) (b2, m2) else 0 := by
  simp [localLiftB, bgLayout, Matrix.one_apply]

private lemma swapPathMatrix_invol (M : PMat) :
    swapPathMatrix (swapPathMatrix M) = M := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

private lemma compressedEffect_entry_mid {M : Type*} [Fintype M] [DecidableEq M]
    (T : CMatrix (FixedMediatorWords.Path × M) (FixedMediatorWords.Path × M))
    (k : M) (q p : FixedMediatorWords.Path) (a b : M) :
    (Tᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * T) (q, a) (p, b) =
      ∑ r : FixedMediatorWords.Path, star (T (r, k) (q, a)) * T (r, k) (p, b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single r]
      · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · intro r' _ hr'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
      · simp
    · intro m' _ hm'; exact Finset.sum_eq_zero fun r' _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hm']
    · simp
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun r _ => ?_
    have h0 : (Tᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ))) (q, a) (r, m') = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun m'' _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hm']
    rw [h0, zero_mul]
  · simp

private lemma compressedEffect_swap_eq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (k : Bus B) :
    compressedEffect ctx.swap.ω.matrix ctx.swap.T k =
      compressedEffect ctx.ω.matrix ctx.T k := by
  ext i j
  simp only [compressedEffect]
  change ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
      swapPathMatrix ctx.ω.matrix p q *
        ((swapWholeMatrix ctx.T)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) *
          swapWholeMatrix ctx.T) (q, i) (p, j) =
    ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
      ctx.ω.matrix p q *
        (ctx.Tᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (q, i) (p, j)
  simp_rw [compressedEffect_entry_mid]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a1 _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun a2 _ => ?_
  simp only [swapPathMatrix]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun br _ => Finset.sum_congr rfl fun ar _ => ?_
  rfl

private def swapMatchingCtx {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    EquatorialMatchingContext ctx.swap where
    H := h.H
    hermitian := h.hermitian
    diagonal_zero := h.diagonal_zero
    nonzero := h.nonzero
    kernel := fun X => by
      have hK : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
          InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
        simp only [InQuantumShadowKernel, compressedEffect_swap_eq]
      exact hK.trans (h.kernel X)
    small := h.small
    sliceA := h.sliceB
    sliceB := by
      change ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix (swapPathMatrix ctx.ω.matrix)) ↔
        Y 0 0 = Y 1 1
      rw [swapPathMatrix_invol]
      exact h.sliceA

/-! ## Section 1: Universal Equatorial PPT & Single-Site Circuit Closure -/

private lemma equatorial_bob_diag_eq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (a1 a2 : Qubit) :
    ctx.ω.matrix (a1, 0) (a2, 0) = ctx.ω.matrix (a1, 1) (a2, 1) := by
  have hMem : sliceA_r3 (swapPathMatrix ctx.ω.matrix) (Matrix.single a2 a1 (1 : ℂ)) ∈
      sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix) :=
    ⟨Matrix.single a2 a1 (1 : ℂ), rfl⟩
  have hEq := (h.sliceB _).mp hMem
  have hEval (b : Qubit) :
      sliceA_r3 (swapPathMatrix ctx.ω.matrix) (Matrix.single a2 a1 (1 : ℂ)) b b =
        ctx.ω.matrix (a1, b) (a2, b) := by
    simp only [sliceA_r3, swapPathMatrix, Matrix.single_apply, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases a2 <;> simp
  rw [hEval 0, hEval 1] at hEq
  exact hEq

/-- **Universal Equatorial PPT Identity:**
For every `EquatorialMatchingContext ctx`, the Bob partial transpose of `ctx.ω.matrix` equals
`(1 ⊗ₖ pauliX) * ctx.ω.matrix * (1 ⊗ₖ pauliX)`, and is therefore `PosSemidef`. -/
theorem eq_eq_equatorial_partialTranspose {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    Classification.partialTranspose ctx.ω.matrix =
      ((1 : QMat) ⊗ₖ pauliX) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ pauliX) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Classification.partialTranspose, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, pauliX_apply]
  fin_cases b1 <;> fin_cases b2
  · simp [Fin.sum_univ_two, equatorial_bob_diag_eq ctx h a1 a2]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, (equatorial_bob_diag_eq ctx h a1 a2).symm]

private lemma eq_eq_equatorial_partialTranspose_posSemidef
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    (Classification.partialTranspose ctx.ω.matrix).PosSemidef := by
  rw [eq_eq_equatorial_partialTranspose ctx h]
  have hH : (((1 : QMat) ⊗ₖ pauliX)ᴴ) = (1 : QMat) ⊗ₖ pauliX := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pauliX_herm.eq]
  simpa [hH] using ctx.ω.positive.conjTranspose_mul_mul_same ((1 : QMat) ⊗ₖ pauliX)

private lemma posSemidef_partialTraceRight {M : Type*} [Fintype M] [DecidableEq M]
    {A : CMatrix (FixedMediatorWords.Path × M) (FixedMediatorWords.Path × M)} (hA : A.PosSemidef) :
    (partialTraceRight A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact congrFun (congrFun hA.1.eq (p, m)) (q, m)
  · intro x
    have hEq : star x ⬝ᵥ (partialTraceRight A *ᵥ x) =
        ∑ m : M, star (fun pm : FixedMediatorWords.Path × M => if pm.2 = m then x pm.1 else 0) ⬝ᵥ
          (A *ᵥ (fun pm : FixedMediatorWords.Path × M => if pm.2 = m then x pm.1 else 0)) := by
      have hTerm (m : M) :
          star (fun pm : FixedMediatorWords.Path × M => if pm.2 = m then x pm.1 else 0) ⬝ᵥ
            (A *ᵥ (fun pm : FixedMediatorWords.Path × M => if pm.2 = m then x pm.1 else 0)) =
          ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
            star (x p) * (A (p, m) (q, m) * x q) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single m]
          · simp
          · intro m2 _ hm2; simp [hm2]
          · simp
        · intro m1 _ hm1; simp [hm1]
        · simp
      simp_rw [hTerm]
      simp only [dotProduct, Matrix.mulVec, partialTraceRight, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      calc ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path, ∑ m : M,
              star (x p) * (A (p, m) (q, m) * x q)
          = ∑ p : FixedMediatorWords.Path, ∑ m : M, ∑ q : FixedMediatorWords.Path,
              star (x p) * (A (p, m) (q, m) * x q) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hEq]
    exact Finset.sum_nonneg fun m _ => hA.2 _

private lemma posSemidef_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : CMatrix α α} {C : CMatrix β β} (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (A ⊗ₖ C).PosSemidef :=
  hA.kronecker hC

private lemma posSemidef_transpose {α : Type*} [Fintype α] [DecidableEq α]
    {A : CMatrix α α} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hH := congrFun (congrFun hA.1.eq j) i
    simpa [Matrix.conjTranspose_apply] using hH
  · intro x
    have hEq : star x ⬝ᵥ (Aᵀ *ᵥ x) = star (star (star x) ⬝ᵥ (A *ᵥ star x)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
        star_star, star_sum, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hH : star (A i j) = A j i := congrFun (congrFun hA.1.eq j) i
      rw [hH]
    rw [hEq]
    have hnn := hA.2 (star x)
    rw [Complex.le_def] at hnn ⊢
    exact ⟨by simpa using hnn.1, by simpa using hnn.2.symm⟩

private lemma partialTranspose_localLiftA_eq {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (M : PMat) (ρ : CMatrix (Bus B) (Bus B)) :
    Classification.partialTranspose (partialTraceRight (localLiftA g * (M ⊗ₖ ρ) * (localLiftA g)ᴴ)) =
      partialTraceRight (localLiftA g * (Classification.partialTranspose M ⊗ₖ ρ) * (localLiftA g)ᴴ) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Classification.partialTranspose, partialTraceRight]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hEval (c1 c2 : Qubit) (N : PMat) :
      (localLiftA g * (N ⊗ₖ ρ) * (localLiftA g)ᴴ) ((a1, c1), m) ((a2, c2), m) =
      ∑ a4 : Qubit, ∑ m4 : Bus B, ∑ a3 : Qubit, ∑ m3 : Bus B,
        g (a1, m) (a3, m3) * (N (a3, c1) (a4, c2) * ρ m3 m4) * star (g (a2, m) (a4, m4)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a4 _ => ?_
    rw [Finset.sum_eq_single c2]
    · refine Finset.sum_congr rfl fun m4 _ => ?_
      rw [Matrix.conjTranspose_apply, localLiftA_apply_eq, if_pos rfl,
        Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a3 _ => ?_
      rw [Finset.sum_mul, Finset.sum_eq_single c1]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m3 _ => ?_
        rw [localLiftA_apply_eq, if_pos rfl, Matrix.kroneckerMap_apply]
      · intro b3 _ hb3; rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun m3 _ => by rw [localLiftA_apply_eq, if_neg (Ne.symm hb3)]; simp
      · simp
    · intro b4 _ hb4
      exact Finset.sum_eq_zero fun m4 _ => by
        rw [Matrix.conjTranspose_apply, localLiftA_apply_eq, if_neg (Ne.symm hb4)]; simp
    · simp
  rw [hEval b2 b1 M, hEval b1 b2 (Classification.partialTranspose M)]
  rfl

private lemma localLiftA_mul {B : Type} [Fintype B] [DecidableEq B]
    (g₁ g₂ : SiteGate B) :
    localLiftA g₁ * localLiftA g₂ = localLiftA (g₁ * g₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [localLiftA_apply_eq]
  by_cases hb : b1 = b2
  · subst hb
    rw [if_pos rfl, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp
    · intro b3 _ hb3; exact Finset.sum_eq_zero fun m3 _ => by simp [hb3]
    · simp
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun b3 _ =>
      Finset.sum_eq_zero fun m3 _ => ?_
    by_cases h1 : b1 = b3
    · subst h1; simp [hb]
    · simp [h1]

private lemma localLiftB_mul {B : Type} [Fintype B] [DecidableEq B]
    (h₁ h₂ : SiteGate B) :
    localLiftB h₁ * localLiftB h₂ = localLiftB (h₁ * h₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [localLiftB_apply_eq]
  by_cases ha : a1 = a2
  · subst ha
    rw [if_pos rfl, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a1]
    · simp
    · intro a3 _ ha3; exact Finset.sum_eq_zero fun b3 _ =>
        Finset.sum_eq_zero fun m3 _ => by simp [ha3]
    · simp
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun b3 _ =>
      Finset.sum_eq_zero fun m3 _ => ?_
    by_cases h1 : a1 = a3
    · subst h1; simp [ha]
    · simp [h1]

private lemma localLiftA_one {B : Type} [DecidableEq B] :
    localLiftA (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftA_apply_eq, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b1 = b2 <;> simp [hb]

private lemma localLiftB_one {B : Type} [DecidableEq B] :
    localLiftB (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftB_apply_eq, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a1 = a2 <;> simp [ha]

private def IsSiteALetter {B : Type} : LocalLetter B → Prop
  | .siteA _ => True
  | .siteB _ => False

private def IsSiteBLetter {B : Type} : LocalLetter B → Prop
  | .siteA _ => False
  | .siteB _ => True

private lemma localCircuit_all_siteA {B : Type} [Fintype B] [DecidableEq B]
    (ls : List (LocalLetter B)) (hAll : ∀ l ∈ ls, IsSiteALetter l) :
    ∃ g : SiteGate B, localCircuit ls = localLiftA g := by
  induction ls with
  | nil => exact ⟨1, localLiftA_one.symm⟩
  | cons l rest ih =>
      obtain ⟨gRest, hRest⟩ := ih fun x hx => hAll x (List.mem_cons_of_mem l hx)
      cases l with
      | siteA g =>
          refine ⟨gRest * g, ?_⟩
          simp only [localCircuit, LocalLetter.toMatrix]
          rw [hRest, localLiftA_mul]
      | siteB _ => exact (hAll _ (List.mem_cons_self ..)).elim

private lemma localCircuit_all_siteB {B : Type} [Fintype B] [DecidableEq B]
    (ls : List (LocalLetter B)) (hAll : ∀ l ∈ ls, IsSiteBLetter l) :
    ∃ hL : SiteGate B, localCircuit ls = localLiftB hL := by
  induction ls with
  | nil => exact ⟨1, localLiftB_one.symm⟩
  | cons l rest ih =>
      obtain ⟨hRest, hR⟩ := ih fun x hx => hAll x (List.mem_cons_of_mem l hx)
      cases l with
      | siteA _ => exact (hAll _ (List.mem_cons_self ..)).elim
      | siteB hL =>
          refine ⟨hRest * hL, ?_⟩
          simp only [localCircuit, LocalLetter.toMatrix]
          rw [hR, localLiftB_mul]

/-- **Universal Single-Site Alice Circuit PPT Theorem:**
If every letter in `wordLetters` acts on Alice (`IsSiteALetter`), then the output state is
unconditionally PPT for every positive semidefinite mediator state `ρ`. -/
theorem eq_eq_all_siteA_circuit_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters : List (LocalLetter B)) (hAll : ∀ l ∈ wordLetters, IsSiteALetter l)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef := by
  obtain ⟨g, hg⟩ := localCircuit_all_siteA wordLetters hAll
  rw [hg, partialTranspose_localLiftA_eq]
  apply posSemidef_partialTraceRight
  have hK := posSemidef_kronecker (eq_eq_equatorial_partialTranspose_posSemidef ctx h) hρ
  exact hK.mul_mul_conjTranspose_same (localLiftA g)

private lemma swapPathMatrix_partialTranspose_eq_transpose (M : PMat) :
    Classification.partialTranspose (swapPathMatrix M) =
      swapPathMatrix (Classification.partialTranspose M)ᵀ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rfl

private lemma swapPathMatrix_posSemidef_iff (M : PMat) :
    (swapPathMatrix M).PosSemidef ↔ M.PosSemidef := by
  have hSwap (A : PMat) (hA : A.PosSemidef) : (swapPathMatrix A).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
    refine ⟨?_, ?_⟩
    · ext ⟨a1, b1⟩ ⟨a2, b2⟩
      exact congrFun (congrFun hA.1.eq (b1, a1)) (b2, a2)
    · intro x
      let y : FixedMediatorWords.Path → ℂ := fun p => x (p.2, p.1)
      have hEq : star x ⬝ᵥ (swapPathMatrix A *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, swapPathMatrix, Matrix.submatrix_apply,
          Equiv.prodComm_apply, Pi.star_apply, y]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a1 _ => ?_
        congr 1
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun a2 _ => rfl
      rw [hEq]; exact hA.2 y
  constructor
  · intro hs
    rw [← swapPathMatrix_invol M]; exact hSwap _ hs
  · exact hSwap M

private lemma partialTraceRight_swapWhole_eq {B : Type} [Fintype B] [DecidableEq B]
    (hL : SiteGate B) (M : PMat) (ρ : CMatrix (Bus B) (Bus B)) :
    swapPathMatrix (partialTraceRight (localLiftB hL * (M ⊗ₖ ρ) * (localLiftB hL)ᴴ)) =
      partialTraceRight (localLiftA hL * (swapPathMatrix M ⊗ₖ ρ) * (localLiftA hL)ᴴ) := by
  ext ⟨b1, a1⟩ ⟨b2, a2⟩
  simp only [swapPathMatrix, partialTraceRight]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hLHS :
      (localLiftB hL * (M ⊗ₖ ρ) * (localLiftB hL)ᴴ) ((a1, b1), m) ((a2, b2), m) =
      ∑ b4 : Qubit, ∑ m4 : Bus B, ∑ b3 : Qubit, ∑ m3 : Bus B,
        hL (b1, m) (b3, m3) * (M (a1, b3) (a2, b4) * ρ m3 m4) * star (hL (b2, m) (b4, m4)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · refine Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun m4 _ => ?_
      rw [Matrix.conjTranspose_apply, localLiftB_apply_eq, if_pos rfl,
        Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b3 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m3 _ => ?_
        rw [localLiftB_apply_eq, if_pos rfl, Matrix.kroneckerMap_apply]
      · intro a3 _ ha3; rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun b3 _ => by
          rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun m3 _ => by
            rw [localLiftB_apply_eq, if_neg (Ne.symm ha3)]; simp
      · simp
    · intro a4 _ ha4; exact Finset.sum_eq_zero fun b4 _ =>
        Finset.sum_eq_zero fun m4 _ => by
          rw [Matrix.conjTranspose_apply, localLiftB_apply_eq, if_neg (Ne.symm ha4)]; simp
    · simp
  have hRHS :
      (localLiftA hL * (swapPathMatrix M ⊗ₖ ρ) * (localLiftA hL)ᴴ) ((b1, a1), m) ((b2, a2), m) =
      ∑ b4 : Qubit, ∑ m4 : Bus B, ∑ b3 : Qubit, ∑ m3 : Bus B,
        hL (b1, m) (b3, m3) * (M (a1, b3) (a2, b4) * ρ m3 m4) * star (hL (b2, m) (b4, m4)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b4 _ => ?_
    rw [Finset.sum_eq_single a2]
    · refine Finset.sum_congr rfl fun m4 _ => ?_
      rw [Matrix.conjTranspose_apply, localLiftA_apply_eq, if_pos rfl,
        Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b3 _ => ?_
      rw [Finset.sum_mul, Finset.sum_eq_single a1]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m3 _ => ?_
        rw [localLiftA_apply_eq, if_pos rfl, Matrix.kroneckerMap_apply]
        rfl
      · intro a3 _ ha3; rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun m3 _ => by
          rw [localLiftA_apply_eq, if_neg (Ne.symm ha3)]; simp
      · simp
    · intro a4 _ ha4; exact Finset.sum_eq_zero fun m4 _ => by
        rw [Matrix.conjTranspose_apply, localLiftA_apply_eq, if_neg (Ne.symm ha4)]; simp
    · simp
  exact hLHS.trans hRHS.symm

/-- **Universal Single-Site Bob Circuit PPT Theorem:**
If every letter in `wordLetters` acts on Bob (`IsSiteBLetter`), then the output state is
unconditionally PPT for every positive semidefinite mediator state `ρ`. -/
theorem eq_eq_all_siteB_circuit_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters : List (LocalLetter B)) (hAll : ∀ l ∈ wordLetters, IsSiteBLetter l)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef := by
  obtain ⟨hL, hh⟩ := localCircuit_all_siteB wordLetters hAll
  rw [hh]
  let Out := partialTraceRight (localLiftB hL * (ctx.ω.matrix ⊗ₖ ρ) * (localLiftB hL)ᴴ)
  have hSwapOut : (Classification.partialTranspose (swapPathMatrix Out)).PosSemidef := by
    change (Classification.partialTranspose (swapPathMatrix (partialTraceRight
      (localLiftB hL * (ctx.ω.matrix ⊗ₖ ρ) * (localLiftB hL)ᴴ)))).PosSemidef
    rw [partialTraceRight_swapWhole_eq, partialTranspose_localLiftA_eq]
    apply posSemidef_partialTraceRight
    have hK := posSemidef_kronecker
      (eq_eq_equatorial_partialTranspose_posSemidef ctx.swap (swapMatchingCtx ctx h)) hρ
    exact hK.mul_mul_conjTranspose_same (localLiftA hL)
  rw [swapPathMatrix_partialTranspose_eq_transpose, swapPathMatrix_posSemidef_iff] at hSwapOut
  have hTT := posSemidef_transpose hSwapOut
  simpa using hTT

/-! ## Section 2: Universal Strict-B2 Cross-Order Mixing & `hComparePack` Block Algebra -/

private lemma compressedEffect_posSemidef {M : Type*} [Fintype M] [DecidableEq M]
    {ω : PMat} (hω : ω.PosSemidef)
    (T : CMatrix (FixedMediatorWords.Path × M) (FixedMediatorWords.Path × M)) (k : M) :
    (compressedEffect ω T k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨compressedEffect_isHermitian ω hω.isHermitian T k, ?_⟩
  intro v
  have hωT : ωᵀ.PosSemidef := posSemidef_transpose hω
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hωT
  have hEq : star v ⬝ᵥ (compressedEffect ω T k *ᵥ v) =
      ∑ r : FixedMediatorWords.Path,
        star (fun p : FixedMediatorWords.Path => ∑ b : M, T (r, k) (p, b) * v b) ⬝ᵥ
          (ωᵀ *ᵥ (fun p : FixedMediatorWords.Path => ∑ b : M, T (r, k) (p, b) * v b)) := by
    have hRHS (r : FixedMediatorWords.Path) :
        star (fun p : FixedMediatorWords.Path => ∑ b : M, T (r, k) (p, b) * v b) ⬝ᵥ
          (ωᵀ *ᵥ (fun p : FixedMediatorWords.Path => ∑ b : M, T (r, k) (p, b) * v b)) =
        ∑ q : FixedMediatorWords.Path, ∑ p : FixedMediatorWords.Path, ∑ a : M, ∑ b : M,
          star (v a) * ω p q * star (T (r, k) (q, a)) * T (r, k) (p, b) * v b := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hRHS]
    simp only [dotProduct, Matrix.mulVec, compressedEffect, Pi.star_apply]
    simp_rw [compressedEffect_entry_mid]
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : M, ∑ b : M, ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
            ∑ r : FixedMediatorWords.Path,
              star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b)
        = ∑ a : M, ∑ b : M, ∑ p : FixedMediatorWords.Path, ∑ r : FixedMediatorWords.Path,
            ∑ q : FixedMediatorWords.Path,
              star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : M, ∑ b : M, ∑ r : FixedMediatorWords.Path, ∑ p : FixedMediatorWords.Path,
            ∑ q : FixedMediatorWords.Path,
              star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : M, ∑ r : FixedMediatorWords.Path, ∑ b : M, ∑ p : FixedMediatorWords.Path,
            ∑ q : FixedMediatorWords.Path,
              star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : FixedMediatorWords.Path, ∑ a : M, ∑ b : M, ∑ p : FixedMediatorWords.Path,
            ∑ q : FixedMediatorWords.Path,
              star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
          Finset.sum_comm
      _ = ∑ r : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path, ∑ p : FixedMediatorWords.Path,
            ∑ a : M, ∑ b : M,
              star (v a) * ω p q * star (T (r, k) (q, a)) * T (r, k) (p, b) * v b := by
          refine Finset.sum_congr rfl fun r _ => ?_
          calc ∑ a : M, ∑ b : M, ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
                  star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b)
              = ∑ a : M, ∑ p : FixedMediatorWords.Path, ∑ b : M, ∑ q : FixedMediatorWords.Path,
                  star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ a : M, ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path, ∑ b : M,
                  star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ p : FixedMediatorWords.Path, ∑ a : M, ∑ q : FixedMediatorWords.Path, ∑ b : M,
                  star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
                Finset.sum_comm
            _ = ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path, ∑ a : M, ∑ b : M,
                  star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ q : FixedMediatorWords.Path, ∑ p : FixedMediatorWords.Path, ∑ a : M, ∑ b : M,
                  star (v a) * (ω p q * (star (T (r, k) (q, a)) * T (r, k) (p, b)) * v b) :=
                Finset.sum_comm
            _ = _ :=
                Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hEq]
  exact Finset.sum_nonneg fun r _ => hωT.2 _

private lemma posSemidef_entry_zero_of_diag_zero {M : Type*} [Fintype M] [DecidableEq M]
    {A : CMatrix M M} (hA : A.PosSemidef) {i : M} (hii : A i i = 0) (j : M) :
    A i j = 0 ∧ A j i = 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA
  have h1 : A i j = 0 := by
    by_contra hne
    let t : ℂ := (-((A j j).re + 1) / (Complex.normSq (A i j) : ℂ)) * A i j
    let v : M → ℂ := fun m => (if m = i then t else 0) + (if m = j then 1 else 0)
    have hnn := hA.2 v
    have hns : (Complex.normSq (A i j) : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.mpr hne).ne'
    have hji : A j i = star (A i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.1.eq j) i).symm
    have hij_ne : i ≠ j := fun e => hne (by subst e; exact hii)
    have hQuad : star v ⬝ᵥ (A *ᵥ v) =
        star t * t * A i i + star t * A i j + t * A j i + A j j := by
      have hMulV (x : M) : (A *ᵥ v) x = A x i * t + A x j := by
        simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib]
        have s1 : ∑ y : M, A x y * (if y = i then t else 0) = A x i * t := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro y _ hy; simp [hy]
          · simp
        have s2 : ∑ y : M, A x y * (if y = j then (1 : ℂ) else 0) = A x j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro y _ hy; simp [hy]
          · simp
        rw [s1, s2]
      simp only [dotProduct, Pi.star_apply, hMulV, v, star_add]
      have hTerm (x : M) :
          (star (if x = i then t else 0) + star (if x = j then (1 : ℂ) else 0)) * (A x i * t + A x j) =
          (if x = i then star t * (A x i * t + A x j) else 0) +
          (if x = j then (A x i * t + A x j) else 0) := by
        by_cases hxi : x = i
        · subst hxi; simp [hij_ne]
        · by_cases hxj : x = j
          · subst hxj; simp [hxi]
          · simp [hxi, hxj]
      simp_rw [hTerm, Finset.sum_add_distrib]
      have p1 : ∑ x : M, (if x = i then star t * (A x i * t + A x j) else 0) =
          star t * (A i i * t + A i j) := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have p2 : ∑ x : M, (if x = j then (A x i * t + A x j) else 0) =
          A j i * t + A j j := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [p1, p2]; ring
    rw [hQuad, hii, hji, mul_zero, zero_add] at hnn
    have hMul : star (A i j) * A i j = (Complex.normSq (A i j) : ℂ) :=
      star_mul_self_eq_normSq (A i j)
    have hR1 : star t * A i j = (-((A j j).re + 1) : ℂ) := by
      dsimp only [t]
      rw [star_mul', star_div₀]
      have hNSr : star (Complex.normSq (A i j) : ℂ) = (Complex.normSq (A i j) : ℂ) := by simp
      have hNum : star (-((A j j).re + 1 : ℂ)) = -((A j j).re + 1 : ℂ) := by
        rw [star_neg, star_add, star_one]; simp
      rw [hNSr, hNum]
      have hStep : (-((A j j).re + 1 : ℂ) / (Complex.normSq (A i j) : ℂ)) * star (A i j) * A i j =
          -((A j j).re + 1 : ℂ) * ((star (A i j) * A i j) / (Complex.normSq (A i j) : ℂ)) := by ring
      rw [hStep, hMul, div_self hns, mul_one]
    have hR2 : t * star (A i j) = (-((A j j).re + 1) : ℂ) := by
      dsimp only [t]
      calc -((A j j).re + 1 : ℂ) / (Complex.normSq (A i j) : ℂ) * A i j * star (A i j)
          = -((A j j).re + 1 : ℂ) * ((star (A i j) * A i j) / (Complex.normSq (A i j) : ℂ)) := by ring
        _ = -((A j j).re + 1 : ℂ) := by rw [hMul, div_self hns, mul_one]
    rw [hR1, hR2] at hnn
    have hRe := (Complex.le_def.mp hnn).1
    have hjj_nn : 0 ≤ (A j j).re := by
      have hvj := hA.2 (fun m => if m = j then 1 else 0)
      have hq : star (fun m : M => if m = j then (1 : ℂ) else 0) ⬝ᵥ
          (A *ᵥ (fun m : M => if m = j then (1 : ℂ) else 0)) = A j j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_one]
          · intro y _ hy; simp [hy]
          · simp
        · intro x _ hx; simp [hx]
        · simp
      rw [hq] at hvj
      exact (Complex.le_def.mp hvj).1
    simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.one_re,
      Complex.ofReal_re] at hRe
    linarith
  refine ⟨h1, ?_⟩
  have hji : A j i = star (A i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.1.eq j) i).symm
  rw [hji, h1, star_zero]

/-- **Universal Strict-B2 Cross-Order Mixing Theorem:**
In every `EquatorialMatchingContext ctx`, there exists an output `k` and opposite-order inputs
`u.1 = 0, v.1 = 1` with `(compressedEffect ω T k) u u ≠ 0 ∧ (compressedEffect ω T k) v v ≠ 0`. -/
theorem eq_eq_cross_order_effect_exists {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    ∃ (k u v : Bus B), u.1 = 0 ∧ v.1 = 1 ∧
      compressedEffect ctx.ω.matrix ctx.T k u u ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T k v v ≠ 0 := by
  by_contra hNone
  let D := compressedEffect ctx.ω.matrix ctx.T
  let S0 : Finset (Bus B) := Finset.univ.filter fun k => ∀ v : Bus B, v.1 = 1 → D k v v = 0
  have hD_ord0 (k : Bus B) (hk : k ∈ S0) (a b : Bus B) (ha : a.1 = 1 ∨ b.1 = 1) : D k a b = 0 := by
    have hV : ∀ v : Bus B, v.1 = 1 → D k v v = 0 := (Finset.mem_filter.mp hk).2
    have hPos := compressedEffect_posSemidef ctx.ω.positive ctx.T k
    rcases ha with ha1 | hb1
    · exact (posSemidef_entry_zero_of_diag_zero hPos (hV a ha1) b).1
    · exact (posSemidef_entry_zero_of_diag_zero hPos (hV b hb1) a).2
  have hD_ord1 (k : Bus B) (hk : k ∉ S0) (a b : Bus B) (ha : a.1 = 0 ∨ b.1 = 0) : D k a b = 0 := by
    have hEx : ∃ v : Bus B, v.1 = 1 ∧ D k v v ≠ 0 := by
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      push_neg at hk
      exact hk
    obtain ⟨v, hv1, hvne⟩ := hEx
    have hU : ∀ u : Bus B, u.1 = 0 → D k u u = 0 := fun u hu0 => by
      by_contra hune
      exact hNone ⟨k, u, v, hu0, hv1, hune, hvne⟩
    have hPos := compressedEffect_posSemidef ctx.ω.positive ctx.T k
    rcases ha with ha0 | hb0
    · exact (posSemidef_entry_zero_of_diag_zero hPos (hU a ha0) b).1
    · exact (posSemidef_entry_zero_of_diag_zero hPos (hU b hb0) a).2
  have hSumP0 : ∑ k ∈ S0, D k = orderProj (B := B) 0 := by
    have hTot : ∑ k : Bus B, D k = (1 : CMatrix (Bus B) (Bus B)) :=
      sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1
    ext a b
    have hSplit : (∑ k : Bus B, D k) a b = (∑ k ∈ S0, D k) a b + (∑ k ∈ S0ᶜ, D k) a b := by
      simp only [Matrix.sum_apply]
      rw [← Finset.sum_add_sum_compl S0 (fun k => D k a b)]
    have hTot_ab : (∑ k : Bus B, D k) a b = (1 : CMatrix (Bus B) (Bus B)) a b :=
      congrFun (congrFun hTot a) b
    by_cases ha0 : a.1 = 0
    · have hCompl0 : (∑ k ∈ S0ᶜ, D k) a b = 0 := by
        simp only [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun k hk => hD_ord1 k (Finset.mem_compl.mp hk) a b (Or.inl ha0)
      rw [hCompl0, add_zero] at hSplit
      rw [← hSplit, hTot_ab]
      by_cases hab : a = b
      · subst hab; simp [orderProj, ha0]
      · simp [orderProj, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    · have ha1 : a.1 = 1 := (fin2_cases a.1).resolve_left ha0
      have hS00 : (∑ k ∈ S0, D k) a b = 0 := by
        simp only [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun k hk => hD_ord0 k hk a b (Or.inl ha1)
      rw [hS00]
      by_cases hab : a = b
      · subst hab; simp [orderProj, ha0]
      · simp [orderProj, Matrix.diagonal_apply_ne _ hab]
  rcases quantum_shadow_dichotomy ctx with hB1 | ⟨_, _, _, _, _, _, hInd⟩
  · exact strict_not_diagonal ctx h hB1
  · let coeff : Option (Bus B) → ℝ := fun o =>
      match o with
      | none => -1
      | some k => if k ∈ S0 then 1 else 0
    have hLin0 : ∑ o : Option (Bus B), coeff o •
        Option.elim' (orderProj (B := B) 0) (compressedEffect ctx.ω.matrix ctx.T) o = 0 := by
      rw [Fintype.sum_option]
      simp only [coeff, Option.elim', neg_one_smul]
      have hS : ∑ k : Bus B, (if k ∈ S0 then (1 : ℝ) else 0) • D k = ∑ k ∈ S0, D k := by
        have hIte : ∀ k : Bus B, (if k ∈ S0 then (1 : ℝ) else 0) • D k = if k ∈ S0 then D k else 0 :=
          fun k => by split_ifs <;> simp
        simp_rw [hIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp
      change -(orderProj (B := B) 0) + ∑ k : Bus B, (if k ∈ S0 then (1 : ℝ) else 0) • D k = 0
      rw [hS, hSumP0, neg_add_cancel]
    have hZero := Fintype.linearIndependent_iff.mp hInd coeff hLin0 none
    simp [coeff] at hZero

private def reflBlock {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (i j : Bus B) : PMat :=
  fun p q => reachedOrderReflection ctx (p, i) (q, j)

private def gateBlock {B : Type} (T : Gate B) (k i : Bus B) : PMat :=
  fun p q => T (p, k) (q, i)

/-- **Universal `hComparePack` Block Identities:**
From `reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ 1) = K' ⊗ₖ Matrix.diagonal f`:
1. `i ≠ j → R_{i, j} * ω = 0`,
2. `R_{i, i} * ω = f i • K'`,
3. `R_{i, i} * K' = f i • ω`. -/
theorem eq_eq_compare_block_identities {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (K' : PMat) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = K' ⊗ₖ Matrix.diagonal f) :
    (∀ i j, i ≠ j → reflBlock ctx i j * ctx.ω.matrix = 0) ∧
    (∀ i, reflBlock ctx i i * ctx.ω.matrix = f i • K') ∧
    (∀ i, reflBlock ctx i i * K' = f i • ctx.ω.matrix) := by
  have hBlk (i j : Bus B) :
      reflBlock ctx i j * ctx.ω.matrix = (Matrix.diagonal f i j) • K' := by
    ext p q
    have hEnt := congrFun (congrFun hCompare (p, i)) (q, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at hEnt
    have hL : ∑ r : FixedMediatorWords.Path, ∑ m : Bus B,
        reachedOrderReflection ctx (p, i) (r, m) *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (r, m) (q, j) =
        (reflBlock ctx i j * ctx.ω.matrix) p q := by
      simp only [Matrix.mul_apply, reflBlock, Matrix.kroneckerMap_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm; simp [hm]
      · simp
    rw [hL] at hEnt
    simpa [Matrix.kroneckerMap_apply, Matrix.smul_apply, mul_comm] using hEnt
  have hOff : ∀ i j, i ≠ j → reflBlock ctx i j * ctx.ω.matrix = 0 := fun i j hij => by
    rw [hBlk i j, Matrix.diagonal_apply_ne _ hij, zero_smul]
  have hDiag : ∀ i, reflBlock ctx i i * ctx.ω.matrix = f i • K' := fun i => by
    rw [hBlk i i, Matrix.diagonal_apply_eq]
  have hRsq : reachedOrderReflection ctx * reachedOrderReflection ctx = 1 := by
    have hZsq : outputOrderSign (M := Bus B) Prod.fst * outputOrderSign (M := Bus B) Prod.fst = 1 := by
      ext x y
      simp only [outputOrderSign, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; split_ifs <;> simp
      · simp [hxy]
    calc reachedOrderReflection ctx * reachedOrderReflection ctx
        = ctx.Tᴴ * (outputOrderSign Prod.fst * (ctx.T * ctx.Tᴴ) * outputOrderSign Prod.fst) * ctx.T := by
          simp only [reachedOrderReflection, Matrix.mul_assoc]
      _ = ctx.Tᴴ * (outputOrderSign Prod.fst * outputOrderSign Prod.fst) * ctx.T := by
          rw [(ctx.hG_unit _ ctx.hT_mem).2, Matrix.mul_one]
      _ = 1 := by rw [hZsq, Matrix.mul_one, (ctx.hG_unit _ ctx.hT_mem).1]
  have hK' : ∀ i, reflBlock ctx i i * K' = f i • ctx.ω.matrix := by
    intro i
    have hfi2 : f i * f i = 1 := by rcases hf i with h1 | h1 <;> rw [h1] <;> norm_num
    have hSum : (∑ k : Bus B, reflBlock ctx i k * (reflBlock ctx k i * ctx.ω.matrix)) = ctx.ω.matrix := by
      ext p q
      have h1 : (reachedOrderReflection ctx * (reachedOrderReflection ctx *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) (p, i) (q, i) = ctx.ω.matrix p q := by
        rw [← Matrix.mul_assoc, hRsq, Matrix.one_mul]
        simp [Matrix.kroneckerMap_apply]
      rw [← h1, Matrix.mul_apply]
      rw [Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B)]
      simp only [Matrix.sum_apply]
      symm
      calc ∑ r : FixedMediatorWords.Path, ∑ k : Bus B,
              reachedOrderReflection ctx (p, i) (r, k) *
                (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (r, k) (q, i)
          = ∑ k : Bus B, ∑ r : FixedMediatorWords.Path,
              reachedOrderReflection ctx (p, i) (r, k) *
                (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (r, k) (q, i) :=
            Finset.sum_comm
        _ = ∑ k : Bus B, (reflBlock ctx i k * (reflBlock ctx k i * ctx.ω.matrix)) p q := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun r _ => ?_
            change reachedOrderReflection ctx (p, i) (r, k) *
                (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (r, k) (q, i) =
              reflBlock ctx i k p r * (reflBlock ctx k i * ctx.ω.matrix) r q
            congr 1
            rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B)]
            simp only [Matrix.mul_apply, reflBlock, Matrix.kroneckerMap_apply, Matrix.one_apply]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro m _ hm; simp [hm]
            · simp
    have hSingle : ∑ k : Bus B, reflBlock ctx i k * (reflBlock ctx k i * ctx.ω.matrix) =
        reflBlock ctx i i * (reflBlock ctx i i * ctx.ω.matrix) := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; rw [hOff k i hki, Matrix.mul_zero]
      · simp
    rw [hSingle, hDiag i, Matrix.mul_smul] at hSum
    have hMul := congrArg (f i • ·) hSum
    simpa only [smul_smul, hfi2, one_smul] using hMul
  exact ⟨hOff, hDiag, hK'⟩

/-! ## Section 3: Universal Component-Permuting Terminal Kill (`eq_eq_component_permuting_false`) -/

/-- A gate `T : Gate B` is **component-permuting** for a matching `H` if it maps each connected
component `C : GraphComp H hH` purely into a single connected component `C' : GraphComp H hH`. -/
def IsComponentPermuting {B : Type} [Fintype B] [DecidableEq B]
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (T : Gate B) : Prop :=
  ∀ C : GraphComp H hH, ∃ C' : GraphComp H hH,
    ∀ (p q : FixedMediatorWords.Path) (k i : Bus B),
      compOf H hH i = C → compOf H hH k ≠ C' → T (p, k) (q, i) = 0

private lemma isComponentPermuting_one {B : Type} [Fintype B] [DecidableEq B]
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) :
    IsComponentPermuting H hH (1 : Gate B) := by
  intro C
  refine ⟨C, fun p q k i hi hk => ?_⟩
  have hne : (p, k) ≠ (q, i) := fun h => hk (by
    have hki : k = i := congrArg Prod.snd h
    rw [hki, hi])
  exact Matrix.one_apply_ne hne

private lemma isComponentPermuting_mul {B : Type} [Fintype B] [DecidableEq B]
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    {T₁ T₂ : Gate B}
    (h₁ : IsComponentPermuting H hH T₁) (h₂ : IsComponentPermuting H hH T₂) :
    IsComponentPermuting H hH (T₁ * T₂) := by
  intro C
  obtain ⟨C₁, hC₁⟩ := h₂ C
  obtain ⟨C₂, hC₂⟩ := h₁ C₁
  refine ⟨C₂, fun p q k i hi hk => ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : compOf H hH m = C₁
  · rw [hC₂ p r k m hm hk, zero_mul]
  · rw [hC₁ r q m i hi hm, mul_zero]

private lemma isComponentPermuting_localCircuit {B : Type} [Fintype B] [DecidableEq B]
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (ls : List (LocalLetter B))
    (hAll : ∀ l ∈ ls, IsComponentPermuting H hH l.toMatrix) :
    IsComponentPermuting H hH (localCircuit ls) := by
  induction ls with
  | nil => exact isComponentPermuting_one H hH
  | cons l rest ih =>
      simp only [localCircuit]
      exact isComponentPermuting_mul H hH
        (ih fun x hx => hAll x (List.mem_cons_of_mem l hx))
        (hAll l (List.mem_cons_self ..))

private lemma reflBlock_eq_sum_gateBlock {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (i j : Bus B) :
    reflBlock ctx i j =
      ∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) •
        ((gateBlock ctx.T k i)ᴴ * gateBlock ctx.T k j) := by
  ext p q
  simp only [reflBlock, reachedOrderReflection, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single k]
    · simp only [Matrix.conjTranspose_apply, gateBlock, outputOrderSign, Matrix.diagonal_apply_eq]; ring
    · intro m _ hm; simp [outputOrderSign, hm]
    · simp
  · intro s _ hs; exact Finset.sum_eq_zero fun m _ => by simp [outputOrderSign, hs]
  · simp

private lemma unitarity_sum_gateBlock {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (i j : Bus B) :
    ∑ k : Bus B, (gateBlock ctx.T k i)ᴴ * gateBlock ctx.T k j =
      if i = j then (1 : PMat) else 0 := by
  ext p q
  have hU := congrFun (congrFun (ctx.hG_unit _ ctx.hT_mem).1 (p, i)) (q, j)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, gateBlock]
  rw [Finset.sum_comm]
  by_cases hij : i = j
  · subst hij; simpa [Matrix.one_apply, Matrix.conjTranspose_apply] using hU
  · simpa [hij, Matrix.one_apply, Matrix.conjTranspose_apply] using hU

private lemma compressedEffect_eq_trace_gateBlock {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (k i j : Bus B) :
    compressedEffect ctx.ω.matrix ctx.T k i j =
      ((gateBlock ctx.T k i)ᴴ * gateBlock ctx.T k j * ctx.ω.matrix).trace := by
  simp only [compressedEffect]
  simp_rw [compressedEffect_entry_mid]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    gateBlock, Finset.mul_sum, Finset.sum_mul]
  calc ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path, ∑ r : FixedMediatorWords.Path,
          ctx.ω.matrix p q * (star (ctx.T (r, k) (q, i)) * ctx.T (r, k) (p, j))
      = ∑ q : FixedMediatorWords.Path, ∑ p : FixedMediatorWords.Path, ∑ r : FixedMediatorWords.Path,
          ctx.ω.matrix p q * (star (ctx.T (r, k) (q, i)) * ctx.T (r, k) (p, j)) :=
        Finset.sum_comm
    _ = ∑ q : FixedMediatorWords.Path, ∑ p : FixedMediatorWords.Path, ∑ r : FixedMediatorWords.Path,
          star (ctx.T (r, k) (q, i)) * ctx.T (r, k) (p, j) * ctx.ω.matrix p q :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun r _ => by ring

private lemma comp_card_eq_of_isComponentPermuting {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hPerm : IsComponentPermuting h.H h.hermitian ctx.T) :
    ∃ π : Equiv.Perm (GraphComp h.H h.hermitian),
      (∀ C : GraphComp h.H h.hermitian,
        (compSet h.H h.hermitian (π C)).card = (compSet h.H h.hermitian C).card) ∧
      (∀ (C : GraphComp h.H h.hermitian) (p q : FixedMediatorWords.Path) (k i : Bus B),
        compOf h.H h.hermitian i = C → compOf h.H h.hermitian k ≠ π C → ctx.T (p, k) (q, i) = 0) := by
  choose φ hφ using hPerm
  have hCardPath : Fintype.card FixedMediatorWords.Path = 4 := by
    change Fintype.card (Fin 2 × Fin 2) = 4
    decide
  have hT_block_sum (C : GraphComp h.H h.hermitian) :
      ∑ k ∈ compSet h.H h.hermitian (φ C), ∑ i ∈ compSet h.H h.hermitian C,
        ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
          Complex.normSq (ctx.T (p, k) (q, i)) =
      (4 * (compSet h.H h.hermitian C).card : ℝ) := by
    have hUnit (i : Bus B) (hi : i ∈ compSet h.H h.hermitian C) (q : FixedMediatorWords.Path) :
        ∑ k ∈ compSet h.H h.hermitian (φ C), ∑ p : FixedMediatorWords.Path,
          Complex.normSq (ctx.T (p, k) (q, i)) = 1 := by
      have hU := congrFun (congrFun (ctx.hG_unit _ ctx.hT_mem).1 (q, i)) (q, i)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq] at hU
      have hNorm : ∑ p : FixedMediatorWords.Path, ∑ k : Bus B,
          Complex.normSq (ctx.T (p, k) (q, i)) = (1 : ℝ) := by
        have hC : ((∑ p : FixedMediatorWords.Path, ∑ k : Bus B,
            Complex.normSq (ctx.T (p, k) (q, i)) : ℝ) : ℂ) = 1 := by
          push_cast
          convert hU using 1
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, star_mul_self_eq_normSq]
        exact_mod_cast hC
      rw [← hNorm]
      calc ∑ k ∈ compSet h.H h.hermitian (φ C), ∑ p : FixedMediatorWords.Path,
              Complex.normSq (ctx.T (p, k) (q, i))
          = ∑ k : Bus B, ∑ p : FixedMediatorWords.Path,
              Complex.normSq (ctx.T (p, k) (q, i)) := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk
            have hne : compOf h.H h.hermitian k ≠ φ C := by simpa [compSet] using hk
            have hiC : compOf h.H h.hermitian i = C := by simpa [compSet] using hi
            exact Finset.sum_eq_zero fun p _ => by rw [hφ C p q k i hiC hne, map_zero]
        _ = _ := Finset.sum_comm
    calc ∑ k ∈ compSet h.H h.hermitian (φ C), ∑ i ∈ compSet h.H h.hermitian C,
            ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
              Complex.normSq (ctx.T (p, k) (q, i))
        = ∑ i ∈ compSet h.H h.hermitian C, ∑ q : FixedMediatorWords.Path,
            ∑ k ∈ compSet h.H h.hermitian (φ C), ∑ p : FixedMediatorWords.Path,
              Complex.normSq (ctx.T (p, k) (q, i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          trans ∑ k ∈ compSet h.H h.hermitian (φ C), ∑ q : FixedMediatorWords.Path,
              ∑ p : FixedMediatorWords.Path, Complex.normSq (ctx.T (p, k) (q, i))
          · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
          · rw [Finset.sum_comm]
      _ = ∑ i ∈ compSet h.H h.hermitian C, ∑ q : FixedMediatorWords.Path, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun q _ => hUnit i hi q
      _ = (4 * (compSet h.H h.hermitian C).card : ℝ) := by
          simp [hCardPath]; ring
  have hPre_le (C' : GraphComp h.H h.hermitian) :
      ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), (compSet h.H h.hermitian C).card ≤
        (compSet h.H h.hermitian C').card := by
    have hRow (k : Bus B) (p : FixedMediatorWords.Path) :
        ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), ∑ i ∈ compSet h.H h.hermitian C,
          ∑ q : FixedMediatorWords.Path, Complex.normSq (ctx.T (p, k) (q, i)) ≤ 1 := by
      have hU := congrFun (congrFun (ctx.hG_unit _ ctx.hT_mem).2 (p, k)) (p, k)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq] at hU
      have hTot : ∑ q : FixedMediatorWords.Path, ∑ i : Bus B,
          Complex.normSq (ctx.T (p, k) (q, i)) = (1 : ℝ) := by
        have hC : ((∑ q : FixedMediatorWords.Path, ∑ i : Bus B,
            Complex.normSq (ctx.T (p, k) (q, i)) : ℝ) : ℂ) = 1 := by
          push_cast
          convert hU using 1
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply, mul_star_self_eq_normSq]
        exact_mod_cast hC
      rw [← hTot, Finset.sum_comm]
      have hDisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun C => φ C = C')))
          (compSet h.H h.hermitian) := by
        intro C1 _ C2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
          hne ((by simpa [compSet] using hx1 : compOf h.H h.hermitian x = C1).symm.trans
            (by simpa [compSet] using hx2))
      rw [← Finset.sum_biUnion hDisj]
      exact Finset.sum_le_univ_sum_of_nonneg fun i =>
        Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
    have hSum : (4 * ∑ C ∈ Finset.univ.filter (fun C => φ C = C'),
          (compSet h.H h.hermitian C).card : ℝ) ≤
        (4 * (compSet h.H h.hermitian C').card : ℝ) := by
      calc (4 * ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), (compSet h.H h.hermitian C).card : ℝ)
          = ∑ C ∈ Finset.univ.filter (fun C => φ C = C'),
              (4 * (compSet h.H h.hermitian C).card : ℝ) := by
            push_cast; rw [Finset.mul_sum]
        _ = ∑ C ∈ Finset.univ.filter (fun C => φ C = C'),
              ∑ k ∈ compSet h.H h.hermitian C', ∑ i ∈ compSet h.H h.hermitian C,
                ∑ p : FixedMediatorWords.Path, ∑ q : FixedMediatorWords.Path,
                  Complex.normSq (ctx.T (p, k) (q, i)) := by
            refine Finset.sum_congr rfl fun C hC => ?_
            have hEq : φ C = C' := (Finset.mem_filter.mp hC).2
            rw [← hEq, hT_block_sum C]
        _ = ∑ k ∈ compSet h.H h.hermitian C', ∑ p : FixedMediatorWords.Path,
              ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), ∑ i ∈ compSet h.H h.hermitian C,
                ∑ q : FixedMediatorWords.Path, Complex.normSq (ctx.T (p, k) (q, i)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            trans ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), ∑ p : FixedMediatorWords.Path,
                ∑ i ∈ compSet h.H h.hermitian C, ∑ q : FixedMediatorWords.Path,
                  Complex.normSq (ctx.T (p, k) (q, i))
            · refine Finset.sum_congr rfl fun C _ => Finset.sum_comm
            · rw [Finset.sum_comm]
        _ ≤ ∑ k ∈ compSet h.H h.hermitian C', ∑ p : FixedMediatorWords.Path, (1 : ℝ) := by
            exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun p _ => hRow k p
        _ = (4 * (compSet h.H h.hermitian C').card : ℝ) := by
            simp [hCardPath]; ring
    have hNat : ((∑ C ∈ Finset.univ.filter (fun C => φ C = C'),
          (compSet h.H h.hermitian C).card : ℕ) : ℝ) ≤
        ((compSet h.H h.hermitian C').card : ℝ) := by
      have h4 : (4 : ℝ) * ((∑ C ∈ Finset.univ.filter (fun C => φ C = C'),
          (compSet h.H h.hermitian C).card : ℕ) : ℝ) ≤
        (4 : ℝ) * ((compSet h.H h.hermitian C').card : ℝ) := by simpa using hSum
      linarith
    exact_mod_cast hNat
  have hPre_eq (C' : GraphComp h.H h.hermitian) :
      ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), (compSet h.H h.hermitian C).card =
        (compSet h.H h.hermitian C').card := by
    have hTotEq : ∑ C' : GraphComp h.H h.hermitian,
        ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), (compSet h.H h.hermitian C).card =
        ∑ C' : GraphComp h.H h.hermitian, (compSet h.H h.hermitian C').card := by
      exact Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) (f := fun C => (compSet h.H h.hermitian C).card)
    by_contra hNe
    have hLt : ∑ C ∈ Finset.univ.filter (fun C => φ C = C'), (compSet h.H h.hermitian C).card <
        (compSet h.H h.hermitian C').card := lt_of_le_of_ne (hPre_le C') hNe
    have hSumLt := Finset.sum_lt_sum (fun x _ => hPre_le x) ⟨C', Finset.mem_univ C', hLt⟩
    exact (ne_of_lt hSumLt) hTotEq
  have hSurj : Function.Surjective φ := by
    intro C'
    have hPos : 0 < (compSet h.H h.hermitian C').card := by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep C'
      exact Finset.card_pos.mpr ⟨v, by simp [compSet, compOf]⟩
    rw [← hPre_eq C'] at hPos
    obtain ⟨C, hC, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPos.ne'
    exact ⟨C, (Finset.mem_filter.mp hC).2⟩
  have hBij : Function.Bijective φ := ⟨Finite.injective_iff_surjective.mpr hSurj, hSurj⟩
  let π : Equiv.Perm (GraphComp h.H h.hermitian) := Equiv.ofBijective φ hBij
  refine ⟨π, fun C => ?_, hφ⟩
  have hFilt : Finset.univ.filter (fun x => φ x = φ C) = {C} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hBij.1.eq_iff
  have hE := hPre_eq (φ C)
  rw [hFilt, Finset.sum_singleton] at hE
  exact hE.symm

/-- **UNIVERSAL COMPONENT-PERMUTING TERMINAL KILL (`eq_eq_component_permuting_false`):**
Works across 100% of `EquatorialMatchingContext ctx` (BOTH Cell 1 AND Cell 2!), ALL `rest ≥ 2`,
ALL `ω`, ALL `K'`, ALL clocks: no component-permuting terminal `ctx.T` can satisfy `hComparePack`. -/
theorem eq_eq_component_permuting_false {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (K' : PMat) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = K' ⊗ₖ Matrix.diagonal f)
    (hPerm : IsComponentPermuting h.H h.hermitian ctx.T) : False := by
  obtain ⟨π, hCardEq, hZero⟩ := comp_card_eq_of_isComponentPermuting ctx h hPerm
  obtain ⟨hOff, _, _⟩ := eq_eq_compare_block_identities ctx K' f hf hCompare
  -- Step 1: Every 2-vertex `H`-component `C` must map to a SAME-ORDER 2-vertex `H`-component `π C`!
  have hImgSameOrd (C : GraphComp h.H h.hermitian) (hC2 : (compSet h.H h.hermitian C).card = 2) :
      ∀ k l : Bus B, k ∈ compSet h.H h.hermitian (π C) → l ∈ compSet h.H h.hermitian (π C) →
        k.1 = l.1 := by
    intro k l hk hl
    by_contra hCross
    have hkl : k ≠ l := fun e => hCross (congrArg Prod.fst e)
    have hC'2 : (compSet h.H h.hermitian (π C)).card = 2 := (hCardEq C).trans hC2
    have hSetC' : compSet h.H h.hermitian (π C) = {k, l} := by
      have hSub : ({k, l} : Finset (Bus B)) ⊆ compSet h.H h.hermitian (π C) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hk
        · rw [Finset.mem_singleton.mp hx2]; exact hl
      exact (Finset.eq_of_subset_of_card_le hSub (by rw [hC'2, Finset.card_pair hkl])).symm
    obtain ⟨i, j, hij, hSetC⟩ : ∃ i j : Bus B, i ≠ j ∧ compSet h.H h.hermitian C = {i, j} :=
      Finset.card_eq_two.mp hC2
    have hiC : compOf h.H h.hermitian i = C := by
      have : i ∈ compSet h.H h.hermitian C := by rw [hSetC]; simp
      simpa [compSet] using this
    have hjC : compOf h.H h.hermitian j = C := by
      have : j ∈ compSet h.H h.hermitian C := by rw [hSetC]; simp
      simpa [compSet] using this
    have hHij : h.H i j ≠ 0 := by
      have hReach : graphReach h.H i j :=
        (compOf_eq_iff h.H h.hermitian i j).mp (hiC.trans hjC.symm)
      by_contra h0
      have hEq : i = j := by
        have hGen : ∀ {u : Bus B}, graphReach h.H i u → i = u := by
          intro u hR
          induction hR with
          | refl => rfl
          | tail hR' hStep ih =>
              rename_i b c
              have hbc : b ≠ c := hStep.1
              have hHbc : h.H b c ≠ 0 := hStep.2
              have hcC : compOf h.H h.hermitian c = C := by
                rw [← hiC, compOf_eq_iff]
                exact (graphReach_equiv h.H h.hermitian).symm (Relation.ReflTransGen.tail hR' hStep)
              have hcMem : c ∈ ({i, j} : Finset (Bus B)) := by
                rw [← hSetC]; simpa [compSet] using hcC
              rw [← ih] at hHbc hbc
              rcases Finset.mem_insert.mp hcMem with rfl | hc2
              · exact (hbc rfl).elim
              · rw [Finset.mem_singleton.mp hc2] at hHbc; exact (hHbc h0).elim
        exact hGen hReach
      exact hij hEq
    have hOut0 (m : Bus B) (hm : m ∉ ({k, l} : Finset (Bus B))) :
        gateBlock ctx.T m i = 0 ∧ gateBlock ctx.T m j = 0 := by
      have hmNe : compOf h.H h.hermitian m ≠ π C := by
        intro hEq; apply hm; rw [← hSetC']; simpa [compSet] using hEq
      exact ⟨by ext p q; exact hZero C p q m i hiC hmNe,
             by ext p q; exact hZero C p q m j hjC hmNe⟩
    let A := (gateBlock ctx.T k i)ᴴ * gateBlock ctx.T k j
    let E := (gateBlock ctx.T l i)ᴴ * gateBlock ctx.T l j
    have hAdd : A + E = 0 := by
      have hU := unitarity_sum_gateBlock ctx i j
      rw [if_neg hij] at hU
      have hSub : ∑ m : Bus B, (gateBlock ctx.T m i)ᴴ * gateBlock ctx.T m j = A + E := by
        calc _ = ∑ m ∈ ({k, l} : Finset (Bus B)), (gateBlock ctx.T m i)ᴴ * gateBlock ctx.T m j := by
              symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro m _ hm
              have hmi : gateBlock ctx.T m i = 0 := (hOut0 m hm).1
              rw [hmi, Matrix.conjTranspose_zero, Matrix.zero_mul]
          _ = A + E := Finset.sum_pair hkl
      rw [← hSub, hU]
    have hSub0 : (A - E) * ctx.ω.matrix = 0 := by
      have hR := hOff i j hij
      rw [reflBlock_eq_sum_gateBlock] at hR
      have hPair : ∑ m : Bus B, (if m.1 = 0 then (1 : ℂ) else -1) •
          ((gateBlock ctx.T m i)ᴴ * gateBlock ctx.T m j) =
          (if k.1 = 0 then (1 : ℂ) else -1) • (A - E) := by
        calc _ = ∑ m ∈ ({k, l} : Finset (Bus B)), (if m.1 = 0 then (1 : ℂ) else -1) •
              ((gateBlock ctx.T m i)ᴴ * gateBlock ctx.T m j) := by
              symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro m _ hm
              have hmi : gateBlock ctx.T m i = 0 := (hOut0 m hm).1
              rw [hmi, Matrix.conjTranspose_zero, Matrix.zero_mul, smul_zero]
          _ = (if k.1 = 0 then (1 : ℂ) else -1) • A + (if l.1 = 0 then (1 : ℂ) else -1) • E :=
              Finset.sum_pair hkl
          _ = (if k.1 = 0 then (1 : ℂ) else -1) • (A - E) := by
              rcases fin2_cases k.1 with hk0 | hk1 <;> rcases fin2_cases l.1 with hl0 | hl1
              · exact (hCross (hk0.trans hl0.symm)).elim
              · simp [hk0, hl1, sub_eq_add_neg]
              · simp [hk1, hl0, sub_eq_add_neg]
              · exact (hCross (hk1.trans hl1.symm)).elim
      rw [hPair, Matrix.smul_mul] at hR
      have hSgn : (if k.1 = 0 then (1 : ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
      exact (smul_eq_zero.mp hR).resolve_left hSgn
    have hAω : A * ctx.ω.matrix = 0 := by
      have h1 : (A + E) * ctx.ω.matrix = 0 := by rw [hAdd, Matrix.zero_mul]
      have h2 : (2 : ℂ) • (A * ctx.ω.matrix) = 0 := by
        calc (2 : ℂ) • (A * ctx.ω.matrix) = (A + E) * ctx.ω.matrix + (A - E) * ctx.ω.matrix := by
              rw [Matrix.add_mul, Matrix.sub_mul]; ext p q; simp; ring
          _ = 0 := by rw [h1, hSub0, add_zero]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hAllEff0 (m : Bus B) : compressedEffect ctx.ω.matrix ctx.T m i j = 0 := by
      rw [compressedEffect_eq_trace_gateBlock]
      by_cases hmk : m = k
      · subst hmk; change (A * ctx.ω.matrix).trace = 0; rw [hAω, Matrix.trace_zero]
      · by_cases hml : m = l
        · subst hml
          have hEω : E * ctx.ω.matrix = 0 := by
            have h1 : (A + E) * ctx.ω.matrix = 0 := by rw [hAdd, Matrix.zero_mul]
            rw [Matrix.add_mul, hAω, zero_add] at h1; exact h1
          change (E * ctx.ω.matrix).trace = 0; rw [hEω, Matrix.trace_zero]
        · have hm : m ∉ ({k, l} : Finset (Bus B)) := by simp [hmk, hml]
          have hmi : gateBlock ctx.T m i = 0 := (hOut0 m hm).1
          rw [hmi, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    have hKerEji : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
      refine ⟨fun m => ?_, fun c => ?_⟩
      · simp [Matrix.trace_mul_single, hAllEff0 m]
      · simp [Matrix.trace_mul_single, orderProj, Matrix.diagonal_apply_ne _ hij]
    have hTr0 := ((h.kernel _).mp hKerEji).2
    simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at hTr0
    exact hHij hTr0
  -- Step 2: Because `π` is a bijection on 2-vertex components, EVERY 2-vertex component is same-order!
  have hAll2SameOrd (C : GraphComp h.H h.hermitian) (hC2 : (compSet h.H h.hermitian C).card = 2) :
      ∀ i j : Bus B, i ∈ compSet h.H h.hermitian C → j ∈ compSet h.H h.hermitian C → i.1 = j.1 := by
    have hPre2 : (compSet h.H h.hermitian (π.symm C)).card = 2 := by
      have h1 := hCardEq (π.symm C)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm.trans hC2
    have hImg := hImgSameOrd (π.symm C) hPre2
    rw [Equiv.apply_symm_apply] at hImg
    exact hImg
  -- Step 3: Every component (size 1 or size 2) is same-order, contradicting `eq_eq_cross_order_effect_exists`!
  have hAllCompSameOrd (C : GraphComp h.H h.hermitian) (i j : Bus B)
      (hi : i ∈ compSet h.H h.hermitian C) (hj : j ∈ compSet h.H h.hermitian C) : i.1 = j.1 := by
    have hLe2 := h.small C
    by_cases hC2 : (compSet h.H h.hermitian C).card = 2
    · exact hAll2SameOrd C hC2 i j hi hj
    · have hLe1 : (compSet h.H h.hermitian C).card ≤ 1 := by omega
      have hij : i = j := Finset.card_le_one.mp hLe1 i hi j hj
      rw [hij]
  obtain ⟨k, u, v, hu0, hv1, huNe, hvNe⟩ := eq_eq_cross_order_effect_exists ctx h
  have hSupport (m : Bus B) (hmNe : compressedEffect ctx.ω.matrix ctx.T k m m ≠ 0) :
      compOf h.H h.hermitian k = π (compOf h.H h.hermitian m) := by
    by_contra hNe
    apply hmNe
    rw [compressedEffect_eq_trace_gateBlock]
    have h0 : gateBlock ctx.T k m = 0 := by
      ext p q; exact hZero (compOf h.H h.hermitian m) p q k m rfl hNe
    rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have hSameComp : compOf h.H h.hermitian u = compOf h.H h.hermitian v :=
    π.injective ((hSupport u huNe).symm.trans (hSupport v hvNe))
  have hOrdEq := hAllCompSameOrd (compOf h.H h.hermitian u) u v
    (by simp [compSet]) (by simp [compSet, hSameComp])
  rw [hu0, hv1] at hOrdEq
  exact zero_ne_one hOrdEq

/-- **Guaranteed Non-Component-Permuting Letter in `wordLetters'`:**
Combining `eq_eq_component_permuting_false` with closure of `IsComponentPermuting` under
`localCircuit`, every admitted `wordLetters'` MUST contain a non-component-permuting letter. -/
theorem eq_eq_exists_non_comp_perm_letter {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters : List (LocalLetter B)) (hT_word : localCircuit wordLetters = ctx.T)
    (K' : PMat) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = K' ⊗ₖ Matrix.diagonal f) :
    ∃ l ∈ wordLetters, ¬ IsComponentPermuting h.H h.hermitian l.toMatrix := by
  by_contra hAll
  push_neg at hAll
  have hPermT : IsComponentPermuting h.H h.hermitian ctx.T := by
    rw [← hT_word]; exact isComponentPermuting_localCircuit h.H h.hermitian wordLetters hAll
  exact eq_eq_component_permuting_false ctx h K' f hf hCompare hPermT

/-! ## Section 4: Dual-Site `mgMat` Strict-B2 Algebra (Alice & Bob) -/

/-- Heisenberg site-observable pullback `gᴴ * (O ⊗ₖ 1) * g` on `Qubit × Bus B`. -/
def eqMgMat {B : Type} [Fintype B] [DecidableEq B] (g : SiteGate B) (O : QMat) : SiteGate B :=
  gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g

/-- Qubit block `(a, b)` of a `SiteGate B` as a `Bus B × Bus B` matrix. -/
def eqBlk {B : Type} (M : SiteGate B) (a b : Qubit) : CMatrix (Bus B) (Bus B) :=
  fun i j => M (a, i) (b, j)

/-- Symmetric diagonal-qubit block `(1/2) • (M₀₀ + M₁₁)` of `eqMgMat g O`. -/
def eqSg {B : Type} [Fintype B] [DecidableEq B] (g : SiteGate B) (O : QMat) :
    CMatrix (Bus B) (Bus B) :=
  (1 / 2 : ℂ) • (eqBlk (eqMgMat g O) 0 0 + eqBlk (eqMgMat g O) 1 1)

/-- Antisymmetric diagonal-qubit block `(1/2) • (M₀₀ - M₁₁)` of `eqMgMat g O`. -/
def eqΔg {B : Type} [Fintype B] [DecidableEq B] (g : SiteGate B) (O : QMat) :
    CMatrix (Bus B) (Bus B) :=
  (1 / 2 : ℂ) • (eqBlk (eqMgMat g O) 0 0 - eqBlk (eqMgMat g O) 1 1)

private lemma trace_liftA_single_eq_eqMgMat_sliceA {B : Type} [Fintype B] [DecidableEq B]
    (M : PMat) (g : SiteGate B) (OA OB : QMat) (j i : Bus B) :
    ((OA ⊗ₖ OB) * partialTraceRight (localLiftA g *
      (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
    ∑ a1 : Qubit, ∑ a2 : Qubit,
      eqMgMat g OA (a1, i) (a2, j) * sliceA_r3 M OB a2 a1 := by
  have h1 :
      ((OA ⊗ₖ OB) * partialTraceRight (localLiftA g *
        (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
      (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight]
    rw [Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B)]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    calc ∑ p2 : FixedMediatorWords.Path, (OA ⊗ₖ OB) p1 p2 *
            ∑ m : Bus B, (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) (p2, m) (p1, m)
        = ∑ p2 : FixedMediatorWords.Path, ∑ m : Bus B, (OA ⊗ₖ OB) p1 p2 *
            (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) (p2, m) (p1, m) :=
          Finset.sum_congr rfl fun p2 _ => Finset.mul_sum ..
      _ = ∑ m : Bus B, ∑ p2 : FixedMediatorWords.Path, (OA ⊗ₖ OB) p1 p2 *
            (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) (p2, m) (p1, m) :=
          Finset.sum_comm
      _ = ∑ m : Bus B, ∑ p2 : FixedMediatorWords.Path, ∑ m' : Bus B,
            ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p1, m) (p2, m') *
              (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) (p2, m') (p1, m) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p2 _ => ?_
          symm
          rw [Finset.sum_eq_single m]
          · simp [Matrix.kroneckerMap_apply]
          · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm')]
          · simp
      _ = _ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          symm
          exact Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B) _
  rw [h1]
  have hCyc : (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
      (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace =
      (((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
        (M ⊗ₖ Matrix.single j i (1 : ℂ))).trace := by
    calc _ = ((((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)))) * (localLiftA g)ᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((localLiftA g)ᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ))))).trace :=
          Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hCyc]
  have hConj (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B) :
      ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g)
        ((a1, b1), m1) ((a2, b2), m2) =
      eqMgMat g OA (a1, m1) (a2, m2) * OB b1 b2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hLHS :
        ∑ a4 : Qubit, ∑ b4 : Qubit, ∑ m4 : Bus B,
          ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) ((a4, b4), m4) *
            localLiftA g ((a4, b4), m4) ((a2, b2), m2) =
        ∑ a4 : Qubit, ∑ m4 : Bus B,
          (∑ a3 : Qubit, star (g (a3, m4) (a1, m1)) * OA a3 a4) * g (a4, m4) (a2, m2) * OB b1 b2 := by
      refine Finset.sum_congr rfl fun a4 _ => ?_
      rw [Finset.sum_eq_single b2]
      · refine Finset.sum_congr rfl fun m4 _ => ?_
        rw [localLiftA_apply_eq, if_pos rfl]
        have hIn :
            ((localLiftA g)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))
              ((a1, b1), m1) ((a4, b2), m4) =
            (∑ a3 : Qubit, star (g (a3, m4) (a1, m1)) * OA a3 a4) * OB b1 b2 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_mul]
          refine Finset.sum_congr rfl fun a3 _ => ?_
          rw [Finset.sum_eq_single b1]
          · rw [Finset.sum_eq_single m4]
            · rw [Matrix.conjTranspose_apply, localLiftA_apply_eq, if_pos rfl,
                Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
              ring
            · intro m3 _ hm3
              rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm3, mul_zero, mul_zero]
            · simp
          · intro b3 _ hb3
            exact Finset.sum_eq_zero fun m3 _ => by
              rw [Matrix.conjTranspose_apply, localLiftA_apply_eq, if_neg hb3, star_zero, zero_mul]
          · simp
        rw [hIn]; ring
      · intro b4 _ hb4
        exact Finset.sum_eq_zero fun m4 _ => by
          rw [localLiftA_apply_eq, if_neg hb4, mul_zero]
      · simp
    rw [hLHS]
    simp only [eqMgMat]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a4 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m4 _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hInR :
        ∑ a3 : Qubit, ∑ m3 : Bus B,
          gᴴ (a1, m1) (a3, m3) * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (a3, m3) (a4, m4) =
        ∑ a3 : Qubit, star (g (a3, m4) (a1, m1)) * OA a3 a4 := by
      refine Finset.sum_congr rfl fun a3 _ => ?_
      rw [Finset.sum_eq_single m4]
      · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · intro m3 _ hm3; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm3]
      · simp
    rw [hInR]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  trans ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
      eqMgMat g OA (a1, i) (a2, j) * OB b1 b2 * M (a2, b2) (a1, b1)
  · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [hConj, Matrix.kroneckerMap_apply]
      · intro m2 _ hm2; simp [Matrix.kroneckerMap_apply, Ne.symm hm2]
      · simp
    · intro m1 _ hm1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun m2 _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hm1]
    · simp
  · refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    simp only [sliceA_r3, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => by ring

/-- **Dual-Site `mgMat` Strict-B2 Law (Alice):**
For EVERY `localLiftA g ∈ ctx.G` and EVERY `O : QMat`, all three blocks `eqSg g O`, `M₀₁(O)`,
`M₁₀(O)` lie in `InStrictB2L h.H` (`Diag ⊕ ℂ H`). -/
theorem eq_eq_mgMat_in_L_A {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat) :
    InStrictB2L h.H (eqSg g O) ∧
    InStrictB2L h.H (eqBlk (eqMgMat g O) 0 1) ∧
    InStrictB2L h.H (eqBlk (eqMgMat g O) 1 0) := by
  have hAnnQA (QA : QMat) (hQA : QA 0 0 = QA 1 1) :
      InStrictB2L h.H (fun i j => ∑ a1 : Qubit, ∑ a2 : Qubit, eqMgMat g O (a1, i) (a2, j) * QA a2 a1) := by
    obtain ⟨OB, hOB⟩ := (h.sliceA QA).mpr hQA
    apply mem_L_complex_of_ann_kern h.H h.diagonal_zero h.nonzero
    intro X hXdiag hXtr
    have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (h.kernel X).mpr ⟨hXdiag, hXtr⟩
    have hPtr0 : partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) = 0 :=
      (ctx.hAnn (localLiftA g) hg X hXker).1
    have hTr0 : ((O ⊗ₖ OB) *
        partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ)).trace = 0 := by
      rw [hPtr0, Matrix.mul_zero, Matrix.trace_zero]
    have hXdecomp : X = ∑ j : Bus B, ∑ i : Bus B, X j i • Matrix.single j i (1 : ℂ) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro i _ his; simp [his]
        · simp
      · intro j _ hjr; exact Finset.sum_eq_zero fun i _ => by simp [hjr]
      · simp
    have hKsum : ctx.ω.matrix ⊗ₖ X =
        ∑ j : Bus B, ∑ i : Bus B, X j i • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) := by
      conv_lhs => rw [hXdecomp]
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hPtrLin : ∀ (f : Bus B → Gate B),
        partialTraceRight (∑ k : Bus B, f k) = ∑ k : Bus B, partialTraceRight (f k) := by
      intro f; ext p q; simp only [partialTraceRight, Matrix.sum_apply]; rw [Finset.sum_comm]
    have hPtrSmul : ∀ (c : ℂ) (N : Gate B),
        partialTraceRight (c • N) = c • partialTraceRight N := by
      intro c N; ext p q; simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [hKsum] at hTr0
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at hTr0
    simp_rw [hPtrLin, hPtrSmul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul] at hTr0
    have hTrEq : ∑ j : Bus B, ∑ i : Bus B, X j i *
        (∑ a1 : Qubit, ∑ a2 : Qubit, eqMgMat g O (a1, i) (a2, j) * QA a2 a1) = 0 := by
      rw [← hTr0]
      have hOB' : sliceA_r3 ctx.ω.matrix OB = QA := hOB
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [trace_liftA_single_eq_eqMgMat_sliceA, hOB']
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simpa only [mul_comm] using hTrEq
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hAnnQA (1 : QMat) rfl
    have hEq : eqSg g O = (1 / 2 : ℂ) • (fun i j =>
        ∑ a1 : Qubit, ∑ a2 : Qubit, eqMgMat g O (a1, i) (a2, j) * (1 : QMat) a2 a1) := by
      ext i j; simp [eqSg, eqBlk, Fin.sum_univ_two]
    rw [hEq]; exact inStrictB2L_smul (1 / 2 : ℂ) h1
  · have h1 := hAnnQA (Matrix.single 1 0 (1 : ℂ)) (by simp)
    have hEq : eqBlk (eqMgMat g O) 0 1 = (fun i j =>
        ∑ a1 : Qubit, ∑ a2 : Qubit, eqMgMat g O (a1, i) (a2, j) * Matrix.single 1 0 (1 : ℂ) a2 a1) := by
      ext i j; simp [eqBlk, Fin.sum_univ_two]
    rw [hEq]; exact h1
  · have h1 := hAnnQA (Matrix.single 0 1 (1 : ℂ)) (by simp)
    have hEq : eqBlk (eqMgMat g O) 1 0 = (fun i j =>
        ∑ a1 : Qubit, ∑ a2 : Qubit, eqMgMat g O (a1, i) (a2, j) * Matrix.single 0 1 (1 : ℂ) a2 a1) := by
      ext i j; simp [eqBlk, Fin.sum_univ_two]
    rw [hEq]; exact h1

/-- **Dual-Site `mgMat` Strict-B2 Law (Bob Mirror):**
For EVERY `localLiftB hL ∈ ctx.G` and EVERY `O : QMat`, all three blocks `eqSg hL O`, `M₀₁(O)`,
`M₁₀(O)` lie in `InStrictB2L h.H`. -/
theorem eq_eq_mgMat_in_L_B {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G) (O : QMat) :
    InStrictB2L h.H (eqSg hL O) ∧
    InStrictB2L h.H (eqBlk (eqMgMat hL O) 0 1) ∧
    InStrictB2L h.H (eqBlk (eqMgMat hL O) 1 0) := by
  have hm : localLiftA hL ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA hL) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eq_eq_mgMat_in_L_A ctx.swap (swapMatchingCtx ctx h) hL hm O

/-- **Cross-Component Derivation Law for `eqΔg`:**
For any `localLiftA g ∈ ctx.G` (with `g * gᴴ = 1`), any `O₁, O₂ : QMat`, and any `i, j` in
distinct `H`-components (`compOf i ≠ compOf j`),
`eqΔg g (O₁ * O₂) i j = (eqSg g O₁ * eqΔg g O₂ + eqΔg g O₁ * eqSg g O₂) i j`. -/
theorem eq_eq_delta_mul_cross_comp {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgR : g * gᴴ = 1)
    (O₁ O₂ : QMat) {i j : Bus B}
    (hNe : compOf h.H h.hermitian i ≠ compOf h.H h.hermitian j) :
    eqΔg g (O₁ * O₂) i j =
      (eqSg g O₁ * eqΔg g O₂ + eqΔg g O₁ * eqSg g O₂) i j := by
  have hL₁ := eq_eq_mgMat_in_L_A ctx h g hg O₁
  have hL₂ := eq_eq_mgMat_in_L_A ctx h g hg O₂
  have hOff0 {A : CMatrix (Bus B) (Bus B)} (hA : InStrictB2L h.H A) {u v : Bus B}
      (huv : compOf h.H h.hermitian u ≠ compOf h.H h.hermitian v) : A u v = 0 := by
    obtain ⟨d, c, rfl⟩ := hA
    have hne : u ≠ v := fun e => huv (by rw [e])
    have hH0 : h.H u v = 0 := by
      by_contra hnz
      exact huv ((compOf_eq_iff h.H h.hermitian u v).mpr (Relation.ReflTransGen.single ⟨hne, hnz⟩))
    simp [Matrix.diagonal_apply_ne _ hne, hH0]
  have hMul : eqMgMat g (O₁ * O₂) = eqMgMat g O₁ * eqMgMat g O₂ := by
    simp only [eqMgMat]
    have hK : (O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
        (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hK]
    calc gᴴ * ((O₁ ⊗ₖ 1) * (O₂ ⊗ₖ 1)) * g
        = gᴴ * (O₁ ⊗ₖ 1) * (g * gᴴ) * (O₂ ⊗ₖ 1) * g := by
          rw [hgR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hBlkMul (a b : Qubit) :
      eqBlk (eqMgMat g (O₁ * O₂)) a b =
        eqBlk (eqMgMat g O₁) a 0 * eqBlk (eqMgMat g O₂) 0 b +
        eqBlk (eqMgMat g O₁) a 1 * eqBlk (eqMgMat g O₂) 1 b := by
    rw [hMul]; ext u v
    simp only [eqBlk, Matrix.mul_apply, Matrix.add_apply]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hBC0 : (eqBlk (eqMgMat g O₁) 0 1 * eqBlk (eqMgMat g O₂) 1 0) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : compOf h.H h.hermitian i = compOf h.H h.hermitian k
    · rw [hOff0 hL₂.2.2 (fun e => hNe (hk.trans e)), mul_zero]
    · rw [hOff0 hL₁.2.1 hk, zero_mul]
  have hCB0 : (eqBlk (eqMgMat g O₁) 1 0 * eqBlk (eqMgMat g O₂) 0 1) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : compOf h.H h.hermitian i = compOf h.H h.hermitian k
    · rw [hOff0 hL₂.2.1 (fun e => hNe (hk.trans e)), mul_zero]
    · rw [hOff0 hL₁.2.2 hk, zero_mul]
  have h00 := congrFun (congrFun (hBlkMul 0 0) i) j
  have h11 := congrFun (congrFun (hBlkMul 1 1) i) j
  simp only [Matrix.add_apply] at h00 h11
  rw [hBC0, add_zero] at h00
  rw [hCB0, zero_add] at h11
  simp only [eqΔg, eqSg, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    smul_eq_mul]
  rw [h00, h11, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ## Section 5: Universal Nilpotent `orderSliceRight` Kill (Alice & Bob) -/

private lemma unitary_comm_single_ne_scalar {U : QMat} (hU : Uᴴ * U = 1)
    {sA sB : Qubit} (hne : sA ≠ sB)
    (hComm : U * Matrix.single sA sB (1 : ℂ) * Uᴴ = Matrix.single sA sB (1 : ℂ)) :
    ∃ μ : ℂ, U = μ • (1 : QMat) := by
  have hMul : U * Matrix.single sA sB (1 : ℂ) = Matrix.single sA sB (1 : ℂ) * U := by
    calc U * Matrix.single sA sB (1 : ℂ) = U * Matrix.single sA sB (1 : ℂ) * (Uᴴ * U) := by
          rw [hU, Matrix.mul_one]
      _ = (U * Matrix.single sA sB (1 : ℂ) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Matrix.single sA sB (1 : ℂ) * U := by rw [hComm]
  have hEnt (a b : Qubit) : (U * Matrix.single sA sB (1 : ℂ)) a b =
      (Matrix.single sA sB (1 : ℂ) * U) a b := congrFun (congrFun hMul a) b
  have hU00 := congrFun (congrFun hU 0) 0
  have hU01 := congrFun (congrFun hU 0) 1
  have hU10 := congrFun (congrFun hU 1) 0
  have hU11 := congrFun (congrFun hU 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, Fin.reduceEq] at hU00 hU01 hU10 hU11
  fin_cases sA <;> fin_cases sB
  · exact (hne rfl).elim
  · have h01 := hEnt 0 1
    have h00 := hEnt 0 0
    simp [Matrix.mul_apply, Matrix.single_apply] at h01 h00
    have h10_zero : U 1 0 = 0 := h00.symm
    have h00_ne : U 0 0 ≠ 0 := by
      intro hz; rw [hz, h10_zero] at hU00; simp at hU00
    have h01_zero : U 0 1 = 0 := by
      rw [h10_zero, star_zero, zero_mul, add_zero] at hU01
      exact (mul_eq_zero.mp hU01).resolve_left (star_ne_zero.mpr h00_ne)
    refine ⟨U 0 0, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b
    · simp
    · simp; exact h01_zero
    · simp; exact h10_zero
    · simp; exact h01.symm
  · have h10 := hEnt 1 0
    have h00 := hEnt 0 0
    simp [Matrix.mul_apply, Matrix.single_apply] at h10 h00
    have h01_zero : U 0 1 = 0 := h00
    have h11_ne : U 1 1 ≠ 0 := by
      intro hz; rw [hz, h01_zero] at hU11; simp at hU11
    have h10_zero : U 1 0 = 0 := by
      rw [h01_zero, star_zero, zero_mul, zero_add] at hU10
      exact (mul_eq_zero.mp hU10).resolve_left (star_ne_zero.mpr h11_ne)
    refine ⟨U 0 0, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b
    · simp
    · simp; exact h01_zero
    · simp; exact h10_zero
    · simp; exact h10
  · exact (hne rfl).elim

/-- **Universal Nilpotent `orderSliceRight` Kill (Alice):**
If `W ∈ ctx.G` and `X ∈ ker` produce `orderSliceRight ctx W X 1 = Matrix.single sA sB 1 ⊗ₖ M`
with `sA ≠ sB` and `M.trace ≠ 0`, then `U_A = (LA 0)ᴴ * LA 1` commutes with `|sA⟩⟨sB|`,
forcing `U_A` scalar — contradicting `ctx.hTO_not_prop.1` across ALL clocks and ALL `ω`. -/
theorem eq_eq_nilpotent_orderSlice_A_false {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (sA sB : Qubit) (hne : sA ≠ sB) (M : QMat) (hMtr : M.trace ≠ 0)
    (hSlice : orderSliceRight ctx W X 1 = Matrix.single sA sB (1 : ℂ) ⊗ₖ M) : False := by
  let UA : QMat := (ctx.LA 0)ᴴ * ctx.LA 1
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUAl : UAᴴ * UA = 1 := by
    simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul, (ctx.hLA_unit 1).1]
  have hUBl : UBᴴ * UB = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 0) (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).2, Matrix.one_mul, (ctx.hLB_unit 1).1]
  have hComm := orderSliceRight_commutes_relClock ctx W hW X hX
  dsimp only at hComm
  rw [hSlice] at hComm
  have hRedKron (A C : QMat) : reducedA_r3 (A ⊗ₖ C) = C.trace • A := by
    ext a1 a2
    simp only [reducedA_r3, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    ring
  have hConjKron : (UA ⊗ₖ UB) * (Matrix.single sA sB (1 : ℂ) ⊗ₖ M) * (UA ⊗ₖ UB)ᴴ =
      (UA * Matrix.single sA sB (1 : ℂ) * UAᴴ) ⊗ₖ (UB * M * UBᴴ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [hConjKron] at hComm
  have hRed := congrArg reducedA_r3 hComm
  rw [hRedKron, hRedKron] at hRed
  have hTrUB : (UB * M * UBᴴ).trace = M.trace := by
    calc (UB * M * UBᴴ).trace = (UBᴴ * (UB * M)).trace := Matrix.trace_mul_comm _ _
      _ = ((UBᴴ * UB) * M).trace := by simp only [Matrix.mul_assoc]
      _ = M.trace := by rw [hUBl, Matrix.one_mul]
  rw [hTrUB] at hRed
  have hFix : UA * Matrix.single sA sB (1 : ℂ) * UAᴴ = Matrix.single sA sB (1 : ℂ) := by
    have h1 := congrArg (M.trace⁻¹ • ·) hRed
    simpa only [smul_smul, inv_mul_cancel₀ hMtr, one_smul] using h1
  obtain ⟨μ, hμ⟩ := unitary_comm_single_ne_scalar hUAl hne hFix
  have hμ0 : μ ≠ 0 := by
    intro hz; rw [hz, zero_smul] at hμ
    have h1 := hUAl; rw [hμ, Matrix.mul_zero] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  apply ctx.hTO_not_prop.1 (μ⁻¹)
  have h1 := congrArg (ctx.LA 0 * ·) hμ
  dsimp only [UA] at h1
  rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
  have h2 := congrArg (μ⁻¹ • ·) h1.symm
  simpa [smul_smul, inv_mul_cancel₀ hμ0] using h2

/-- **Universal Nilpotent `orderSliceRight` Kill (Bob Mirror):**
If `W ∈ ctx.G` and `X ∈ ker` produce `orderSliceRight ctx W X 1 = M ⊗ₖ Matrix.single sB sA 1`
with `sB ≠ sA` and `M.trace ≠ 0`, then `False`. -/
theorem eq_eq_nilpotent_orderSlice_B_false {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (sB sA : Qubit) (hne : sB ≠ sA) (M : QMat) (hMtr : M.trace ≠ 0)
    (hSlice : orderSliceRight ctx W X 1 = M ⊗ₖ Matrix.single sB sA (1 : ℂ)) : False := by
  have hW' : swapWholeMatrix W ∈ ctx.swap.G := by
    change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
    have h2 : swapWholeMatrix (swapWholeMatrix W) = W := by ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, n⟩; rfl
    rwa [h2]
  have hX' : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X := by
    rw [InQuantumShadowKernel]
    simp_rw [compressedEffect_swap_eq]
    exact hX
  have hSlice' : orderSliceRight ctx.swap (swapWholeMatrix W) X 1 =
      Matrix.single sB sA (1 : ℂ) ⊗ₖ M := by
    have hSwap : orderSliceRight ctx.swap (swapWholeMatrix W) X 1 =
        swapPathMatrix (orderSliceRight ctx W X 1) := by
      ext ⟨b1, a1⟩ ⟨b2, a2⟩
      simp only [swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
      rw [orderSliceRight_apply, orderSliceRight_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun a4 _ =>
        Finset.sum_congr rfl fun m4 _ => ?_
      have hR1 : (swapWholeMatrix W)ᴴ ((a4, b4), m4) ((b2, a2), (1, m)) =
          Wᴴ ((b4, a4), m4) ((a2, b2), (1, m)) := rfl
      rw [hR1]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := FixedMediatorWords.Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun a3 _ =>
        Finset.sum_congr rfl fun m3 _ => ?_
      rfl
    rw [hSwap, hSlice]
    ext ⟨b1, a1⟩ ⟨b2, a2⟩
    simp [swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]
  exact eq_eq_nilpotent_orderSlice_A_false ctx.swap (swapWholeMatrix W) hW' X hX'
    sB sA hne M hMtr hSlice'

/-! ## Section 6: Strengthened Cell-1 Marginal-Spectral Dispatcher (`eq_eq_cell1_finish_dispatch`) -/

/-- Strengthened discharged invariant bundle on `EQEQ_C1_NONMAXMIX_MARGINAL_V2`:
extends `#247`'s `NonMaxMixDischargedInvariants` with guaranteed non-component-permuting terminal
and letter, guaranteed presence of BOTH an Alice letter and a Bob letter in `wordLetters'`,
guaranteed strict-B2 cross-order effect mixing, and dual-site `mgMat` `InStrictB2L` invariants. -/
structure Cell1FinishInvariants {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' : List (LocalLetter B)) : Prop where
  base : NonMaxMixDischargedInvariants ctx' h wordLetters'
  notCompPermT : ¬ IsComponentPermuting h.H h.hermitian ctx'.T
  hasNonCompPermLetter : ∃ l ∈ wordLetters', ¬ IsComponentPermuting h.H h.hermitian l.toMatrix
  hasSiteALetter : ∃ l ∈ wordLetters', IsSiteALetter l
  hasSiteBLetter : ∃ l ∈ wordLetters', IsSiteBLetter l
  hasCrossOrderEffect :
    ∃ (k u v : Bus B), u.1 = 0 ∧ v.1 = 1 ∧
      compressedEffect ctx'.ω.matrix ctx'.T k u u ≠ 0 ∧
      compressedEffect ctx'.ω.matrix ctx'.T k v v ≠ 0
  mgMatInLA : ∀ (g : SiteGate B), localLiftA g ∈ ctx'.G → ∀ (O : QMat),
    InStrictB2L h.H (eqSg g O) ∧
    InStrictB2L h.H (eqBlk (eqMgMat g O) 0 1) ∧
    InStrictB2L h.H (eqBlk (eqMgMat g O) 1 0)
  mgMatInLB : ∀ (hL : SiteGate B), localLiftB hL ∈ ctx'.G → ∀ (O : QMat),
    InStrictB2L h.H (eqSg hL O) ∧
    InStrictB2L h.H (eqBlk (eqMgMat hL O) 0 1) ∧
    InStrictB2L h.H (eqBlk (eqMgMat hL O) 1 0)

/-- Strengthened Cell-1 exit disjunction extending `#247`'s `NonMaxMixExitWitness` with
nilpotent `orderSliceRight` exclusions (Alice & Bob). -/
inductive Cell1FinishExitWitness {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' temporalLetters' : List (LocalLetter B)) : Prop
  | ofNonMaxMix (hW : NonMaxMixExitWitness ctx' h wordLetters' temporalLetters')
  | ofNilpotentOrderSliceA
      (W : Gate B) (hW : W ∈ ctx'.G)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (sA sB : Qubit) (hne : sA ≠ sB) (M : QMat) (hMtr : M.trace ≠ 0)
      (hSlice : orderSliceRight ctx' W X 1 = Matrix.single sA sB (1 : ℂ) ⊗ₖ M)
  | ofNilpotentOrderSliceB
      (W : Gate B) (hW : W ∈ ctx'.G)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (sB sA : Qubit) (hne : sB ≠ sA) (M : QMat) (hMtr : M.trace ≠ 0)
      (hSlice : orderSliceRight ctx' W X 1 = M ⊗ₖ Matrix.single sB sA (1 : ℂ))

/-- **Strengthened Cell-1 (`EQEQ_C1_NONMAXMIX_MARGINAL_V2`) Dispatcher:**
Wires directly into frozen `eq_eq_marginal_2cell_partition`'s `hC1` slot via `#247`, unconditionally
absorbing 100% of single-site circuits to PPT and 100% of component-permuting terminals / nilpotent
`orderSliceRight` / `#247` exits to `False`, leaving only the explicit residual callback
`hFinishExit` on the strictly narrowed active 2-site non-component-permuting core. -/
theorem eq_eq_cell1_finish_dispatch
    (m : ConcreteSemantics.Model)
    (rest : ℕ) [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (ctx : QuantumContext (Fin rest))
    (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
    (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
    (hEqCtx' : EquatorialMatchingContext (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hT : localCircuit wordLetters = ctx.T)
    (hW' : ∀ l ∈ wordLetters.map (localLetterConjAB UA UB),
      l.toMatrix ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G)
    (hD' : ∀ l ∈ temporalLetters.map (localLetterConjAB UA UB),
      l.toMatrix ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G)
    (hT' : localCircuit (wordLetters.map (localLetterConjAB UA UB)) =
      (ctxConjLocalAB_r3 ctx UA UB hUA hUB).T)
    (hDword' : localCircuit (temporalLetters.map (localLetterConjAB UA UB)) =
      sharedTemporalOp (ctxConjLocalAB_r3 ctx UA UB hUA hUB).LA
        (ctxConjLocalAB_r3 ctx UA UB hUA hUB).LB)
    (hOut : partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hPPTBack : ∀ ρ : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
      (Classification.partialTranspose (partialTraceRight
        (localCircuit (wordLetters.map (localLetterConjAB UA UB)) *
          ((ctxConjLocalAB_r3 ctx UA UB hUA hUB).ω.matrix ⊗ₖ ρ) *
          (localCircuit (wordLetters.map (localLetterConjAB UA UB)))ᴴ))).PosSemidef →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) *
          (localCircuit wordLetters)ᴴ))).PosSemidef)
    (hActiveSite :
      (∃ gA : SiteGate (Fin rest),
        localLiftA gA ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
      (∃ gB : SiteGate (Fin rest),
        localLiftB gB ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G ∧ ¬ HasDiagonalMediatorOrbit gB))
    (hComparePack : ∃ (K' : PMat) (f : Bus (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧
      (∀ b, f (0, b) = -f (1, b)) ∧
      (∀ i j, hEqCtx'.H i j ≠ 0 → f i = f j) ∧
      (∃ b d : Fin rest, f (0, b) ≠ f (0, d)) ∧
      reachedOrderReflection (ctxConjLocalAB_r3 ctx UA UB hUA hUB) *
        ((ctxConjLocalAB_r3 ctx UA UB hUA hUB).ω.matrix ⊗ₖ
          (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
        K' ⊗ₖ Matrix.diagonal f)
    (hC1 : EqEqCell_NonMaxMix_V2 (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hFinishExit :
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      let wl' := wordLetters.map (localLetterConjAB UA UB)
      let tl' := temporalLetters.map (localLetterConjAB UA UB)
      Cell1FinishInvariants ctx' hEqCtx' wl' →
      Cell1FinishExitWitness ctx' hEqCtx' wl' tl') :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  let wl' := wordLetters.map (localLetterConjAB UA UB)
  let tl' := temporalLetters.map (localLetterConjAB UA UB)
  by_cases hAllA : ∀ l ∈ wl', IsSiteALetter l
  · apply not_gie_of_ppt_return m
    rw [← hOut, ← hT]
    apply hPPTBack (m.point.mediator.reindex e).matrix
    exact eq_eq_all_siteA_circuit_ppt ctx' hEqCtx' wl' hAllA _ (m.point.mediator.reindex e).positive
  · by_cases hAllB : ∀ l ∈ wl', IsSiteBLetter l
    · apply not_gie_of_ppt_return m
      rw [← hOut, ← hT]
      apply hPPTBack (m.point.mediator.reindex e).matrix
      exact eq_eq_all_siteB_circuit_ppt ctx' hEqCtx' wl' hAllB _ (m.point.mediator.reindex e).positive
    · have hHasB : ∃ l ∈ wl', IsSiteBLetter l := by
        push_neg at hAllA
        obtain ⟨l, hl, hnotA⟩ := hAllA
        cases l with
        | siteA _ => exact (hnotA trivial).elim
        | siteB _ => exact ⟨_, hl, trivial⟩
      have hHasA : ∃ l ∈ wl', IsSiteALetter l := by
        push_neg at hAllB
        obtain ⟨l, hl, hnotB⟩ := hAllB
        cases l with
        | siteA _ => exact ⟨_, hl, trivial⟩
        | siteB _ => exact (hnotB trivial).elim
      rcases hComparePack with ⟨K', f, hf, hOpp, hEdges, hVar, hCompare⟩
      have hNotPermT : ¬ IsComponentPermuting hEqCtx'.H hEqCtx'.hermitian ctx'.T :=
        fun hP => eq_eq_component_permuting_false ctx' hEqCtx' K' f hf hCompare hP
      have hNonPermL : ∃ l ∈ wl', ¬ IsComponentPermuting hEqCtx'.H hEqCtx'.hermitian l.toMatrix :=
        eq_eq_exists_non_comp_perm_letter ctx' hEqCtx' wl' hT' K' f hf hCompare
      exact eq_eq_cell1_nonmaxmix_dispatch m rest e ctx UA UB hUA hUB
        wordLetters temporalLetters hEqCtx' hT hW' hD' hT' hDword'
        hOut hPPTBack hActiveSite ⟨K', f, hf, hOpp, hEdges, hVar, hCompare⟩ hC1 (fun hInv => by
          have hFinInv : Cell1FinishInvariants ctx' hEqCtx' wl' := {
            base := hInv
            notCompPermT := hNotPermT
            hasNonCompPermLetter := hNonPermL
            hasSiteALetter := hHasA
            hasSiteBLetter := hHasB
            hasCrossOrderEffect := eq_eq_cross_order_effect_exists ctx' hEqCtx'
            mgMatInLA := fun g hg O => eq_eq_mgMat_in_L_A ctx' hEqCtx' g hg O
            mgMatInLB := fun hL hh O => eq_eq_mgMat_in_L_B ctx' hEqCtx' hL hh O
          }
          rcases hFinishExit hFinInv with hW0 | ⟨W, hWmem, X, hX, sA, sB, hne, M, hMtr, hSl⟩ |
              ⟨W, hWmem, X, hX, sB, sA, hne, M, hMtr, hSl⟩
          · exact hW0
          · exact (eq_eq_nilpotent_orderSlice_A_false ctx' W hWmem X hX sA sB hne M hMtr hSl).elim
          · exact (eq_eq_nilpotent_orderSlice_B_false ctx' W hWmem X hX sB sA hne M hMtr hSl).elim)

end EqEqCell1Finish

end SixBirdsQGGR.Verdict
