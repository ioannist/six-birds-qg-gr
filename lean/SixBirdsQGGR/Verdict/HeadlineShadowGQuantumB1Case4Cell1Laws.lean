import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4FinitePartition

/-!
# Cell-1 (`B1_CASE4_C1_SUPP2_COL`) Structural Rigidity Laws & Stacked Backward Pullback

**Wave:** `WAVE-20261203B-B1-CASE4-CELL1-SUPP2-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.B1_CASE4` (`w = 10.0`, original target obligation `V2.V.ROWS`)
**Route:** `ROUTE-B1-CASE4-COMPONENT-PT-SCHUR`
**Frozen Partition:** `B1_CASE4_SUPP_BALANCED_3CELL_V1` (`SixBirdsQGGR.Verdict.b1_case4_3cell_partition`)

Strictly additive Lean 4 child module importing
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4FinitePartition` across arbitrary finite
nonempty buses `B` (`[Fintype B] [DecidableEq B] [Nonempty B]`), ZERO `sorry`, ZERO edits
to frozen files, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Cross-Order Type-A Prohibition Theorem (Sites A & B, Output & Input Pairs):**
   - `unitary_comm_matUnit_offdiag_scalar`: any `2×2` unitary commuting with `matUnit s (1 - s)`
     is scalar.
   - `case4_typeA_same_order_out` & `case4_typeA_same_order_in` (and Bob mirrors `_B`):
     directly from `sharedTemporalOp ctx.LA ctx.LB ∈ ctx.G` (`ctx.hD_mem`), `IsDiagonalB1 ctx`,
     `EquatorA`/`EquatorB`, and `ctx.hTO_not_prop`, EVERY Type-A pair `{i, j} ↦ {k0, k1}` of any
     `localLiftA g ∈ ctx.G` (or `localLiftB h ∈ ctx.G`) satisfies `k0.1 = k1.1` AND `i.1 = j.1`.

2. **Section 2 — Diagonal Shadow-Kernel Injectivity (`ctx.hG_one` + `ctx.hAnn`):**
   - `compressedEffect_one_eq_single` & `case4_diag_shadowKernel_eq_zero`:
     every diagonal matrix `Matrix.diagonal v` in `InQuantumShadowKernel ctx.ω.matrix ctx.T`
     satisfies `v = 0`, forcing `rank([Q; orderProj 0; orderProj 1]) = 2|B|`.

3. **Section 3 — Unconditional Case-2a Cell-1 Exclusion (Sole-Source Type-A Split):**
   - `case4PauliDet_zero_of_alice_fixed_output` & `case4_cell1_not_sole_source_typeA_split_A` / `_B`:
     any column `col` of `ctx.T = localLiftA g * W` (or `localLiftB h * W`) arising from a Type-A
     split of a `Case4SoleOutput W col` column has `case4PauliDet = 0`, excluding it from
     `Case4Cell_C1_SUPP2_COL`.

4. **Section 4 — Exact Case-4 Stacked Partner-Row Backward `Lᴴ * V` Law & Partner-Match Closure:**
   - `case4_cell1_stacked_partner_equator_eq`: exact `2×2` Bob-block equator discrepancy
     cancellation on `Lᴴ * V` (`E_{col, n}`) for ANY 2-output column (`r1 ≠ r2`) where `gᴴ` is
     Type-A on both `r1` (partner `s1 ∉ {r1, r2}`) and `r2` (partner `s2 ∉ {r1, r2}`).
   - `case4_cell1_false_of_partner_col_match`: unconditional `False` contradiction on
     `Case4Cell_C1_SUPP2_COL` whenever a partner column `n` realizes `(S1_n, S2_n) = (λ • K1, μ • K2)`
     with matching phase weights `star z0₁ * w0₁ * star λ = star z0₂ * w0₂ * star μ ≠ 0`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical
open Matrix

namespace SixBirdsQGGR.Verdict

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
open SixBirdsQGGR.Verdict.ConcreteSemantics SixBirdsQGGR.Mediation SixBirdsQGGR.Process
open SixBirdsQGGR.Verdict.ChunkEquatorClose
open SixBirdsQGGR.Verdict.ChunkEquatorClose.PTSymmetry
open SixBirdsQGGR.Verdict.ChunkEquatorClose.RotatedEquator
open SixBirdsQGGR.Mediation.FixedMediatorWords hiding Qubit

open private Bus Circuit SiteGate from chunk_equator_stepA_case4

section Case4Cell1StructuralLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ### Common local block-sum & trace utilities -/

private lemma qubit_cases' (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma qubit_ne_iff_one_sub (a s : Qubit) : a ≠ s ↔ a = 1 - s := by
  fin_cases a <;> fin_cases s <;> decide

omit [Nonempty B] in
private lemma case4_offdiag_eq_sum_blocks
    (W : Circuit B) (ω : CMatrix Path Path) (m0 m1 : Bus B) :
    partialTraceRight (W * (ω ⊗ₖ matUnit m0 m1) * Wᴴ) =
      ∑ r : Bus B, case4Block W r m0 * ω * (case4Block W r m1)ᴴ := by
  ext p1 p2
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    case4Block, Matrix.kroneckerMap_apply, matUnit]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
  rw [Finset.sum_eq_single m1]
  · refine Finset.sum_congr rfl fun q2 _ => ?_
    congr 1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
    rw [Finset.sum_eq_single m0]
    · refine Finset.sum_congr rfl fun q1 _ => by simp
    · intro x _ hx
      exact Finset.sum_eq_zero fun q1 _ => by simp [hx]
    · intro h; exact (h (Finset.mem_univ m0)).elim
  · intro y _ hy
    refine Finset.sum_eq_zero fun q2 _ => ?_
    have h0 : (∑ x : Whole (Bus B),
        W (p1, r) x * (ω x.1 q2 * (if x.2 = m0 ∧ y = m1 then 1 else 0))) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [hy]
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ m1)).elim

omit [Nonempty B] in
private lemma case4Block_sharedTemporalOp_mul
    (LA LB : Qubit → CMatrix Qubit Qubit) (W : Circuit B) (r m : Bus B) :
    case4Block (sharedTemporalOp (B := B) LA LB * W) r m =
      (LA r.1 ⊗ₖ LB r.1) * case4Block W r m := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [case4Block, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
    Matrix.diagonal_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.sum_eq_single r.1]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact (h (Finset.mem_univ r.1)).elim
  · intro x _ hx
    refine Finset.sum_eq_zero fun p _ => ?_
    have hZ : (∑ c : Qubit, (LA c a1 p.1 * LB c b1 p.2) *
        if r = x then if r.1 = c then (1 : ℂ) else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [Ne.symm hx]
    rw [hZ, zero_mul]
  · intro h; exact (h (Finset.mem_univ r)).elim

omit [DecidableEq B] [Nonempty B] in
private lemma case4Block_mul_eq_sum (U V : Circuit B) (r m : Bus B) :
    case4Block (U * V) r m = ∑ x : Bus B, case4Block U r x * case4Block V x m := by
  ext p q
  simp only [case4Block, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
  rw [Finset.sum_comm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_conjTranspose (W : Circuit B) (r m : Bus B) :
    case4Block Wᴴ r m = (case4Block W m r)ᴴ := rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftA (g : SiteGate B) (r m : Bus B) :
    case4Block (localLiftA g) r m =
      (fun a p => g (a, r) (p, m)) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a, b⟩ ⟨p, q⟩
  simp [case4Block, localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

/-! ### Section 1: Cross-Order Type-A Prohibition Theorem (Sites A & B, Output & Input Pairs) -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Any `2×2` unitary `U` satisfying `U * matUnit s (1 - s) * Uᴴ = matUnit s (1 - s)` is scalar. -/
theorem unitary_comm_matUnit_offdiag_scalar (U : CMatrix Qubit Qubit)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (s : Qubit)
    (hComm : U * matUnit s (1 - s) * Uᴴ = matUnit s (1 - s)) :
    ∃ μ : ℂ, U = μ • (1 : CMatrix Qubit Qubit) := by
  have hMul : U * matUnit s (1 - s) = matUnit s (1 - s) * U := by
    calc U * matUnit s (1 - s)
        = (U * matUnit s (1 - s) * Uᴴ) * U := by
            simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
      _ = matUnit s (1 - s) * U := by rw [hComm]
  have hNormCol (j : Qubit) : Complex.normSq (U 0 j) + Complex.normSq (U 1 j) = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hU1 j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
    have hn : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      change ((starRingEnd ℂ) z * z).re = Complex.normSq z
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rwa [hn, hn] at h
  have hNormRow (i : Qubit) : Complex.normSq (U i 0) + Complex.normSq (U i 1) = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hU2 i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
    have hn : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
      change (z * (starRingEnd ℂ) z).re = Complex.normSq z
      rw [Complex.mul_conj, Complex.ofReal_re]
    rwa [hn, hn] at h
  refine ⟨U 0 0, ?_⟩
  rcases qubit_cases' s with rfl | rfl
  · have h10 : U 1 0 = 0 := by
      have h := congrFun (congrFun hMul 1) 1
      simpa [Matrix.mul_apply, matUnit, Fin.sum_univ_two] using h
    have hDiag : U 0 0 = U 1 1 := by
      have h := congrFun (congrFun hMul 0) 1
      simpa [Matrix.mul_apply, matUnit, Fin.sum_univ_two] using h
    have h01 : U 0 1 = 0 := by
      have hc0 := hNormCol 0
      have hr0 := hNormRow 0
      have h10n : Complex.normSq (U 1 0) = 0 := by simp [h10]
      have h01n : Complex.normSq (U 0 1) = 0 := by linarith
      exact Complex.normSq_eq_zero.mp h01n
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h10, h01, hDiag]
  · have h01 : U 0 1 = 0 := by
      have h := congrFun (congrFun hMul 0) 0
      simpa [Matrix.mul_apply, matUnit, Fin.sum_univ_two] using h
    have hDiag : U 1 1 = U 0 0 := by
      have h := congrFun (congrFun hMul 1) 0
      simpa [Matrix.mul_apply, matUnit, Fin.sum_univ_two] using h
    have h10 : U 1 0 = 0 := by
      have hc1 := hNormCol 1
      have hr1 := hNormRow 1
      have h01n : Complex.normSq (U 0 1) = 0 := by simp [h01]
      have h10n : Complex.normSq (U 1 0) = 0 := by linarith
      exact Complex.normSq_eq_zero.mp h10n
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h10, h01, hDiag]

/-- **CROSS-ORDER TYPE-A PROHIBITION THEOREM (OUTPUT PAIR, SITE A):**
For EVERY `ctx : QuantumContext B` with `IsDiagonalB1 ctx` and `EquatorA ctx.ω.matrix`,
every Type-A pair `{i, j} ↦ {k0, k1}` of any `g` with `localLiftA g ∈ ctx.G` MUST have
equal output order bits `k0.1 = k1.1` (zero cross-order Type-A splits!). -/
theorem case4_typeA_same_order_out
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx) (hEqA : EquatorA ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j k0 k1 : Bus B) (hij : i ≠ j) (hkk : k0 ≠ k1) (s : Qubit)
    (α β γ δ : ℂ)
    (hα : star α * α = 1) (_hβ : star β * β = 1) (hγ : star γ * γ = 1) (hδ : star δ * δ = 1)
    (hOrth : α * δ + β * γ = 0)
    (h0i : ∀ c r, g (c, r) (0, i) = if c = s ∧ r = k0 then α else 0)
    (h1i : ∀ c r, g (c, r) (1, i) = if c = s ∧ r = k1 then β else 0)
    (h0j : ∀ c r, g (c, r) (0, j) = if c ≠ s ∧ r = k0 then γ else 0)
    (h1j : ∀ c r, g (c, r) (1, j) = if c ≠ s ∧ r = k1 then δ else 0) :
    k0.1 = k1.1 := by
  let D : Circuit B := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Circuit B := D * localLiftA g
  have hW : W ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftA g) hg
  have hAnn := b1_annihilates_matter ctx hB1 W hW i j hij
  rw [case4_offdiag_eq_sum_blocks] at hAnn
  have hBlock_g_i (r : Bus B) (hr0 : r ≠ k0) (hr1 : r ≠ k1) :
      case4Block (localLiftA g) r i = 0 := by
    rw [case4Block_localLiftA]
    have hZ : (fun a p => g (a, r) (p, i) : CMatrix Qubit Qubit) = 0 := by
      ext a p
      rcases qubit_cases' p with rfl | rfl
      · simp [h0i, hr0]
      · simp [h1i, hr1]
    rw [hZ, Matrix.zero_kronecker]
  have hBlock_g_k0_i : case4Block (localLiftA g) k0 i =
      α • (matUnit s 0 ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [case4Block_localLiftA]
    ext ⟨a, b⟩ ⟨p, q⟩
    rcases qubit_cases' p with rfl | rfl
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h0i, and_true]
      by_cases ha : a = s <;> by_cases hb : b = q <;> simp [ha, hb]
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h1i, hkk, and_false, ↓reduceIte, zero_mul, one_ne_zero, mul_zero]
  have hBlock_g_k1_i : case4Block (localLiftA g) k1 i =
      β • (matUnit s 1 ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [case4Block_localLiftA]
    ext ⟨a, b⟩ ⟨p, q⟩
    rcases qubit_cases' p with rfl | rfl
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h0i, hkk.symm, and_false, ↓reduceIte, zero_mul, zero_ne_one, mul_zero]
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h1i, and_true]
      by_cases ha : a = s <;> by_cases hb : b = q <;> simp [ha, hb]
  have hBlock_g_k0_j : case4Block (localLiftA g) k0 j =
      γ • (matUnit (1 - s) 0 ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [case4Block_localLiftA]
    ext ⟨a, b⟩ ⟨p, q⟩
    rcases qubit_cases' p with rfl | rfl
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h0j, and_true, qubit_ne_iff_one_sub]
      by_cases ha : a = 1 - s <;> by_cases hb : b = q <;> simp [ha, hb]
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h1j, hkk, and_false, ↓reduceIte, zero_mul, one_ne_zero, mul_zero]
  have hBlock_g_k1_j : case4Block (localLiftA g) k1 j =
      δ • (matUnit (1 - s) 1 ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [case4Block_localLiftA]
    ext ⟨a, b⟩ ⟨p, q⟩
    rcases qubit_cases' p with rfl | rfl
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h0j, hkk.symm, and_false, ↓reduceIte, zero_mul, zero_ne_one, mul_zero]
    · simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
        Matrix.one_apply, h1j, and_true, qubit_ne_iff_one_sub]
      by_cases ha : a = 1 - s <;> by_cases hb : b = q <;> simp [ha, hb]
  -- Reduce the sum over `r : Bus B` to `k0` and `k1`.
  have hTwo :
      (∑ r : Bus B, case4Block W r i * ctx.ω.matrix * (case4Block W r j)ᴴ) =
      case4Block W k0 i * ctx.ω.matrix * (case4Block W k0 j)ᴴ +
      case4Block W k1 i * ctx.ω.matrix * (case4Block W k1 j)ᴴ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset (Bus B))), Finset.sum_pair hkk]
    intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [show case4Block W r i = (ctx.LA r.1 ⊗ₖ ctx.LB r.1) * case4Block (localLiftA g) r i from
      case4Block_sharedTemporalOp_mul ctx.LA ctx.LB (localLiftA g) r i,
      hBlock_g_i r hr.1 hr.2, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  rw [hTwo] at hAnn
  -- Evaluate the `k0` and `k1` contributions explicitly via `EquatorA`.
  have hInner (t : Qubit) :
      (matUnit s t ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix *
        (matUnit (1 - s) t ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ =
      matUnit s (1 - s) ⊗ₖ aliceBlock00 ctx.ω.matrix := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      matUnit, Matrix.one_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), aliceBlock00]
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single b2]
      · rw [Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single b1]
          · rcases qubit_cases' t with rfl | rfl
            · by_cases h1 : a1 = s <;> by_cases h2 : a2 = 1 - s <;> simp [h1, h2]
            · rw [← hEqA b1 b2]
              by_cases h1 : a1 = s <;> by_cases h2 : a2 = 1 - s <;> simp [h1, h2]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ b1)).elim
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
        · intro h; exact (h (Finset.mem_univ t)).elim
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ b2)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h; exact (h (Finset.mem_univ t)).elim
  have hTerm (c t : Qubit) (z w : ℂ) :
      ((ctx.LA c ⊗ₖ ctx.LB c) * (z • (matUnit s t ⊗ₖ (1 : CMatrix Qubit Qubit)))) *
        ctx.ω.matrix *
        ((ctx.LA c ⊗ₖ ctx.LB c) * (w • (matUnit (1 - s) t ⊗ₖ (1 : CMatrix Qubit Qubit))))ᴴ =
      (z * star w) •
        ((ctx.LA c * matUnit s (1 - s) * (ctx.LA c)ᴴ) ⊗ₖ
          (ctx.LB c * aliceBlock00 ctx.ω.matrix * (ctx.LB c)ᴴ)) := by
    have hAssoc :
        ((ctx.LA c ⊗ₖ ctx.LB c) * (z • (matUnit s t ⊗ₖ (1 : CMatrix Qubit Qubit)))) *
          ctx.ω.matrix *
          ((ctx.LA c ⊗ₖ ctx.LB c) * (w • (matUnit (1 - s) t ⊗ₖ (1 : CMatrix Qubit Qubit))))ᴴ =
        (z * star w) •
          ((ctx.LA c ⊗ₖ ctx.LB c) *
            ((matUnit s t ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix *
              (matUnit (1 - s) t ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) *
            (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_smul, smul_smul, Matrix.mul_assoc]
      rw [mul_comm (star w) z]
    rw [hAssoc, hInner t, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [case4Block_sharedTemporalOp_mul, case4Block_sharedTemporalOp_mul,
    case4Block_sharedTemporalOp_mul, case4Block_sharedTemporalOp_mul,
    hBlock_g_k0_i, hBlock_g_k0_j, hBlock_g_k1_i, hBlock_g_k1_j,
    hTerm k0.1 0 α γ, hTerm k1.1 1 β δ] at hAnn
  -- Phase sign relation: `β * star δ = -(α * star γ)` and `α * star γ ≠ 0`.
  have hSign : β * star δ = -(α * star γ) := by
    have h1 : β * star δ * (γ * star γ) = -(α * star γ) * (δ * star δ) := by
      have hMul : (α * δ + β * γ) * (star γ * star δ) = 0 := by rw [hOrth, zero_mul]
      linear_combination hMul
    have hγ' : γ * star γ = 1 := by simpa [mul_comm] using hγ
    have hδ' : δ * star δ = 1 := by simpa [mul_comm] using hδ
    rw [hγ', hδ', mul_one, mul_one] at h1
    exact h1
  have hα_ne : α ≠ 0 := fun h => by rw [h, mul_zero] at hα; exact zero_ne_one hα
  have hγ_ne : star γ ≠ 0 := fun h => by rw [h, zero_mul] at hγ; exact zero_ne_one hγ
  have hCoeff_ne : α * star γ ≠ 0 := mul_ne_zero hα_ne hγ_ne
  rw [hSign, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hAnn
  have hEqMat := sub_eq_zero.mp ((smul_eq_zero.mp hAnn).resolve_left hCoeff_ne)
  -- Take partial trace over Bob (`∑ b, M (a1, b) (a2, b)`): `Tr(LB c * R * (LB c)ᴴ) = 1/2 ≠ 0`.
  have hTrR : (aliceBlock00 ctx.ω.matrix).trace = (2 : ℂ)⁻¹ := by
    have hTr := ctx.ω.trace_one
    have hExp : ctx.ω.matrix.trace =
        (aliceBlock00 ctx.ω.matrix).trace + (aliceBlock00 ctx.ω.matrix).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two, aliceBlock00]
      rw [← hEqA 0 0, ← hEqA 1 1]
    rw [hExp] at hTr
    linear_combination (2 : ℂ)⁻¹ * hTr
  have hTrConj (c : Qubit) :
      (ctx.LB c * aliceBlock00 ctx.ω.matrix * (ctx.LB c)ᴴ).trace = (2 : ℂ)⁻¹ := by
    rw [Matrix.trace_mul_cycle, (ctx.hLB_unit c).1, Matrix.one_mul, hTrR]
  have hLA_eq :
      ctx.LA k0.1 * matUnit s (1 - s) * (ctx.LA k0.1)ᴴ =
      ctx.LA k1.1 * matUnit s (1 - s) * (ctx.LA k1.1)ᴴ := by
    ext a1 a2
    have hSum :
        (∑ b : Qubit, ((ctx.LA k0.1 * matUnit s (1 - s) * (ctx.LA k0.1)ᴴ) ⊗ₖ
          (ctx.LB k0.1 * aliceBlock00 ctx.ω.matrix * (ctx.LB k0.1)ᴴ)) (a1, b) (a2, b)) =
        ∑ b : Qubit, ((ctx.LA k1.1 * matUnit s (1 - s) * (ctx.LA k1.1)ᴴ) ⊗ₖ
          (ctx.LB k1.1 * aliceBlock00 ctx.ω.matrix * (ctx.LB k1.1)ᴴ)) (a1, b) (a2, b) := by
      refine Finset.sum_congr rfl fun b _ => congrFun (congrFun hEqMat (a1, b)) (a2, b)
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum] at hSum
    change (ctx.LA k0.1 * matUnit s (1 - s) * (ctx.LA k0.1)ᴴ) a1 a2 *
        (ctx.LB k0.1 * aliceBlock00 ctx.ω.matrix * (ctx.LB k0.1)ᴴ).trace =
      (ctx.LA k1.1 * matUnit s (1 - s) * (ctx.LA k1.1)ᴴ) a1 a2 *
        (ctx.LB k1.1 * aliceBlock00 ctx.ω.matrix * (ctx.LB k1.1)ᴴ).trace at hSum
    rw [hTrConj k0.1, hTrConj k1.1] at hSum
    exact mul_right_cancel₀ (by norm_num : ((2 : ℂ)⁻¹) ≠ 0) hSum
  -- Deduce `k0.1 = k1.1` from `ctx.hTO_not_prop.1`.
  by_contra hNe
  let U : CMatrix Qubit Qubit := (ctx.LA k1.1)ᴴ * ctx.LA k0.1
  have hU1 : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA k1.1) (ctx.LA k1.1)ᴴ, (ctx.hLA_unit k1.1).2, Matrix.one_mul,
      (ctx.hLA_unit k0.1).1]
  have hU2 : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA k0.1) (ctx.LA k0.1)ᴴ, (ctx.hLA_unit k0.1).2, Matrix.one_mul,
      (ctx.hLA_unit k1.1).1]
  have hComm : U * matUnit s (1 - s) * Uᴴ = matUnit s (1 - s) := by
    calc U * matUnit s (1 - s) * Uᴴ
        = (ctx.LA k1.1)ᴴ * (ctx.LA k0.1 * matUnit s (1 - s) * (ctx.LA k0.1)ᴴ) * ctx.LA k1.1 := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = (ctx.LA k1.1)ᴴ * (ctx.LA k1.1 * matUnit s (1 - s) * (ctx.LA k1.1)ᴴ) * ctx.LA k1.1 := by
            rw [hLA_eq]
      _ = ((ctx.LA k1.1)ᴴ * ctx.LA k1.1) * matUnit s (1 - s) * ((ctx.LA k1.1)ᴴ * ctx.LA k1.1) := by
            simp only [Matrix.mul_assoc]
      _ = matUnit s (1 - s) := by
            rw [(ctx.hLA_unit k1.1).1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨μ, hμ⟩ := unitary_comm_matUnit_offdiag_scalar U hU1 hU2 s hComm
  have hProp : ctx.LA k0.1 = μ • ctx.LA k1.1 := by
    calc ctx.LA k0.1 = ctx.LA k1.1 * U := by
          simp only [U, ← Matrix.mul_assoc, (ctx.hLA_unit k1.1).2, Matrix.one_mul]
      _ = ctx.LA k1.1 * (μ • 1) := by rw [hμ]
      _ = μ • ctx.LA k1.1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  rcases qubit_cases' k0.1 with hk0 | hk0 <;> rcases qubit_cases' k1.1 with hk1 | hk1
  · exact hNe (hk0.trans hk1.symm)
  · rw [hk0, hk1] at hProp
    exact ctx.hTO_not_prop.1 μ hProp
  · rw [hk0, hk1] at hProp
    have hμ_ne : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hProp
      have h1 := (ctx.hLA_unit 1).1
      rw [hProp, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
      have h00 := congrFun (congrFun h1 0) 0
      simp at h00
    exact ctx.hTO_not_prop.1 μ⁻¹ (by rw [hProp, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul])
  · exact hNe (hk0.trans hk1.symm)

omit [Nonempty B] in
private lemma siteGate_row_zero_of_normOne {g : SiteGate B} (hg : g * gᴴ = 1)
    (r c0 : Qubit × Bus B) (hUnit : star (g r c0) * g r c0 = 1)
    (c : Qubit × Bus B) (hc : c ≠ c0) : g r c = 0 := by
  have hRow : ∑ x : Qubit × Bus B, Complex.normSq (g r x) = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hg r) r)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at h
    have hn : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
      change (z * (starRingEnd ℂ) z).re = Complex.normSq z
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa [hn] using h
  have hN0 : Complex.normSq (g r c0) = 1 := by
    have hr := congrArg Complex.re hUnit
    change ((starRingEnd ℂ) (g r c0) * g r c0).re = 1 at hr
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re] at hr
    exact hr
  have hRest : ∑ x ∈ Finset.univ.erase c0, Complex.normSq (g r x) = 0 := by
    have hAdd := Finset.add_sum_erase Finset.univ (fun x => Complex.normSq (g r x))
      (Finset.mem_univ c0)
    linarith
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _).mp hRest c
      (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩))

/-- **CROSS-ORDER TYPE-A PROHIBITION THEOREM (INPUT PAIR, SITE A):**
Applying `case4_typeA_same_order_out` to `gᴴ` proves `i.1 = j.1` for every Type-A input pair! -/
theorem case4_typeA_same_order_in
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx) (hEqA : EquatorA ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j k0 k1 : Bus B) (hij : i ≠ j) (hkk : k0 ≠ k1) (s : Qubit)
    (α β γ δ : ℂ)
    (hα : star α * α = 1) (hβ : star β * β = 1) (hγ : star γ * γ = 1) (hδ : star δ * δ = 1)
    (hOrth : α * δ + β * γ = 0)
    (h0i : ∀ c r, g (c, r) (0, i) = if c = s ∧ r = k0 then α else 0)
    (h1i : ∀ c r, g (c, r) (1, i) = if c = s ∧ r = k1 then β else 0)
    (h0j : ∀ c r, g (c, r) (0, j) = if c ≠ s ∧ r = k0 then γ else 0)
    (h1j : ∀ c r, g (c, r) (1, j) = if c ≠ s ∧ r = k1 then δ else 0) :
    i.1 = j.1 := by
  have hgUnit : g * gᴴ = 1 := (localLiftA_unitary g (ctx.hG_unit _ hg).1).1
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  -- In `gᴴ`, `{k0, k1}` is a Type-A pair mapping to `{i, j}` with qubit `0` / `1`!
  -- Wait: `(s, k0) ↦ (0, i)`, `(1-s, k0) ↦ (0, j)`, `(s, k1) ↦ (1, i)`, `(1-s, k1) ↦ (1, j)`!
  -- To match `case4_typeA_same_order_out` (which fixes input qubit `0, 1` to `k0, k1`),
  -- note if `s = 0` then `(0, k0) ↦ (0, i), (1, k0) ↦ (0, j), (0, k1) ↦ (1, i), (1, k1) ↦ (1, j)`;
  -- if `s = 1` then `(0, k0) ↦ (0, j), (1, k0) ↦ (0, i), (0, k1) ↦ (1, j), (1, k1) ↦ (1, i)`!
  have hRowEntry (c r : Qubit × Bus B) (p0 : Qubit × Bus B) (z : ℂ)
      (hz : star z * z = 1) (hEq : g r p0 = z) :
      gᴴ c r = if c = p0 then star z else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases hc : c = p0
    · subst hc; rw [hEq, if_pos rfl]
    · rw [if_neg hc, siteGate_row_zero_of_normOne hgUnit r p0 (by rwa [hEq]) c hc, star_zero]
  have hOrthStar : star α * star δ + star γ * star β = 0 := by
    have h := congrArg star hOrth
    simpa [star_add, star_mul', mul_comm] using h
  rcases qubit_cases' s with rfl | rfl
  · have h0k0 : ∀ c r, gᴴ (c, r) (0, k0) = if c = 0 ∧ r = i then star α else 0 := fun c r => by
      have h := hRowEntry (c, r) (0, k0) (0, i) α hα (by simpa using h0i 0 k0)
      simpa [Prod.ext_iff] using h
    have h1k0 : ∀ c r, gᴴ (c, r) (1, k0) = if c = 0 ∧ r = j then star γ else 0 := fun c r => by
      have h := hRowEntry (c, r) (1, k0) (0, j) γ hγ (by simpa using h0j 1 k0)
      simpa [Prod.ext_iff] using h
    have h0k1 : ∀ c r, gᴴ (c, r) (0, k1) = if c ≠ 0 ∧ r = i then star β else 0 := fun c r => by
      have h := hRowEntry (c, r) (0, k1) (1, i) β hβ (by simpa using h1i 0 k1)
      have hc : (c = 1) ↔ (c ≠ 0) := by fin_cases c <;> decide
      simpa [Prod.ext_iff, hc] using h
    have h1k1 : ∀ c r, gᴴ (c, r) (1, k1) = if c ≠ 0 ∧ r = j then star δ else 0 := fun c r => by
      have h := hRowEntry (c, r) (1, k1) (1, j) δ hδ (by simpa using h1j 1 k1)
      have hc : (c = 1) ↔ (c ≠ 0) := by fin_cases c <;> decide
      simpa [Prod.ext_iff, hc] using h
    exact case4_typeA_same_order_out ctx hB1 hEqA gᴴ hgAdj k0 k1 i j hkk hij 0
      (star α) (star γ) (star β) (star δ)
      (by simpa [mul_comm] using hα) (by simpa [mul_comm] using hγ)
      (by simpa [mul_comm] using hβ) (by simpa [mul_comm] using hδ)
      hOrthStar h0k0 h1k0 h0k1 h1k1
  · have h0k0 : ∀ c r, gᴴ (c, r) (0, k0) = if c = 0 ∧ r = j then star γ else 0 := fun c r => by
      have h := hRowEntry (c, r) (0, k0) (0, j) γ hγ (by simpa using h0j 0 k0)
      simpa [Prod.ext_iff] using h
    have h1k0 : ∀ c r, gᴴ (c, r) (1, k0) = if c = 0 ∧ r = i then star α else 0 := fun c r => by
      have h := hRowEntry (c, r) (1, k0) (0, i) α hα (by simpa using h0i 1 k0)
      simpa [Prod.ext_iff] using h
    have h0k1 : ∀ c r, gᴴ (c, r) (0, k1) = if c ≠ 0 ∧ r = j then star δ else 0 := fun c r => by
      have h := hRowEntry (c, r) (0, k1) (1, j) δ hδ (by simpa using h1j 0 k1)
      have hc : (c = 1) ↔ (c ≠ 0) := by fin_cases c <;> decide
      simpa [Prod.ext_iff, hc] using h
    have h1k1 : ∀ c r, gᴴ (c, r) (1, k1) = if c ≠ 0 ∧ r = i then star β else 0 := fun c r => by
      have h := hRowEntry (c, r) (1, k1) (1, i) β hβ (by simpa using h1i 1 k1)
      have hc : (c = 1) ↔ (c ≠ 0) := by fin_cases c <;> decide
      simpa [Prod.ext_iff, hc] using h
    have hji := case4_typeA_same_order_out ctx hB1 hEqA gᴴ hgAdj k0 k1 j i hkk hij.symm 0
      (star γ) (star α) (star δ) (star β)
      (by simpa [mul_comm] using hγ) (by simpa [mul_comm] using hα)
      (by simpa [mul_comm] using hδ) (by simpa [mul_comm] using hβ)
      (by linear_combination hOrthStar) h0k0 h1k0 h0k1 h1k1
    exact hji.symm

/-- **CROSS-ORDER TYPE-A PROHIBITION THEOREM (SITE B MIRROR — OUTPUT & INPUT PAIRS):** -/
theorem case4_typeA_same_order_B
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx) (hEqB : EquatorB ctx.ω.matrix)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G)
    (i j k0 k1 : Bus B) (hij : i ≠ j) (hkk : k0 ≠ k1) (s : Qubit)
    (α β γ δ : ℂ)
    (hα : star α * α = 1) (hβ : star β * β = 1) (hγ : star γ * γ = 1) (hδ : star δ * δ = 1)
    (hOrth : α * δ + β * γ = 0)
    (h0i : ∀ c r, h (c, r) (0, i) = if c = s ∧ r = k0 then α else 0)
    (h1i : ∀ c r, h (c, r) (1, i) = if c = s ∧ r = k1 then β else 0)
    (h0j : ∀ c r, h (c, r) (0, j) = if c ≠ s ∧ r = k0 then γ else 0)
    (h1j : ∀ c r, h (c, r) (1, j) = if c ≠ s ∧ r = k1 then δ else 0) :
    k0.1 = k1.1 ∧ i.1 = j.1 := by
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h) = localLiftB h := by
      ext ⟨⟨a1, b1⟩, r1⟩ ⟨⟨a2, b2⟩, r2⟩
      simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply]
    rwa [hEq]
  have hEqASwap : EquatorA ctx.swap.ω.matrix := fun a1 a2 => hEqB a1 a2
  exact ⟨case4_typeA_same_order_out ctx.swap (isDiagonalB1_swap ctx hB1) hEqASwap h hhSwap
      i j k0 k1 hij hkk s α β γ δ hα hβ hγ hδ hOrth h0i h1i h0j h1j,
    case4_typeA_same_order_in ctx.swap (isDiagonalB1_swap ctx hB1) hEqASwap h hhSwap
      i j k0 k1 hij hkk s α β γ δ hα hβ hγ hδ hOrth h0i h1i h0j h1j⟩

/-! ### Section 2: Diagonal Shadow-Kernel Injectivity (`ctx.hG_one` + `ctx.hAnn`) -/

omit [Nonempty B] in
/-- `compressedEffect ω 1 j = Matrix.single j j 1` for every density matrix `ω`. -/
theorem compressedEffect_one_eq_single (ω : Density Path) (j : Bus B) :
    compressedEffect ω.matrix (1 : Circuit B) j = Matrix.single j j (1 : ℂ) := by
  ext a b
  simp only [compressedEffect, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : j = a ∧ j = b
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    have hSum : (∑ p : Path, ∑ q : Path, ω.matrix p q * if q = p then (1 : ℂ) else 0) =
        ω.matrix.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hSum, ω.trace_one]
  · simp [hab]

/-- **DIAGONAL SHADOW-KERNEL INJECTIVITY:**
Directly from `ctx.hG_one` and `ctx.hAnn`, every diagonal matrix in
`InQuantumShadowKernel ctx.ω.matrix ctx.T` is identically `0`! -/
theorem case4_diag_shadowKernel_eq_zero (ctx : QuantumContext B)
    (v : Bus B → ℂ) (hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.diagonal v)) :
    v = 0 := by
  funext j
  have hAnn := (ctx.hAnn 1 ctx.hG_one (Matrix.diagonal v) hKer).2 j
  rw [compressedEffect_one_eq_single ctx.ω j] at hAnn
  have hTr : Matrix.trace (Matrix.single j j (1 : ℂ) * Matrix.diagonal v) = v j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro r _ hr
      exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rwa [hTr] at hAnn

/-! ### Section 3: Unconditional Case-2a Cell-1 Exclusion (Sole-Source Type-A Split) -/

omit [Nonempty B] in
/-- If every block `case4Block W r col` has Alice output supported on a single computational qubit `s`,
then `case4PauliDet W col ω = 0`! -/
theorem case4PauliDet_zero_of_alice_fixed_output
    (W : Circuit B) (col : Bus B) (ω : CMatrix Path Path) (s : Qubit)
    (hFix : ∀ (r : Bus B) (a b p q : Qubit), a ≠ s → case4Block W r col (a, b) (p, q) = 0) :
    case4PauliDet W col ω = 0 := by
  let R : CMatrix Path Path := partialTraceRight (W * (ω ⊗ₖ matUnit col col) * Wᴴ)
  have hR_zero : ∀ a1 b1 a2 b2 : Qubit, a1 ≠ s → R (a1, b1) (a2, b2) = 0 := by
    intro a1 b1 a2 b2 ha1
    change (partialTraceRight (W * (ω ⊗ₖ matUnit col col) * Wᴴ)) (a1, b1) (a2, b2) = 0
    rw [case4_offdiag_eq_sum_blocks W ω col col]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun x _ => ?_
    have h0 : (∑ y : Path, case4Block W r col (a1, b1) y * ω y x) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hFix r a1 b1 y.1 y.2 ha1, zero_mul]
    rw [h0, zero_mul]
  let N : CMatrix Qubit Qubit := matUnit (1 - s) (1 - s)
  have hN_ne : N ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (1 - s)) (1 - s)
    simp [N, matUnit] at h
  have hAnnN : ∀ O : CMatrix Qubit Qubit, ((N ⊗ₖ O) * R).trace = 0 := by
    intro O
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), N, matUnit]
    refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ =>
      Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
    by_cases h2 : a2 = 1 - s
    · subst h2
      have hne : (1 - s : Qubit) ≠ s := by fin_cases s <;> decide
      rw [hR_zero (1 - s) b2 a1 b1 hne, mul_zero]
    · simp [h2]
  let v : Fin 4 → ℂ := fun a => (case4Pauli a * N).trace / 2
  have hN_exp : N = ∑ a : Fin 4, v a • case4Pauli a := by
    ext i j
    simp only [v, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, case4Pauli]
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · ring_nf; rw [Complex.I_sq]; ring
    · ring_nf; rw [Complex.I_sq]; ring
    · ring
  have hv_ne : v ≠ 0 := fun h0 => hN_ne (by rw [hN_exp, h0]; simp)
  have hv_mul : Matrix.vecMul v (case4PauliMatrix W col ω) = 0 := by
    ext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, case4PauliMatrix]
    have hAnnB := hAnnN (case4Pauli b)
    have hExpK : N ⊗ₖ case4Pauli b = ∑ a : Fin 4, v a • (case4Pauli a ⊗ₖ case4Pauli b) := by
      ext ⟨p1, q1⟩ ⟨p2, q2⟩
      rw [hN_exp]
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hExpK, Matrix.sum_mul, Matrix.trace_sum] at hAnnB
    simpa only [R, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using hAnnB
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩

/-- **UNCONDITIONAL CASE-2a CELL-1 EXCLUSION (SITE A):**
If `ctx.T = localLiftA g * W` where `W` is sole-output at bus `u` on column `col`, and `g` is
Type-A on `u` (output qubit `s`), then `Case4Cell_C1_SUPP2_COL ctx word col` is impossible (`False`)! -/
theorem case4_cell1_not_sole_source_typeA_split_A
    (ctx : QuantumContext B) (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (col : Bus B) (hC1 : Case4Cell_C1_SUPP2_COL ctx word col)
    (g : SiteGate B) (W : Circuit B) (hSplit : ctx.T = localLiftA g * W)
    (u k0 k1 : Bus B) (s : Qubit) (α β : ℂ)
    (hSoleW : ∀ x : Bus B, x ≠ u → case4Block W x col = 0)
    (h0u : ∀ c r, g (c, r) (0, u) = if c = s ∧ r = k0 then α else 0)
    (h1u : ∀ c r, g (c, r) (1, u) = if c = s ∧ r = k1 then β else 0) :
    False := by
  have hDet0 : case4PauliDet ctx.T col ctx.ω.matrix = 0 := by
    apply case4PauliDet_zero_of_alice_fixed_output ctx.T col ctx.ω.matrix s
    intro r a b p q ha
    rw [hSplit, case4Block_mul_eq_sum]
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single u]
    · rw [case4Block_localLiftA]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rcases qubit_cases' x with rfl | rfl
      · simp [h0u, ha]
      · simp [h1u, ha]
    · intro x _ hx
      rw [hSoleW x hx, Matrix.mul_zero]; rfl
    · intro h; exact (h (Finset.mem_univ u)).elim
  rw [hT] at hDet0
  exact hC1.1 (Or.inl (Or.inr (Or.inl (Or.inl hDet0))))

/-- **UNCONDITIONAL CASE-2a CELL-1 EXCLUSION (SITE B MIRROR):** -/
theorem case4_cell1_not_sole_source_typeA_split_B
    (ctx : QuantumContext B) (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (col : Bus B) (hC1 : Case4Cell_C1_SUPP2_COL ctx word col)
    (h : SiteGate B) (W : Circuit B) (hSplit : ctx.T = localLiftB h * W)
    (u k0 k1 : Bus B) (s : Qubit) (α β : ℂ)
    (hSoleW : ∀ x : Bus B, x ≠ u → case4Block W x col = 0)
    (h0u : ∀ c r, h (c, r) (0, u) = if c = s ∧ r = k0 then α else 0)
    (h1u : ∀ c r, h (c, r) (1, u) = if c = s ∧ r = k1 then β else 0) :
    False := by
  have hDet0 : case4PauliDet ctx.T col ctx.ω.matrix = 0 := by
    -- Direct Bob-fixed annihilator `O ⊗ₖ matUnit (1 - s) (1 - s)` on `case4PauliMatrix`!
    let R : CMatrix Path Path := partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit col col) * ctx.Tᴴ)
    have hFixB : ∀ (r : Bus B) (a b p q : Qubit), b ≠ s → case4Block ctx.T r col (a, b) (p, q) = 0 := by
      intro r a b p q hb
      rw [hSplit, case4Block_mul_eq_sum]
      simp only [Matrix.sum_apply]
      rw [Finset.sum_eq_single u]
      · simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          case4Block, localLiftB_apply]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rcases qubit_cases' y with rfl | rfl
        · simp [h0u, hb]
        · simp [h1u, hb]
      · intro x _ hx; rw [hSoleW x hx, Matrix.mul_zero]; rfl
      · intro hm; exact (hm (Finset.mem_univ u)).elim
    have hR_zero : ∀ a1 b1 a2 b2 : Qubit, b1 ≠ s → R (a1, b1) (a2, b2) = 0 := by
      intro a1 b1 a2 b2 hb1
      change (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit col col) * ctx.Tᴴ)) (a1, b1) (a2, b2) = 0
      rw [case4_offdiag_eq_sum_blocks ctx.T ctx.ω.matrix col col]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun x _ => ?_
      have h0 : (∑ y : Path, case4Block ctx.T r col (a1, b1) y * ctx.ω.matrix y x) = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [hFixB r a1 b1 y.1 y.2 hb1, zero_mul]
      rw [h0, zero_mul]
    let N : CMatrix Qubit Qubit := matUnit (1 - s) (1 - s)
    have hN_ne : N ≠ 0 := by
      intro h0
      have he := congrFun (congrFun h0 (1 - s)) (1 - s)
      simp [N, matUnit] at he
    have hAnnN : ∀ O : CMatrix Qubit Qubit, ((O ⊗ₖ N) * R).trace = 0 := by
      intro O
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), N, matUnit]
      refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ =>
        Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
      by_cases h2 : b2 = 1 - s
      · subst h2
        have hne : (1 - s : Qubit) ≠ s := by fin_cases s <;> decide
        rw [hR_zero a2 (1 - s) a1 b1 hne, mul_zero]
      · simp [h2]
    let v : Fin 4 → ℂ := fun b => (case4Pauli b * N).trace / 2
    have hN_exp : N = ∑ b : Fin 4, v b • case4Pauli b := by
      ext i j
      simp only [v, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, case4Pauli]
      fin_cases i <;> fin_cases j <;> simp
      · ring
      · ring_nf; rw [Complex.I_sq]; ring
      · ring_nf; rw [Complex.I_sq]; ring
      · ring
    have hv_ne : v ≠ 0 := fun h0 => hN_ne (by rw [hN_exp, h0]; simp)
    have hv_mul : Matrix.mulVec (case4PauliMatrix ctx.T col ctx.ω.matrix) v = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, case4PauliMatrix]
      have hAnnA := hAnnN (case4Pauli a)
      have hExpK : case4Pauli a ⊗ₖ N = ∑ b : Fin 4, v b • (case4Pauli a ⊗ₖ case4Pauli b) := by
        ext ⟨p1, q1⟩ ⟨p2, q2⟩
        rw [hN_exp]
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hExpK, Matrix.sum_mul, Matrix.trace_sum] at hAnnA
      have hSwap :
          (∑ b : Fin 4, ((case4Pauli a ⊗ₖ case4Pauli b) * R).trace * v b) =
          ∑ b : Fin 4, v b * ((case4Pauli a ⊗ₖ case4Pauli b) * R).trace :=
        Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hSwap]
      simpa only [R, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using hAnnA
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩
  rw [hT] at hDet0
  exact hC1.1 (Or.inl (Or.inr (Or.inl (Or.inl hDet0))))

/-! ### Section 4: Exact Case-4 Stacked Partner-Row Backward `Lᴴ * V` Law & Partner-Match Closure -/

/-- `2×2` Bob-block Alice-equator discrepancy `Δ_A(M) := M_{(0,·),(0,·)} - M_{(1,·),(1,·)}`. -/
def case4AliceEqDiff (M : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun b1 b2 => M (0, b1) (0, b2) - M (1, b1) (1, b2)

lemma equatorA_iff_case4AliceEqDiff_eq_zero (M : CMatrix Path Path) :
    EquatorA M ↔ case4AliceEqDiff M = 0 := by
  constructor
  · intro h; ext b1 b2; simp [case4AliceEqDiff, h b1 b2]
  · intro h b1 b2; exact sub_eq_zero.mp (congrFun (congrFun h b1) b2)

/-- **EXACT CASE-4 STACKED PARTNER-ROW BACKWARD `Lᴴ * V` LAW:**
For ANY `V ∈ ctx.G`, `L = localLiftA g ∈ ctx.G`, and 2-output column `col` (`r1 ≠ r2`, all other
blocks zero) where `gᴴ` is Type-A on BOTH `r1` (partner `s1 ∉ {r1, r2}`, outputs `{k1, j1}`,
color `c1`, phases `z0₁, z1₁, w0₁, w1₁`) and `r2` (partner `s2 ∉ {r1, r2}`, outputs `{k2, j2}`,
color `c2`, phases `z0₂, z1₂, w0₂, w1₂`, disjoint output pairs `{k1, j1} ∩ {k2, j2} = ∅`):
for EVERY `n : Bus B` (`S1 := case4Block V s1 n`, `S2 := case4Block V s2 n`):
- when `c1 = c2`, `(z0₁ * star w0₁) • Δ_A(K1 ω S1ᴴ) + (z0₂ * star w0₂) • Δ_A(K2 ω S2ᴴ) = 0`;
- when `c1 ≠ c2`, BOTH `Δ_A(K1 ω S1ᴴ) = 0` AND `Δ_A(K2 ω S2ᴴ) = 0` individually! -/
theorem case4_cell1_stacked_partner_equator_eq
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (V : Circuit B) (hV : V ∈ ctx.G) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (col r1 r2 : Bus B) (hr12 : r1 ≠ r2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block V r col = 0)
    (s1 k1 j1 s2 k2 j2 : Bus B)
    (hs1_r1 : s1 ≠ r1) (hs1_r2 : s1 ≠ r2) (hs2_r1 : s2 ≠ r1) (hs2_r2 : s2 ≠ r2)
    (hkj1 : k1 ≠ j1) (hkj2 : k2 ≠ j2)
    (hDisj : k1 ≠ k2 ∧ k1 ≠ j2 ∧ j1 ≠ k2 ∧ j1 ≠ j2)
    (c1 c2 : Qubit) (z0₁ z1₁ w0₁ w1₁ z0₂ z1₂ w0₂ w1₂ : ℂ)
    (hPhase1 : z1₁ * star w1₁ = -(z0₁ * star w0₁))
    (hPhase2 : z1₂ * star w1₂ = -(z0₂ * star w0₂))
    (hC1_ne : z0₁ * star w0₁ ≠ 0) (hC2_ne : z0₂ * star w0₂ ≠ 0)
    (hG1_r1 : ∀ c o, gᴴ (c, o) (0, r1) = if c = c1 ∧ o = k1 then z0₁ else 0)
    (hG1_r1' : ∀ c o, gᴴ (c, o) (1, r1) = if c = c1 ∧ o = j1 then z1₁ else 0)
    (hG1_s1 : ∀ c o, gᴴ (c, o) (0, s1) = if c = 1 - c1 ∧ o = k1 then w0₁ else 0)
    (hG1_s1' : ∀ c o, gᴴ (c, o) (1, s1) = if c = 1 - c1 ∧ o = j1 then w1₁ else 0)
    (hG1_other : ∀ o : Bus B, o = k1 ∨ o = j1 → ∀ x : Bus B, x ≠ r1 → x ≠ s1 →
      ∀ c a, gᴴ (c, o) (a, x) = 0)
    (hG2_r2 : ∀ c o, gᴴ (c, o) (0, r2) = if c = c2 ∧ o = k2 then z0₂ else 0)
    (hG2_r2' : ∀ c o, gᴴ (c, o) (1, r2) = if c = c2 ∧ o = j2 then z1₂ else 0)
    (hG2_s2 : ∀ c o, gᴴ (c, o) (0, s2) = if c = 1 - c2 ∧ o = k2 then w0₂ else 0)
    (hG2_s2' : ∀ c o, gᴴ (c, o) (1, s2) = if c = 1 - c2 ∧ o = j2 then w1₂ else 0)
    (hG2_other : ∀ o : Bus B, o = k2 ∨ o = j2 → ∀ x : Bus B, x ≠ r2 → x ≠ s2 →
      ∀ c a, gᴴ (c, o) (a, x) = 0)
    (n : Bus B) :
    let K1 := case4Block V r1 col
    let K2 := case4Block V r2 col
    let S1 := case4Block V s1 n
    let S2 := case4Block V s2 n
    (c1 = c2 →
      (z0₁ * star w0₁) • case4AliceEqDiff (K1 * ctx.ω.matrix * S1ᴴ) +
      (z0₂ * star w0₂) • case4AliceEqDiff (K2 * ctx.ω.matrix * S2ᴴ) = 0) ∧
    (c1 ≠ c2 →
      case4AliceEqDiff (K1 * ctx.ω.matrix * S1ᴴ) = 0 ∧
      case4AliceEqDiff (K2 * ctx.ω.matrix * S2ᴴ) = 0) := by
  dsimp only
  by_cases hEqn : n = col
  · subst hEqn
    have hS10 : case4Block V s1 n = 0 := hSupp2 s1 hs1_r1 hs1_r2
    have hS20 : case4Block V s2 n = 0 := hSupp2 s2 hs2_r1 hs2_r2
    have hD1 : case4AliceEqDiff (case4Block V r1 n * ctx.ω.matrix * (case4Block V s1 n)ᴴ) = 0 := by
      rw [hS10, Matrix.conjTranspose_zero, Matrix.mul_zero]; ext b1 b2; simp [case4AliceEqDiff]
    have hD2 : case4AliceEqDiff (case4Block V r2 n * ctx.ω.matrix * (case4Block V s2 n)ᴴ) = 0 := by
      rw [hS20, Matrix.conjTranspose_zero, Matrix.mul_zero]; ext b1 b2; simp [case4AliceEqDiff]
    exact ⟨fun _ => by simp [hD1, hD2], fun _ => ⟨hD1, hD2⟩⟩
  · let L : Circuit B := (localLiftA g)ᴴ
    have hL : L ∈ ctx.G := ctx.hG_adj _ hg
    have hLV : L * V ∈ ctx.G := ctx.hG_mul _ hL _ hV
    have hAnn := b1_annihilates_matter ctx hB1 (L * V) hLV col n (Ne.symm hEqn)
    rw [case4_offdiag_eq_sum_blocks] at hAnn
    have hL_eq : L = localLiftA gᴴ := HeadlineShadowGQFTExclusion.localLiftA_conjTranspose g
    -- Helper: block `(o, x)` of `L = localLiftA gᴴ`
    have hBlkL (o x : Bus B) :
        case4Block L o x = (fun c a => gᴴ (c, o) (a, x)) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
      rw [hL_eq, case4Block_localLiftA]
    -- Column `col` of `L * V` is nonzero ONLY on `{k1, j1, k2, j2}`!
    have hCol_zero (o : Bus B) (h1 : o ≠ k1) (h2 : o ≠ j1) (h3 : o ≠ k2) (h4 : o ≠ j2) :
        case4Block (L * V) o col = 0 := by
      rw [case4Block_mul_eq_sum, ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))),
        Finset.sum_pair hr12]
      · have hr1z : case4Block L o r1 = 0 := by
          rw [hBlkL]; have hz : (fun c a => gᴴ (c, o) (a, r1) : CMatrix Qubit Qubit) = 0 := by
            ext c a; rcases qubit_cases' a with rfl | rfl
            · rw [hG1_r1]; simp [h1]
            · rw [hG1_r1']; simp [h2]
          rw [hz, Matrix.zero_kronecker]
        have hr2z : case4Block L o r2 = 0 := by
          rw [hBlkL]; have hz : (fun c a => gᴴ (c, o) (a, r2) : CMatrix Qubit Qubit) = 0 := by
            ext c a; rcases qubit_cases' a with rfl | rfl
            · rw [hG2_r2]; simp [h3]
            · rw [hG2_r2']; simp [h4]
          rw [hz, Matrix.zero_kronecker]
        rw [hr1z, hr2z, Matrix.zero_mul, Matrix.zero_mul, add_zero]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [hSupp2 x hx.1 hx.2, Matrix.mul_zero]
    -- Compute `case4Block (L * V)` on `k1, j1, k2, j2` for `col` and `n`!
    have hPairEntry (o r s : Bus B) (c t : Qubit) (z w : ℂ) (hrs : r ≠ s)
        (hr_a : ∀ a' c', gᴴ (c', o) (a', r) = if a' = t ∧ c' = c then z else 0)
        (hs_a : ∀ a' c', gᴴ (c', o) (a', s) = if a' = t ∧ c' = 1 - c then w else 0)
        (hoth : ∀ x : Bus B, x ≠ r → x ≠ s → ∀ c' a', gᴴ (c', o) (a', x) = 0)
        (m : Bus B) :
        case4Block (L * V) o m =
          (z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r m +
          (w • (matUnit (1 - c) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V s m := by
      rw [case4Block_mul_eq_sum, ← Finset.sum_subset (Finset.subset_univ ({r, s} : Finset (Bus B))),
        Finset.sum_pair hrs]
      · congr 1
        · congr 1; rw [hBlkL]; ext ⟨c', b1⟩ ⟨a', b2⟩
          simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
            Matrix.one_apply, hr_a]
          by_cases h1 : a' = t <;> by_cases h2 : c' = c <;> by_cases h3 : b1 = b2 <;> simp [h1, h2, h3]
        · congr 1; rw [hBlkL]; ext ⟨c', b1⟩ ⟨a', b2⟩
          simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
            Matrix.one_apply, hs_a]
          by_cases h1 : a' = t <;> by_cases h2 : c' = 1 - c <;> by_cases h3 : b1 = b2 <;> simp [h1, h2, h3]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hxz : case4Block L o x = 0 := by
          rw [hBlkL]
          have hz : (fun c' a' => gᴴ (c', o) (a', x) : CMatrix Qubit Qubit) = 0 := by
            ext c' a'; exact hoth x hx.1 hx.2 c' a'
          rw [hz, Matrix.zero_kronecker]
        rw [hxz, Matrix.zero_mul]
    have hK1_col : case4Block (L * V) k1 col =
        (z0₁ • (matUnit c1 0 ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 col := by
      have h := hPairEntry k1 r1 s1 c1 0 z0₁ w0₁ hs1_r1.symm
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_r1]; simp }; { rw [hG1_r1']; simp [hkj1] })
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_s1]; simp }; { rw [hG1_s1']; simp [hkj1] })
        (hG1_other k1 (Or.inl rfl)) col
      rw [hSupp2 s1 hs1_r1 hs1_r2, Matrix.mul_zero, add_zero] at h; exact h
    have hJ1_col : case4Block (L * V) j1 col =
        (z1₁ • (matUnit c1 1 ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 col := by
      have h := hPairEntry j1 r1 s1 c1 1 z1₁ w1₁ hs1_r1.symm
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_r1]; simp [hkj1.symm] }; { rw [hG1_r1']; simp })
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_s1]; simp [hkj1.symm] }; { rw [hG1_s1']; simp })
        (hG1_other j1 (Or.inr rfl)) col
      rw [hSupp2 s1 hs1_r1 hs1_r2, Matrix.mul_zero, add_zero] at h; exact h
    have hK2_col : case4Block (L * V) k2 col =
        (z0₂ • (matUnit c2 0 ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r2 col := by
      have h := hPairEntry k2 r2 s2 c2 0 z0₂ w0₂ hs2_r2.symm
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_r2]; simp }; { rw [hG2_r2']; simp [hkj2] })
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_s2]; simp }; { rw [hG2_s2']; simp [hkj2] })
        (hG2_other k2 (Or.inl rfl)) col
      rw [hSupp2 s2 hs2_r1 hs2_r2, Matrix.mul_zero, add_zero] at h; exact h
    have hJ2_col : case4Block (L * V) j2 col =
        (z1₂ • (matUnit c2 1 ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r2 col := by
      have h := hPairEntry j2 r2 s2 c2 1 z1₂ w1₂ hs2_r2.symm
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_r2]; simp [hkj2.symm] }; { rw [hG2_r2']; simp })
        (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_s2]; simp [hkj2.symm] }; { rw [hG2_s2']; simp })
        (hG2_other j2 (Or.inr rfl)) col
      rw [hSupp2 s2 hs2_r1 hs2_r2, Matrix.mul_zero, add_zero] at h; exact h
    have hK1_n := hPairEntry k1 r1 s1 c1 0 z0₁ w0₁ hs1_r1.symm
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_r1]; simp }; { rw [hG1_r1']; simp [hkj1] })
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_s1]; simp }; { rw [hG1_s1']; simp [hkj1] })
      (hG1_other k1 (Or.inl rfl)) n
    have hJ1_n := hPairEntry j1 r1 s1 c1 1 z1₁ w1₁ hs1_r1.symm
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_r1]; simp [hkj1.symm] }; { rw [hG1_r1']; simp })
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG1_s1]; simp [hkj1.symm] }; { rw [hG1_s1']; simp })
      (hG1_other j1 (Or.inr rfl)) n
    have hK2_n := hPairEntry k2 r2 s2 c2 0 z0₂ w0₂ hs2_r2.symm
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_r2]; simp }; { rw [hG2_r2']; simp [hkj2] })
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_s2]; simp }; { rw [hG2_s2']; simp [hkj2] })
      (hG2_other k2 (Or.inl rfl)) n
    have hJ2_n := hPairEntry j2 r2 s2 c2 1 z1₂ w1₂ hs2_r2.symm
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_r2]; simp [hkj2.symm] }; { rw [hG2_r2']; simp })
      (fun a' c' => by rcases qubit_cases' a' with rfl | rfl; { rw [hG2_s2]; simp [hkj2.symm] }; { rw [hG2_s2']; simp })
      (hG2_other j2 (Or.inr rfl)) n
    -- Reduce `hAnn` to the 4 distinct buses `{k1, j1, k2, j2}`.
    let S4 : Finset (Bus B) := {k1, j1, k2, j2}
    have hSum4 :
        (∑ o : Bus B, case4Block (L * V) o col * ctx.ω.matrix * (case4Block (L * V) o n)ᴴ) =
        case4Block (L * V) k1 col * ctx.ω.matrix * (case4Block (L * V) k1 n)ᴴ +
        case4Block (L * V) j1 col * ctx.ω.matrix * (case4Block (L * V) j1 n)ᴴ +
        case4Block (L * V) k2 col * ctx.ω.matrix * (case4Block (L * V) k2 n)ᴴ +
        case4Block (L * V) j2 col * ctx.ω.matrix * (case4Block (L * V) j2 n)ᴴ := by
      rw [← Finset.sum_subset (Finset.subset_univ S4)]
      · simp only [S4]
        rw [Finset.sum_insert (by simp [hkj1, hDisj.1, hDisj.2.1]),
          Finset.sum_insert (by simp [hDisj.2.2.1, hDisj.2.2.2]),
          Finset.sum_pair hkj2]
        abel
      · intro o _ ho
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at ho
        rw [hCol_zero o ho.1 ho.2.1 ho.2.2.1 ho.2.2.2, Matrix.zero_mul, Matrix.zero_mul]
    rw [hSum4] at hAnn
    -- Entrywise formula for the `(a1, b1), (a2, b2)` entry of
    -- `(z • (E_{c,t} ⊗ I)) * M * (w • (E_{d,t} ⊗ I))ᴴ`
    have hProjEntry (c d t : Qubit) (z w : ℂ) (M : CMatrix Path Path) (a1 b1 a2 b2 : Qubit) :
        ((z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) * M *
          (w • (matUnit d t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ) (a1, b1) (a2, b2) =
        if a1 = c ∧ a2 = d then (z * star w) * M (t, b1) (t, b2) else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, matUnit, Matrix.one_apply, smul_eq_mul,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single b2]
        · rw [Finset.sum_eq_single t]
          · rw [Finset.sum_eq_single b1]
            · by_cases h1 : a1 = c <;> by_cases h2 : a2 = d
              · simp [h1, h2]; ring
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact (h (Finset.mem_univ b1)).elim
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
          · intro h; exact (h (Finset.mem_univ t)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ b2)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro h; exact (h (Finset.mem_univ t)).elim
    -- Evaluate the `(c0, b1), (1 - c0, b2)` off-diagonal Alice entry of each of the 4 terms!
    have hPairTerm (r s : Bus B) (c t a1 a2 b1 b2 : Qubit) (z w : ℂ) (ha_ne : a1 ≠ a2) :
        (((z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r col) *
          ctx.ω.matrix *
          ((z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r n +
           (w • (matUnit (1 - c) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V s n)ᴴ)
            (a1, b1) (a2, b2) =
        if a1 = c ∧ a2 = 1 - c then
          (z * star w) * (case4Block V r col * ctx.ω.matrix * (case4Block V s n)ᴴ) (t, b1) (t, b2)
        else 0 := by
      have hExp :
          (((z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r col) *
            ctx.ω.matrix *
            ((z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r n +
             (w • (matUnit (1 - c) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V s n)ᴴ) =
          (z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
            (case4Block V r col * ctx.ω.matrix * (case4Block V r n)ᴴ) *
            (z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ +
          (z • (matUnit c t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
            (case4Block V r col * ctx.ω.matrix * (case4Block V s n)ᴴ) *
            (w • (matUnit (1 - c) t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [hExp, Matrix.add_apply, hProjEntry, hProjEntry]
      have hSameZero : ¬ (a1 = c ∧ a2 = c) := fun h => ha_ne (h.1.trans h.2.symm)
      rw [if_neg hSameZero, zero_add]
    have hEvalAt (c0 b1 b2 : Qubit) :
        (if c0 = c1 then
          (z0₁ * star w0₁) * case4AliceEqDiff (case4Block V r1 col * ctx.ω.matrix * (case4Block V s1 n)ᴴ) b1 b2
        else 0) +
        (if c0 = c2 then
          (z0₂ * star w0₂) * case4AliceEqDiff (case4Block V r2 col * ctx.ω.matrix * (case4Block V s2 n)ᴴ) b1 b2
        else 0) = 0 := by
      have hEntry := congrFun (congrFun hAnn (c0, b1)) (1 - c0, b2)
      have hNeC : c0 ≠ 1 - c0 := by fin_cases c0 <;> decide
      have hIff (c : Qubit) : (c0 = c ∧ 1 - c0 = 1 - c) ↔ c0 = c := by
        fin_cases c0 <;> fin_cases c <;> decide
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        hK1_col, hK1_n, hJ1_col, hJ1_n, hK2_col, hK2_n, hJ2_col, hJ2_n,
        hPairTerm r1 s1 c1 0 c0 (1 - c0) b1 b2 z0₁ w0₁ hNeC,
        hPairTerm r1 s1 c1 1 c0 (1 - c0) b1 b2 z1₁ w1₁ hNeC,
        hPairTerm r2 s2 c2 0 c0 (1 - c0) b1 b2 z0₂ w0₂ hNeC,
        hPairTerm r2 s2 c2 1 c0 (1 - c0) b1 b2 z1₂ w1₂ hNeC] at hEntry
      simp only [hIff, Matrix.zero_apply, hPhase1, hPhase2] at hEntry
      by_cases h1 : c0 = c1 <;> by_cases h2 : c0 = c2
      · simp only [if_pos h1, if_pos h2] at hEntry ⊢
        dsimp only [case4AliceEqDiff]
        linear_combination hEntry
      · simp only [if_pos h1, if_neg h2] at hEntry ⊢
        dsimp only [case4AliceEqDiff]
        linear_combination hEntry
      · simp only [if_neg h1, if_pos h2] at hEntry ⊢
        dsimp only [case4AliceEqDiff]
        linear_combination hEntry
      · simp only [if_neg h1, if_neg h2] at hEntry ⊢
        simp
    refine ⟨fun hEqc => ?_, fun hNec => ?_⟩
    · ext b1 b2
      have h := hEvalAt c1 b1 b2
      simp only [↓reduceIte, hEqc] at h
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
    · constructor
      · ext b1 b2
        have h := hEvalAt c1 b1 b2
        simp only [↓reduceIte, hNec, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hC1_ne
      · ext b1 b2
        have h := hEvalAt c2 b1 b2
        simp only [↓reduceIte, hNec.symm, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hC2_ne

/-- **PARTNER-COLUMN MATCH CLOSURE ON `Case4Cell_C1_SUPP2_COL` (UNCONDITIONAL `False`):**
Whenever a 2-output column in Case 4 admits a partner column `n` realizing
`(S1_n, S2_n) = (λ • K1, μ • K2)` with matching phase weights
`(z0₁ * star w0₁) * star λ = (z0₂ * star w0₂) * star μ ≠ 0` (covering `M_xor_Z3`, `M_and_Z3`,
`M_and_Z2`, etc., and violated by `T_kill`!), the stacked backward `Lᴴ * V` law directly forces
`EquatorA (σ_col)` → `case4PauliDet = 0` → `False`! -/
theorem case4_cell1_false_of_partner_col_match
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (col r1 r2 : Bus B) (hC1 : Case4Cell_C1_SUPP2_COL ctx word col) (hr12 : r1 ≠ r2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block ctx.T r col = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (s1 k1 j1 s2 k2 j2 : Bus B)
    (hs1_r1 : s1 ≠ r1) (hs1_r2 : s1 ≠ r2) (hs2_r1 : s2 ≠ r1) (hs2_r2 : s2 ≠ r2)
    (hkj1 : k1 ≠ j1) (hkj2 : k2 ≠ j2)
    (hDisj : k1 ≠ k2 ∧ k1 ≠ j2 ∧ j1 ≠ k2 ∧ j1 ≠ j2)
    (c1 c2 : Qubit) (z0₁ z1₁ w0₁ w1₁ z0₂ z1₂ w0₂ w1₂ : ℂ)
    (hPhase1 : z1₁ * star w1₁ = -(z0₁ * star w0₁))
    (hPhase2 : z1₂ * star w1₂ = -(z0₂ * star w0₂))
    (hC1_ne : z0₁ * star w0₁ ≠ 0) (hC2_ne : z0₂ * star w0₂ ≠ 0)
    (hG1_r1 : ∀ c o, gᴴ (c, o) (0, r1) = if c = c1 ∧ o = k1 then z0₁ else 0)
    (hG1_r1' : ∀ c o, gᴴ (c, o) (1, r1) = if c = c1 ∧ o = j1 then z1₁ else 0)
    (hG1_s1 : ∀ c o, gᴴ (c, o) (0, s1) = if c = 1 - c1 ∧ o = k1 then w0₁ else 0)
    (hG1_s1' : ∀ c o, gᴴ (c, o) (1, s1) = if c = 1 - c1 ∧ o = j1 then w1₁ else 0)
    (hG1_other : ∀ o : Bus B, o = k1 ∨ o = j1 → ∀ x : Bus B, x ≠ r1 → x ≠ s1 →
      ∀ c a, gᴴ (c, o) (a, x) = 0)
    (hG2_r2 : ∀ c o, gᴴ (c, o) (0, r2) = if c = c2 ∧ o = k2 then z0₂ else 0)
    (hG2_r2' : ∀ c o, gᴴ (c, o) (1, r2) = if c = c2 ∧ o = j2 then z1₂ else 0)
    (hG2_s2 : ∀ c o, gᴴ (c, o) (0, s2) = if c = 1 - c2 ∧ o = k2 then w0₂ else 0)
    (hG2_s2' : ∀ c o, gᴴ (c, o) (1, s2) = if c = 1 - c2 ∧ o = j2 then w1₂ else 0)
    (hG2_other : ∀ o : Bus B, o = k2 ∨ o = j2 → ∀ x : Bus B, x ≠ r2 → x ≠ s2 →
      ∀ c a, gᴴ (c, o) (a, x) = 0)
    (n : Bus B) (lam mu : ℂ)
    (hMatch1 : case4Block ctx.T s1 n = lam • case4Block ctx.T r1 col)
    (hMatch2 : case4Block ctx.T s2 n = mu • case4Block ctx.T r2 col)
    (hLam_ne : lam ≠ 0) (hMu_ne : mu ≠ 0)
    (hBalWeight : c1 = c2 → (z0₁ * star w0₁) * star lam = (z0₂ * star w0₂) * star mu) :
    False := by
  have hStack := case4_cell1_stacked_partner_equator_eq ctx hB1 ctx.T ctx.hT_mem g hg
    col r1 r2 hr12 hSupp2 s1 k1 j1 s2 k2 j2 hs1_r1 hs1_r2 hs2_r1 hs2_r2 hkj1 hkj2 hDisj
    c1 c2 z0₁ z1₁ w0₁ w1₁ z0₂ z1₂ w0₂ w1₂ hPhase1 hPhase2 hC1_ne hC2_ne
    hG1_r1 hG1_r1' hG1_s1 hG1_s1' hG1_other hG2_r2 hG2_r2' hG2_s2 hG2_s2' hG2_other n
  dsimp only at hStack
  rw [hMatch1, hMatch2] at hStack
  have hSmulDiff (c : ℂ) (M : CMatrix Path Path) :
      case4AliceEqDiff (c • M) = c • case4AliceEqDiff M := by
    ext b1 b2; simp [case4AliceEqDiff, mul_sub]
  have hPull (c : ℂ) (K : CMatrix Path Path) :
      K * ctx.ω.matrix * (c • K)ᴴ = (star c) • (K * ctx.ω.matrix * Kᴴ) := by
    simp [Matrix.conjTranspose_smul]
  rw [hPull, hPull, hSmulDiff, hSmulDiff, smul_smul, smul_smul] at hStack
  have hSumEq : EquatorA (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit col col) * ctx.Tᴴ)) := by
    rw [case4_offdiag_eq_sum_blocks,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))), Finset.sum_pair hr12]
    · rw [equatorA_iff_case4AliceEqDiff_eq_zero]
      have hAdd : case4AliceEqDiff
          (case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r1 col)ᴴ +
           case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r2 col)ᴴ) =
          case4AliceEqDiff (case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r1 col)ᴴ) +
          case4AliceEqDiff (case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r2 col)ᴴ) := by
        ext b1 b2; simp only [case4AliceEqDiff, Matrix.add_apply]; ring
      rw [hAdd]
      by_cases hc : c1 = c2
      · have hEq := hStack.1 hc
        rw [← hBalWeight hc, ← smul_add] at hEq
        exact (smul_eq_zero.mp hEq).resolve_left (mul_ne_zero hC1_ne (star_ne_zero.mpr hLam_ne))
      · obtain ⟨h1, h2⟩ := hStack.2 hc
        have h1' : case4AliceEqDiff (case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r1 col)ᴴ) = 0 :=
          (smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr hLam_ne)
        have h2' : case4AliceEqDiff (case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r2 col)ᴴ) = 0 :=
          (smul_eq_zero.mp h2).resolve_left (star_ne_zero.mpr hMu_ne)
        rw [h1', h2', add_zero]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
  -- `EquatorA` implies `case4PauliDet = 0`, contradicting `¬ Case4ClockGramColumnCovered`!
  have hTraceEq (M : CMatrix Path Path) (hM : EquatorA M) (b : Fin 4) :
      Matrix.trace (M * (case4Pauli 3 ⊗ₖ case4Pauli b)) = 0 := by
    have hZ00 : case4Pauli 3 0 0 = 1 := rfl
    have hZ01 : case4Pauli 3 0 1 = 0 := rfl
    have hZ10 : case4Pauli 3 1 0 = 0 := rfl
    have hZ11 : case4Pauli 3 1 1 = -1 := rfl
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      hZ00, hZ01, hZ10, hZ11]
    rw [hM 0 0, hM 0 1, hM 1 0, hM 1 1]
    ring
  have hDet0 : case4PauliDet ctx.T col ctx.ω.matrix = 0 := by
    let v : Fin 4 → ℂ := fun a => if a = 3 then 1 else 0
    have hv_ne : v ≠ 0 := by
      intro h0; have h := congrFun h0 3; simp [v] at h
    have hv_mul : Matrix.vecMul v (case4PauliMatrix ctx.T col ctx.ω.matrix) = 0 := by
      ext b
      change (∑ a : Fin 4, (if a = 3 then (1 : ℂ) else 0) * case4PauliMatrix ctx.T col ctx.ω.matrix a b) = 0
      rw [Finset.sum_eq_single (3 : Fin 4)]
      · simp only [↓reduceIte, one_mul, case4PauliMatrix]
        rw [Matrix.trace_mul_comm]
        exact hTraceEq _ hSumEq b
      · intro a _ ha; simp [ha]
      · intro h; exact (h (Finset.mem_univ 3)).elim
    exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩
  rw [hT] at hDet0
  exact hC1.1 (Or.inl (Or.inr (Or.inl (Or.inl hDet0))))

end Case4Cell1StructuralLaws

end SixBirdsQGGR.Verdict
