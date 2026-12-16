import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4Cell1Laws

/-!
# Cell-1 (`B1_CASE4_C1_SUPP2_COL`) C2 Fredholm Right-`M₂(ℂ)` Partner-Span Laws &
  Exhaustive 4-Configuration Last-Letter Classification

**Wave:** `WAVE-20261203C-B1-CASE4-PARTNER-SPAN-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.B1_CASE4` (`w = 10.0`, original target obligation `V2.V.ROWS`)
**Route:** `ROUTE-B1-CASE4-COMPONENT-PT-SCHUR`
**Frozen Partition:** `B1_CASE4_SUPP_BALANCED_3CELL_V1` (`SixBirdsQGGR.Verdict.b1_case4_3cell_partition`)

Strictly additive Lean 4 child module importing `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4Cell1Laws`
across arbitrary finite nonempty buses `B` (`[Fintype B] [DecidableEq B] [Nonempty B]`), ZERO `sorry`,
ZERO edits to frozen files, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Multi-Column C2 Fredholm Right-`M₂(ℂ)` Partner-Span Closure on `Case4Cell_C1_SUPP2_COL`:**
   - `case4AliceEqDiff_add`, `case4AliceEqDiff_smul`, `case4AliceEqDiff_sum`,
     `case4AliceEqDiff_mul_kron_right`: exact right-`M₂(ℂ)`-module linearity of `case4AliceEqDiff`.
   - `case4_cell1_false_of_c2_partner_span`: strictly generalizes Module #212's single-column scalar
     `case4_cell1_false_of_partner_col_match` to arbitrary multi-column right-`M₂(ℂ)` linear
     combinations combining ALL backward partner-row `hAnn(Lᴴ * V)` blocks and `hAnn(V)` blocks
     across all columns `n ≠ col` (covering both `c1 = c2` coupled spans and `c1 ≠ c2` decoupled spans!).
2. **Section 2 — Config 2 (Shared Type-A Pair `{r1, r2}`) Exact Backward `Lᴴ * V` Law & C2 Span Closure:**
   - `case4_cell1_shared_pair_equator_eq`: unconditional `case4AliceEqDiff (K1 * ω * R2_nᴴ) = 0` and
     `case4AliceEqDiff (K2 * ω * R1_nᴴ) = 0` for every `n ≠ col`.
   - `case4_cell1_false_of_shared_pair_span`: unconditional `False` on `Case4Cell_C1_SUPP2_COL`
     whenever `(K1ᴴ, K2ᴴ)` lies in the right-`M₂(ℂ)` span of `{R2_nᴴ}` / `{R1_nᴴ}` plus `hAnn(V)`.
3. **Section 3 — Config 3 (One Type-A `{r1, s1}` + One Mono `r2 ↦ k2`) Exact Backward `Lᴴ * V` Coupling Law:**
   - `case4_cell1_typeA_mono_equator_eq`: exact `2×2` Bob-block coupling between
     `(z0₁ * star w0₁) • case4AliceEqDiff (K1 * ω * S1_nᴴ)` and the `(c1, 1 - c1)` Alice off-diagonal
     block of `(U2 ⊗ₖ 1) * (K2 * ω * R2_nᴴ) * (U2 ⊗ₖ 1)ᴴ` for every `n ≠ col`.
4. **Section 4 — Config 1 (Mono + Mono) Support-2 Invariance, Identical-Unitary PPT Transport & Adjoint `hAnn(Vᴴ)` Law:**
   - `case4_cell1_adjoint_r1r2_ann`: unconditional `hAnn(Vᴴ)` row-pair coupling
     `∑ m, (case4Block V r1 m)ᴴ * ω * (case4Block V r2 m) = 0` (eliminating `V_esc2` and `Alice_X_on_r1`).
   - `case4_cell1_mono_mono_supp2_blocks` & `case4_cell1_mono_mono_sameU_ppt`: exact 2-row support
     preservation and unconditional `IsPPT` transport when `U1 = U2`.
5. **Section 5 — Exhaustive 4-Configuration Last-Letter Classification on `Case4Cell_C1_SUPP2_COL`:**
   - `case4_cell1_last_letter_4configs_A`: proves unconditionally from `IsR3EquatorGate gᴴ` that
     every Alice gate `g` on any `r1 ≠ r2 : Bus B` falls into one of the 4 configurations
     (Mono+Mono, Shared Type-A, Type-A+Mono, or Disjoint Type-A+Type-A).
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

section Case4Cell1PartnerSpan

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_cases_s (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [DecidableEq B] [Nonempty B] in
private lemma case4Block_mul_eq_sum_s (U V : Circuit B) (r m : Bus B) :
    case4Block (U * V) r m = ∑ x : Bus B, case4Block U r x * case4Block V x m := by
  ext p q
  simp only [case4Block, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
  rw [Finset.sum_comm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftA_s (g : SiteGate B) (r m : Bus B) :
    case4Block (localLiftA g) r m =
      (fun a p => g (a, r) (p, m)) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a, b⟩ ⟨p, q⟩
  simp [case4Block, localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

omit [Nonempty B] in
private lemma case4_offdiag_eq_sum_blocks_s (W : Circuit B) (R : CMatrix Path Path) (m0 m1 : Bus B) :
    partialTraceRight (W * (R ⊗ₖ matUnit m0 m1) * Wᴴ) =
      ∑ r : Bus B, case4Block W r m0 * R * (case4Block W r m1)ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), case4Block, matUnit]
  simp [mul_ite, ite_and, Finset.sum_ite_eq']

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4PauliDet_zero_of_equatorA_s (W : Circuit B) (col : Bus B)
    (ω : CMatrix Path Path) [Fintype B] [DecidableEq B]
    (hEq : EquatorA (partialTraceRight (W * (ω ⊗ₖ matUnit col col) * Wᴴ))) :
    case4PauliDet W col ω = 0 := by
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
  let v : Fin 4 → ℂ := fun a => if a = 3 then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0; have h := congrFun h0 3; simp [v] at h
  have hv_mul : Matrix.vecMul v (case4PauliMatrix W col ω) = 0 := by
    ext b
    change (∑ a : Fin 4, (if a = 3 then (1 : ℂ) else 0) * case4PauliMatrix W col ω a b) = 0
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · simp only [↓reduceIte, one_mul, case4PauliMatrix]
      rw [Matrix.trace_mul_comm]
      exact hTraceEq _ hEq b
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ 3)).elim
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma projEntry_s (c d t : Qubit) (z w : ℂ) (M : CMatrix Path Path) (a1 b1 a2 b2 : Qubit) :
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

/-! ### Section 1: Multi-Column C2 Fredholm Right-`M₂(ℂ)` Partner-Span Closure -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem case4AliceEqDiff_zero : case4AliceEqDiff (0 : CMatrix Path Path) = 0 := by
  ext b1 b2; simp [case4AliceEqDiff]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem case4AliceEqDiff_add (M N : CMatrix Path Path) :
    case4AliceEqDiff (M + N) = case4AliceEqDiff M + case4AliceEqDiff N := by
  ext b1 b2; simp only [case4AliceEqDiff, Matrix.add_apply]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem case4AliceEqDiff_smul (c : ℂ) (M : CMatrix Path Path) :
    case4AliceEqDiff (c • M) = c • case4AliceEqDiff M := by
  ext b1 b2; simp only [case4AliceEqDiff, Matrix.smul_apply, smul_eq_mul]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem case4AliceEqDiff_sum {ι : Type*} (s : Finset ι) (f : ι → CMatrix Path Path) :
    case4AliceEqDiff (∑ i ∈ s, f i) = ∑ i ∈ s, case4AliceEqDiff (f i) := by
  ext b1 b2
  simp only [case4AliceEqDiff, Matrix.sum_apply, Finset.sum_sub_distrib]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **RIGHT-`M₂(ℂ)` EQUIVARIANCE OF `case4AliceEqDiff`:**
Multiplying a `4×4` matter matrix on the right by `1 ⊗ₖ R` commutes with `case4AliceEqDiff`. -/
theorem case4AliceEqDiff_mul_kron_right (M : CMatrix Path Path) (R : CMatrix Qubit Qubit) :
    case4AliceEqDiff (M * ((1 : CMatrix Qubit Qubit) ⊗ₖ R)) = case4AliceEqDiff M * R := by
  ext b1 b2
  simp [case4AliceEqDiff, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
  ring

/-- **MULTI-COLUMN C2 FREDHOLM RIGHT-`M₂(ℂ)` PARTNER-SPAN CLOSURE ON `Case4Cell_C1_SUPP2_COL`:**
Strictly generalizes `case4_cell1_false_of_partner_col_match` (Module #212) to arbitrary
multi-column right-`M₂(ℂ)` linear combinations over ALL `n ≠ col`, combining BOTH the backward
partner-row `hAnn(Lᴴ * V)` blocks and the `hAnn(V)` blocks:
- When `c1 = c2`: if `(K1ᴴ, K2ᴴ)` lies in the right-`M₂(ℂ)` span of
  `{((z0₁ * star w0₁) • S1_nᴴ, (z0₂ * star w0₂) • S2_nᴴ) : n ≠ col}` augmented with
  `{(R1_nᴴ, R2_nᴴ) : n ≠ col}`, then `EquatorA(σ_col)` → `case4PauliDet = 0` → `False`.
- When `c1 ≠ c2`: if `K1ᴴ` lies in the right-`M₂(ℂ)` span of `{S1_nᴴ : n ≠ col}` and `K2ᴴ`
  lies in the right-`M₂(ℂ)` span of `{S2_nᴴ : n ≠ col}` (augmented with coupled `hAnn(V)` blocks),
  then `EquatorA(σ_col)` → `case4PauliDet = 0` → `False`. -/
theorem case4_cell1_false_of_c2_partner_span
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
    (R1 R2 Q : Bus B → CMatrix Qubit Qubit)
    (hSameR : c1 = c2 → ∀ n : Bus B, n ≠ col → R1 n = R2 n)
    (hSpan1 : (case4Block ctx.T r1 col)ᴴ =
      ∑ n ∈ Finset.univ.erase col,
        (((z0₁ * star w0₁) • (case4Block ctx.T s1 n)ᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ R1 n) +
         (case4Block ctx.T r1 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n)))
    (hSpan2 : (case4Block ctx.T r2 col)ᴴ =
      ∑ n ∈ Finset.univ.erase col,
        (((z0₂ * star w0₂) • (case4Block ctx.T s2 n)ᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ R2 n) +
         (case4Block ctx.T r2 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n))) :
    False := by
  -- For every `n ≠ col`, `hAnn(ctx.T)` gives `K1 * ω * R1_nᴴ + K2 * ω * R2_nᴴ = 0`.
  have hAnnT (n : Bus B) (hn : n ≠ col) :
      case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r1 n)ᴴ +
      case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r2 n)ᴴ = 0 := by
    have hA := b1_annihilates_matter ctx hB1 ctx.T ctx.hT_mem col n (Ne.symm hn)
    rw [case4_offdiag_eq_sum_blocks_s,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))),
      Finset.sum_pair hr12] at hA
    · exact hA
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
  -- For every `n`, the stacked partner-row pullback law holds!
  have hStack (n : Bus B) := case4_cell1_stacked_partner_equator_eq ctx hB1 ctx.T ctx.hT_mem g hg
    col r1 r2 hr12 hSupp2 s1 k1 j1 s2 k2 j2 hs1_r1 hs1_r2 hs2_r1 hs2_r2 hkj1 hkj2 hDisj
    c1 c2 z0₁ z1₁ w0₁ w1₁ z0₂ z1₂ w0₂ w1₂ hPhase1 hPhase2 hC1_ne hC2_ne
    hG1_r1 hG1_r1' hG1_s1 hG1_s1' hG1_other hG2_r2 hG2_r2' hG2_s2 hG2_s2' hG2_other n
  -- Prove `EquatorA (σ_col)` directly by summing over `n ∈ univ.erase col`!
  have hSumEq : EquatorA (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit col col) * ctx.Tᴴ)) := by
    rw [case4_offdiag_eq_sum_blocks_s,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))), Finset.sum_pair hr12]
    · rw [equatorA_iff_case4AliceEqDiff_eq_zero]
      rw [hSpan1, hSpan2, Matrix.mul_sum, Matrix.mul_sum, ← Finset.sum_add_distrib,
        case4AliceEqDiff_sum]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_ne : n ≠ col := (Finset.mem_erase.mp hn).1
      have hDist :
          case4Block ctx.T r1 col * ctx.ω.matrix *
            (((z0₁ * star w0₁) • (case4Block ctx.T s1 n)ᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ R1 n) +
             (case4Block ctx.T r1 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n)) +
          case4Block ctx.T r2 col * ctx.ω.matrix *
            (((z0₂ * star w0₂) • (case4Block ctx.T s2 n)ᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ R2 n) +
             (case4Block ctx.T r2 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n)) =
          ((z0₁ * star w0₁) • (case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T s1 n)ᴴ)) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ R1 n) +
          ((z0₂ * star w0₂) • (case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T s2 n)ᴴ)) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ R2 n) +
          (case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r1 n)ᴴ +
           case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r2 n)ᴴ) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        abel
      rw [hDist, hAnnT n hn_ne, Matrix.zero_mul, add_zero, case4AliceEqDiff_add,
        case4AliceEqDiff_mul_kron_right, case4AliceEqDiff_mul_kron_right,
        case4AliceEqDiff_smul, case4AliceEqDiff_smul]
      by_cases hc : c1 = c2
      · rw [hSameR hc n hn_ne, ← Matrix.add_mul, (hStack n).1 hc, Matrix.zero_mul]
      · obtain ⟨h1, h2⟩ := (hStack n).2 hc
        rw [h1, h2, smul_zero, smul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
  have hDet0 := case4PauliDet_zero_of_equatorA_s ctx.T col ctx.ω.matrix hSumEq
  rw [hT] at hDet0
  exact hC1.1 (Or.inl (Or.inr (Or.inl (Or.inl hDet0))))

/-! ### Section 2: Config 2 (Shared Type-A Pair `{r1, r2}`) Exact Backward `Lᴴ * V` Law & C2 Span -/

/-- **CONFIG 2 (SHARED TYPE-A PAIR `{r1, r2}`) EXACT BACKWARD `Lᴴ * V` LAW:**
If `gᴴ` pairs `r1` WITH `r2` itself (`{r1, r2} ↦ {k, j}`, `k ≠ j`, phases `z0, z1, w0, w1` with
`z1 * star w1 = -(z0 * star w0) ≠ 0`), then for EVERY column `n ≠ col`, `hAnn(Lᴴ * V)` forces:
- `case4AliceEqDiff (K1 * ω * (case4Block V r2 n)ᴴ) = 0`, AND
- `case4AliceEqDiff (K2 * ω * (case4Block V r1 n)ᴴ) = 0`! -/
theorem case4_cell1_shared_pair_equator_eq
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (V : Circuit B) (hV : V ∈ ctx.G) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (col r1 r2 : Bus B) (hr12 : r1 ≠ r2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block V r col = 0)
    (k j : Bus B) (hkj : k ≠ j)
    (c0 : Qubit) (z0 z1 w0 w1 : ℂ)
    (hPhase : z1 * star w1 = -(z0 * star w0))
    (hC_ne : z0 * star w0 ≠ 0)
    (hG_r1_0 : ∀ c o, gᴴ (c, o) (0, r1) = if c = c0 ∧ o = k then z0 else 0)
    (hG_r1_1 : ∀ c o, gᴴ (c, o) (1, r1) = if c = c0 ∧ o = j then z1 else 0)
    (hG_r2_0 : ∀ c o, gᴴ (c, o) (0, r2) = if c = 1 - c0 ∧ o = k then w0 else 0)
    (hG_r2_1 : ∀ c o, gᴴ (c, o) (1, r2) = if c = 1 - c0 ∧ o = j then w1 else 0)
    (hG_other : ∀ o : Bus B, o = k ∨ o = j → ∀ x : Bus B, x ≠ r1 → x ≠ r2 →
      ∀ c a, gᴴ (c, o) (a, x) = 0)
    (n : Bus B) (hn : n ≠ col) :
    case4AliceEqDiff (case4Block V r1 col * ctx.ω.matrix * (case4Block V r2 n)ᴴ) = 0 ∧
    case4AliceEqDiff (case4Block V r2 col * ctx.ω.matrix * (case4Block V r1 n)ᴴ) = 0 := by
  let L : Circuit B := (localLiftA g)ᴴ
  have hL : L ∈ ctx.G := ctx.hG_adj _ hg
  have hLV : L * V ∈ ctx.G := ctx.hG_mul _ hL _ hV
  have hAnn := b1_annihilates_matter ctx hB1 (L * V) hLV col n (Ne.symm hn)
  rw [case4_offdiag_eq_sum_blocks_s] at hAnn
  have hL_eq : L = localLiftA gᴴ := HeadlineShadowGQFTExclusion.localLiftA_conjTranspose g
  have hBlkL (o x : Bus B) :
      case4Block L o x = (fun c a => gᴴ (c, o) (a, x)) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
    rw [hL_eq, case4Block_localLiftA_s]
  have hCol_zero (o : Bus B) (h1 : o ≠ k) (h2 : o ≠ j) : case4Block (L * V) o col = 0 := by
    rw [case4Block_mul_eq_sum_s, ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))),
      Finset.sum_pair hr12]
    · have hr1z : case4Block L o r1 = 0 := by
        rw [hBlkL]; have hz : (fun c a => gᴴ (c, o) (a, r1) : CMatrix Qubit Qubit) = 0 := by
          ext c a; rcases qubit_cases_s a with rfl | rfl
          · rw [hG_r1_0]; simp [h1]
          · rw [hG_r1_1]; simp [h2]
        rw [hz, Matrix.zero_kronecker]
      have hr2z : case4Block L o r2 = 0 := by
        rw [hBlkL]; have hz : (fun c a => gᴴ (c, o) (a, r2) : CMatrix Qubit Qubit) = 0 := by
          ext c a; rcases qubit_cases_s a with rfl | rfl
          · rw [hG_r2_0]; simp [h1]
          · rw [hG_r2_1]; simp [h2]
        rw [hz, Matrix.zero_kronecker]
      rw [hr1z, hr2z, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hSupp2 x hx.1 hx.2, Matrix.mul_zero]
  have hBlkAt (o : Bus B) (t : Qubit) (z w : ℂ)
      (hr1_a : ∀ a' c', gᴴ (c', o) (a', r1) = if a' = t ∧ c' = c0 then z else 0)
      (hr2_a : ∀ a' c', gᴴ (c', o) (a', r2) = if a' = t ∧ c' = 1 - c0 then w else 0)
      (hoth : ∀ x : Bus B, x ≠ r1 → x ≠ r2 → ∀ c' a', gᴴ (c', o) (a', x) = 0)
      (m : Bus B) :
      case4Block (L * V) o m =
        (z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 m +
        (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r2 m := by
    rw [case4Block_mul_eq_sum_s, ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))),
      Finset.sum_pair hr12]
    · congr 1
      · congr 1; rw [hBlkL]; ext ⟨c', b1⟩ ⟨a', b2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
          Matrix.one_apply, hr1_a]
        by_cases h1 : a' = t <;> by_cases h2 : c' = c0 <;> by_cases h3 : b1 = b2 <;> simp [h1, h2, h3]
      · congr 1; rw [hBlkL]; ext ⟨c', b1⟩ ⟨a', b2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
          Matrix.one_apply, hr2_a]
        by_cases h1 : a' = t <;> by_cases h2 : c' = 1 - c0 <;> by_cases h3 : b1 = b2 <;> simp [h1, h2, h3]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hxz : case4Block L o x = 0 := by
        rw [hBlkL]
        have hz : (fun c' a' => gᴴ (c', o) (a', x) : CMatrix Qubit Qubit) = 0 := by
          ext c' a'; exact hoth x hx.1 hx.2 c' a'
        rw [hz, Matrix.zero_kronecker]
      rw [hxz, Matrix.zero_mul]
  have hK (m : Bus B) := hBlkAt k 0 z0 w0
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG_r1_0]; simp }; { rw [hG_r1_1]; simp [hkj] })
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG_r2_0]; simp }; { rw [hG_r2_1]; simp [hkj] })
    (hG_other k (Or.inl rfl)) m
  have hJ (m : Bus B) := hBlkAt j 1 z1 w1
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG_r1_0]; simp [hkj.symm] }; { rw [hG_r1_1]; simp })
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG_r2_0]; simp [hkj.symm] }; { rw [hG_r2_1]; simp })
    (hG_other j (Or.inr rfl)) m
  have hSum2 :
      (∑ o : Bus B, case4Block (L * V) o col * ctx.ω.matrix * (case4Block (L * V) o n)ᴴ) =
      case4Block (L * V) k col * ctx.ω.matrix * (case4Block (L * V) k n)ᴴ +
      case4Block (L * V) j col * ctx.ω.matrix * (case4Block (L * V) j n)ᴴ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k, j} : Finset (Bus B))), Finset.sum_pair hkj]
    intro o _ ho
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
    rw [hCol_zero o ho.1 ho.2, Matrix.zero_mul, Matrix.zero_mul]
  rw [hSum2, hK col, hK n, hJ col, hJ n] at hAnn
  have hOff (t : Qubit) (z w : ℂ) (a1 a2 b1 b2 : Qubit) (ha_ne : a1 ≠ a2) :
      (((z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 col +
        (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r2 col) *
        ctx.ω.matrix *
        ((z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 n +
         (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r2 n)ᴴ)
          (a1, b1) (a2, b2) =
      (if a1 = c0 ∧ a2 = 1 - c0 then
        (z * star w) * (case4Block V r1 col * ctx.ω.matrix * (case4Block V r2 n)ᴴ) (t, b1) (t, b2)
      else 0) +
      (if a1 = 1 - c0 ∧ a2 = c0 then
        (w * star z) * (case4Block V r2 col * ctx.ω.matrix * (case4Block V r1 n)ᴴ) (t, b1) (t, b2)
      else 0) := by
    have hExp :
        (((z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 col +
          (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r2 col) *
          ctx.ω.matrix *
          ((z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 n +
           (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r2 n)ᴴ) =
        ((z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
          (case4Block V r1 col * ctx.ω.matrix * (case4Block V r1 n)ᴴ) *
          (z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ +
         (z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
          (case4Block V r1 col * ctx.ω.matrix * (case4Block V r2 n)ᴴ) *
          (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ) +
        ((w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
          (case4Block V r2 col * ctx.ω.matrix * (case4Block V r1 n)ᴴ) *
          (z • (matUnit c0 t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ +
         (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
          (case4Block V r2 col * ctx.ω.matrix * (case4Block V r2 n)ᴴ) *
          (w • (matUnit (1 - c0) t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [hExp, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      projEntry_s, projEntry_s, projEntry_s, projEntry_s]
    have hZ1 : ¬ (a1 = c0 ∧ a2 = c0) := fun h => ha_ne (h.1.trans h.2.symm)
    have hZ2 : ¬ (a1 = 1 - c0 ∧ a2 = 1 - c0) := fun h => ha_ne (h.1.trans h.2.symm)
    rw [if_neg hZ1, if_neg hZ2, zero_add, add_zero]
  have hNeC : c0 ≠ 1 - c0 := by fin_cases c0 <;> decide
  have hPhase' : w1 * star z1 = -(w0 * star z0) := by
    have h := congrArg star hPhase
    simpa [star_mul', star_neg, mul_comm] using h
  have hC'_ne : w0 * star z0 ≠ 0 := by
    intro h0
    have h := congrArg star h0
    simp only [star_mul', star_star, star_zero] at h
    exact hC_ne (by simpa [mul_comm] using h)
  constructor
  · ext b1 b2
    have hE := congrFun (congrFun hAnn (c0, b1)) (1 - c0, b2)
    rw [Matrix.add_apply, hOff 0 z0 w0 c0 (1 - c0) b1 b2 hNeC,
      hOff 1 z1 w1 c0 (1 - c0) b1 b2 hNeC] at hE
    simp only [and_self, ↓reduceIte, hNeC, false_and, add_zero, Matrix.zero_apply, hPhase] at hE
    have hFac : (z0 * star w0) *
        case4AliceEqDiff (case4Block V r1 col * ctx.ω.matrix * (case4Block V r2 n)ᴴ) b1 b2 = 0 := by
      dsimp only [case4AliceEqDiff]; linear_combination hE
    exact (mul_eq_zero.mp hFac).resolve_left hC_ne
  · ext b1 b2
    have hE := congrFun (congrFun hAnn (1 - c0, b1)) (c0, b2)
    rw [Matrix.add_apply, hOff 0 z0 w0 (1 - c0) c0 b1 b2 hNeC.symm,
      hOff 1 z1 w1 (1 - c0) c0 b1 b2 hNeC.symm] at hE
    simp only [and_self, ↓reduceIte, hNeC.symm, false_and, zero_add, Matrix.zero_apply, hPhase'] at hE
    have hFac : (w0 * star z0) *
        case4AliceEqDiff (case4Block V r2 col * ctx.ω.matrix * (case4Block V r1 n)ᴴ) b1 b2 = 0 := by
      dsimp only [case4AliceEqDiff]; linear_combination hE
    exact (mul_eq_zero.mp hFac).resolve_left hC'_ne

/-- **CONFIG 2 C2 FREDHOLM SPAN CLOSURE ON `Case4Cell_C1_SUPP2_COL`:**
Whenever `gᴴ` pairs `{r1, r2}` together and `(K1ᴴ, K2ᴴ)` lies in the right-`M₂(ℂ)` span of
`{(R2_nᴴ, 0), (0, R1_nᴴ), (R1_nᴴ, R2_nᴴ) : n ≠ col}`, then `EquatorA(σ_col)` → `False`. -/
theorem case4_cell1_false_of_shared_pair_span
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (col r1 r2 : Bus B) (hC1 : Case4Cell_C1_SUPP2_COL ctx word col) (hr12 : r1 ≠ r2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block ctx.T r col = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (k j : Bus B) (hkj : k ≠ j)
    (c0 : Qubit) (z0 z1 w0 w1 : ℂ)
    (hPhase : z1 * star w1 = -(z0 * star w0))
    (hC_ne : z0 * star w0 ≠ 0)
    (hG_r1_0 : ∀ c o, gᴴ (c, o) (0, r1) = if c = c0 ∧ o = k then z0 else 0)
    (hG_r1_1 : ∀ c o, gᴴ (c, o) (1, r1) = if c = c0 ∧ o = j then z1 else 0)
    (hG_r2_0 : ∀ c o, gᴴ (c, o) (0, r2) = if c = 1 - c0 ∧ o = k then w0 else 0)
    (hG_r2_1 : ∀ c o, gᴴ (c, o) (1, r2) = if c = 1 - c0 ∧ o = j then w1 else 0)
    (hG_other : ∀ o : Bus B, o = k ∨ o = j → ∀ x : Bus B, x ≠ r1 → x ≠ r2 →
      ∀ c a, gᴴ (c, o) (a, x) = 0)
    (A1 A2 Q : Bus B → CMatrix Qubit Qubit)
    (hSpan1 : (case4Block ctx.T r1 col)ᴴ =
      ∑ n ∈ Finset.univ.erase col,
        ((case4Block ctx.T r2 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ A1 n) +
         (case4Block ctx.T r1 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n)))
    (hSpan2 : (case4Block ctx.T r2 col)ᴴ =
      ∑ n ∈ Finset.univ.erase col,
        ((case4Block ctx.T r1 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ A2 n) +
         (case4Block ctx.T r2 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n))) :
    False := by
  have hAnnT (n : Bus B) (hn : n ≠ col) :
      case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r1 n)ᴴ +
      case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r2 n)ᴴ = 0 := by
    have hA := b1_annihilates_matter ctx hB1 ctx.T ctx.hT_mem col n (Ne.symm hn)
    rw [case4_offdiag_eq_sum_blocks_s,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))),
      Finset.sum_pair hr12] at hA
    · exact hA
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
  have hSumEq : EquatorA (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit col col) * ctx.Tᴴ)) := by
    rw [case4_offdiag_eq_sum_blocks_s,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))), Finset.sum_pair hr12]
    · rw [equatorA_iff_case4AliceEqDiff_eq_zero]
      rw [hSpan1, hSpan2, Matrix.mul_sum, Matrix.mul_sum, ← Finset.sum_add_distrib,
        case4AliceEqDiff_sum]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_ne : n ≠ col := (Finset.mem_erase.mp hn).1
      obtain ⟨hS1, hS2⟩ := case4_cell1_shared_pair_equator_eq ctx hB1 ctx.T ctx.hT_mem g hg
        col r1 r2 hr12 hSupp2 k j hkj c0 z0 z1 w0 w1 hPhase hC_ne
        hG_r1_0 hG_r1_1 hG_r2_0 hG_r2_1 hG_other n hn_ne
      have hDist :
          case4Block ctx.T r1 col * ctx.ω.matrix *
            ((case4Block ctx.T r2 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ A1 n) +
             (case4Block ctx.T r1 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n)) +
          case4Block ctx.T r2 col * ctx.ω.matrix *
            ((case4Block ctx.T r1 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ A2 n) +
             (case4Block ctx.T r2 n)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n)) =
          (case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r2 n)ᴴ) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ A1 n) +
          (case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r1 n)ᴴ) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ A2 n) +
          (case4Block ctx.T r1 col * ctx.ω.matrix * (case4Block ctx.T r1 n)ᴴ +
           case4Block ctx.T r2 col * ctx.ω.matrix * (case4Block ctx.T r2 n)ᴴ) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ Q n) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      rw [hDist, hAnnT n hn_ne, Matrix.zero_mul, add_zero, case4AliceEqDiff_add,
        case4AliceEqDiff_mul_kron_right, case4AliceEqDiff_mul_kron_right,
        hS1, hS2, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
  have hDet0 := case4PauliDet_zero_of_equatorA_s ctx.T col ctx.ω.matrix hSumEq
  rw [hT] at hDet0
  exact hC1.1 (Or.inl (Or.inr (Or.inl (Or.inl hDet0))))

/-! ### Section 3: Config 3 (One Type-A `{r1, s1}` + One Mono `r2 ↦ k2`) Exact Backward Law -/

/-- **CONFIG 3 (ONE TYPE-A + ONE MONO) EXACT BACKWARD `Lᴴ * V` COUPLING LAW:**
When `gᴴ` is Type-A on `r1` (partner `s1 ∉ {r1, r2}`, outputs `{k1, j1}`) and Type-M on `r2`
(output `k2 ∉ {k1, j1}`, `2×2` Alice unitary `U2`), then for EVERY `n ≠ col` and EVERY `b1, b2`,
`hAnn(Lᴴ * V)` couples `(z0₁ * star w0₁) * case4AliceEqDiff (K1 * ω * S1_nᴴ) b1 b2` directly to
the `(c1, 1 - c1)` Alice off-diagonal entry of
`(U2 ⊗ₖ 1) * (K2 * ω * R2_nᴴ) * (U2 ⊗ₖ 1)ᴴ`! -/
theorem case4_cell1_typeA_mono_equator_eq
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (V : Circuit B) (hV : V ∈ ctx.G) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (col r1 r2 : Bus B) (hr12 : r1 ≠ r2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block V r col = 0)
    (s1 k1 j1 k2 : Bus B)
    (hs1_r1 : s1 ≠ r1) (hs1_r2 : s1 ≠ r2)
    (hkj1 : k1 ≠ j1) (hk2_k1 : k2 ≠ k1) (hk2_j1 : k2 ≠ j1)
    (c1 : Qubit) (z0₁ z1₁ w0₁ w1₁ : ℂ)
    (hPhase1 : z1₁ * star w1₁ = -(z0₁ * star w0₁))
    (hG1_r1 : ∀ c o, gᴴ (c, o) (0, r1) = if c = c1 ∧ o = k1 then z0₁ else 0)
    (hG1_r1' : ∀ c o, gᴴ (c, o) (1, r1) = if c = c1 ∧ o = j1 then z1₁ else 0)
    (hG1_s1 : ∀ c o, gᴴ (c, o) (0, s1) = if c = 1 - c1 ∧ o = k1 then w0₁ else 0)
    (hG1_s1' : ∀ c o, gᴴ (c, o) (1, s1) = if c = 1 - c1 ∧ o = j1 then w1₁ else 0)
    (hG1_other : ∀ o : Bus B, o = k1 ∨ o = j1 → ∀ x : Bus B, x ≠ r1 → x ≠ s1 →
      ∀ c a, gᴴ (c, o) (a, x) = 0)
    (U2 : CMatrix Qubit Qubit)
    (hG2_r2 : ∀ c a o, gᴴ (c, o) (a, r2) = if o = k2 then U2 c a else 0)
    (hG2_other : ∀ x : Bus B, x ≠ r2 → ∀ c a, gᴴ (c, k2) (a, x) = 0)
    (n : Bus B) (hn : n ≠ col) (b1 b2 : Qubit) :
    (z0₁ * star w0₁) *
      case4AliceEqDiff (case4Block V r1 col * ctx.ω.matrix * (case4Block V s1 n)ᴴ) b1 b2 +
    ((U2 ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      (case4Block V r2 col * ctx.ω.matrix * (case4Block V r2 n)ᴴ) *
      (U2 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (c1, b1) (1 - c1, b2) = 0 := by
  let L : Circuit B := (localLiftA g)ᴴ
  have hL : L ∈ ctx.G := ctx.hG_adj _ hg
  have hLV : L * V ∈ ctx.G := ctx.hG_mul _ hL _ hV
  have hAnn := b1_annihilates_matter ctx hB1 (L * V) hLV col n (Ne.symm hn)
  rw [case4_offdiag_eq_sum_blocks_s] at hAnn
  have hL_eq : L = localLiftA gᴴ := HeadlineShadowGQFTExclusion.localLiftA_conjTranspose g
  have hBlkL (o x : Bus B) :
      case4Block L o x = (fun c a => gᴴ (c, o) (a, x)) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
    rw [hL_eq, case4Block_localLiftA_s]
  have hCol_zero (o : Bus B) (h1 : o ≠ k1) (h2 : o ≠ j1) (h3 : o ≠ k2) :
      case4Block (L * V) o col = 0 := by
    rw [case4Block_mul_eq_sum_s, ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))),
      Finset.sum_pair hr12]
    · have hr1z : case4Block L o r1 = 0 := by
        rw [hBlkL]; have hz : (fun c a => gᴴ (c, o) (a, r1) : CMatrix Qubit Qubit) = 0 := by
          ext c a; rcases qubit_cases_s a with rfl | rfl
          · rw [hG1_r1]; simp [h1]
          · rw [hG1_r1']; simp [h2]
        rw [hz, Matrix.zero_kronecker]
      have hr2z : case4Block L o r2 = 0 := by
        rw [hBlkL]; have hz : (fun c a => gᴴ (c, o) (a, r2) : CMatrix Qubit Qubit) = 0 := by
          ext c a; rw [hG2_r2]; simp [h3]
        rw [hz, Matrix.zero_kronecker]
      rw [hr1z, hr2z, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hSupp2 x hx.1 hx.2, Matrix.mul_zero]
  have hPairAt (o : Bus B) (t : Qubit) (z w : ℂ)
      (hr1_a : ∀ a' c', gᴴ (c', o) (a', r1) = if a' = t ∧ c' = c1 then z else 0)
      (hs1_a : ∀ a' c', gᴴ (c', o) (a', s1) = if a' = t ∧ c' = 1 - c1 then w else 0)
      (hoth : ∀ x : Bus B, x ≠ r1 → x ≠ s1 → ∀ c' a', gᴴ (c', o) (a', x) = 0)
      (m : Bus B) :
      case4Block (L * V) o m =
        (z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 m +
        (w • (matUnit (1 - c1) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V s1 m := by
    rw [case4Block_mul_eq_sum_s, ← Finset.sum_subset (Finset.subset_univ ({r1, s1} : Finset (Bus B))),
      Finset.sum_pair hs1_r1.symm]
    · congr 1
      · congr 1; rw [hBlkL]; ext ⟨c', b1'⟩ ⟨a', b2'⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
          Matrix.one_apply, hr1_a]
        by_cases h1 : a' = t <;> by_cases h2 : c' = c1 <;> by_cases h3 : b1' = b2' <;> simp [h1, h2, h3]
      · congr 1; rw [hBlkL]; ext ⟨c', b1'⟩ ⟨a', b2'⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, matUnit,
          Matrix.one_apply, hs1_a]
        by_cases h1 : a' = t <;> by_cases h2 : c' = 1 - c1 <;> by_cases h3 : b1' = b2' <;> simp [h1, h2, h3]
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
    have h := hPairAt k1 0 z0₁ w0₁
      (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_r1]; simp }; { rw [hG1_r1']; simp [hkj1] })
      (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_s1]; simp }; { rw [hG1_s1']; simp [hkj1] })
      (hG1_other k1 (Or.inl rfl)) col
    rw [hSupp2 s1 hs1_r1 hs1_r2, Matrix.mul_zero, add_zero] at h; exact h
  have hJ1_col : case4Block (L * V) j1 col =
      (z1₁ • (matUnit c1 1 ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 col := by
    have h := hPairAt j1 1 z1₁ w1₁
      (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_r1]; simp [hkj1.symm] }; { rw [hG1_r1']; simp })
      (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_s1]; simp [hkj1.symm] }; { rw [hG1_s1']; simp })
      (hG1_other j1 (Or.inr rfl)) col
    rw [hSupp2 s1 hs1_r1 hs1_r2, Matrix.mul_zero, add_zero] at h; exact h
  have hK1_n := hPairAt k1 0 z0₁ w0₁
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_r1]; simp }; { rw [hG1_r1']; simp [hkj1] })
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_s1]; simp }; { rw [hG1_s1']; simp [hkj1] })
    (hG1_other k1 (Or.inl rfl)) n
  have hJ1_n := hPairAt j1 1 z1₁ w1₁
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_r1]; simp [hkj1.symm] }; { rw [hG1_r1']; simp })
    (fun a' c' => by rcases qubit_cases_s a' with rfl | rfl; { rw [hG1_s1]; simp [hkj1.symm] }; { rw [hG1_s1']; simp })
    (hG1_other j1 (Or.inr rfl)) n
  have hK2 (m : Bus B) :
      case4Block (L * V) k2 m = (U2 ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block V r2 m := by
    rw [case4Block_mul_eq_sum_s, Finset.sum_eq_single r2]
    · congr 1; rw [hBlkL]; congr 1; ext c a; rw [hG2_r2]; simp
    · intro x _ hx
      have hxz : case4Block L k2 x = 0 := by
        rw [hBlkL]
        have hz : (fun c a => gᴴ (c, k2) (a, x) : CMatrix Qubit Qubit) = 0 := by
          ext c a; exact hG2_other x hx c a
        rw [hz, Matrix.zero_kronecker]
      rw [hxz, Matrix.zero_mul]
    · intro h; exact (h (Finset.mem_univ r2)).elim
  have hSum3 :
      (∑ o : Bus B, case4Block (L * V) o col * ctx.ω.matrix * (case4Block (L * V) o n)ᴴ) =
      case4Block (L * V) k1 col * ctx.ω.matrix * (case4Block (L * V) k1 n)ᴴ +
      case4Block (L * V) j1 col * ctx.ω.matrix * (case4Block (L * V) j1 n)ᴴ +
      case4Block (L * V) k2 col * ctx.ω.matrix * (case4Block (L * V) k2 n)ᴴ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k1, j1, k2} : Finset (Bus B)))]
    · rw [Finset.sum_insert (by simp [hkj1, hk2_k1.symm]), Finset.sum_pair hk2_j1.symm]; abel
    · intro o _ ho
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
      rw [hCol_zero o ho.1 ho.2.1 ho.2.2, Matrix.zero_mul, Matrix.zero_mul]
  rw [hSum3, hK1_col, hK1_n, hJ1_col, hJ1_n, hK2 col, hK2 n] at hAnn
  have hNeC : c1 ≠ 1 - c1 := by fin_cases c1 <;> decide
  have hPairTerm (t : Qubit) (z w : ℂ) :
      (((z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 col) *
        ctx.ω.matrix *
        ((z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 n +
         (w • (matUnit (1 - c1) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V s1 n)ᴴ)
          (c1, b1) (1 - c1, b2) =
      (z * star w) * (case4Block V r1 col * ctx.ω.matrix * (case4Block V s1 n)ᴴ) (t, b1) (t, b2) := by
    have hExp :
        (((z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 col) *
          ctx.ω.matrix *
          ((z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V r1 n +
           (w • (matUnit (1 - c1) t ⊗ₖ (1 : CMatrix Qubit Qubit))) * case4Block V s1 n)ᴴ) =
        (z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
          (case4Block V r1 col * ctx.ω.matrix * (case4Block V r1 n)ᴴ) *
          (z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ +
        (z • (matUnit c1 t ⊗ₖ (1 : CMatrix Qubit Qubit))) *
          (case4Block V r1 col * ctx.ω.matrix * (case4Block V s1 n)ᴴ) *
          (w • (matUnit (1 - c1) t ⊗ₖ (1 : CMatrix Qubit Qubit)))ᴴ := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hExp, Matrix.add_apply, projEntry_s, projEntry_s]
    have hZ : ¬ (c1 = c1 ∧ 1 - c1 = c1) := fun h => hNeC h.2.symm
    rw [if_neg hZ, zero_add, if_pos ⟨rfl, rfl⟩]
  have hE := congrFun (congrFun hAnn (c1, b1)) (1 - c1, b2)
  rw [Matrix.add_apply, Matrix.add_apply, hPairTerm 0 z0₁ w0₁, hPairTerm 1 z1₁ w1₁] at hE
  have hAssocK2 :
      ((U2 ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block V r2 col) * ctx.ω.matrix *
        ((U2 ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block V r2 n)ᴴ =
      (U2 ⊗ₖ (1 : CMatrix Qubit Qubit)) *
        (case4Block V r2 col * ctx.ω.matrix * (case4Block V r2 n)ᴴ) *
        (U2 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssocK2, hPhase1, Matrix.zero_apply] at hE
  dsimp only [case4AliceEqDiff]
  linear_combination hE

/-! ### Section 4: Config 1 (Mono + Mono) Invariance & Adjoint `hAnn(Vᴴ)` Coupling Law -/

/-- **UNCONDITIONAL ADJOINT `hAnn(Vᴴ)` ROW-PAIR COUPLING LAW:**
For ANY `V ∈ ctx.G` and ANY `r1 ≠ r2 : Bus B`, `ctx.hG_adj` + `b1_annihilates_matter` forces
`∑ m : Bus B, (case4Block V r1 m)ᴴ * ctx.ω.matrix * (case4Block V r2 m) = 0`.
This is the exact law that eliminates both `V_esc2` (at `(0, 1)`) and `Alice_X_on_r1 * M_xor_Z3`
(at `(48, 49)`). -/
theorem case4_cell1_adjoint_r1r2_ann
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (V : Circuit B) (hV : V ∈ ctx.G) (r1 r2 : Bus B) (hr12 : r1 ≠ r2) :
    ∑ m : Bus B, (case4Block V r1 m)ᴴ * ctx.ω.matrix * case4Block V r2 m = 0 := by
  have hAnn := b1_annihilates_matter ctx hB1 Vᴴ (ctx.hG_adj _ hV) r1 r2 hr12
  rw [case4_offdiag_eq_sum_blocks_s] at hAnn
  have hBlk (r m : Bus B) : case4Block Vᴴ m r = (case4Block V r m)ᴴ := rfl
  simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hAnn

omit [Nonempty B] in
/-- **CONFIG 1 (MONO + MONO) SUPPORT-2 BLOCK PRESERVATION:**
When `gᴴ` is Type-M on both `r1` (`r1 ↦ k1`, unitary `U1`) and `r2` (`r2 ↦ k2`, unitary `U2`,
`k1 ≠ k2`), `L * V = (localLiftA g)ᴴ * V` preserves exact 2-row support `{k1, k2}` on column `col`
with blocks `(U1 ⊗ₖ 1) * K1` and `(U2 ⊗ₖ 1) * K2`. -/
theorem case4_cell1_mono_mono_supp2_blocks
    (V : Circuit B) (g : SiteGate B)
    (col r1 r2 k1 k2 : Bus B) (hr12 : r1 ≠ r2) (hk12 : k1 ≠ k2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block V r col = 0)
    (U1 U2 : CMatrix Qubit Qubit)
    (hG1 : ∀ c a o, gᴴ (c, o) (a, r1) = if o = k1 then U1 c a else 0)
    (hG2 : ∀ c a o, gᴴ (c, o) (a, r2) = if o = k2 then U2 c a else 0) :
    let L : Circuit B := (localLiftA g)ᴴ
    case4Block (L * V) k1 col = (U1 ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block V r1 col ∧
    case4Block (L * V) k2 col = (U2 ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block V r2 col ∧
    (∀ o : Bus B, o ≠ k1 → o ≠ k2 → case4Block (L * V) o col = 0) := by
  dsimp only
  have hL_eq : (localLiftA g)ᴴ = localLiftA gᴴ := HeadlineShadowGQFTExclusion.localLiftA_conjTranspose g
  have hBlkL (o x : Bus B) :
      case4Block (localLiftA g)ᴴ o x = (fun c a => gᴴ (c, o) (a, x)) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
    rw [hL_eq, case4Block_localLiftA_s]
  have hSum (o : Bus B) :
      case4Block ((localLiftA g)ᴴ * V) o col =
        case4Block (localLiftA g)ᴴ o r1 * case4Block V r1 col +
        case4Block (localLiftA g)ᴴ o r2 * case4Block V r2 col := by
    rw [case4Block_mul_eq_sum_s, ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))),
      Finset.sum_pair hr12]
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [hSupp2 x hx.1 hx.2, Matrix.mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hSum k1, hBlkL k1 r1, hBlkL k1 r2]
    have h1 : (fun c a => gᴴ (c, k1) (a, r1) : CMatrix Qubit Qubit) = U1 := by
      ext c a; rw [hG1]; simp
    have h2 : (fun c a => gᴴ (c, k1) (a, r2) : CMatrix Qubit Qubit) = 0 := by
      ext c a; rw [hG2]; simp [hk12]
    rw [h1, h2, Matrix.zero_kronecker, Matrix.zero_mul, add_zero]
  · rw [hSum k2, hBlkL k2 r1, hBlkL k2 r2]
    have h1 : (fun c a => gᴴ (c, k2) (a, r1) : CMatrix Qubit Qubit) = 0 := by
      ext c a; rw [hG1]; simp [hk12.symm]
    have h2 : (fun c a => gᴴ (c, k2) (a, r2) : CMatrix Qubit Qubit) = U2 := by
      ext c a; rw [hG2]; simp
    rw [h1, h2, Matrix.zero_kronecker, Matrix.zero_mul, zero_add]
  · intro o ho1 ho2
    rw [hSum o, hBlkL o r1, hBlkL o r2]
    have h1 : (fun c a => gᴴ (c, o) (a, r1) : CMatrix Qubit Qubit) = 0 := by
      ext c a; rw [hG1]; simp [ho1]
    have h2 : (fun c a => gᴴ (c, o) (a, r2) : CMatrix Qubit Qubit) = 0 := by
      ext c a; rw [hG2]; simp [ho2]
    rw [h1, h2, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.zero_mul, add_zero]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma partialTranspose_conj_alice (U : CMatrix Qubit Qubit) (M : CMatrix Path Path) :
    Classification.partialTranspose
        ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * M * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) =
      (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * Classification.partialTranspose M *
        (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases b1 <;> fin_cases b2 <;>
    simp [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]

omit [Nonempty B] in
/-- **CONFIG 1 IDENTICAL-UNITARY PPT TRANSPORT:**
When `gᴴ` is Type-M on both `r1, r2` with the SAME `2×2` Alice unitary `U1 = U2 = U`
(`Uᴴ * U = 1`), `IsPPT` of column `col` on `(localLiftA g)ᴴ * V` implies `IsPPT` on `V`! -/
theorem case4_cell1_mono_mono_sameU_ppt
    (V : Circuit B) (g : SiteGate B) (ω : CMatrix Path Path)
    (col r1 r2 k1 k2 : Bus B) (hr12 : r1 ≠ r2) (hk12 : k1 ≠ k2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block V r col = 0)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hG1 : ∀ c a o, gᴴ (c, o) (a, r1) = if o = k1 then U c a else 0)
    (hG2 : ∀ c a o, gᴴ (c, o) (a, r2) = if o = k2 then U c a else 0)
    (hPPT : (Classification.partialTranspose (partialTraceRight
      (((localLiftA g)ᴴ * V) * (ω ⊗ₖ matUnit col col) * ((localLiftA g)ᴴ * V)ᴴ))).PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (V * (ω ⊗ₖ matUnit col col) * Vᴴ))).PosSemidef := by
  obtain ⟨hK1, hK2, hOth⟩ := case4_cell1_mono_mono_supp2_blocks V g col r1 r2 k1 k2 hr12 hk12
    hSupp2 U U hG1 hG2
  let UA : CMatrix Path Path := U ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hRel :
      partialTraceRight (((localLiftA g)ᴴ * V) * (ω ⊗ₖ matUnit col col) * ((localLiftA g)ᴴ * V)ᴴ) =
      UA * partialTraceRight (V * (ω ⊗ₖ matUnit col col) * Vᴴ) * UAᴴ := by
    rw [case4_offdiag_eq_sum_blocks_s, case4_offdiag_eq_sum_blocks_s,
      ← Finset.sum_subset (Finset.subset_univ ({k1, k2} : Finset (Bus B))), Finset.sum_pair hk12,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))), Finset.sum_pair hr12]
    · rw [hK1, hK2]
      simp only [UA, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
    · intro o _ ho
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
      rw [hOth o ho.1 ho.2, Matrix.zero_mul, Matrix.zero_mul]
  rw [hRel, partialTranspose_conj_alice] at hPPT
  have hUA1 : UAᴴ * UA = 1 := by
    simp only [UA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hConj := hPPT.conjTranspose_mul_mul_same UA
  have hSimp :
      UAᴴ * (UA * Classification.partialTranspose (partialTraceRight (V * (ω ⊗ₖ matUnit col col) * Vᴴ)) * UAᴴ) * UA =
      Classification.partialTranspose (partialTraceRight (V * (ω ⊗ₖ matUnit col col) * Vᴴ)) := by
    calc UAᴴ * (UA * Classification.partialTranspose (partialTraceRight (V * (ω ⊗ₖ matUnit col col) * Vᴴ)) * UAᴴ) * UA
        = (UAᴴ * UA) * Classification.partialTranspose (partialTraceRight (V * (ω ⊗ₖ matUnit col col) * Vᴴ)) * (UAᴴ * UA) := by
            simp only [Matrix.mul_assoc]
      _ = Classification.partialTranspose (partialTraceRight (V * (ω ⊗ₖ matUnit col col) * Vᴴ)) := by
            rw [hUA1, Matrix.one_mul, Matrix.mul_one]
  rwa [hSimp] at hConj

/-! ### Section 5: Exhaustive 4-Configuration Last-Letter Classification -/

omit [Nonempty B] in
/-- **EXHAUSTIVE 4-CONFIGURATION LAST-LETTER CLASSIFICATION ON `r1 ≠ r2`:**
Directly from `IsR3EquatorGate gᴴ`, every Alice gate `g` on any two distinct output buses `r1 ≠ r2`
falls into one of the exact 4 configurations:
1. **Config 1 (Mono + Mono):** both `r1, r2` are Type-M under `gᴴ`,
2. **Config 2 (Shared Type-A):** `gᴴ` pairs `r1` with `r2` itself,
3. **Config 3 (Type-A + Mono):** one of `r1, r2` is Type-A and the other is Type-M,
4. **Config 4 (Disjoint Type-A + Type-A):** both `r1, r2` are Type-A with partners `s1, s2 ∉ {r1, r2}`! -/
theorem case4_cell1_last_letter_4configs_A
    (g : SiteGate B) (hG : IsR3EquatorGate gᴴ) (r1 r2 : Bus B) (_hr12 : r1 ≠ r2) :
    -- Config 1: Mono + Mono
    ((∃ k1 U1, U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1 ∧
        ∀ a c o, gᴴ (c, o) (a, r1) = if o = k1 then U1 c a else 0) ∧
     (∃ k2 U2, U2ᴴ * U2 = 1 ∧ U2 * U2ᴴ = 1 ∧
        ∀ a c o, gᴴ (c, o) (a, r2) = if o = k2 then U2 c a else 0)) ∨
    -- Config 2: Shared Type-A pair `{r1, r2}`
    (∃ (k j : Bus B) (c0 : Qubit) (z0 z1 w0 w1 : ℂ),
      k ≠ j ∧ star z0 * z0 = 1 ∧ star z1 * z1 = 1 ∧ star w0 * w0 = 1 ∧ star w1 * w1 = 1 ∧
      z0 * w1 + z1 * w0 = 0 ∧
      (∀ c o, gᴴ (c, o) (0, r1) = if c = c0 ∧ o = k then z0 else 0) ∧
      (∀ c o, gᴴ (c, o) (1, r1) = if c = c0 ∧ o = j then z1 else 0) ∧
      (∀ c o, gᴴ (c, o) (0, r2) = if c ≠ c0 ∧ o = k then w0 else 0) ∧
      (∀ c o, gᴴ (c, o) (1, r2) = if c ≠ c0 ∧ o = j then w1 else 0)) ∨
    -- Config 3: One Type-A + One Mono (either `(r1 Type-A, r2 Type-M)` or `(r2 Type-A, r1 Type-M)`)
    ((∃ (s1 k1 j1 : Bus B) (c1 : Qubit) (z0 z1 w0 w1 : ℂ),
        s1 ≠ r1 ∧ s1 ≠ r2 ∧ k1 ≠ j1 ∧
        (∀ c o, gᴴ (c, o) (0, r1) = if c = c1 ∧ o = k1 then z0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, r1) = if c = c1 ∧ o = j1 then z1 else 0) ∧
        (∀ c o, gᴴ (c, o) (0, s1) = if c ≠ c1 ∧ o = k1 then w0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, s1) = if c ≠ c1 ∧ o = j1 then w1 else 0)) ∧
     (∃ k2 U2, U2ᴴ * U2 = 1 ∧ U2 * U2ᴴ = 1 ∧
        ∀ a c o, gᴴ (c, o) (a, r2) = if o = k2 then U2 c a else 0)) ∨
    ((∃ (s2 k2 j2 : Bus B) (c2 : Qubit) (z0 z1 w0 w1 : ℂ),
        s2 ≠ r2 ∧ s2 ≠ r1 ∧ k2 ≠ j2 ∧
        (∀ c o, gᴴ (c, o) (0, r2) = if c = c2 ∧ o = k2 then z0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, r2) = if c = c2 ∧ o = j2 then z1 else 0) ∧
        (∀ c o, gᴴ (c, o) (0, s2) = if c ≠ c2 ∧ o = k2 then w0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, s2) = if c ≠ c2 ∧ o = j2 then w1 else 0)) ∧
     (∃ k1 U1, U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1 ∧
        ∀ a c o, gᴴ (c, o) (a, r1) = if o = k1 then U1 c a else 0)) ∨
    -- Config 4: Two Disjoint Type-A pairs (`s1, s2 ∉ {r1, r2}`)
    ((∃ (s1 k1 j1 : Bus B) (c1 : Qubit) (z0 z1 w0 w1 : ℂ),
        s1 ≠ r1 ∧ s1 ≠ r2 ∧ k1 ≠ j1 ∧
        star z0 * z0 = 1 ∧ star z1 * z1 = 1 ∧ star w0 * w0 = 1 ∧ star w1 * w1 = 1 ∧
        z0 * w1 + z1 * w0 = 0 ∧
        (∀ c o, gᴴ (c, o) (0, r1) = if c = c1 ∧ o = k1 then z0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, r1) = if c = c1 ∧ o = j1 then z1 else 0) ∧
        (∀ c o, gᴴ (c, o) (0, s1) = if c ≠ c1 ∧ o = k1 then w0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, s1) = if c ≠ c1 ∧ o = j1 then w1 else 0)) ∧
     (∃ (s2 k2 j2 : Bus B) (c2 : Qubit) (z0 z1 w0 w1 : ℂ),
        s2 ≠ r2 ∧ s2 ≠ r1 ∧ k2 ≠ j2 ∧
        star z0 * z0 = 1 ∧ star z1 * z1 = 1 ∧ star w0 * w0 = 1 ∧ star w1 * w1 = 1 ∧
        z0 * w1 + z1 * w0 = 0 ∧
        (∀ c o, gᴴ (c, o) (0, r2) = if c = c2 ∧ o = k2 then z0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, r2) = if c = c2 ∧ o = j2 then z1 else 0) ∧
        (∀ c o, gᴴ (c, o) (0, s2) = if c ≠ c2 ∧ o = k2 then w0 else 0) ∧
        (∀ c o, gᴴ (c, o) (1, s2) = if c ≠ c2 ∧ o = j2 then w1 else 0))) := by
  obtain ⟨isM, hM, hA⟩ := hG
  by_cases hm1 : isM r1 <;> by_cases hm2 : isM r2
  · exact Or.inl ⟨hM r1 hm1, hM r2 hm2⟩
  · obtain ⟨s2, k2, j2, c2, z0, z1, w0, w1, hs2A, hs2_ne, hkj2, _, _, _, _, _, h0, h1, hs0, hs1⟩ :=
      hA r2 hm2
    have hs2_r1 : s2 ≠ r1 := fun heq => hs2A (heq ▸ hm1)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨s2, k2, j2, c2, z0, z1, w0, w1, hs2_ne, hs2_r1, hkj2,
      h0, h1, hs0, hs1⟩, hM r1 hm1⟩)))
  · obtain ⟨s1, k1, j1, c1, z0, z1, w0, w1, hs1A, hs1_ne, hkj1, _, _, _, _, _, h0, h1, hs0, hs1⟩ :=
      hA r1 hm1
    have hs1_r2 : s1 ≠ r2 := fun heq => hs1A (heq ▸ hm2)
    exact Or.inr (Or.inr (Or.inl ⟨⟨s1, k1, j1, c1, z0, z1, w0, w1, hs1_ne, hs1_r2, hkj1,
      h0, h1, hs0, hs1⟩, hM r2 hm2⟩))
  · obtain ⟨s1, k1, j1, c1, z0₁, z1₁, w0₁, w1₁, _, hs1_ne, hkj1, hz0₁, hz1₁, hw0₁, hw1₁, hO1,
        h0₁, h1₁, hs0₁, hs1₁⟩ := hA r1 hm1
    by_cases hs12 : s1 = r2
    · subst hs12
      exact Or.inr (Or.inl ⟨k1, j1, c1, z0₁, z1₁, w0₁, w1₁, hkj1, hz0₁, hz1₁, hw0₁, hw1₁, hO1,
        h0₁, h1₁, hs0₁, hs1₁⟩)
    · obtain ⟨s2, k2, j2, c2, z0₂, z1₂, w0₂, w1₂, _, hs2_ne, hkj2, hz0₂, hz1₂, hw0₂, hw1₂, hO2,
          h0₂, h1₂, hs0₂, hs1₂⟩ := hA r2 hm2
      by_cases hs21 : s2 = r1
      · subst hs21
        have hFlip (c : Qubit) : (c ≠ c2) ↔ (c = 1 - c2) := by fin_cases c <;> fin_cases c2 <;> decide
        have hFlip' (c : Qubit) : (c = c2) ↔ (c ≠ 1 - c2) := by fin_cases c <;> fin_cases c2 <;> decide
        refine Or.inr (Or.inl ⟨k2, j2, 1 - c2, w0₂, w1₂, z0₂, z1₂, hkj2, hw0₂, hw1₂, hz0₂, hz1₂,
          by linear_combination hO2, ?_, ?_, ?_, ?_⟩)
        · intro c o; simpa [hFlip] using hs0₂ c o
        · intro c o; simpa [hFlip] using hs1₂ c o
        · intro c o; simpa [hFlip'] using h0₂ c o
        · intro c o; simpa [hFlip'] using h1₂ c o
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨⟨s1, k1, j1, c1, z0₁, z1₁, w0₁, w1₁, hs1_ne, hs12, hkj1, hz0₁, hz1₁, hw0₁, hw1₁, hO1,
            h0₁, h1₁, hs0₁, hs1₁⟩,
           ⟨s2, k2, j2, c2, z0₂, z1₂, w0₂, w1₂, hs2_ne, hs21, hkj2, hz0₂, hz1₂, hw0₂, hw1₂, hO2,
            h0₂, h1₂, hs0₂, hs1₂⟩⟩)))

end Case4Cell1PartnerSpan

end SixBirdsQGGR.Verdict
