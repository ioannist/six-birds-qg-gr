import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1Obstruction
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose

/-!
# Signed-Word Structural Theorems & Case-K1 Sector Geometry for `V2.V.ROWS.Q.1B` Cell `C1`

Strictly additive Lean 4 module under
`WAVE-20261203B-R1-1B-CELL1-SIGNED-WORD-CLOSE-NEON`
(`V2.V.ROWS.Q.1B`, route `ROUTE-R1-1B-SIGNED-WITNESS`), with ZERO edits to any frozen
upstream Lean file and ZERO extra axioms.

Establishes uniformly across EVERY finite nonempty bus `B` (ZERO `ω`-invertibility,
ZERO word-length restrictions, ZERO assumptions on `f`, ZERO unpaid callbacks):

1. **Case-K1 Exact Block Annihilation (`r1_1b_case_K1_block_omega_zero`):**
   In Case K1 (`K * ctx.ω.matrix = cK • ctx.ω.matrix`, `cK = ±1`), for every `k, i : Qubit × B`
   with `f i ≠ cK * (if k.1 = 0 then 1 else -1)`, the `(k, i)` matter block of `ctx.T`
   annihilates `ctx.ω.matrix` directly: `(Matrix.of fun p q => ctx.T (p, k) (q, i)) * ctx.ω.matrix = 0`.

2. **Case-K1 Output-Order Phase Localization & `D * T` Conjugation Invariance
   (`r1_1b_case_K1_output_order_phase`):**
   In Case K1 with active sector `s₀` (`cK * σ_{c₀} = s₀`), every diagonal block
   `(ctx.T * (ctx.ω.matrix ⊗ₖ H) * ctx.Tᴴ) (p, k) (q, k)` vanishes for `k.1 ≠ c₀`, and
   `terminalMatterOf ctx (sharedTemporalOp ctx.LA ctx.LB * ctx.T) H` equals the unitary clock
   conjugate `(ctx.LA c₀ ⊗ₖ ctx.LB c₀) * terminalMatter ctx H * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ`
   (explaining why `D * T` alone cannot kill Case-K1 witnesses such as `T_bell`).

3. **Case-K1 Full Signed-Orbit Outside-Sector Annihilation (`r1_1b_case_K1_out_sector_ann`):**
   For every off-diagonal pair `a ≠ b` outside the active sector `s₀` (`f a ≠ s₀ ∨ f b ≠ s₀`)
   and EVERY `W ∈ ctx.G` (including `T^2, T * D, T * D * T, Tᴴ`, all `wordLetters`, all
   `temporalLetters`), both matter and population readouts vanish identically.

4. **Uniform `T * D`, `T^2`, and `Tᴴ` Phase-Skew Annihilation (`r1_1b_TD_T2_phase_skew_ann`):**
   Uniformly across BOTH Case K1 and Case K2 and arbitrary finite nonempty `B`, for every
   `i ≠ j` the phase-skew observable `S = H i j • matUnit i j - H j i • matUnit j i` lies in
   the native kernel and has identically zero matter and population readouts under ALL THREE
   signed words `T * D`, `T * T`, and `Tᴴ`.

5. **Case-K1 Sector Cardinality & `|B| ≥ 2` Lower Bound (`r1_1b_case_K1_sector_card`):**
   From `NAT-1` linear independence of `{compressedEffect ctx.ω.matrix ctx.T k}` and opposite-sector
   diagonality (`case_K1_single_sector_H`), `Fintype.card B ≤ Fintype.card {i // f i = -s₀}` and
   `2 ≤ Fintype.card {i // f i = s₀}`, forcing `2 ≤ Fintype.card B` unconditionally in Case K1
   (refuting `|B| = 1` with zero extra hypotheses).

6. **Case-K1 `Fin 2` Single Cross-Order Edge Collapse (`r1_1b_case_K1_fin2_cross_edge`):**
   On `B = Fin 2` in Case K1, sector cardinality + cross-order coarrival force `|S_act| = 2`,
   `|S_opp| = 2`, and collapse `H` unconditionally to a SINGLE purely cross-order edge
   (`∃ a b, a.1 = 0 ∧ b.1 = 1 ∧ H a b ≠ 0 ∧ ∀ i j, H i j ≠ 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a)`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1SignedStruct

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR1LiteralPolytope
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition
open HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
open HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose
open HeadlineShadowGQuantumB2NativeR1BCell1Obstruction

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

section SignedWordStructure

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- Spectral PSD trace-zero lemma: if `ω ⪰ 0` and `(Mᴴ * M * ω).trace = 0`, then `M * ω = 0`. -/
private theorem mul_psd_eq_zero_of_trace_conj_mul_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M ω : CMatrix α α} (hω : ω.PosSemidef) (hTr : (Mᴴ * M * ω).trace = 0) :
    M * ω = 0 := by
  let U : CMatrix α α := hω.isHermitian.eigenvectorUnitary
  let ev : α → ℝ := hω.isHermitian.eigenvalues
  have hevNN : ∀ r : α, 0 ≤ ev r := fun r => hω.eigenvalues_nonneg r
  have hSpec : ω = U * Matrix.diagonal (fun r => (ev r : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hω.isHermitian.spectral_theorem
  have hωEntry (p q : α) : ω p q = ∑ r : α, (ev r : ℂ) * (U p r * star (U q r)) := by
    conv_lhs => rw [hSpec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro s _ hsr; simp [Ne.symm hsr]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  have hTrRe :
      (Mᴴ * M * ω).trace.re =
        ∑ r : α, ev r * ∑ t : α, Complex.normSq ((M *ᵥ (fun q : α => U q r)) t) := by
    have hExpand :
        (Mᴴ * M * ω).trace =
          ∑ r : α, (ev r : ℂ) *
            ∑ t : α, (Complex.normSq ((M *ᵥ (fun q : α => U q r)) t) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hStep1 :
          (∑ p : α, ∑ q : α, (∑ t : α, star (M t p) * M t q) * ω q p) =
            ∑ r : α, (ev r : ℂ) * ∑ t : α,
              (∑ p : α, star (M t p) * star (U p r)) * (∑ q : α, M t q * U q r) := by
        calc
          ∑ p : α, ∑ q : α, (∑ t : α, star (M t p) * M t q) * ω q p
              = ∑ p : α, ∑ q : α, ∑ t : α, ∑ r : α,
                  (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                rw [hωEntry q p, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ r : α, (ev r : ℂ) * ∑ t : α, ∑ p : α, ∑ q : α,
                (star (M t p) * star (U p r)) * (M t q * U q r) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                calc
                  ∑ q : α, ∑ p : α, ∑ t : α, ∑ r : α,
                      (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r))
                      = ∑ q : α, ∑ p : α, ∑ r : α, ∑ t : α,
                          (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) := by
                        refine Finset.sum_congr rfl fun q _ =>
                          Finset.sum_congr rfl fun p _ => Finset.sum_comm
                  _ = ∑ q : α, ∑ r : α, ∑ p : α, ∑ t : α,
                          (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) := by
                        refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
                  _ = ∑ r : α, ∑ q : α, ∑ p : α, ∑ t : α,
                          (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) :=
                        Finset.sum_comm
                  _ = ∑ r : α, ∑ t : α, ∑ p : α, ∑ q : α,
                          (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) := by
                        refine Finset.sum_congr rfl fun r _ => ?_
                        calc
                          ∑ q : α, ∑ p : α, ∑ t : α,
                              (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r))
                              = ∑ q : α, ∑ t : α, ∑ p : α,
                                  (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) :=
                                Finset.sum_congr rfl fun q _ => Finset.sum_comm
                          _ = ∑ t : α, ∑ q : α, ∑ p : α,
                                  (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) :=
                                Finset.sum_comm
                          _ = ∑ t : α, ∑ p : α, ∑ q : α,
                                  (ev r : ℂ) * (star (M t p) * star (U p r) * (M t q * U q r)) :=
                                Finset.sum_congr rfl fun t _ => Finset.sum_comm
          _ = ∑ r : α, (ev r : ℂ) * ∑ t : α,
                (∑ p : α, star (M t p) * star (U p r)) * (∑ q : α, M t q * U q r) := by
                refine Finset.sum_congr rfl fun r _ => congrArg ((ev r : ℂ) * ·) ?_
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      rw [hStep1]
      refine Finset.sum_congr rfl fun r _ => congrArg ((ev r : ℂ) * ·) ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      have hMulVec : (M *ᵥ (fun q : α => U q r)) t = ∑ q : α, M t q * U q r := rfl
      have hStar : (∑ p : α, star (M t p) * star (U p r)) =
          star ((M *ᵥ (fun q : α => U q r)) t) := by
        rw [hMulVec, star_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [star_mul']
      rw [hStar, ← hMulVec, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hExpand, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hSumZero :
      ∑ r : α, ev r * ∑ t : α, Complex.normSq ((M *ᵥ (fun q : α => U q r)) t) = 0 := by
    rw [← hTrRe, hTr, Complex.zero_re]
  have hTermZero :
      ∀ r : α, ev r * ∑ t : α, Complex.normSq ((M *ᵥ (fun q : α => U q r)) t) = 0 := by
    intro r
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (hevNN s) (Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _)).mp
      hSumZero r (Finset.mem_univ r)
  ext t q
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  calc
    ∑ p : α, M t p * ω p q
        = ∑ r : α, (ev r : ℂ) * ((M *ᵥ (fun p : α => U p r)) t) * star (U q r) := by
          simp_rw [hωEntry, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hMV : (M *ᵥ (fun p : α => U p r)) t = ∑ p : α, M t p * U p r := rfl
          rw [hMV, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
    _ = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rcases mul_eq_zero.mp (hTermZero r) with hEv0 | hNormSum0
          · simp [hEv0]
          · have hNt : Complex.normSq ((M *ᵥ (fun p : α => U p r)) t) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Complex.normSq_nonneg _).mp
                hNormSum0 t (Finset.mem_univ t)
            have hZero : (M *ᵥ (fun p : α => U p r)) t = 0 := Complex.normSq_eq_zero.mp hNt
            simp [hZero]

omit [Nonempty B] in
/-- Diagonal entry `(compressedEffect ω W k) i i` equals the trace `(Mᴴ * M * ω).trace`
for the `(k, i)` matter block `M p q = W (p, k) (q, i)`. -/
private theorem compressedEffect_diag_eq_block_trace
    (ω : Matter) (W : Gate B) (k i : Label B) :
    compressedEffect ω W k i i =
      ((Matrix.of fun p q : Path => W (p, k) (q, i))ᴴ *
        (Matrix.of fun p q : Path => W (p, k) (q, i)) * ω).trace := by
  have hLHS :
      compressedEffect ω W k i i =
        ∑ p : Path, ∑ q : Path, ω p q * ∑ r : Path, star (W (r, k) (q, i)) * W (r, k) (p, i) := by
    simp only [compressedEffect]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg (ω p q * ·) ?_
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hxk; simp [Ne.symm hxk]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      · intro s _ hsr
        refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hsr]
      · intro hm; exact (hm (Finset.mem_univ r)).elim
    · intro y _ hyk
      rw [Fintype.sum_prod_type]
      have h0 : ∑ s : Path, ∑ x : Label B,
          ((if r = s then (1 : ℂ) else 0) * if k = y ∧ k = x then (1 : ℂ) else 0) *
            W (s, x) (p, i) = 0 :=
        Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun x _ => by simp [Ne.symm hyk]
      rw [h0, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  rw [hLHS]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

/-- **Theorem 1 (Case-K1 Exact Matter-Block Annihilation):**
In Case K1 (`K * ctx.ω.matrix = cK • ctx.ω.matrix`, `cK = ±1`), every matter block
`(p, q) ↦ ctx.T (p, k) (q, i)` outside the matched sector (`f i ≠ cK * σ_k`) annihilates
`ctx.ω.matrix` directly. -/
theorem case_K1_block_omega_zero (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (k i : Label B) (hMismatch : f i ≠ cK * (if k.1 = 0 then (1 : ℂ) else -1)) :
    (Matrix.of fun p q : Path => ctx.T (p, k) (q, i)) * ctx.ω.matrix = 0 := by
  have hDiagZero : compressedEffect ctx.ω.matrix ctx.T k i i = 0 := by
    by_contra hNe
    exact hMismatch (case_K1_effect_support ctx K f hCompare cK hcK hK1 k i i hNe).1
  rw [compressedEffect_diag_eq_block_trace] at hDiagZero
  exact mul_psd_eq_zero_of_trace_conj_mul_eq_zero ctx.ω.positive hDiagZero

omit [Nonempty B] in
/-- Action of `sharedTemporalOp LA LB` on a `(p, k)` row pulls out the block unitary `LA k.1 ⊗ₖ LB k.1`. -/
private theorem sharedTemporalOp_mul_apply (LA LB : Qubit → CMatrix Qubit Qubit)
    (A : Gate B) (p : Path) (k : Label B) (z : Whole (Label B)) :
    (sharedTemporalOp (B := B) LA LB * A) (p, k) z =
      ∑ r : Path, (LA k.1 ⊗ₖ LB k.1) p r * A (r, k) z := by
  simp only [Matrix.mul_apply, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    orderProj, Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k.1]
    · simp
    · intro c _ hck; simp [Ne.symm hck]
    · intro hm; exact (hm (Finset.mem_univ k.1)).elim
  · intro y _ hyk
    have h0 : ∑ c : Qubit, LA c p.1 r.1 * LB c p.2 r.2 *
        (if k = y then if k.1 = c then (1 : ℂ) else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [Ne.symm hyk]
    rw [h0, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ k)).elim

omit [Nonempty B] in
/-- Action of `(sharedTemporalOp LA LB)ᴴ` on a `(q, k)` column pulls out `(LA k.1 ⊗ₖ LB k.1)ᴴ`. -/
private theorem mul_sharedTemporalOp_conjTranspose_apply (LA LB : Qubit → CMatrix Qubit Qubit)
    (A : Gate B) (z : Whole (Label B)) (q : Path) (k : Label B) :
    (A * (sharedTemporalOp (B := B) LA LB)ᴴ) z (q, k) =
      ∑ s : Path, A z (s, k) * (LA k.1 ⊗ₖ LB k.1)ᴴ s q := by
  simp only [Matrix.mul_apply, sharedTemporalOp, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k.1]
    · simp [star_mul']
    · intro c _ hck; simp [Ne.symm hck]
    · intro hm; exact (hm (Finset.mem_univ k.1)).elim
  · intro y _ hyk
    have h0 : star (∑ c : Qubit, LA c q.1 s.1 * LB c q.2 s.2 *
        (if k = y then if k.1 = c then (1 : ℂ) else 0 else 0)) = 0 := by
      rw [Finset.sum_eq_zero fun c _ => by simp [Ne.symm hyk], star_zero]
    rw [h0, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ k)).elim

/-- **Theorem 2 (Case-K1 Output-Order Phase Localization & `D * T` Conjugation Invariance):**
In Case K1 with active sector `s₀` (`cK * σ_{c₀} = s₀`), every diagonal block
`(ctx.T * (ctx.ω.matrix ⊗ₖ H) * ctx.Tᴴ) (p, k) (q, k)` vanishes for `k.1 ≠ c₀`, and
`terminalMatterOf ctx (sharedTemporalOp ctx.LA ctx.LB * ctx.T) H` equals the clock unitary
conjugate `(ctx.LA c₀ ⊗ₖ ctx.LB c₀) * terminalMatter ctx H * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ`. -/
theorem case_K1_output_order_phase (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (s₀ : ℂ) (c₀ : Qubit),
      (s₀ = 1 ∨ s₀ = -1) ∧
      (if c₀ = 0 then (1 : ℂ) else -1) = cK * s₀ ∧
      (∀ i j : Label B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      (∀ k : Label B, k.1 ≠ c₀ → ∀ p q : Path,
        (ctx.T * (ctx.ω.matrix ⊗ₖ H) * ctx.Tᴴ) (p, k) (q, k) = 0) ∧
      terminalMatterOf ctx (sharedTemporalOp ctx.LA ctx.LB * ctx.T) H =
        (ctx.LA c₀ ⊗ₖ ctx.LB c₀) * terminalMatter ctx H * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ := by
  obtain ⟨s₀, hs₀, hSuppH, _⟩ :=
    case_K1_single_sector_H ctx K f hCompare cK hcK hK1 H hH hd hn hk
  let c₀ : Qubit := if cK * s₀ = 1 then 0 else 1
  have hc₀Eq : (if c₀ = 0 then (1 : ℂ) else -1) = cK * s₀ := by
    dsimp only [c₀]
    rcases hcK with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> norm_num
  have hOppZero : ∀ k : Label B, k.1 ≠ c₀ → ∀ p q : Path,
      (ctx.T * (ctx.ω.matrix ⊗ₖ H) * ctx.Tᴴ) (p, k) (q, k) = 0 := by
    intro k hkNe p q
    have hMis : s₀ ≠ cK * (if k.1 = 0 then (1 : ℂ) else -1) := by
      have hkSignNe : (if k.1 = 0 then (1 : ℂ) else -1) ≠ cK * s₀ := by
        rw [← hc₀Eq]
        have hc₀Cases : c₀ = 0 ∨ c₀ = 1 := by dsimp only [c₀]; split_ifs <;> simp
        have hkCases : k.1 = 0 ∨ k.1 = 1 := by
          rcases k with ⟨k1, _⟩; fin_cases k1 <;> simp
        rcases hc₀Cases with hc0 | hc0 <;> rcases hkCases with hk0 | hk0
        · exact (hkNe (hk0.trans hc0.symm)).elim
        · simp [hc0, hk0]; norm_num
        · simp [hc0, hk0]; norm_num
        · exact (hkNe (hk0.trans hc0.symm)).elim
      intro hEq
      apply hkSignNe
      rcases hcK with rfl | rfl
      · simpa using hEq.symm
      · calc
          (if k.1 = 0 then (1 : ℂ) else -1) = -(-1 * (if k.1 = 0 then (1 : ℂ) else -1)) := by ring
          _ = -s₀ := by rw [← hEq]
          _ = -1 * s₀ := by ring
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
    have hLeft : (ctx.T * (ctx.ω.matrix ⊗ₖ H)) (p, k) (r, j) = 0 := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hHij : H i j = 0
      · refine Finset.sum_eq_zero fun s _ => by simp [hHij]
      · have hfi : f i = s₀ := (hSuppH i j hHij).1
        have hBlkZero :=
          case_K1_block_omega_zero ctx K f hCompare cK hcK hK1 k i (hfi.symm ▸ hMis)
        have hEntry := congrFun (congrFun hBlkZero p) r
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at hEntry
        calc
          ∑ s : Path, ctx.T (p, k) (s, i) * (ctx.ω.matrix s r * H i j)
              = (∑ s : Path, ctx.T (p, k) (s, i) * ctx.ω.matrix s r) * H i j := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ => by ring
          _ = 0 * H i j := by rw [hEntry]
          _ = 0 := zero_mul _
    rw [hLeft, zero_mul]
  refine ⟨s₀, c₀, hs₀, hc₀Eq, hSuppH, hOppZero, ?_⟩
  let A : Gate B := ctx.T * (ctx.ω.matrix ⊗ₖ H) * ctx.Tᴴ
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  have hDT_eq : (D * ctx.T) * (ctx.ω.matrix ⊗ₖ H) * (D * ctx.T)ᴴ = D * A * Dᴴ := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  ext p q
  simp only [terminalMatterOf, terminalMatter, partialTraceRight]
  rw [hDT_eq]
  have hTerm (k : Label B) :
      (D * A * Dᴴ) (p, k) (q, k) =
        ∑ r : Path, ∑ s : Path,
          (ctx.LA k.1 ⊗ₖ ctx.LB k.1) p r * A (r, k) (s, k) * (ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ s q := by
    dsimp only [D]
    rw [mul_sharedTemporalOp_conjTranspose_apply ctx.LA ctx.LB (sharedTemporalOp ctx.LA ctx.LB * A) (p, k) q k]
    simp_rw [sharedTemporalOp_mul_apply ctx.LA ctx.LB A p k, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hRHS :
      ((ctx.LA c₀ ⊗ₖ ctx.LB c₀) * (partialTraceRight A) * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ) p q =
        ∑ k : Label B, ∑ r : Path, ∑ s : Path,
          (ctx.LA c₀ ⊗ₖ ctx.LB c₀) p r * A (r, k) (s, k) * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ s q := by
    simp only [partialTraceRight, Matrix.mul_apply]
    calc
      ∑ s : Path, (∑ r : Path, (ctx.LA c₀ ⊗ₖ ctx.LB c₀) p r * ∑ k : Label B, A (r, k) (s, k)) *
          (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ s q
          = ∑ s : Path, ∑ r : Path, ∑ k : Label B,
              (ctx.LA c₀ ⊗ₖ ctx.LB c₀) p r * A (r, k) (s, k) * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ s q := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k : Label B, ∑ r : Path, ∑ s : Path,
              (ctx.LA c₀ ⊗ₖ ctx.LB c₀) p r * A (r, k) (s, k) * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ s q := by
            rw [Finset.sum_comm]
            calc
              ∑ r : Path, ∑ s : Path, ∑ k : Label B,
                  (ctx.LA c₀ ⊗ₖ ctx.LB c₀) p r * A (r, k) (s, k) * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ s q
                  = ∑ r : Path, ∑ k : Label B, ∑ s : Path,
                      (ctx.LA c₀ ⊗ₖ ctx.LB c₀) p r * A (r, k) (s, k) *
                        (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ s q :=
                    Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = ∑ k : Label B, ∑ r : Path, ∑ s : Path,
                      (ctx.LA c₀ ⊗ₖ ctx.LB c₀) p r * A (r, k) (s, k) *
                        (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ s q := Finset.sum_comm
  change ∑ k : Label B, (D * A * Dᴴ) (p, k) (q, k) =
    ((ctx.LA c₀ ⊗ₖ ctx.LB c₀) * partialTraceRight A * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ) p q
  rw [hRHS]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hTerm k]
  by_cases hk : k.1 = c₀
  · rw [hk]
  · have hA0 : ∀ r s : Path, A (r, k) (s, k) = 0 := hOppZero k hk
    simp [hA0]

omit [Nonempty B] in
/-- Trace pairing `(M * matUnit a b).trace = M b a`. -/
private theorem trace_mul_matUnit (M : BusMat B) (a b : Label B) :
    (M * matUnit a b).trace = M b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  · intro y _ hyb
    refine Finset.sum_eq_zero fun x _ => by simp [hyb]
  · intro hm; exact (hm (Finset.mem_univ b)).elim

/-- **Theorem 3 (Case-K1 Full Signed-Orbit Outside-Sector Annihilation):**
For every off-diagonal pair `a ≠ b` outside the active sector `s₀` (`f a ≠ s₀ ∨ f b ≠ s₀`)
and EVERY `W ∈ ctx.G` (including `T^2, T * D, T * D * T, Tᴴ`, all `wordLetters`, and all
`temporalLetters`), both matter and population readouts vanish identically. -/
theorem case_K1_out_sector_ann (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ s₀ : ℂ, (s₀ = 1 ∨ s₀ = -1) ∧
      (∀ i j : Label B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      ∀ a b : Label B, a ≠ b → (f a ≠ s₀ ∨ f b ≠ s₀) →
        ∀ W ∈ ctx.G,
          partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit a b) * Wᴴ) = 0 ∧
          ∀ k : Label B, compressedEffect ctx.ω.matrix W k b a = 0 := by
  obtain ⟨s₀, hs₀, hSuppH, _⟩ :=
    case_K1_single_sector_H ctx K f hCompare cK hcK hK1 H hH hd hn hk
  refine ⟨s₀, hs₀, hSuppH, ?_⟩
  intro a b hab hOut W hW
  have hHba : H b a = 0 := by
    by_contra hNe
    have hPair := hSuppH b a hNe
    rcases hOut with ha | hb
    · exact ha hPair.2
    · exact hb hPair.1
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit a b) := by
    rw [hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [matUnit]
      by_cases hia : i = a
      · subst hia; simp [hab]
      · simp [hia]
    · rw [trace_mul_matUnit, hHba]
  have hAnn := ctx.hAnn W hW (matUnit a b) hKer
  refine ⟨hAnn.1, fun k => ?_⟩
  have hk0 := hAnn.2 k
  rwa [trace_mul_matUnit] at hk0

/-- **Theorem 4 (Uniform `T * D`, `T^2`, and `Tᴴ` Phase-Skew Annihilation):**
Uniformly across BOTH Case K1 and Case K2 and arbitrary finite nonempty `B`, for every `i ≠ j`
the phase-skew observable `S = H i j • matUnit i j - H j i • matUnit j i` lies in the native
kernel and is annihilated (both matter AND population readouts) by ALL THREE signed words
`T * D`, `T * T`, and `Tᴴ`. -/
theorem td_t2_phase_skew_ann (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) :
    let S : BusMat B := H i j • matUnit i j - H j i • matUnit j i
    let TD : Gate B := ctx.T * sharedTemporalOp ctx.LA ctx.LB
    let T2 : Gate B := ctx.T * ctx.T
    (partialTraceRight (TD * (ctx.ω.matrix ⊗ₖ S) * TDᴴ) = 0 ∧
      ∀ k : Label B, Matrix.trace (compressedEffect ctx.ω.matrix TD k * S) = 0) ∧
    (partialTraceRight (T2 * (ctx.ω.matrix ⊗ₖ S) * T2ᴴ) = 0 ∧
      ∀ k : Label B, Matrix.trace (compressedEffect ctx.ω.matrix T2 k * S) = 0) ∧
    (partialTraceRight (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ S) * (ctx.Tᴴ)ᴴ) = 0 ∧
      ∀ k : Label B, Matrix.trace (compressedEffect ctx.ω.matrix ctx.Tᴴ k * S) = 0) := by
  dsimp only
  let S : BusMat B := H i j • matUnit i j - H j i • matUnit j i
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T S := by
    rw [hk]
    refine ⟨fun x => ?_, ?_⟩
    · simp only [S, Matrix.sub_apply, Matrix.smul_apply, matUnit, smul_eq_mul]
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · by_cases hxj : x = j
        · subst hxj; simp [Ne.symm hij]
        · simp [hxi, hxj]
    · simp only [S, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, trace_mul_matUnit]
      ring
  have hTD : ctx.T * sharedTemporalOp ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul ctx.T ctx.hT_mem _ ctx.hD_mem
  have hT2 : ctx.T * ctx.T ∈ ctx.G :=
    ctx.hG_mul ctx.T ctx.hT_mem ctx.T ctx.hT_mem
  have hTdag : ctx.Tᴴ ∈ ctx.G :=
    ctx.hG_adj ctx.T ctx.hT_mem
  exact ⟨ctx.hAnn _ hTD S hKer, ctx.hAnn _ hT2 S hKer, ctx.hAnn _ hTdag S hKer⟩

/-- **Theorem 5 (Case-K1 Sector Cardinality & `|B| ≥ 2` Lower Bound):**
In Case K1 (`K * ctx.ω.matrix = cK • ctx.ω.matrix`, `cK = ±1`), with ZERO extra assumptions on `f`:
- `Fintype.card B ≤ Fintype.card {i : Label B // f i = -s₀}` (via `NAT-1` linear independence
  of the `|B|` purely diagonal opposite-sector effects),
- `2 ≤ Fintype.card {i : Label B // f i = s₀}` (since `H ≠ 0` is zero-diagonal inside `s₀`), and
- `2 ≤ Fintype.card B` unconditionally (refuting `|B| = 1` in Case K1). -/
theorem case_K1_sector_card (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ s₀ : ℂ, (s₀ = 1 ∨ s₀ = -1) ∧
      (∀ i j : Label B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      Fintype.card B ≤ Fintype.card {i : Label B // f i = -s₀} ∧
      2 ≤ Fintype.card {i : Label B // f i = s₀} ∧
      2 ≤ Fintype.card B := by
  obtain ⟨s₀, hs₀, hSuppH, hOppDiag⟩ :=
    case_K1_single_sector_H ctx K f hCompare cK hcK hK1 H hH hd hn hk
  -- First extract `NAT-1` linear independence from `quantum_shadow_dichotomy ctx`.
  have hNotB1 : ¬ IsDiagonalB1 ctx := by
    intro hB1
    apply hn
    ext i j
    by_cases hij : i = j
    · subst hij; exact hd i
    · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) :=
        hB1 j i (Ne.symm hij)
      have hTr := (hk (matUnit j i)).mp hKer |>.2
      rwa [trace_mul_matUnit] at hTr
  obtain ⟨_, _, _, _, _, _, hLinAll⟩ := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
  -- Opposite output order `c_opp` satisfies `cK * σ_{c_opp} = -s₀`.
  let c_opp : Qubit := if cK * s₀ = 1 then 1 else 0
  have hcOppSign : cK * (if c_opp = 0 then (1 : ℂ) else -1) = -s₀ := by
    dsimp only [c_opp]
    rcases hcK with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> norm_num
  have hcOppNe : cK * (if c_opp = 0 then (1 : ℂ) else -1) ≠ s₀ := by
    rw [hcOppSign]
    rcases hs₀ with rfl | rfl <;> norm_num
  -- Restrict `hLinAll` to the `|B|` opposite-order effects `b ↦ D_{(c_opp, b)}(T)`.
  have hInj : Function.Injective (fun b : B => some (c_opp, b)) := by
    intro b₁ b₂ h; exact congrArg Prod.snd (Option.some.inj h)
  have hLinOpp :
      LinearIndependent ℝ (fun b : B => compressedEffect ctx.ω.matrix ctx.T (c_opp, b)) := by
    simpa [Function.comp_def] using hLinAll.comp (fun b : B => some (c_opp, b)) hInj
  -- Factor every opposite-order effect through the `ℝ`-linear diagonal embedding on `{i // f i = -s₀}`.
  let φ : ({i : Label B // f i = -s₀} → ℝ) →ₗ[ℝ] BusMat B :=
    { toFun := fun v => Matrix.diagonal (fun i => if h : f i = -s₀ then (v ⟨i, h⟩ : ℂ) else 0)
      map_add' := fun v w => by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h : f i = -s₀ <;> simp [h]
        · simp [hij]
      map_smul' := fun r v => by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h : f i = -s₀ <;> simp [h, Complex.real_smul]
        · simp [hij] }
  let g : B → ({i : Label B // f i = -s₀} → ℝ) :=
    fun b i => (compressedEffect ctx.ω.matrix ctx.T (c_opp, b) i.1 i.1).re
  have hFactor :
      (fun b : B => compressedEffect ctx.ω.matrix ctx.T (c_opp, b)) = φ ∘ g := by
    funext b
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply,
        ↓reduceIte, g]
      by_cases hfi : f i = -s₀
      · simp only [hfi, ↓reduceDIte]
        have hHerm := (compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive ctx.T (c_opp, b)).isHermitian
        have hDiagReal :
            star (compressedEffect ctx.ω.matrix ctx.T (c_opp, b) i i) =
              compressedEffect ctx.ω.matrix ctx.T (c_opp, b) i i := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq i) i
        have hIm0 : (compressedEffect ctx.ω.matrix ctx.T (c_opp, b) i i).im = 0 := by
          have hIm := congrArg Complex.im hDiagReal
          simp only [Complex.star_def, Complex.conj_im] at hIm
          linarith
        exact Complex.ext rfl hIm0
      · simp only [hfi, ↓reduceDIte]
        by_contra hNe
        have hEq := (case_K1_effect_support ctx K f hCompare cK hcK hK1 (c_opp, b) i i hNe).1
        rw [hcOppSign] at hEq
        exact hfi hEq
    · simp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.diagonal_apply_ne _ hij]
      exact hOppDiag (c_opp, b) hcOppNe i j hij
  have hLinG : LinearIndependent ℝ g := by
    rw [hFactor] at hLinOpp
    exact LinearIndependent.of_comp φ hLinOpp
  have hCardOpp : Fintype.card B ≤ Fintype.card {i : Label B // f i = -s₀} := by
    have hLe := hLinG.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hLe
  -- `H ≠ 0` with zero diagonal gives two distinct elements in `{i // f i = s₀}`.
  obtain ⟨i₀, j₀, hHij₀⟩ : ∃ i j : Label B, H i j ≠ 0 := by
    by_contra hAll; push_neg at hAll; exact hn (Matrix.ext fun i j => hAll i j)
  have hij₀ : i₀ ≠ j₀ := fun h => hHij₀ (h ▸ hd i₀)
  have hfi₀ : f i₀ = s₀ := (hSuppH i₀ j₀ hHij₀).1
  have hfj₀ : f j₀ = s₀ := (hSuppH i₀ j₀ hHij₀).2
  have hCardAct : 2 ≤ Fintype.card {i : Label B // f i = s₀} := by
    have hPairCard :
        ({⟨i₀, hfi₀⟩, ⟨j₀, hfj₀⟩} : Finset {i : Label B // f i = s₀}).card = 2 := by
      refine Finset.card_pair ?_
      intro hEq
      exact hij₀ (congrArg Subtype.val hEq)
    calc
      2 = ({⟨i₀, hfi₀⟩, ⟨j₀, hfj₀⟩} : Finset {i : Label B // f i = s₀}).card := hPairCard.symm
      _ ≤ Fintype.card {i : Label B // f i = s₀} := Finset.card_le_univ _
  -- Disjointness of `s₀` and `-s₀` inside `Label B` (`card = 2 * card B`) forces `2 ≤ card B`.
  have hDisjSum :
      Fintype.card {i : Label B // f i = s₀} + Fintype.card {i : Label B // f i = -s₀} ≤
        2 * Fintype.card B := by
    have hSub1 : Fintype.card {i : Label B // f i = s₀} =
        (Finset.univ.filter (fun i : Label B => f i = s₀)).card := Fintype.card_subtype _
    have hSub2 : Fintype.card {i : Label B // f i = -s₀} =
        (Finset.univ.filter (fun i : Label B => f i = -s₀)).card := Fintype.card_subtype _
    have hDisj : Disjoint (Finset.univ.filter (fun i : Label B => f i = s₀))
        (Finset.univ.filter (fun i : Label B => f i = -s₀)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      have hEq : s₀ = -s₀ := h1.symm.trans h2
      rcases hs₀ with rfl | rfl <;> norm_num at hEq
    rw [hSub1, hSub2, ← Finset.card_union_of_disjoint hDisj]
    have hLeAll := Finset.card_le_univ
      (Finset.univ.filter (fun i : Label B => f i = s₀) ∪
        Finset.univ.filter (fun i : Label B => f i = -s₀))
    simpa [Label, Fintype.card_prod, Fintype.card_fin] using hLeAll
  refine ⟨s₀, hs₀, hSuppH, hCardOpp, hCardAct, by omega⟩

/-- **Theorem 6 (Case-K1 `Fin 2` Single Cross-Order Edge Collapse):**
On `B = Fin 2` in Case K1 (`K * ctx.ω.matrix = cK • ctx.ω.matrix`, `cK = ±1`), with ZERO extra
assumptions on `f`, `H` collapses unconditionally to a SINGLE purely cross-order edge. -/
theorem case_K1_fin2_cross_edge (ctx : QuantumContext (Fin 2))
    (K : Matter) (f : Label (Fin 2) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : BusMat (Fin 2)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ a b : Label (Fin 2),
      a.1 = 0 ∧ b.1 = 1 ∧ H a b ≠ 0 ∧
      ∀ i j : Label (Fin 2), H i j ≠ 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  obtain ⟨s₀, hs₀, hSuppH, hCardOpp, hCardAct, _⟩ :=
    case_K1_sector_card ctx K f hCompare cK hcK hK1 H hH hd hn hk
  have hSubAct : Fintype.card {i : Label (Fin 2) // f i = s₀} =
      (Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀)).card := Fintype.card_subtype _
  have hSubOpp : Fintype.card {i : Label (Fin 2) // f i = -s₀} =
      (Finset.univ.filter (fun i : Label (Fin 2) => f i = -s₀)).card := Fintype.card_subtype _
  have hDisj : Disjoint (Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀))
      (Finset.univ.filter (fun i : Label (Fin 2) => f i = -s₀)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    have hEq : s₀ = -s₀ := h1.symm.trans h2
    rcases hs₀ with rfl | rfl <;> norm_num at hEq
  have hUnionLe :
      (Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀) ∪
        Finset.univ.filter (fun i : Label (Fin 2) => f i = -s₀)).card ≤ 4 := by
    have hLe := Finset.card_le_univ
      (Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀) ∪
        Finset.univ.filter (fun i : Label (Fin 2) => f i = -s₀))
    simpa [Label, Fintype.card_prod, Fintype.card_fin] using hLe
  rw [Finset.card_union_of_disjoint hDisj, ← hSubAct, ← hSubOpp] at hUnionLe
  have hCard2Fin : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hCard2Fin] at hCardOpp
  have hActEq2 : Fintype.card {i : Label (Fin 2) // f i = s₀} = 2 := by omega
  have hOppEq2 : Fintype.card {i : Label (Fin 2) // f i = -s₀} = 2 := by omega
  -- Pick the unique edge `{i₀, j₀}` of `H`, which exhausts the 2-element active sector `S_act`.
  obtain ⟨i₀, j₀, hHij₀⟩ : ∃ i j : Label (Fin 2), H i j ≠ 0 := by
    by_contra hAll; push_neg at hAll; exact hn (Matrix.ext fun i j => hAll i j)
  have hij₀ : i₀ ≠ j₀ := fun h => hHij₀ (h ▸ hd i₀)
  have hfi₀ : f i₀ = s₀ := (hSuppH i₀ j₀ hHij₀).1
  have hfj₀ : f j₀ = s₀ := (hSuppH i₀ j₀ hHij₀).2
  have hActPair :
      Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀) = {i₀, j₀} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi₀⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj₀⟩
    · rw [← hSubAct, hActEq2, Finset.card_pair hij₀]
  -- Prove `i₀.1 ≠ j₀.1` from `case_K1_cross_coarrival`!
  have hCross : i₀.1 ≠ j₀.1 := by
    intro hSameOrd
    -- Every element of `S_act = {i₀, j₀}` has first coordinate `i₀.1`.
    have hActSame : ∀ x : Label (Fin 2), f x = s₀ → x.1 = i₀.1 := by
      intro x hfx
      have hxMem : x ∈ Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
      rw [hActPair, Finset.mem_insert, Finset.mem_singleton] at hxMem
      rcases hxMem with rfl | rfl
      · rfl
      · exact hSameOrd.symm
    -- Hence `S_act` equals the 2-element set `{x | x.1 = i₀.1}`, so `S_opp` has all `.1 ≠ i₀.1`!
    have hActEqOrd :
        Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀) =
          Finset.univ.filter (fun i : Label (Fin 2) => i.1 = i₀.1) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hActSame x (Finset.mem_filter.mp hx).2⟩
      · have hOrdCard : (Finset.univ.filter (fun i : Label (Fin 2) => i.1 = i₀.1)).card = 2 := by
          have hiCases : i₀.1 = 0 ∨ i₀.1 = 1 := by
            rcases i₀ with ⟨a, _⟩; fin_cases a <;> simp
          rcases hiCases with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
        rw [hOrdCard, ← hSubAct, hActEq2]
    have hOppNeOrd : ∀ x : Label (Fin 2), f x = -s₀ → x.1 ≠ i₀.1 := by
      intro x hfx hxOrd
      have hxInAct : x ∈ Finset.univ.filter (fun i : Label (Fin 2) => f i = s₀) := by
        rw [hActEqOrd]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxOrd⟩
      have hEq : s₀ = -s₀ := (Finset.mem_filter.mp hxInAct).2.symm.trans hfx
      rcases hs₀ with rfl | rfl <;> norm_num at hEq
    -- Now invoke `case_K1_cross_coarrival` for an immediate contradiction!
    obtain ⟨k₀, a, b, hfa, hfb, ha0, hb1, _, _⟩ :=
      case_K1_cross_coarrival ctx K f hCompare cK hcK hK1 H hd hn hk
    have hVal : cK * (if k₀.1 = 0 then (1 : ℂ) else -1) = s₀ ∨
        cK * (if k₀.1 = 0 then (1 : ℂ) else -1) = -s₀ := by
      rcases hcK with rfl | rfl <;> rcases hs₀ with rfl | rfl <;>
        by_cases hk0 : k₀.1 = 0 <;> simp [hk0]
    rcases hVal with hS | hNegS
    · have haOrd : a.1 = i₀.1 := hActSame a (hfa.trans hS)
      have hbOrd : b.1 = i₀.1 := hActSame b (hfb.trans hS)
      have h01 : (0 : Qubit) = 1 := ha0.symm.trans (haOrd.trans (hbOrd.symm.trans hb1))
      exact absurd h01 (by decide)
    · have haNe : a.1 ≠ i₀.1 := hOppNeOrd a (hfa.trans hNegS)
      have hbNe : b.1 ≠ i₀.1 := hOppNeOrd b (hfb.trans hNegS)
      have hiCases : i₀.1 = 0 ∨ i₀.1 = 1 := by
        rcases i₀ with ⟨a', _⟩; fin_cases a' <;> simp
      rcases hiCases with h0 | h1
      · exact haNe (ha0.trans h0.symm)
      · exact hbNe (hb1.trans h1.symm)
  -- Helper showing any nonzero edge of `H` must be `(i₀, j₀)` or `(j₀, i₀)`.
  have hOnlyEdge : ∀ i j : Label (Fin 2), H i j ≠ 0 →
      (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) := by
    intro i j hHij
    have hij : i ≠ j := fun h => hHij (h ▸ hd i)
    have hiMem : i ∈ ({i₀, j₀} : Finset (Label (Fin 2))) := by
      rw [← hActPair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSuppH i j hHij).1⟩
    have hjMem : j ∈ ({i₀, j₀} : Finset (Label (Fin 2))) := by
      rw [← hActPair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSuppH i j hHij).2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiMem hjMem
    rcases hiMem with rfl | rfl <;> rcases hjMem with rfl | rfl
    · exact (hij rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hij rfl).elim
  -- Orient `(a, b)` so `a.1 = 0 ∧ b.1 = 1`.
  have hiCases : i₀.1 = 0 ∨ i₀.1 = 1 := by rcases i₀ with ⟨a, _⟩; fin_cases a <;> simp
  have hjCases : j₀.1 = 0 ∨ j₀.1 = 1 := by rcases j₀ with ⟨b, _⟩; fin_cases b <;> simp
  rcases hiCases with hi0 | hi0 <;> rcases hjCases with hj0 | hj0
  · exact (hCross (hi0.trans hj0.symm)).elim
  · exact ⟨i₀, j₀, hi0, hj0, hHij₀, hOnlyEdge⟩
  · have hHji₀ : H j₀ i₀ ≠ 0 := by
      have hSym : H j₀ i₀ = star (H i₀ j₀) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j₀) i₀).symm
      rw [hSym]; exact star_ne_zero.mpr hHij₀
    refine ⟨j₀, i₀, hj0, hi0, hHji₀, fun i j hHij => ?_⟩
    exact (hOnlyEdge i j hHij).symm
  · exact (hCross (hi0.trans hj0.symm)).elim

end SignedWordStructure

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1SignedStruct

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose
open HeadlineShadowGQuantumB2NativeR1BCell1SignedStruct

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Short-name top-level export: Case-K1 matter blocks outside the matched sector annihilate `ω`. -/
theorem r1_1b_case_K1_block_omega_zero (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (k i : Qubit × B) (hMismatch : f i ≠ cK * (if k.1 = 0 then (1 : ℂ) else -1)) :
    (Matrix.of fun p q : Path => ctx.T (p, k) (q, i)) * ctx.ω.matrix = 0 :=
  case_K1_block_omega_zero ctx K f hCompare cK hcK hK1 k i hMismatch

/-- Short-name top-level export: Case-K1 output-order localization & `D * T` clock conjugation. -/
theorem r1_1b_case_K1_output_order_phase (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (s₀ : ℂ) (c₀ : Qubit),
      (s₀ = 1 ∨ s₀ = -1) ∧
      (if c₀ = 0 then (1 : ℂ) else -1) = cK * s₀ ∧
      (∀ i j : Qubit × B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      (∀ k : Qubit × B, k.1 ≠ c₀ → ∀ p q : Path,
        (ctx.T * (ctx.ω.matrix ⊗ₖ H) * ctx.Tᴴ) (p, k) (q, k) = 0) ∧
      terminalMatterOf ctx (sharedTemporalOp ctx.LA ctx.LB * ctx.T) H =
        (ctx.LA c₀ ⊗ₖ ctx.LB c₀) * terminalMatter ctx H * (ctx.LA c₀ ⊗ₖ ctx.LB c₀)ᴴ :=
  case_K1_output_order_phase ctx K f hCompare cK hcK hK1 H hH hd hn hk

/-- Short-name top-level export: Case-K1 full signed-orbit annihilation outside the active sector. -/
theorem r1_1b_case_K1_out_sector_ann (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ s₀ : ℂ, (s₀ = 1 ∨ s₀ = -1) ∧
      (∀ i j : Qubit × B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      ∀ a b : Qubit × B, a ≠ b → (f a ≠ s₀ ∨ f b ≠ s₀) →
        ∀ W ∈ ctx.G,
          partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit a b) * Wᴴ) = 0 ∧
          ∀ k : Qubit × B, compressedEffect ctx.ω.matrix W k b a = 0 :=
  case_K1_out_sector_ann ctx K f hCompare cK hcK hK1 H hH hd hn hk

/-- Short-name top-level export: uniform `T * D`, `T^2`, and `Tᴴ` phase-skew annihilation. -/
theorem r1_1b_TD_T2_phase_skew_ann (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Qubit × B) (hij : i ≠ j) :
    let S : CMatrix (Qubit × B) (Qubit × B) := H i j • matUnit i j - H j i • matUnit j i
    let TD := ctx.T * sharedTemporalOp ctx.LA ctx.LB
    let T2 := ctx.T * ctx.T
    (partialTraceRight (TD * (ctx.ω.matrix ⊗ₖ S) * TDᴴ) = 0 ∧
      ∀ k : Qubit × B, Matrix.trace (compressedEffect ctx.ω.matrix TD k * S) = 0) ∧
    (partialTraceRight (T2 * (ctx.ω.matrix ⊗ₖ S) * T2ᴴ) = 0 ∧
      ∀ k : Qubit × B, Matrix.trace (compressedEffect ctx.ω.matrix T2 k * S) = 0) ∧
    (partialTraceRight (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ S) * (ctx.Tᴴ)ᴴ) = 0 ∧
      ∀ k : Qubit × B, Matrix.trace (compressedEffect ctx.ω.matrix ctx.Tᴴ k * S) = 0) :=
  td_t2_phase_skew_ann ctx H hk i j hij

/-- Short-name top-level export: Case-K1 sector cardinality bounds and unconditional `2 ≤ |B|`. -/
theorem r1_1b_case_K1_sector_card (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ s₀ : ℂ, (s₀ = 1 ∨ s₀ = -1) ∧
      (∀ i j : Qubit × B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      Fintype.card B ≤ Fintype.card {i : Qubit × B // f i = -s₀} ∧
      2 ≤ Fintype.card {i : Qubit × B // f i = s₀} ∧
      2 ≤ Fintype.card B :=
  case_K1_sector_card ctx K f hCompare cK hcK hK1 H hH hd hn hk

/-- Short-name top-level export: Case-K1 on `Fin 2` collapses `H` to a single cross-order edge. -/
theorem r1_1b_case_K1_fin2_cross_edge (ctx : QuantumContext (Fin 2))
    (K : CMatrix Path Path) (f : Qubit × Fin 2 → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 2) (Qubit × Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ a b : Qubit × Fin 2,
      a.1 = 0 ∧ b.1 = 1 ∧ H a b ≠ 0 ∧
      ∀ i j : Qubit × Fin 2, H i j ≠ 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a) :=
  case_K1_fin2_cross_edge ctx K f hCompare cK hcK hK1 H hH hd hn hk

end SixBirdsQGGR.Verdict
