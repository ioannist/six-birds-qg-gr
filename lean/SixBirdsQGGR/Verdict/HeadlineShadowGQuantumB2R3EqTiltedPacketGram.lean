import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonPureClose

/-!
# Unconditional Pure-Bus / Unitary-Dressed & Scalar-Sign `[T², Z_out] = 0` Exclusions,
Exact Bidirectional `8 × 8` Skew-Hermitian PSD Lift Equivalence at the Actual Preparation `ω`,
and Shifted Packet-Gram Consumer Return for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-FULL-ORBIT-NATIVE-PACKET-GRAM`
Wave:  `WAVE-20261201-EQTILTED-FULL-ORBIT-NATIVE-PACKET-GRAM-NEON`

Contents (100% uniform over arbitrary finite nonempty bus `B`, both faithful and singular
preparations `ω`, zero edits to frozen modules, zero extra axioms):

1. **Section 1 — Reusable Strict-Phase Rank-Contradiction Engine:**
   - `false_of_orderProj0_in_terminalPopSpan`: whenever `orderProj 0` lies in the complex
     linear span of the terminal population effects `{compressedEffect ctx.ω.matrix ctx.T k}`,
     Hermiticity reduces the relation to `ℝ`, directly contradicting `NAT-1`
     (`LinearIndependent ℝ (Option.elim' (orderProj 0) (compressedEffect ctx.ω.matrix ctx.T))`)
     from `quantum_shadow_dichotomy`.

2. **Section 2 — UNCONDITIONAL CLOSURE #1: Pure-Bus & Unitary-Dressed `T = V ⊗ₖ U` Exclusion
   (ZERO exit hypotheses!):**
   - `compressedEffect_kronecker_unitary`: proves
     `compressedEffect ctx.ω.matrix (V ⊗ₖ U) k = Uᴴ * Matrix.single k k 1 * U` for any
     matter unitary `V` (`Vᴴ * V = 1`), independently of `ω` (faithful or singular).
   - `false_of_eq_tilted_unitaryDressed_T` / `false_of_eq_tilted_pureBus_T`: mechanizes the
     7-step obstruction across arbitrary finite nonempty `B` (both faithful and singular `ω`):
     rank-1 support meets only a unique matching edge `{u, v}`, adjoint `Tᴴ ∈ ctx.G` forces
     `U` to preserve `{u, v}` as a 2D block and act monomially outside `{u, v}`, same-order
     `u.1 = v.1` puts `orderProj 0` into `span{D_k(T)}` (contradicting Section 1), and
     cross-order `u.1 ≠ v.1` forces `Tr((Uᴴ Z_out U)|_{u,v}) = 0 = 2 * Tr(A) * f u`, killing
     `Uᴴ Z_out U = 0` and contradicting `(Uᴴ Z_out U)² = 1`.
   - `quantum_strict_b2_r3_eq_tilted_not_gie_of_unitaryDressed_T` and
     `quantum_strict_b2_r3_eq_tilted_not_gie_of_pureBus_T`: literal GIE exclusions
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` with ZERO
     exit hypotheses.

3. **Section 3 — UNCONDITIONAL CLOSURE #2: Scalar-Sign `[T², I ⊗ Z_out] = 0` Exclusion
   (ZERO exit hypotheses!):**
   - `false_of_eq_tilted_scalarSign_tSq_comm_Zout`: whenever `reachedOrderReflection ctx =
     c • (1 ⊗ₖ diag(f))` (`c ≠ 0`) and `Commute (ctx.T * ctx.T) (outputOrderSign Prod.fst)`,
     conjugating by `ctx.T` yields `ctx.Tᴴ * (1 ⊗ₖ diag(f)) * ctx.T = c⁻¹ • outputOrderSign Prod.fst`,
     putting `orderProj 0` into `span_ℂ{D_k(T)}` and contradicting Section 1 (`False`).
   - `quantum_strict_b2_r3_eq_tilted_not_gie_of_scalarSign_tSq_comm_Zout`: literal GIE exclusion
     with ZERO exit hypotheses.

4. **Section 4 — Exact Bidirectional `8 × 8` Skew-Hermitian PSD Lift Equivalence at `ω`
   (Including Singular `A, D`!) & Packet-Gram Consumer Return:**
   - `realSlope_pencil_posSemidef_iff_exists_skewLift`: for ANY finite index type `α` and ANY
     Hermitian matrices `A, B, D : CMatrix α α` (including singular `A` and `D`!), proves BOTH
     directions unconditionally:
     `(∀ a b : ℝ, (((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • B + ((b * b : ℝ) : ℂ) • D).PosSemidef)`
     `↔ ∃ S : CMatrix α α, Sᴴ = -S ∧ (Matrix.fromBlocks A (B + S) (B - S) D).PosSemidef`.
     The converse uses closedness of the bounded-trace lift cone `K` (compactness of
     `Metric.closedBall` in finite dimension), `geometric_hahn_banach_point_closed`, explicit
     dual extraction `(U, V, W)`, positive-definite regularization `U_ε = U + ε • 1`, and
     spectral Schur decomposition.
   - `shiftedEdgePencil_posSemidef_iff_exists_skewLift` and
     `quantum_strict_b2_r3_eq_tilted_packetGram_not_gie`: exact wiring into
     `HeadlineShadowGQuantumB2R3EqTiltedNonPureClose.quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin`
     at literal `η = 11/1000` (unconditional `PureChoiA` + skew-lift non-`PureChoiA` consumer).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical Topology
open scoped Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedPacketGram

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private small_component_vertices from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private terminalPT_isHermitian from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open private edgeCouplingPT_isHermitian from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeGram

private abbrev Bus (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path

/-! ## Section 1: Reusable Strict-Phase Rank-Contradiction Engine -/

section RankContradiction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
private theorem orderProj_zero_isHermitian :
    (orderProj (B := B) 0).IsHermitian := by
  rw [Matrix.IsHermitian, orderProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hi : i.1 = 0 <;> simp [hi]

/-- **Reusable Strict-Phase Rank Contradiction:**
In any strict-phase `QuantumContext B` (with nonzero zero-diagonal kernel generator `H`),
`orderProj 0` CANNOT lie in the complex linear span of the terminal population effects
`{compressedEffect ctx.ω.matrix ctx.T k | k : Bus B}`.
Taking the Hermitian part reduces complex coefficients to `ℝ`, directly contradicting `NAT-1`
from `quantum_shadow_dichotomy`. -/
theorem false_of_orderProj0_in_terminalPopSpan
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (α : Bus B → ℂ)
    (hSpan : orderProj (B := B) 0 = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k) :
    False := by
  have hStrict : ¬ IsDiagonalB1 ctx := by
    intro hB1
    obtain ⟨k, i, j, hij, he⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
    exact he ((isDiagonalB1_iff_effects_diag ctx).mp hB1 k i j hij)
  rcases quantum_shadow_dichotomy ctx with hB1 | ⟨_, _, _, _, _, _, hInd⟩
  · exact hStrict hB1
  · let E := compressedEffect ctx.ω.matrix ctx.T
    let P := orderProj (B := B) 0
    have hE_herm : ∀ k, (E k)ᴴ = E k := fun k =>
      (compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian ctx.T k).eq
    have hP_herm : Pᴴ = P := orderProj_zero_isHermitian.eq
    have hSpanConj : P = ∑ k : Bus B, star (α k) • E k := by
      calc
        P = Pᴴ := hP_herm.symm
        _ = (∑ k : Bus B, α k • E k)ᴴ := congrArg Matrix.conjTranspose hSpan
        _ = ∑ k : Bus B, (α k • E k)ᴴ := by rw [Matrix.conjTranspose_sum]
        _ = ∑ k : Bus B, star (α k) • E k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_smul, hE_herm k]
    have hRealSpan : P = ∑ k : Bus B, ((α k).re : ℝ) • E k := by
      ext i j
      have h1 := congrFun (congrFun hSpan i) j
      have h2 := congrFun (congrFun hSpanConj i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul] at h1 h2 ⊢
      have hAdd : (2 : ℂ) * P i j = ∑ k : Bus B, (α k + star (α k)) * E k i j := by
        calc
          (2 : ℂ) * P i j = P i j + P i j := by ring
          _ = (∑ k : Bus B, α k * E k i j) + (∑ k : Bus B, star (α k) * E k i j) := by
            rw [← h1, ← h2]
          _ = ∑ k : Bus B, (α k + star (α k)) * E k i j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
      have hRe : ∀ z : ℂ, z + star z = (2 : ℂ) * (z.re : ℂ) := by
        intro z
        apply Complex.ext
        · simp; ring
        · simp
      simp_rw [hRe, mul_assoc, ← Finset.mul_sum] at hAdd
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hAdd
    let coeff : Option (Bus B) → ℝ := Option.elim' (-1 : ℝ) (fun k => (α k).re)
    have hZero : ∑ o : Option (Bus B), coeff o • Option.elim' P E o = 0 := by
      rw [Fintype.sum_option]
      change (-1 : ℝ) • P + ∑ k : Bus B, (α k).re • E k = 0
      rw [← hRealSpan, neg_smul, one_smul, neg_add_cancel]
    have hNone := Fintype.linearIndependent_iff.mp hInd coeff hZero none
    change (-1 : ℝ) = 0 at hNone
    norm_num at hNone

end RankContradiction

/-! ## Section 2: UNCONDITIONAL CLOSURE #1 — Pure-Bus & Unitary-Dressed `T = V ⊗ₖ U` Exclusion -/

section UnitaryDressedNoGo

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- For ANY unitary-dressed product operator `V ⊗ₖ U` (`Vᴴ * V = 1`), the compressed population
effect at `k` equals `Uᴴ * E_{kk} * U`, completely independent of the matter state `ω`
(faithful or singular). -/
theorem compressedEffect_kronecker_unitary
    (ω : Density Path)
    (V : Matter) (hV : Vᴴ * V = 1)
    (U : CMatrix (Bus B) (Bus B)) (k : Bus B) :
    compressedEffect ω.matrix (V ⊗ₖ U) k =
      Uᴴ * Matrix.single k k (1 : ℂ) * U := by
  have hConj :
      (V ⊗ₖ U)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * (V ⊗ₖ U) =
        (1 : Matter) ⊗ₖ (Uᴴ * Matrix.single k k (1 : ℂ) * U) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hV]
  ext a b
  simp only [compressedEffect, hConj, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hRow : ∀ p : Path,
      (∑ q : Path, ω.matrix p q * ((if q = p then (1 : ℂ) else 0) *
        (Uᴴ * Matrix.single k k (1 : ℂ) * U) a b)) =
        ω.matrix p p * (Uᴴ * Matrix.single k k (1 : ℂ) * U) a b := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · simp
  simp_rw [hRow, ← Finset.sum_mul]
  have hTr : (∑ p : Path, ω.matrix p p) = 1 := ω.trace_one
  rw [hTr, one_mul]

omit [Nonempty B] in
private theorem rankOne_conj_entry (U : CMatrix (Bus B) (Bus B)) (k a b : Bus B) :
    (Uᴴ * Matrix.single k k (1 : ℂ) * U) a b = star (U k a) * U k b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk; simp [Ne.symm hrk]
    · simp
  · intro r _ hrk
    rw [Finset.sum_eq_zero fun s _ => by simp [Ne.symm hrk], zero_mul]
  · simp

omit [Nonempty B] in
private theorem matching_deg_le_one
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    {u v x : Bus B} (huv : H u v ≠ 0) (hux : H u x ≠ 0) :
    x = v := by
  have huv_ne : u ≠ v := fun e => huv (e ▸ hDiag u)
  have hux_ne : u ≠ x := fun e => hux (e ▸ hDiag u)
  let c : GraphComp H hH := compOf H hH u
  have hu_mem : u ∈ compSet H hH c := by simp [compSet, c]
  have hv_mem : v ∈ compSet H hH c := by
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, c, compOf]
    exact Quotient.sound (Relation.ReflTransGen.single (graphAdj_symm H hH ⟨huv_ne, huv⟩))
  have hx_mem : x ∈ compSet H hH c := by
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, c, compOf]
    exact Quotient.sound (Relation.ReflTransGen.single (graphAdj_symm H hH ⟨hux_ne, hux⟩))
  rcases small_component_vertices H hH c (hSmall c) with ⟨a, ha⟩ | ⟨a, b, _, _, hab⟩
  · rw [ha] at hu_mem hv_mem
    have h1 : u = a := Finset.mem_singleton.mp hu_mem
    have h2 : v = a := Finset.mem_singleton.mp hv_mem
    exact (huv_ne (h1.trans h2.symm)).elim
  · rw [hab] at hu_mem hv_mem hx_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem hx_mem
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl <;> rcases hx_mem with rfl | rfl
    all_goals first | rfl | exact (huv_ne rfl).elim | exact (hux_ne rfl).elim

/-- **UNCONDITIONAL CLOSURE #1 (Core Context Level — ZERO Exit Hypotheses!):**
No strict-phase matching `QuantumContext B` (arbitrary finite nonempty `B`, faithful OR
singular `ω`) can realize its terminal unitary as a unitary-dressed product `ctx.T = V ⊗ₖ U`
(`V` matter unitary, `U` bus unitary) alongside a reached comparison
`reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ 1) = A ⊗ₖ Matrix.diagonal f` whose sign
`f : Bus B → ℂ` (`f i = ±1`) is constant on every phase edge of `H`. -/
theorem false_of_eq_tilted_unitaryDressed_T
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (V : Matter) (hV : Vᴴ * V = 1)
    (U : CMatrix (Bus B) (Bus B)) (hU : Uᴴ * U = 1)
    (hT_kron : ctx.T = V ⊗ₖ U)
    (A : Matter) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hEdgeSign : ∀ i j, H i j ≠ 0 → f i = f j)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f) :
    False := by
  have hVR : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  -- Step 1: Explicit rank-1 formulas for terminal effects of `T` and `Tᴴ ∈ ctx.G`.
  have hEffT : ∀ k : Bus B,
      compressedEffect ctx.ω.matrix ctx.T k = Uᴴ * Matrix.single k k (1 : ℂ) * U := by
    intro k
    rw [hT_kron]
    exact compressedEffect_kronecker_unitary ctx.ω V hV U k
  have hTadj_kron : ctx.Tᴴ = Vᴴ ⊗ₖ Uᴴ := by
    rw [hT_kron, Matrix.conjTranspose_kronecker]
  have hEffTadj : ∀ k : Bus B,
      compressedEffect ctx.ω.matrix ctx.Tᴴ k = U * Matrix.single k k (1 : ℂ) * Uᴴ := by
    intro k
    rw [hTadj_kron]
    have hVadj : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hVR
    simpa only [Matrix.conjTranspose_conjTranspose] using
      compressedEffect_kronecker_unitary ctx.ω Vᴴ hVadj Uᴴ k
  -- Step 2: Annihilation of off-phase matrix units by both `T` and `Tᴴ`.
  have hOffT : ∀ k i j : Bus B, i ≠ j → H i j = 0 → star (U k i) * U k j = 0 := by
    intro k i j hij hHij
    let X : CMatrix (Bus B) (Bus B) := Matrix.single j i (1 : ℂ)
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [hKer]
      refine ⟨fun r => ?_, ?_⟩
      · by_cases hjr : j = r
        · subst hjr; simp [X, hij]
        · simp [X, hjr]
      · simpa [X, Matrix.trace_mul_single] using hHij
    have hZero := (ctx.hAnn ctx.T ctx.hT_mem X hX).2 k
    rw [hEffT k] at hZero
    simpa [X, Matrix.trace_mul_single, rankOne_conj_entry] using hZero
  have hOffTadj : ∀ k i j : Bus B, i ≠ j → H i j = 0 → U i k * star (U j k) = 0 := by
    intro k i j hij hHij
    let X : CMatrix (Bus B) (Bus B) := Matrix.single j i (1 : ℂ)
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [hKer]
      refine ⟨fun r => ?_, ?_⟩
      · by_cases hjr : j = r
        · subst hjr; simp [X, hij]
        · simp [X, hjr]
      · simpa [X, Matrix.trace_mul_single] using hHij
    have hZero := (ctx.hAnn ctx.Tᴴ (ctx.hG_adj ctx.T ctx.hT_mem) X hX).2 k
    rw [hEffTadj k] at hZero
    have hEnt : (U * Matrix.single k k (1 : ℂ) * Uᴴ) i j = U i k * star (U j k) := by
      have := rankOne_conj_entry Uᴴ k i j
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply,
        star_star, mul_comm] using this
    simpa [X, Matrix.trace_mul_single, hEnt] using hZero
  -- Step 3: Existence of a mixed entry `(k₀, u, v)` and uniqueness of the matching edge `{u, v}`.
  obtain ⟨k₀, u, v, huv_ne, hNz⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
  rw [hEffT k₀, rankOne_conj_entry] at hNz
  have hUk0u : U k₀ u ≠ 0 := fun h => hNz (by simp [h])
  have hUk0v : U k₀ v ≠ 0 := fun h => hNz (by simp [h])
  have hHuv : H u v ≠ 0 := by
    intro h0
    exact hNz (hOffT k₀ u v huv_ne h0)
  have hHvu : H v u ≠ 0 := by
    intro h0
    have hEq := congrFun (congrFun hH.eq u) v
    rw [Matrix.conjTranspose_apply, h0, star_zero] at hEq
    exact hHuv hEq.symm
  -- Every nonzero entry of `H` must be `(u, v)` or `(v, u)`!
  have hUniqueEdge : ∀ x y : Bus B, H x y ≠ 0 → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y hHxy
    have hxy_ne : x ≠ y := fun e => hHxy (e ▸ hDiag x)
    let X : CMatrix (Bus B) (Bus B) :=
      H x y • Matrix.single v u (1 : ℂ) - H u v • Matrix.single y x (1 : ℂ)
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [hKer]
      refine ⟨fun r => ?_, ?_⟩
      · have h1 : (Matrix.single v u (1 : ℂ)) r r = 0 := by
          by_cases hvr : v = r
          · subst hvr; simp [huv_ne]
          · simp [hvr]
        have h2 : (Matrix.single y x (1 : ℂ)) r r = 0 := by
          by_cases hyr : y = r
          · subst hyr; simp [hxy_ne]
          · simp [hyr]
        simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, h2, mul_zero, sub_zero]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, op_smul_eq_mul, mul_one]
        ring
    have hZero := (ctx.hAnn ctx.T ctx.hT_mem X hX).2 k₀
    rw [hEffT k₀] at hZero
    simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_single, smul_eq_mul, op_smul_eq_mul, mul_one, rankOne_conj_entry] at hZero
    have hNzxy : star (U k₀ x) * U k₀ y ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at hZero
      exact mul_ne_zero hHxy hNz hZero
    have hUk0x : U k₀ x ≠ 0 := fun h => hNzxy (by simp [h])
    have hUk0y : U k₀ y ≠ 0 := fun h => hNzxy (by simp [h])
    have hx_mem : x = u ∨ x = v := by
      by_contra hNot
      push_neg at hNot
      have hHux : H u x = 0 := by
        by_contra hne
        exact hNot.2 (matching_deg_le_one H hH hDiag hSmall hHuv hne)
      have h0 := hOffT k₀ u x hNot.1.symm hHux
      exact mul_ne_zero (star_ne_zero.mpr hUk0u) hUk0x h0
    have hy_mem : y = u ∨ y = v := by
      by_contra hNot
      push_neg at hNot
      have hHuy : H u y = 0 := by
        by_contra hne
        exact hNot.2 (matching_deg_le_one H hH hDiag hSmall hHuv hne)
      have h0 := hOffT k₀ u y hNot.1.symm hHuy
      exact mul_ne_zero (star_ne_zero.mpr hUk0u) hUk0y h0
    rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
    · exact (hxy_ne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hxy_ne rfl).elim
  -- Step 4: Column orthogonality + `Tᴴ ∈ ctx.G` forces `{k₀, k₁} = {u, v}` and `U` block-diagonal on `{u, v}`!
  have hOrth : ∑ k : Bus B, star (U k u) * U k v = 0 := by
    have h1 := congrFun (congrFun hU u) v
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, huv_ne,
      ite_false] using h1
  have hExists_k1 : ∃ k₁ : Bus B, k₁ ≠ k₀ ∧ star (U k₁ u) * U k₁ v ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    rw [Finset.sum_eq_single k₀] at hOrth
    · exact hNz hOrth
    · intro k _ hk; exact hAll k hk
    · simp
  obtain ⟨k₁, hk1_ne, hNz1⟩ := hExists_k1
  have hUk1u : U k₁ u ≠ 0 := fun h => hNz1 (by simp [h])
  have hHk0k1 : H k₀ k₁ ≠ 0 := by
    intro h0
    exact mul_ne_zero hUk0u (star_ne_zero.mpr hUk1u) (hOffTadj u k₀ k₁ hk1_ne.symm h0)
  have hk0_mem : k₀ = u ∨ k₀ = v := by
    rcases hUniqueEdge k₀ k₁ hHk0k1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Columns `u` and `v` vanish outside `{u, v}`!
  have hColU_zero : ∀ k : Bus B, k ≠ u → k ≠ v → U k u = 0 := by
    intro k hku hkv
    by_contra hne
    have hkk0 : k ≠ k₀ := by
      rcases hk0_mem with rfl | rfl
      · exact hku
      · exact hkv
    have hHkk0 : H k k₀ = 0 := by
      by_contra hHne
      rcases hUniqueEdge k k₀ hHne with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hku rfl
      · exact hkv rfl
    exact mul_ne_zero hne (star_ne_zero.mpr hUk0u) (hOffTadj u k k₀ hkk0 hHkk0)
  have hColV_zero : ∀ k : Bus B, k ≠ u → k ≠ v → U k v = 0 := by
    intro k hku hkv
    by_contra hne
    have hkk0 : k ≠ k₀ := by
      rcases hk0_mem with rfl | rfl
      · exact hku
      · exact hkv
    have hHkk0 : H k k₀ = 0 := by
      by_contra hHne
      rcases hUniqueEdge k k₀ hHne with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hku rfl
      · exact hkv rfl
    exact mul_ne_zero hne (star_ne_zero.mpr hUk0v) (hOffTadj v k k₀ hkk0 hHkk0)
  -- Rows `u` and `v` vanish outside `{u, v}`!
  have hRowU_zero : ∀ m : Bus B, m ≠ u → m ≠ v → U u m = 0 := by
    intro m hmu hmv
    have hUuu_or_Uuv : U u u ≠ 0 ∨ U u v ≠ 0 := by
      rcases hk0_mem with rfl | rfl
      · exact Or.inl hUk0u
      · have hEq : k₁ = u := by
          rcases hUniqueEdge k₀ k₁ hHk0k1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (huv_ne h1.symm).elim
          · exact h2
        subst hEq
        exact Or.inl hUk1u
    by_contra hne
    rcases hUuu_or_Uuv with hUuu | hUuv
    · have hHum : H u m = 0 := by
        by_contra hHne
        rcases hUniqueEdge u m hHne with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hmv rfl
        · exact huv_ne h1
      exact mul_ne_zero (star_ne_zero.mpr hUuu) hne (hOffT u u m hmu.symm hHum)
    · have hHvm : H v m = 0 := by
        by_contra hHne
        rcases hUniqueEdge v m hHne with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact huv_ne h1.symm
        · exact hmu rfl
      exact mul_ne_zero (star_ne_zero.mpr hUuv) hne (hOffT u v m hmv.symm hHvm)
  have hRowV_zero : ∀ m : Bus B, m ≠ u → m ≠ v → U v m = 0 := by
    intro m hmu hmv
    have hUvu_or_Uvv : U v u ≠ 0 ∨ U v v ≠ 0 := by
      rcases hk0_mem with rfl | rfl
      · have hEq : k₁ = v := by
          rcases hUniqueEdge k₀ k₁ hHk0k1 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact (huv_ne h1).elim
        subst hEq
        exact Or.inl hUk1u
      · exact Or.inl hUk0u
    by_contra hne
    rcases hUvu_or_Uvv with hUvu | hUvv
    · have hHum : H u m = 0 := by
        by_contra hHne
        rcases hUniqueEdge u m hHne with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hmv rfl
        · exact huv_ne h1
      exact mul_ne_zero (star_ne_zero.mpr hUvu) hne (hOffT v u m hmu.symm hHum)
    · have hHvm : H v m = 0 := by
        by_contra hHne
        rcases hUniqueEdge v m hHne with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact huv_ne h1.symm
        · exact hmu rfl
      exact mul_ne_zero (star_ne_zero.mpr hUvv) hne (hOffT v v m hmv.symm hHvm)
  -- Step 5 vs Step 6: Split on whether the unique matching edge `{u, v}` is same-order or cross-order!
  by_cases hSame : u.1 = v.1
  · -- Step 5 (Same-order `u.1 = v.1`): `orderProj 0 ∈ span_ℂ{compressedEffect ctx.ω.matrix ctx.T k}`!
    -- For every `k ∉ {u, v}`, row `k` has at most one nonzero entry (monomial outside `{u, v}`),
    -- so `Uᴴ E_{kk} U` is diagonal with a single `1` on some `m_k ∉ {u, v}`!
    have hRowOutside_unique : ∀ k : Bus B, k ≠ u → k ≠ v →
        ∃ m : Bus B, (∀ j : Bus B, j ≠ m → U k j = 0) ∧ star (U k m) * U k m = 1 := by
      intro k hku hkv
      have hNorm : ∑ m : Bus B, U k m * star (U k m) = 1 := by
        have h1 := congrFun (congrFun hUR k) k
        simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] using h1
      have hExists : ∃ m : Bus B, U k m ≠ 0 := by
        by_contra hAll
        push_neg at hAll
        have : (∑ m : Bus B, U k m * star (U k m)) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [hAll m]
        rw [this] at hNorm
        exact zero_ne_one hNorm
      obtain ⟨m, hm⟩ := hExists
      have hmu : m ≠ u := fun e => hm (e ▸ hColU_zero k hku hkv)
      have hmv : m ≠ v := fun e => hm (e ▸ hColV_zero k hku hkv)
      have hOther : ∀ j : Bus B, j ≠ m → U k j = 0 := by
        intro j hjm
        by_contra hj
        have hHmj : H m j = 0 := by
          by_contra hHne
          rcases hUniqueEdge m j hHne with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hmu rfl
          · exact hmv rfl
        exact mul_ne_zero (star_ne_zero.mpr hm) hj (hOffT k m j hjm.symm hHmj)
      refine ⟨m, hOther, ?_⟩
      rw [Finset.sum_eq_single m] at hNorm
      · simpa only [mul_comm] using hNorm
      · intro j _ hjm; simp [hOther j hjm]
      · simp
    -- Define the exact indicator coefficient `α k ∈ {0, 1}` so `∑ k, α k • D_k(T) = orderProj 0`!
    let α : Bus B → ℂ := fun k =>
      if k = u ∨ k = v then
        if u.1 = 0 then 1 else 0
      else
        if ∃ m : Bus B, U k m ≠ 0 ∧ m.1 = 0 then 1 else 0
    have hSpan : orderProj (B := B) 0 = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k := by
      ext a b
      simp_rw [hEffT]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne_conj_entry,
        orderProj, Matrix.diagonal_apply]
      by_cases ha : a = u ∨ a = v
      · -- `a ∈ {u, v}`: only `k = u` and `k = v` can have `U k a ≠ 0`!
        have hOut : ∀ k : Bus B, k ≠ u → k ≠ v → α k * (star (U k a) * U k b) = 0 := by
          intro k hku hkv
          rcases ha with rfl | rfl
          · simp [hColU_zero k hku hkv]
          · simp [hColV_zero k hku hkv]
        have hSumUV :
            (∑ k : Bus B, α k * (star (U k a) * U k b)) =
              (if u.1 = 0 then (1 : ℂ) else 0) * (∑ k : Bus B, star (U k a) * U k b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hku : k = u
          · subst hku; simp [α]
          · by_cases hkv : k = v
            · subst hkv; simp [α]
            · rw [hOut k hku hkv]
              rcases ha with rfl | rfl
              · simp [hColU_zero k hku hkv]
              · simp [hColV_zero k hku hkv]
        rw [hSumUV]
        have hUnitAB : (∑ k : Bus B, star (U k a) * U k b) = if a = b then (1 : ℂ) else 0 := by
          have h1 := congrFun (congrFun hU a) b
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
        rw [hUnitAB]
        have ha1 : a.1 = u.1 := by
          rcases ha with rfl | rfl
          · rfl
          · exact hSame.symm
        by_cases hab : a = b
        · subst hab; simp [ha1]
        · simp [hab]
      · -- `a ∉ {u, v}`: only `k ∉ {u, v}` can have `U k a ≠ 0`, and each such row has unique support!
        push_neg at ha
        have hTerm : ∀ k : Bus B,
            α k * (star (U k a) * U k b) =
              (if a.1 = 0 then (1 : ℂ) else 0) * (star (U k a) * U k b) := by
          intro k
          by_cases hku : k = u
          · subst hku; simp [hRowU_zero a ha.1 ha.2]
          · by_cases hkv : k = v
            · subst hkv; simp [hRowV_zero a ha.1 ha.2]
            · by_cases hUka : U k a = 0
              · simp [hUka]
              · obtain ⟨m, hOther, _⟩ := hRowOutside_unique k hku hkv
                have ham : a = m := by
                  by_contra hne
                  exact hUka (hOther a hne)
                subst ham
                have hCond : (∃ m' : Bus B, U k m' ≠ 0 ∧ m'.1 = 0) ↔ a.1 = 0 := by
                  constructor
                  · rintro ⟨m', hm', hm0⟩
                    have : m' = a := by
                      by_contra hne
                      exact hm' (hOther m' hne)
                    rwa [← this]
                  · intro ha0
                    exact ⟨a, hUka, ha0⟩
                have hAlpha : α k = if a.1 = 0 then (1 : ℂ) else 0 := by
                  dsimp only [α]
                  rw [if_neg (not_or.mpr ⟨hku, hkv⟩)]
                  by_cases ha0 : a.1 = 0
                  · rw [if_pos (hCond.mpr ha0), if_pos ha0]
                  · rw [if_neg (fun h => ha0 (hCond.mp h)), if_neg ha0]
                rw [hAlpha]
        simp_rw [hTerm, ← Finset.mul_sum]
        have hUnitAB : (∑ k : Bus B, star (U k a) * U k b) = if a = b then (1 : ℂ) else 0 := by
          have h1 := congrFun (congrFun hU a) b
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
        rw [hUnitAB]
        by_cases hab : a = b <;> simp [hab]
    exact false_of_orderProj0_in_terminalPopSpan ctx H hDiag hNe hKer α hSpan
  · -- Step 6 (Cross-order `u.1 ≠ v.1`): `Uᴴ * Z_bus * U = A.trace • diag(f)` gives `2 * A.trace * f u = 0`!
    let z : Bus B → ℂ := fun k => if k.1 = 0 then 1 else -1
    let Zbus : CMatrix (Bus B) (Bus B) := Matrix.diagonal z
    have hOutSign : outputOrderSign (Prod.fst : Bus B → Qubit) = (1 : Matter) ⊗ₖ Zbus := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [outputOrderSign, Zbus, z, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2 <;> simp [hp, hm]
    have hRefl : reachedOrderReflection ctx = (1 : Matter) ⊗ₖ (Uᴴ * Zbus * U) := by
      rw [reachedOrderReflection, hT_kron, hOutSign, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV]
    rw [hRefl, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at hWeighted
    -- Trace out the matter factor using `ctx.ω.trace_one`!
    have hBusEq : Uᴴ * Zbus * U = A.trace • Matrix.diagonal f := by
      ext i j
      have hSum : (∑ p : Path, (ctx.ω.matrix ⊗ₖ (Uᴴ * Zbus * U)) (p, i) (p, j)) =
          ∑ p : Path, (A ⊗ₖ Matrix.diagonal f) (p, i) (p, j) :=
        Finset.sum_congr rfl fun p _ => congrFun (congrFun hWeighted (p, i)) (p, j)
      simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul] at hSum
      have hTr : (∑ p : Path, ctx.ω.matrix p p) = 1 := ctx.ω.trace_one
      rw [hTr, one_mul] at hSum
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply] using hSum
    -- Evaluate the trace on `{u, v}`!
    have hDiagEntry : ∀ x : Bus B,
        (Uᴴ * Zbus * U) x x = ∑ k : Bus B, star (U k x) * U k x * z k := by
      intro x
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Zbus, Matrix.diagonal_apply]
      have hIn : ∀ k : Bus B,
          (∑ r : Bus B, star (U r x) * (if r = k then z r else 0)) * U k x =
            star (U k x) * U k x * z k := by
        intro k
        rw [Finset.sum_eq_single k]
        · simp only [ite_true]; ring
        · intro r _ hrk; simp [hrk]
        · simp
      simp_rw [hIn]
    have hRowSumU : U u u * star (U u u) + U u v * star (U u v) = 1 := by
      have h1 := congrFun (congrFun hUR u) u
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h1
      rw [← h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩)]
      have hRest : ∑ m ∈ (Finset.univ.erase u).erase v, U u m * star (U u m) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hmv := (Finset.mem_erase.mp hm).1
          have hmu := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [hRowU_zero m hmu hmv]
      rw [hRest, add_zero]
    have hRowSumV : U v u * star (U v u) + U v v * star (U v v) = 1 := by
      have h1 := congrFun (congrFun hUR v) v
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h1
      rw [← h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩)]
      have hRest : ∑ m ∈ (Finset.univ.erase u).erase v, U v m * star (U v m) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hmv := (Finset.mem_erase.mp hm).1
          have hmu := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [hRowV_zero m hmu hmv]
      rw [hRest, add_zero]
    have hLHS_sum : (Uᴴ * Zbus * U) u u + (Uᴴ * Zbus * U) v v = z u + z v := by
      rw [hDiagEntry u, hDiagEntry v, ← Finset.sum_add_distrib]
      have hTerm : ∀ k : Bus B,
          star (U k u) * U k u * z k + star (U k v) * U k v * z k =
            if k = u then z u else if k = v then z v else 0 := by
        intro k
        by_cases hku : k = u
        · rw [hku, if_pos rfl]
          calc
            star (U u u) * U u u * z u + star (U u v) * U u v * z u
                = (U u u * star (U u u) + U u v * star (U u v)) * z u := by ring
            _ = 1 * z u := by rw [hRowSumU]
            _ = z u := one_mul _
        · by_cases hkv : k = v
          · rw [hkv, if_neg huv_ne.symm, if_pos rfl]
            calc
              star (U v u) * U v u * z v + star (U v v) * U v v * z v
                  = (U v u * star (U v u) + U v v * star (U v v)) * z v := by ring
              _ = 1 * z v := by rw [hRowSumV]
              _ = z v := one_mul _
          · simp [hku, hkv, hColU_zero k hku hkv, hColV_zero k hku hkv]
      simp_rw [hTerm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩)]
      simp only [ite_true, huv_ne.symm, ite_false]
      have hRest : ∑ x ∈ (Finset.univ.erase u).erase v,
          (if x = u then z u else if x = v then z v else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hxv := (Finset.mem_erase.mp hx).1
          have hxu := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxu, hxv]
      rw [hRest, add_zero]
    have hZ_zero : z u + z v = 0 := by
      rcases u with ⟨au, bu⟩
      rcases v with ⟨av, bv⟩
      change au ≠ av at hSame
      fin_cases au <;> fin_cases av
      · exact (hSame rfl).elim
      · simp [z]
      · simp [z]
      · exact (hSame rfl).elim
    have hRHS_sum : (Uᴴ * Zbus * U) u u + (Uᴴ * Zbus * U) v v = (2 : ℂ) * (A.trace * f u) := by
      rw [hBusEq]
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, hEdgeSign u v hHuv]
      ring
    have hProdZero : A.trace * f u = 0 := by
      have h2 : (2 : ℂ) * (A.trace * f u) = 0 := by
        rw [← hRHS_sum, hLHS_sum, hZ_zero]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hFu_ne : f u ≠ 0 := by
      rcases hf u with h1 | h1 <;> simp [h1]
    have hAtr_zero : A.trace = 0 := (mul_eq_zero.mp hProdZero).resolve_right hFu_ne
    -- Hence `Uᴴ * Zbus * U = 0`, contradicting `(Uᴴ * Zbus * U)² = 1`!
    have hZeroMat : Uᴴ * Zbus * U = 0 := by
      rw [hBusEq, hAtr_zero, zero_smul]
    have hZbusSq : Zbus * Zbus = 1 := by
      rw [show Zbus = Matrix.diagonal z from rfl, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext k
      by_cases hk : k.1 = 0 <;> simp [z, hk]
    have hSqOne : (Uᴴ * Zbus * U) * (Uᴴ * Zbus * U) = 1 := by
      calc
        (Uᴴ * Zbus * U) * (Uᴴ * Zbus * U)
            = Uᴴ * (Zbus * ((U * Uᴴ) * Zbus)) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Zbus * Zbus) * U := by rw [hUR, Matrix.one_mul]
        _ = Uᴴ * U := by rw [hZbusSq, Matrix.mul_one]
        _ = 1 := hU
    rw [hZeroMat, Matrix.zero_mul] at hSqOne
    have h10 := congrFun (congrFun hSqOne u) u
    simp only [Matrix.zero_apply, Matrix.one_apply, ite_true] at h10
    exact zero_ne_one h10

/-- Pure-bus specialization (`V = 1`) of `false_of_eq_tilted_unitaryDressed_T`. -/
theorem false_of_eq_tilted_pureBus_T
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (U : CMatrix (Bus B) (Bus B)) (hU : Uᴴ * U = 1)
    (hT_pure : ctx.T = (1 : Matter) ⊗ₖ U)
    (A : Matter) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hEdgeSign : ∀ i j, H i j ≠ 0 → f i = f j)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f) :
    False :=
  false_of_eq_tilted_unitaryDressed_T ctx H hH hDiag hNe hKer hSmall
    (1 : Matter) (by simp) U hU hT_pure A f hf hEdgeSign hWeighted

/-- **UNCONDITIONAL CLOSURE #1 (`Model`-Level Literal `not_gie` — Unitary-Dressed `T = V ⊗ₖ U`,
ZERO Exit Hypotheses!):**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` unconditionally
for every `EquatorialTiltedMatchingContext` model whose terminal unitary factors as `V ⊗ₖ U`
(arbitrary finite nonempty bus `B`, faithful OR singular `ω`). -/
theorem quantum_strict_b2_r3_eq_tilted_not_gie_of_unitaryDressed_T
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ _h : EquatorialTiltedMatchingContext ctx,
          ∃ (V : Matter) (U : CMatrix (Bus (Fin rest)) (Bus (Fin rest))),
            Vᴴ * V = 1 ∧ Uᴴ * U = 1 ∧ ctx.T = V ⊗ₖ U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, hLayout, hω, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, V, U, hV, hU, hT_kron⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, hf, _, hK, hComm, hSq, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
  have hEdgeSign := strict_phase_reached_sign_constant_on_edges ctx h.H h.kernel f hf hConj
  exact (false_of_eq_tilted_unitaryDressed_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
    h.kernel h.small V hV U hU hT_kron (K * ctx.ω.matrix) f hf hEdgeSign hWeighted).elim

/-- **UNCONDITIONAL CLOSURE #1 (`Model`-Level Literal `not_gie` — Pure-Bus `T = 1 ⊗ₖ U`,
ZERO Exit Hypotheses!):** -/
theorem quantum_strict_b2_r3_eq_tilted_not_gie_of_pureBus_T
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ _h : EquatorialTiltedMatchingContext ctx,
          ∃ U : CMatrix (Bus (Fin rest)) (Bus (Fin rest)),
            Uᴴ * U = 1 ∧ ctx.T = (1 : Matter) ⊗ₖ U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_tilted_not_gie_of_unitaryDressed_T kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx hLayout hω hCirc
  obtain ⟨h, U, hU, hT_pure⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  exact ⟨h, (1 : Matter), U, by simp, hU, hT_pure⟩

end UnitaryDressedNoGo

/-! ## Section 3: UNCONDITIONAL CLOSURE #2 — Scalar-Sign `[T², I ⊗ Z_out] = 0` Exclusion -/

section ScalarSignTSqComm

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNCONDITIONAL CLOSURE #2 (Core Context Level — ZERO Exit Hypotheses!):**
In ANY strict-phase `QuantumContext B` (arbitrary finite nonempty `B`, faithful OR singular `ω`),
if the reached comparison has scalar-sign operator form
`reachedOrderReflection ctx = c • ((1 : Matter) ⊗ₖ Matrix.diagonal f)` (`c ≠ 0`) AND
`ctx.T * ctx.T` commutes with `outputOrderSign Prod.fst`, then
`ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal f) * ctx.T = c⁻¹ • outputOrderSign Prod.fst`,
which puts `orderProj 0` directly inside `span_ℂ{compressedEffect ctx.ω.matrix ctx.T k}`,
contradicting strict native rank `2|B| + 1` (`False`). -/
theorem false_of_eq_tilted_scalarSign_tSq_comm_Zout
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : ℂ) (hc : c ≠ 0) (f : Bus B → ℂ)
    (hScalar : reachedOrderReflection ctx = c • ((1 : Matter) ⊗ₖ Matrix.diagonal f))
    (hComm : Commute (ctx.T * ctx.T) (outputOrderSign (Prod.fst : Bus B → Qubit))) :
    False := by
  have hTU : ctx.Tᴴ * ctx.T = 1 := (ctx.hG_unit ctx.T ctx.hT_mem).1
  let Z_M := outputOrderSign (Prod.fst : Bus B → Qubit)
  -- Step 1: Conjugate `hScalar` by `ctx.T` using `[T², Z_M] = 0`.
  have hPull : ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal f) * ctx.T = c⁻¹ • Z_M := by
    have hStep :
        c • (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal f) * ctx.T) = Z_M := by
      calc
        c • (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal f) * ctx.T)
            = ctx.Tᴴ * (c • ((1 : Matter) ⊗ₖ Matrix.diagonal f)) * ctx.T := by
              simp
        _ = ctx.Tᴴ * (reachedOrderReflection ctx) * ctx.T := by rw [← hScalar]
        _ = (ctx.Tᴴ * ctx.Tᴴ) * (Z_M * (ctx.T * ctx.T)) := by
              simp only [reachedOrderReflection, Z_M, Matrix.mul_assoc]
        _ = (ctx.Tᴴ * ctx.Tᴴ) * ((ctx.T * ctx.T) * Z_M) := by rw [← hComm.eq]
        _ = (ctx.Tᴴ * (ctx.Tᴴ * ctx.T) * ctx.T) * Z_M := by simp only [Matrix.mul_assoc]
        _ = Z_M := by rw [hTU, Matrix.mul_one, hTU, Matrix.one_mul]
    calc
      ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal f) * ctx.T
          = c⁻¹ • (c • (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal f) * ctx.T)) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • Z_M := by rw [hStep]
  -- Step 2: Contract with `ctx.ω.matrix` to get `∑ k, f k • D_k(T) = c⁻¹ • Z_bus`.
  let Zbus : CMatrix (Bus B) (Bus B) := Matrix.diagonal fun k => if k.1 = 0 then (1 : ℂ) else -1
  have hDiagSum : Matrix.diagonal f = ∑ k : Bus B, f k • Matrix.single k k (1 : ℂ) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · simp
    · simp only [hij, ite_false]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  let Emat : Bus B → CMatrix (Whole (Bus B)) (Whole (Bus B)) :=
    fun k => ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T
  have hMat : ∑ k : Bus B, f k • Emat k = c⁻¹ • Z_M := by
    have hKron :
        (1 : Matter) ⊗ₖ (∑ k : Bus B, f k • Matrix.single k k (1 : ℂ)) =
          ∑ k : Bus B, f k • ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [← hPull, hDiagSum, hKron, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Emat]
  have hSumEff : ∑ k : Bus B, f k • compressedEffect ctx.ω.matrix ctx.T k = c⁻¹ • Zbus := by
    ext a b
    have hEntry :
        (∑ k : Bus B, f k • compressedEffect ctx.ω.matrix ctx.T k) a b =
          ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (c⁻¹ • Z_M) (q, a) (p, b) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, compressedEffect, smul_eq_mul]
      have hStep1 :
          (∑ k : Bus B, f k * ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * Emat k (q, a) (p, b)) =
            ∑ k : Bus B, ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (f k * Emat k (q, a) (p, b)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      change (∑ k : Bus B, f k * ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * Emat k (q, a) (p, b)) = _
      rw [hStep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hEq := congrFun (congrFun hMat (q, a)) (p, b)
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hEq
    rw [hEntry]
    have hZM_apply : ∀ p q : Path,
        (c⁻¹ • Z_M) (q, a) (p, b) = if q = p then (c⁻¹ • Zbus) a b else 0 := by
      intro p q
      simp only [Z_M, outputOrderSign, Zbus, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul, Prod.mk.injEq]
      by_cases hqp : q = p <;> by_cases hab : a = b <;> simp [hqp, hab]
    simp_rw [hZM_apply]
    have hRow : ∀ p : Path,
        (∑ q : Path, ctx.ω.matrix p q * (if q = p then (c⁻¹ • Zbus) a b else 0)) =
          ctx.ω.matrix p p * (c⁻¹ • Zbus) a b := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · simp
    simp_rw [hRow, ← Finset.sum_mul]
    have hTr : (∑ p : Path, ctx.ω.matrix p p) = 1 := ctx.ω.trace_one
    rw [hTr, one_mul]
  -- Step 3: Combine with `∑ k, D_k(T) = 1` and `2 • orderProj 0 = 1 + Zbus`!
  have hSumOne : ∑ k : Bus B, compressedEffect ctx.ω.matrix ctx.T k = 1 :=
    sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T hTU
  have hZbus_eq : (1 : CMatrix (Bus B) (Bus B)) + Zbus = (2 : ℂ) • orderProj (B := B) 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Zbus, orderProj, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.1 = 0
      · simp [hi]; ring
      · simp [hi]
    · simp [hij]
  let α : Bus B → ℂ := fun k => ((1 : ℂ) + c * f k) / 2
  have hSpan : orderProj (B := B) 0 = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k := by
    have hTwo : (2 : ℂ) • orderProj (B := B) 0 =
        ∑ k : Bus B, ((1 : ℂ) + c * f k) • compressedEffect ctx.ω.matrix ctx.T k := by
      rw [← hZbus_eq, ← hSumOne]
      have hCF : c • (c⁻¹ • Zbus) = Zbus := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [← hCF, ← hSumEff, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, add_smul, one_smul]
    calc
      orderProj (B := B) 0 = ((2 : ℂ)⁻¹) • ((2 : ℂ) • orderProj (B := B) 0) := by
        rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      _ = ((2 : ℂ)⁻¹) • ∑ k : Bus B, ((1 : ℂ) + c * f k) • compressedEffect ctx.ω.matrix ctx.T k := by
        rw [hTwo]
      _ = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
        congr 1
        simp [α, div_eq_inv_mul]
  exact false_of_orderProj0_in_terminalPopSpan ctx H hDiag hNe hKer α hSpan

/-- **UNCONDITIONAL CLOSURE #2 (`Model`-Level Literal `not_gie` — Scalar-Sign `[T², Z_out] = 0`,
ZERO Exit Hypotheses!):** -/
theorem quantum_strict_b2_r3_eq_tilted_not_gie_of_scalarSign_tSq_comm_Zout
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ _h : EquatorialTiltedMatchingContext ctx,
          ∃ (c : ℂ) (f : Bus (Fin rest) → ℂ),
            c ≠ 0 ∧
            reachedOrderReflection ctx = c • ((1 : Matter) ⊗ₖ Matrix.diagonal f) ∧
            Commute (ctx.T * ctx.T) (outputOrderSign (Prod.fst : Bus (Fin rest) → Qubit))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, hLayout, hω, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, c, f, hc, hScalar, hComm⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  exact (false_of_eq_tilted_scalarSign_tSq_comm_Zout ctx h.H h.diagonal_zero h.nonzero
    h.kernel c hc f hScalar hComm).elim

end ScalarSignTSqComm

/-! ## Section 4: Exact Bidirectional `8 × 8` Skew-Hermitian PSD Lift Equivalence at `ω`
    (Including Singular `A, D`!) & Packet-Gram Consumer Return -/

section SkewLiftEquivalence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Elementary real-quadrant positivity helper for `Matrix.PosSemidef` over `ℂ`. -/
private theorem complex_nonneg_of_re_nonneg_im_zero {z : ℂ} (hre : 0 ≤ z.re) (him : z.im = 0) :
    0 ≤ z := by
  rw [Complex.le_def]
  exact ⟨hre, him.symm⟩

private theorem posSemidef_of_hermitian_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.IsHermitian)
    (hRe : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ M.mulVec x).re) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM, fun x => complex_nonneg_of_re_nonneg_im_zero (hRe x) ?_⟩
  -- Direct proof of `(star x ⬝ᵥ M.mulVec x).im = 0` from `Mᴴ = M`:
  have hConj : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hMji : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j
    rw [hMji]
    ring
  have hIm := congrArg Complex.im hConj
  rw [Complex.star_def, Complex.conj_im] at hIm
  linarith

omit [DecidableEq α] in
/-- **Forward (`←`) Direction of the Skew-Hermitian Lift Equivalence:**
If `fromBlocks A (B + S) (B - S) D ⪰ 0` for some skew-Hermitian `S` (`Sᴴ = -S`), then the
real-slope homogeneous pencil `a² A + 2ab B + b² D` is PSD for ALL `a, b ∈ ℝ`. -/
theorem realSlope_pencil_posSemidef_of_exists_skewLift
    (A B D : CMatrix α α)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hD : D.IsHermitian)
    (hLift : ∃ S : CMatrix α α, Sᴴ = -S ∧ (Matrix.fromBlocks A (B + S) (B - S) D).PosSemidef) :
    ∀ a b : ℝ,
      (((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • B + ((b * b : ℝ) : ℂ) • D).PosSemidef := by
  obtain ⟨S, _, hPos⟩ := hLift
  intro a b
  have hHerm :
      (((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • B + ((b * b : ℝ) : ℂ) • D).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hA.eq, hB.eq, hD.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  let w : α ⊕ α → ℂ := Sum.elim ((a : ℂ) • v) ((b : ℂ) • v)
  have hQuad := hPos.dotProduct_mulVec_nonneg w
  have hEq :
      star w ⬝ᵥ (Matrix.fromBlocks A (B + S) (B - S) D).mulVec w =
        star v ⬝ᵥ ((((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • B +
          ((b * b : ℝ) : ℂ) • D).mulVec v) := by
    simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rwa [← hEq]

/-- Every `PosSemidef` matrix `X` has real nonnegative diagonal entries bounded by `(X.trace).re`
and every off-diagonal entry bounded in norm by `(X.trace).re`. -/
private theorem posSemidef_norm_le_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : CMatrix ι ι) (hX : X.PosSemidef) :
    0 ≤ (X.trace).re ∧ ∀ i j : ι, ‖X i j‖ ≤ (X.trace).re := by
  have hH : X.IsHermitian := hX.isHermitian
  have hDiag : ∀ i : ι, 0 ≤ (X i i).re ∧ (X i i).im = 0 := by
    intro i
    let e : ι → ℂ := fun k => if k = i then 1 else 0
    have h0 := hX.dotProduct_mulVec_nonneg e
    have hEval : star e ⬝ᵥ X.mulVec e = X i i := by
      simp only [dotProduct, Matrix.mulVec, e, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · simp
      · intro k _ hki; simp [hki]
      · simp
    rw [hEval, Complex.le_def] at h0
    exact ⟨h0.1, h0.2.symm⟩
  have hTrRe : (X.trace).re = ∑ i : ι, (X i i).re := by
    simp [Matrix.trace, Matrix.diag_apply]
  have hTrNonneg : 0 ≤ (X.trace).re := by
    rw [hTrRe]
    exact Finset.sum_nonneg fun i _ => (hDiag i).1
  refine ⟨hTrNonneg, fun i j => ?_⟩
  have hDiagLe : ∀ k : ι, (X k k).re ≤ (X.trace).re := by
    intro k
    rw [hTrRe]
    exact Finset.single_le_sum (fun r _ => (hDiag r).1) (Finset.mem_univ k)
  by_cases hij : i = j
  · subst hij
    have hNorm : ‖X i i‖ = (X i i).re := by
      have hReal : X i i = ((X i i).re : ℂ) := by
        apply Complex.ext
        · exact (Complex.ofReal_re _).symm
        · exact (hDiag i).2
      conv_lhs => rw [hReal]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hDiag i).1]
    rw [hNorm]
    exact hDiagLe i
  · -- `2×2` principal minor inequality: `‖X i j‖² ≤ (X i i).re * (X j j).re ≤ (X.trace).re²`!
    have hXji : X j i = star (X i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
    have hSqLe : Complex.normSq (X i j) ≤ (X i i).re * (X j j).re := by
      by_cases hXij : X i j = 0
      · simp [hXij, mul_nonneg (hDiag i).1 (hDiag j).1]
      · -- Evaluate `X.PosSemidef` on `a • e_i + b • (star (X i j) / ‖X i j‖) • e_j`
        -- Even simpler: evaluate on `a • e_i - (b : ℂ) * X j i • e_j`!
        have hQuad : ∀ a b : ℝ,
            0 ≤ a * a * (X i i).re + 2 * a * b * Complex.normSq (X i j) +
              b * b * (Complex.normSq (X i j) * (X j j).re) := by
          intro a b
          let v : ι → ℂ := fun k =>
            if k = i then (a : ℂ) else if k = j then (b : ℂ) * X j i else 0
          have h0 := (Complex.le_def.mp (hX.dotProduct_mulVec_nonneg v)).1
          have hVal :
              star v ⬝ᵥ X.mulVec v =
                ((a * a * (X i i).re + 2 * a * b * Complex.normSq (X i j) +
                  b * b * (Complex.normSq (X i j) * (X j j).re) : ℝ) : ℂ) := by
            have hSub : ∀ r : ι,
                star (v r) * (X.mulVec v r) =
                  if r = i then (a : ℂ) * (X i i * (a : ℂ) + X i j * ((b : ℂ) * X j i))
                  else if r = j then (b : ℂ) * star (X j i) * (X j i * (a : ℂ) + X j j * ((b : ℂ) * X j i))
                  else 0 := by
              intro r
              have hMV : X.mulVec v r = X r i * (a : ℂ) + X r j * ((b : ℂ) * X j i) := by
                simp only [Matrix.mulVec, dotProduct]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
                have hRest : ∑ k ∈ (Finset.univ.erase i).erase j, X r k * v k = 0 :=
                  Finset.sum_eq_zero fun k hk => by
                    have hkj := (Finset.mem_erase.mp hk).1
                    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                    simp [v, hki, hkj]
                rw [hRest, add_zero]
                simp [v, Ne.symm hij]
              rw [hMV]
              by_cases hri : r = i
              · subst hri; simp [v]
              · by_cases hrj : r = j
                · subst hrj; simp [v, hri, mul_comm]
                · simp [v, hri, hrj]
            simp only [dotProduct, Pi.star_apply]
            simp_rw [hSub]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
            have hRest : ∑ r ∈ (Finset.univ.erase i).erase j,
                (if r = i then (a : ℂ) * (X i i * (a : ℂ) + X i j * ((b : ℂ) * X j i))
                 else if r = j then (b : ℂ) * star (X j i) * (X j i * (a : ℂ) + X j j * ((b : ℂ) * X j i))
                 else 0) = 0 :=
              Finset.sum_eq_zero fun r hr => by
                have hrj := (Finset.mem_erase.mp hr).1
                have hri := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                simp [hri, hrj]
            rw [hRest, add_zero]
            simp only [ite_true, Ne.symm hij, ite_false, hXji, star_star]
            have hXii : X i i = ((X i i).re : ℂ) :=
              Complex.ext (Complex.ofReal_re _).symm (hDiag i).2
            have hXjj : X j j = ((X j j).re : ℂ) :=
              Complex.ext (Complex.ofReal_re _).symm (hDiag j).2
            have hNS : X i j * star (X i j) = (Complex.normSq (X i j) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj]
            conv_lhs => rw [hXii, hXjj]
            push_cast
            calc
              (a : ℂ) * ((X i i).re * (a : ℂ) + X i j * ((b : ℂ) * star (X i j))) +
                  (b : ℂ) * X i j * (star (X i j) * (a : ℂ) + (X j j).re * ((b : ℂ) * star (X i j)))
                  = (a : ℂ) * (a : ℂ) * (X i i).re +
                    2 * (a : ℂ) * (b : ℂ) * (X i j * star (X i j)) +
                    (b : ℂ) * (b : ℂ) * ((X i j * star (X i j)) * (X j j).re) := by ring
              _ = (a : ℂ) * (a : ℂ) * (X i i).re +
                    2 * (a : ℂ) * (b : ℂ) * (Complex.normSq (X i j) : ℂ) +
                    (b : ℂ) * (b : ℂ) * ((Complex.normSq (X i j) : ℂ) * (X j j).re) := by rw [hNS]
              _ = _ := by ring
          rw [hVal, Complex.ofReal_re] at h0
          exact h0
        have hNS_pos : 0 < Complex.normSq (X i j) := Complex.normSq_pos.mpr hXij
        by_cases hJ0 : (X j j).re = 0
        · have h := hQuad 1 (-( (X i i).re + 1 ) / (2 * Complex.normSq (X i j)))
          rw [hJ0, mul_zero, mul_zero, add_zero] at h
          have hSimpl : 1 * 1 * (X i i).re +
              2 * 1 * (-((X i i).re + 1) / (2 * Complex.normSq (X i j))) * Complex.normSq (X i j) = -1 := by
            field_simp [hNS_pos.ne']
            ring
          rw [hSimpl] at h
          linarith
        · have hJpos : 0 < (X j j).re := lt_of_le_of_ne (hDiag j).1 (Ne.symm hJ0)
          have h := hQuad (X j j).re (-1)
          have hFact : (X j j).re * (X j j).re * (X i i).re +
              2 * (X j j).re * (-1) * Complex.normSq (X i j) +
              (-1) * (-1) * (Complex.normSq (X i j) * (X j j).re) =
              (X j j).re * ((X i i).re * (X j j).re - Complex.normSq (X i j)) := by ring
          rw [hFact] at h
          have hDiff : 0 ≤ (X i i).re * (X j j).re - Complex.normSq (X i j) :=
            nonneg_of_mul_nonneg_right h hJpos
          linarith
    have hProdLe : (X i i).re * (X j j).re ≤ (X.trace).re * (X.trace).re :=
      mul_le_mul (hDiagLe i) (hDiagLe j) (hDiag j).1 hTrNonneg
    have hNormSq : ‖X i j‖ ^ 2 ≤ (X.trace).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, sq]
      exact hSqLe.trans hProdLe
    nlinarith [norm_nonneg (X i j)]

/-- Closedness of `Matrix.PosSemidef` under sequential limits. -/
private theorem isClosed_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsClosed { X : CMatrix ι ι | X.PosSemidef } := by
  rw [← isSeqClosed_iff_isClosed]
  intro u X hu hLim
  change X.PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hEntCont : ∀ r s : ι, Continuous (fun M : CMatrix ι ι => M r s) :=
    fun r s => (continuous_apply s).comp (continuous_apply r)
  refine ⟨?_, fun v => ?_⟩
  · -- Limit of Hermitian matrices is Hermitian
    rw [Matrix.IsHermitian]
    ext i j
    have hCont1 : Filter.Tendsto (fun n => star (u n j i)) Filter.atTop (nhds (star (X j i))) :=
      continuous_star.continuousAt.tendsto.comp ((hEntCont j i).continuousAt.tendsto.comp hLim)
    have hCont2 : Filter.Tendsto (fun n => u n i j) Filter.atTop (nhds (X i j)) :=
      (hEntCont i j).continuousAt.tendsto.comp hLim
    have hEq : ∀ n, star (u n j i) = u n i j := fun n => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hu n).isHermitian.eq i) j
    simp_rw [hEq] at hCont1
    exact tendsto_nhds_unique hCont1 hCont2
  · -- Pointwise quadratic form passes to the limit
    have hQuadLim : Filter.Tendsto (fun n => star v ⬝ᵥ (u n).mulVec v) Filter.atTop
        (nhds (star v ⬝ᵥ X.mulVec v)) := by
      have hCont : Continuous (fun M : CMatrix ι ι => star v ⬝ᵥ M.mulVec v) := by
        simp only [dotProduct, Matrix.mulVec]
        refine continuous_finset_sum _ fun i _ => continuous_const.mul ?_
        refine continuous_finset_sum _ fun j _ => ?_
        exact ((hEntCont i j).mul continuous_const)
      exact hCont.continuousAt.tendsto.comp hLim
    have hReLim : Filter.Tendsto (fun n => (star v ⬝ᵥ (u n).mulVec v).re) Filter.atTop
        (nhds (star v ⬝ᵥ X.mulVec v).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hQuadLim
    have hImLim : Filter.Tendsto (fun n => (star v ⬝ᵥ (u n).mulVec v).im) Filter.atTop
        (nhds (star v ⬝ᵥ X.mulVec v).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hQuadLim
    have hReGe : 0 ≤ (star v ⬝ᵥ X.mulVec v).re :=
      ge_of_tendsto' hReLim fun n => (Complex.le_def.mp ((hu n).dotProduct_mulVec_nonneg v)).1
    have hImZero : (star v ⬝ᵥ X.mulVec v).im = 0 := by
      have hConst : ∀ n, (star v ⬝ᵥ (u n).mulVec v).im = 0 := fun n =>
        (Complex.le_def.mp ((hu n).dotProduct_mulVec_nonneg v)).2.symm
      simp_rw [hConst] at hImLim
      exact tendsto_nhds_unique hImLim tendsto_const_nhds
    exact complex_nonneg_of_re_nonneg_im_zero hReGe hImZero

/-- Explicit representation of ANY `ℝ`-linear functional `φ : CMatrix α α →ₗ[ℝ] ℝ` by a
Hermitian matrix `M` on Hermitian inputs: `φ H = ((M * H).trace).re`. -/
private theorem exists_hermitian_repr_real_linear (φ : CMatrix α α →ₗ[ℝ] ℝ) :
    ∃ M : CMatrix α α, M.IsHermitian ∧
      ∀ H : CMatrix α α, H.IsHermitian → ((M * H).trace).re = φ H := by
  let M₀ : CMatrix α α := fun j i => ⟨φ (Matrix.single i j (1 : ℂ)), -φ (Matrix.single i j Complex.I)⟩
  have hM0 : ∀ X : CMatrix α α, ((M₀ * X).trace).re = φ X := by
    intro X
    have hDecomp : X = ∑ i : α, ∑ j : α,
        ((X i j).re • Matrix.single i j (1 : ℂ) + (X i j).im • Matrix.single i j Complex.I) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
        Complex.real_smul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp [Complex.re_add_im]
        · intro j _ hjs; simp [hjs]
        · simp
      · intro i _ hir
        refine Finset.sum_eq_zero fun j _ => by simp [hir]
      · simp
    conv_rhs => rw [hDecomp]
    simp only [map_sum, map_add, LinearMap.map_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      Complex.mul_re, M₀]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let M : CMatrix α α := ((2 : ℂ)⁻¹) • (M₀ + M₀ᴴ)
  have hMHerm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [M, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  refine ⟨M, hMHerm, fun H hH => ?_⟩
  have hConjTr : ((M₀ᴴ * H).trace).re = ((M₀ * H).trace).re := by
    have h1 : (M₀ᴴ * H).trace = star ((M₀ * H).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, Matrix.trace_mul_comm]
    rw [h1, Complex.star_def, Complex.conj_re]
  have hTrM : (M * H).trace = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((M₀ * H).trace + (M₀ᴴ * H).trace) := by
    have hHalf : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [show M * H = ((2 : ℂ)⁻¹) • (M₀ * H + M₀ᴴ * H) by simp [M, Matrix.add_mul]]
    rw [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, hHalf]
  rw [hTrM, Complex.re_ofReal_mul, Complex.add_re, hConjTr, hM0 H]
  ring

/-- For two PSD matrices `R, D : CMatrix α α`, `0 ≤ ((R * D).trace).re`. -/
private theorem posSemidef_trace_mul_re_nonneg
    (R D : CMatrix α α) (hR : R.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ ((R * D).trace).re := by
  have hRH : R.IsHermitian := hR.isHermitian
  let P : CMatrix α α := (hRH.eigenvectorUnitary : CMatrix α α)
  have hSpec : R = P * Matrix.diagonal (fun k => (hRH.eigenvalues k : ℂ)) * Pᴴ := by
    simpa only [P, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hRH.spectral_theorem
  have hDecomp : R = ∑ k : α, (hRH.eigenvalues k : ℂ) •
      Matrix.vecMulVec (fun i => P i k) (star (fun i => P i k)) := by
    conv_lhs => rw [hSpec]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    have hIn : ∀ r : α,
        (∑ k : α, P i k * (if k = r then (hRH.eigenvalues k : ℂ) else 0)) * star (P j r) =
          (hRH.eigenvalues r : ℂ) * (P i r * star (P j r)) := by
      intro r
      rw [Finset.sum_eq_single r]
      · simp; ring
      · intro k _ hkr; simp [hkr]
      · simp
    simp_rw [hIn]
  rw [hDecomp, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have hEig : 0 ≤ hRH.eigenvalues k := hR.eigenvalues_nonneg k
  let v : α → ℂ := fun i => P i k
  have hTr : (Matrix.vecMulVec v (star v) * D).trace = star v ⬝ᵥ D.mulVec v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hTr, Complex.re_ofReal_mul]
  exact mul_nonneg hEig (Complex.le_def.mp (hD.dotProduct_mulVec_nonneg v)).1

private def skewLiftProj (X : CMatrix (α ⊕ α) (α ⊕ α)) :
    CMatrix α α × CMatrix α α × CMatrix α α :=
  (X.submatrix Sum.inl Sum.inl,
   X.submatrix Sum.inr Sum.inr,
   ((2 : ℂ)⁻¹) • (X.submatrix Sum.inl Sum.inr + (X.submatrix Sum.inl Sum.inr)ᴴ))

private def skewLiftCone : Set (CMatrix α α × CMatrix α α × CMatrix α α) :=
  { p | ∃ X : CMatrix (α ⊕ α) (α ⊕ α), X.PosSemidef ∧ p = skewLiftProj X }

omit [DecidableEq α] in
private theorem skewLiftCone_convex : Convex ℝ (skewLiftCone (α := α)) := by
  rintro p₁ ⟨X₁, hX₁, rfl⟩ p₂ ⟨X₂, hX₂, rfl⟩ a b ha hb _
  refine ⟨(a : ℂ) • X₁ + (b : ℂ) • X₂, ?_, ?_⟩
  · have hScale : ∀ (c : ℝ) (Y : CMatrix (α ⊕ α) (α ⊕ α)), 0 ≤ c → Y.PosSemidef →
        ((c : ℂ) • Y).PosSemidef := by
      intro c Y hc hY
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hY.isHermitian.eq]
      · have hcC : (0 : ℂ) ≤ (c : ℂ) := by rw [Complex.le_def]; exact ⟨hc, rfl⟩
        simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          mul_nonneg hcC (hY.dotProduct_mulVec_nonneg v)
    exact (hScale a X₁ ha hX₁).add (hScale b X₂ hb hX₂)
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i j; simp [skewLiftProj, Complex.real_smul]
    · ext i j; simp [skewLiftProj, Complex.real_smul]
    · ext i j
      change (a : ℂ) * (((2 : ℂ)⁻¹) * (X₁ (Sum.inl i) (Sum.inr j) + star (X₁ (Sum.inl j) (Sum.inr i)))) +
          (b : ℂ) * (((2 : ℂ)⁻¹) * (X₂ (Sum.inl i) (Sum.inr j) + star (X₂ (Sum.inl j) (Sum.inr i)))) =
          ((2 : ℂ)⁻¹) * (((a : ℂ) * X₁ (Sum.inl i) (Sum.inr j) + (b : ℂ) * X₂ (Sum.inl i) (Sum.inr j)) +
          star ((a : ℂ) * X₁ (Sum.inl j) (Sum.inr i) + (b : ℂ) * X₂ (Sum.inl j) (Sum.inr i)))
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring

private theorem skewLiftCone_isClosed : IsClosed (skewLiftCone (α := α)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro pSeq p hpSeq hpLim
  choose XSeq hXSeq_psd hXSeq_eq using hpSeq
  have hTrEq : ∀ n, ((XSeq n).trace).re = ((pSeq n).1.trace).re + ((pSeq n).2.1.trace).re := by
    intro n
    rw [hXSeq_eq n]
    simp [skewLiftProj, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      Matrix.submatrix_apply]
  have hTrLim : Filter.Tendsto (fun n => ((XSeq n).trace).re) Filter.atTop
      (nhds ((p.1.trace).re + (p.2.1.trace).re)) := by
    simp_rw [hTrEq]
    have hContTr : Continuous (fun M : CMatrix α α => (M.trace).re) := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine continuous_finset_sum _ fun i _ =>
        Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
    exact (hContTr.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hpLim)).add
      (hContTr.continuousAt.tendsto.comp ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hpLim))
  have hBdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ((XSeq n).trace).re ≤ M := by
    obtain ⟨C, hC⟩ := hTrLim.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    let Sfin : Finset ℕ := Finset.range (N + 1)
    let M : ℝ := max (max 0 C) (Sfin.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n => ((XSeq n).trace).re))
    refine ⟨M, le_trans (le_max_left 0 C) (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun k => ((XSeq k).trace).re)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · exact le_trans (hN n (by omega)) (le_trans (le_max_right 0 C) (le_max_left _ _))
  obtain ⟨M, hM0, hMBdd⟩ := hBdd
  have hInBall : ∀ n, XSeq n ∈ Metric.closedBall (0 : CMatrix (α ⊕ α) (α ⊕ α)) M := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hM0]
    intro i j
    exact le_trans ((posSemidef_norm_le_trace_re (XSeq n) (hXSeq_psd n)).2 i j) (hMBdd n)
  obtain ⟨X, _, φ, hφ_mono, hXLim⟩ :=
    (isCompact_closedBall (0 : CMatrix (α ⊕ α) (α ⊕ α)) M).tendsto_subseq hInBall
  have hX_psd : X.PosSemidef :=
    isClosed_posSemidef.mem_of_tendsto hXLim (Filter.Eventually.of_forall fun k => hXSeq_psd (φ k))
  have hProjCont : Continuous (skewLiftProj (α := α)) := by
    have hSub : ∀ (f g : α → α ⊕ α), Continuous (fun Y : CMatrix (α ⊕ α) (α ⊕ α) => Y.submatrix f g) := by
      intro f g
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact (continuous_apply (g j)).comp (continuous_apply (f i))
    have hAdj : Continuous (fun Y : CMatrix α α => Yᴴ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    refine Continuous.prodMk (hSub Sum.inl Sum.inl) (Continuous.prodMk (hSub Sum.inr Sum.inr) ?_)
    exact continuous_const.smul ((hSub Sum.inl Sum.inr).add (hAdj.comp (hSub Sum.inl Sum.inr)))
  have hLim1 : Filter.Tendsto (fun k => skewLiftProj (XSeq (φ k))) Filter.atTop
      (nhds (skewLiftProj X)) :=
    hProjCont.continuousAt.tendsto.comp hXLim
  have hLim2 : Filter.Tendsto (fun k => skewLiftProj (XSeq (φ k))) Filter.atTop (nhds p) := by
    have hEqSub : (fun k => skewLiftProj (XSeq (φ k))) = fun k => pSeq (φ k) :=
      funext fun k => (hXSeq_eq (φ k)).symm
    rw [hEqSub]
    exact hpLim.comp hφ_mono.tendsto_atTop
  exact ⟨X, hX_psd, tendsto_nhds_unique hLim2 hLim1⟩

/-- Regularized spectral Schur pairing bound: for any PSD dual block matrix `fromBlocks U W W V ⪰ 0`,
any `ε > 0`, and any real-slope PSD pencil `(A, B, D)`,
`0 ≤ Re Tr((U + ε • 1) A + V D + 2 W B)`. -/
private theorem skewLift_spectral_pairing_nonneg
    (A B D U V W : CMatrix α α)
    (hU_herm : U.IsHermitian) (hV_herm : V.IsHermitian) (hW_herm : W.IsHermitian)
    (hQ_psd : (Matrix.fromBlocks U W W V).PosSemidef)
    (hPencil : ∀ a b : ℝ,
      (((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • B + ((b * b : ℝ) : ℂ) • D).PosSemidef)
    (ε : ℝ) (hε_pos : 0 < ε) :
    0 ≤ (((U + (ε : ℂ) • (1 : CMatrix α α)) * A).trace).re + ((V * D).trace).re +
      2 * ((W * B).trace).re := by
  have hD_psd : D.PosSemidef := by simpa using hPencil 0 1
  have hU_psd : U.PosSemidef := by
    refine posSemidef_of_hermitian_re_nonneg U hU_herm fun v => ?_
    have h0 := (Complex.le_def.mp (hQ_psd.dotProduct_mulVec_nonneg (Sum.elim v 0))).1
    have hEq : star (Sum.elim v 0) ⬝ᵥ (Matrix.fromBlocks U W W V).mulVec (Sum.elim v 0) =
        star v ⬝ᵥ U.mulVec v := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rwa [hEq] at h0
  let Uε : CMatrix α α := U + (ε : ℂ) • (1 : CMatrix α α)
  have hUε_herm : Uε.IsHermitian := by
    rw [Matrix.IsHermitian]; simp [Uε, hU_herm.eq]
  have hQε_psd : (Matrix.fromBlocks Uε W W V).PosSemidef := by
    have hAdd : Matrix.fromBlocks Uε W W V =
        Matrix.fromBlocks U W W V + Matrix.fromBlocks ((ε : ℂ) • (1 : CMatrix α α)) 0 0 0 := by
      ext (i | i) (j | j) <;> simp [Uε]
    rw [hAdd]
    refine hQ_psd.add (posSemidef_of_hermitian_re_nonneg _ ?_ fun v => ?_)
    · rw [Matrix.IsHermitian]; simp [Matrix.fromBlocks_conjTranspose]
    · have hEval :
          (star v ⬝ᵥ (Matrix.fromBlocks ((ε : ℂ) • (1 : CMatrix α α)) 0 0 0).mulVec v).re =
            ε * ∑ i : α, Complex.normSq (v (Sum.inl i)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_zero,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.star_apply]
        have hTerm : ∀ i : α,
            star (v (Sum.inl i)) * ∑ j : α, (ε : ℂ) * (if i = j then 1 else 0) * v (Sum.inl j) =
              (ε : ℂ) * (Complex.normSq (v (Sum.inl i)) : ℂ) := by
          intro i
          rw [Finset.sum_eq_single i]
          · simp only [ite_true, mul_one]
            rw [← mul_assoc, mul_comm (star (v (Sum.inl i))) (ε : ℂ), mul_assoc,
              mul_comm (star (v (Sum.inl i))), Complex.star_def, Complex.mul_conj]
          · intro j _ hji; simp [Ne.symm hji]
          · simp
        simp_rw [hTerm, ← Finset.mul_sum, Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re]
      rw [hEval]
      exact mul_nonneg hε_pos.le (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
  let P : CMatrix α α := (hUε_herm.eigenvectorUnitary : CMatrix α α)
  let μ : α → ℝ := hUε_herm.eigenvalues
  have hPU_L : Pᴴ * P = 1 := by
    simpa [P, Matrix.star_eq_conjTranspose] using
      (Unitary.mem_iff.mp hUε_herm.eigenvectorUnitary.2).1
  have hPU_R : P * Pᴴ = 1 := by
    simpa [P, Matrix.star_eq_conjTranspose] using
      (Unitary.mem_iff.mp hUε_herm.eigenvectorUnitary.2).2
  have hSpecUε : Uε = P * Matrix.diagonal (fun i => (μ i : ℂ)) * Pᴴ := by
    simpa only [P, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hUε_herm.spectral_theorem
  have hμ_pos : ∀ i : α, 0 < μ i := by
    intro i
    let e : α → ℂ := fun k => P k i
    have hNormOne : ∑ k : α, star (e k) * e k = 1 := by
      have h1 := congrFun (congrFun hPU_L i) i
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, e] using h1
    have hEigEval : star e ⬝ᵥ Uε.mulVec e = (μ i : ℂ) := by
      have hMul : Uε.mulVec e = (μ i : ℂ) • e := by
        ext r
        have h1 : (Uε * P) r i = (P * Matrix.diagonal (fun k => (μ k : ℂ))) r i := by
          rw [hSpecUε, Matrix.mul_assoc, Matrix.mul_assoc, hPU_L, Matrix.mul_one]
        rw [Matrix.mul_diagonal] at h1
        simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, e,
          mul_comm] using h1
      rw [hMul, dotProduct_smul, smul_eq_mul]
      change (μ i : ℂ) * ∑ k : α, star (e k) * e k = (μ i : ℂ)
      rw [hNormOne, mul_one]
    have hGe : ε ≤ μ i := by
      have hRe : (star e ⬝ᵥ Uε.mulVec e).re = (star e ⬝ᵥ U.mulVec e).re + ε := by
        have hSplit : star e ⬝ᵥ Uε.mulVec e =
            star e ⬝ᵥ U.mulVec e + (ε : ℂ) * ∑ k : α, star (e k) * e k := by
          rw [show Uε.mulVec e = U.mulVec e + (ε : ℂ) • e by
            simp [Uε, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]]
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          rfl
        rw [hSplit, hNormOne, mul_one, Complex.add_re, Complex.ofReal_re]
      rw [hEigEval, Complex.ofReal_re] at hRe
      have hU0 : 0 ≤ (star e ⬝ᵥ U.mulVec e).re := by
        simpa only [Complex.zero_re] using (Complex.le_def.mp (hU_psd.dotProduct_mulVec_nonneg e)).1
      linarith
    exact lt_of_lt_of_le hε_pos hGe
  let S_pos : CMatrix α α := P * Matrix.diagonal (fun i => (Real.sqrt (μ i) : ℂ)) * Pᴴ
  let S_inv : CMatrix α α := P * Matrix.diagonal (fun i => ((Real.sqrt (μ i))⁻¹ : ℂ)) * Pᴴ
  have hSpos_herm : S_pos.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [S_pos, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; congr 1; funext i; simp
  have hSinv_herm : S_inv.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [S_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; congr 1; funext i; simp
  have hSpos_sq : S_pos * S_pos = Uε := by
    calc
      S_pos * S_pos
          = P * (Matrix.diagonal (fun i => (Real.sqrt (μ i) : ℂ)) *
              ((Pᴴ * P) * Matrix.diagonal (fun i => (Real.sqrt (μ i) : ℂ)))) * Pᴴ := by
            simp only [S_pos, Matrix.mul_assoc]
      _ = P * (Matrix.diagonal (fun i => (Real.sqrt (μ i) : ℂ)) *
              Matrix.diagonal (fun i => (Real.sqrt (μ i) : ℂ))) * Pᴴ := by
            rw [hPU_L, Matrix.one_mul]
      _ = Uε := by
            rw [Matrix.diagonal_mul_diagonal, hSpecUε]
            congr 2; congr 1; funext i
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_pos i).le]
  have hSpos_Sinv : S_pos * S_inv = 1 := by
    calc
      S_pos * S_inv
          = P * (Matrix.diagonal (fun i => (Real.sqrt (μ i) : ℂ)) *
              ((Pᴴ * P) * Matrix.diagonal (fun i => ((Real.sqrt (μ i))⁻¹ : ℂ)))) * Pᴴ := by
            simp only [S_pos, S_inv, Matrix.mul_assoc]
      _ = P * (Matrix.diagonal (fun i => (Real.sqrt (μ i) : ℂ)) *
              Matrix.diagonal (fun i => ((Real.sqrt (μ i))⁻¹ : ℂ))) * Pᴴ := by
            rw [hPU_L, Matrix.one_mul]
      _ = P * (1 : CMatrix α α) * Pᴴ := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 2; congr 1; funext i
            have hne : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
            exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hne)
      _ = 1 := by rw [Matrix.mul_one, hPU_R]
  have hSinv_Spos : S_inv * S_pos = 1 := mul_eq_one_comm.mp hSpos_Sinv
  let Wtilde : CMatrix α α := S_inv * W * S_inv
  have hWtilde_herm : Wtilde.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Wtilde, Matrix.conjTranspose_mul, hSinv_herm.eq, hW_herm.eq, Matrix.mul_assoc]
  let O : CMatrix α α := (hWtilde_herm.eigenvectorUnitary : CMatrix α α)
  let lam : α → ℝ := hWtilde_herm.eigenvalues
  have hOU_L : Oᴴ * O = 1 := by
    simpa [O, Matrix.star_eq_conjTranspose] using
      (Unitary.mem_iff.mp hWtilde_herm.eigenvectorUnitary.2).1
  have hOU_R : O * Oᴴ = 1 := by
    simpa [O, Matrix.star_eq_conjTranspose] using
      (Unitary.mem_iff.mp hWtilde_herm.eigenvectorUnitary.2).2
  have hSpecWtilde : Wtilde = O * Matrix.diagonal (fun k => (lam k : ℂ)) * Oᴴ := by
    simpa only [O, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hWtilde_herm.spectral_theorem
  let R : CMatrix α α := V - W * (S_inv * S_inv) * W
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hV_herm.eq, hW_herm.eq,
      hSinv_herm.eq, Matrix.mul_assoc]
  have hR_psd : R.PosSemidef := by
    refine posSemidef_of_hermitian_re_nonneg R hR_herm fun y => ?_
    let x : α → ℂ := -((S_inv * S_inv) * W).mulVec y
    have h0 := (Complex.le_def.mp (hQε_psd.dotProduct_mulVec_nonneg (Sum.elim x y))).1
    have hUε_Sinv : Uε * (S_inv * S_inv) = 1 := by
      calc
        Uε * (S_inv * S_inv) = (S_pos * (S_pos * S_inv)) * S_inv := by
          rw [← hSpos_sq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSpos_Sinv, Matrix.mul_one, hSpos_Sinv]
    have hUx : Uε.mulVec x + W.mulVec y = 0 := by
      simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUε_Sinv,
        Matrix.one_mul, neg_add_cancel]
    have hSplit :
        star (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks Uε W W V).mulVec (Sum.elim x y) =
          star x ⬝ᵥ (Uε.mulVec x + W.mulVec y) + star y ⬝ᵥ (W.mulVec x + V.mulVec y) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Pi.star_apply, Pi.add_apply]
    have hEq : star (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks Uε W W V).mulVec (Sum.elim x y) =
        star y ⬝ᵥ R.mulVec y := by
      rw [hSplit, hUx, dotProduct_zero, zero_add]
      congr 1
      rw [show R.mulVec y = V.mulVec y - (W * (S_inv * S_inv) * W).mulVec y from Matrix.sub_mulVec _ _ _]
      simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg, add_comm, Matrix.mul_assoc]
    rwa [hEq] at h0
  let M : CMatrix α α := S_pos * O
  let v : α → α → ℂ := fun k i => M i k
  have hM_mul : ∀ d : α → ℂ,
      M * Matrix.diagonal d * Mᴴ =
        ∑ k : α, d k • Matrix.vecMulVec (v k) (star (v k)) := by
    intro d
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, v]
    have hIn : ∀ r : α,
        (∑ k : α, M i k * (if k = r then d k else 0)) * star (M j r) =
          d r * (M i r * star (M j r)) := by
      intro r
      rw [Finset.sum_eq_single r]
      · simp only [ite_true]; ring
      · intro k _ hkr; simp [hkr]
      · simp
    simp_rw [hIn]
  have hSum_Uε : ∑ k : α, Matrix.vecMulVec (v k) (star (v k)) = Uε := by
    have h1 := hM_mul (fun _ => (1 : ℂ))
    simp only [one_smul, Matrix.diagonal_one, Matrix.mul_one] at h1
    rw [← h1]
    calc
      M * Mᴴ = S_pos * (O * Oᴴ) * S_posᴴ := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uε := by rw [hOU_R, Matrix.mul_one, hSpos_herm.eq, hSpos_sq]
  have hSum_W : ∑ k : α, (lam k : ℂ) • Matrix.vecMulVec (v k) (star (v k)) = W := by
    rw [← hM_mul (fun k => (lam k : ℂ))]
    calc
      M * Matrix.diagonal (fun k => (lam k : ℂ)) * Mᴴ
          = S_pos * (O * Matrix.diagonal (fun k => (lam k : ℂ)) * Oᴴ) * S_posᴴ := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = S_pos * Wtilde * S_pos := by rw [← hSpecWtilde, hSpos_herm.eq]
      _ = (S_pos * S_inv) * W * (S_inv * S_pos) := by simp only [Wtilde, Matrix.mul_assoc]
      _ = W := by rw [hSpos_Sinv, hSinv_Spos, Matrix.one_mul, Matrix.mul_one]
  have hSum_VR : ∑ k : α, ((lam k * lam k : ℝ) : ℂ) • Matrix.vecMulVec (v k) (star (v k)) =
      W * (S_inv * S_inv) * W := by
    have hDiagSq :
        Matrix.diagonal (fun k => ((lam k * lam k : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => (lam k : ℂ)) * Matrix.diagonal (fun k => (lam k : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext k; push_cast; ring
    rw [← hM_mul (fun k => ((lam k * lam k : ℝ) : ℂ)), hDiagSq]
    calc
      M * (Matrix.diagonal (fun k => (lam k : ℂ)) * Matrix.diagonal (fun k => (lam k : ℂ))) * Mᴴ
          = S_pos * ((O * Matrix.diagonal (fun k => (lam k : ℂ)) * Oᴴ) *
              (O * Matrix.diagonal (fun k => (lam k : ℂ)) * Oᴴ)) * S_posᴴ := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            calc
              S_pos * (O * (Matrix.diagonal (fun k => (lam k : ℂ)) *
                  (Matrix.diagonal (fun k => (lam k : ℂ)) * (Oᴴ * S_posᴴ))))
                  = S_pos * (O * (Matrix.diagonal (fun k => (lam k : ℂ)) *
                    ((Oᴴ * O) * (Matrix.diagonal (fun k => (lam k : ℂ)) * (Oᴴ * S_posᴴ))))) := by
                    rw [hOU_L, Matrix.one_mul]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = S_pos * (Wtilde * Wtilde) * S_pos := by rw [← hSpecWtilde, hSpos_herm.eq]
      _ = (S_pos * S_inv) * W * (S_inv * S_inv) * W * (S_inv * S_pos) := by
            simp only [Wtilde, Matrix.mul_assoc]
      _ = W * (S_inv * S_inv) * W := by
            rw [hSpos_Sinv, hSinv_Spos, Matrix.one_mul, Matrix.mul_one]
  have hV_eq : V = R + W * (S_inv * S_inv) * W := by simp [R]
  have hVecTr : ∀ (k : α) (Y : CMatrix α α),
      (Matrix.vecMulVec (v k) (star (v k)) * Y).trace = star (v k) ⬝ᵥ Y.mulVec (v k) := by
    intro k Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hDecomp :
      ((Uε * A).trace).re + ((V * D).trace).re + 2 * ((W * B).trace).re =
        ((R * D).trace).re +
        ∑ k : α, (star (v k) ⬝ᵥ
          ((((1 * 1 : ℝ) : ℂ) • A + ((2 * 1 * lam k : ℝ) : ℂ) • B +
            ((lam k * lam k : ℝ) : ℂ) • D).mulVec (v k))).re := by
    have hTrU : ((Uε * A).trace).re = ∑ k : α, (star (v k) ⬝ᵥ A.mulVec (v k)).re := by
      rw [← hSum_Uε, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hVecTr]
    have hTrW : ((W * B).trace).re = ∑ k : α, lam k * (star (v k) ⬝ᵥ B.mulVec (v k)).re := by
      rw [← hSum_W, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hVecTr, Complex.re_ofReal_mul]
    have hTrV : ((V * D).trace).re =
        ((R * D).trace).re + ∑ k : α, lam k * lam k * (star (v k) ⬝ᵥ D.mulVec (v k)).re := by
      rw [hV_eq, Matrix.add_mul, Matrix.trace_add, Complex.add_re, ← hSum_VR,
        Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hVecTr, Complex.re_ofReal_mul]
    rw [hTrU, hTrV, hTrW, Finset.mul_sum]
    have hCombine :
        (∑ k : α, (star (v k) ⬝ᵥ A.mulVec (v k)).re) +
        (∑ k : α, lam k * lam k * (star (v k) ⬝ᵥ D.mulVec (v k)).re) +
        (∑ k : α, 2 * (lam k * (star (v k) ⬝ᵥ B.mulVec (v k)).re)) =
        ∑ k : α, (star (v k) ⬝ᵥ
          ((((1 * 1 : ℝ) : ℂ) • A + ((2 * 1 * lam k : ℝ) : ℂ) • B +
            ((lam k * lam k : ℝ) : ℂ) • D).mulVec (v k))).re := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      ring
    linarith
  change 0 ≤ ((Uε * A).trace).re + ((V * D).trace).re + 2 * ((W * B).trace).re
  rw [hDecomp]
  refine add_nonneg (posSemidef_trace_mul_re_nonneg R D hR_psd hD_psd) ?_
  refine Finset.sum_nonneg fun k _ =>
    (Complex.le_def.mp ((hPencil 1 (lam k)).dotProduct_mulVec_nonneg (v k))).1

/-- **Converse (`→`) Direction of the Skew-Hermitian Lift Equivalence (Unconditional,
INCLUDING Singular `A` and `D`!):**
If `a² A + 2ab B + b² D ⪰ 0` for all real `a, b`, then there exists `S : CMatrix α α`
with `Sᴴ = -S` and `(Matrix.fromBlocks A (B + S) (B - S) D).PosSemidef`. -/
theorem exists_skewLift_of_realSlope_pencil_posSemidef
    (A B D : CMatrix α α)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hD : D.IsHermitian)
    (hPencil : ∀ a b : ℝ,
      (((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • B + ((b * b : ℝ) : ℂ) • D).PosSemidef) :
    ∃ S : CMatrix α α, Sᴴ = -S ∧ (Matrix.fromBlocks A (B + S) (B - S) D).PosSemidef := by
  have hA_psd : A.PosSemidef := by simpa using hPencil 1 0
  -- Step 1: Membership `(A, D, B) ∈ skewLiftCone` directly gives `S = (X₁₂ - X₁₂ᴴ) / 2`.
  suffices hMem : (A, D, B) ∈ skewLiftCone (α := α) by
    obtain ⟨X, hX_psd, hEq⟩ := hMem
    have h11 : A = X.submatrix Sum.inl Sum.inl := congrArg Prod.fst hEq
    have h22 : D = X.submatrix Sum.inr Sum.inr := congrArg (fun p => p.2.1) hEq
    have h12 : B = ((2 : ℂ)⁻¹) • (X.submatrix Sum.inl Sum.inr + (X.submatrix Sum.inl Sum.inr)ᴴ) :=
      congrArg (fun p => p.2.2) hEq
    let X12 : CMatrix α α := X.submatrix Sum.inl Sum.inr
    let S : CMatrix α α := ((2 : ℂ)⁻¹) • (X12 - X12ᴴ)
    have hSkew : Sᴴ = -S := by
      simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose]
      have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      rw [h2, ← smul_neg, neg_sub]
    have hFromEq : Matrix.fromBlocks A (B + S) (B - S) D = X := by
      have hBS : B + S = X12 := by
        rw [h12]; ext i j
        simp only [S, X12, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hBmS : B - S = X12ᴴ := by
        rw [h12]; ext i j
        simp only [S, X12, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have h21 : X.submatrix Sum.inr Sum.inl = X12ᴴ := by
        ext i j
        have hXH := congrFun (congrFun hX_psd.isHermitian.eq (Sum.inr i)) (Sum.inl j)
        simpa [X12, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using hXH.symm
      rw [h11, h22, hBS, hBmS, ← h21]
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.submatrix_apply, X12]
    exact ⟨S, hSkew, hFromEq.symm ▸ hX_psd⟩
  -- Step 2: Strict Hahn–Banach separation on the closed convex cone `skewLiftCone`.
  by_contra hNotMem
  obtain ⟨f, u, hfu, hfK⟩ :=
    geometric_hahn_banach_point_closed (skewLiftCone_convex (α := α))
      (skewLiftCone_isClosed (α := α)) hNotMem
  have hZeroMem : (0 : CMatrix α α × CMatrix α α × CMatrix α α) ∈ skewLiftCone (α := α) :=
    ⟨0, Matrix.PosSemidef.zero, by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [skewLiftProj]⟩
  have hu_neg : u < 0 := by
    have h0 := hfK 0 hZeroMem
    rwa [map_zero] at h0
  have hfADB_neg : f (A, D, B) < 0 := lt_trans hfu hu_neg
  have hfK_nonneg : ∀ p ∈ skewLiftCone (α := α), 0 ≤ f p := by
    intro p hp
    by_contra hNeg
    push_neg at hNeg
    let t : ℝ := (u - 1) / f p
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hNeg
    obtain ⟨X, hX_psd, rfl⟩ := hp
    have htMem : t • skewLiftProj X ∈ skewLiftCone (α := α) := by
      refine ⟨(t : ℂ) • X, ?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            hX_psd.isHermitian.eq]
        · have htC : (0 : ℂ) ≤ (t : ℂ) := by rw [Complex.le_def]; exact ⟨ht_pos.le, rfl⟩
          simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
            mul_nonneg htC (hX_psd.dotProduct_mulVec_nonneg v)
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i j; simp [skewLiftProj, Complex.real_smul]
        · ext i j; simp [skewLiftProj, Complex.real_smul]
        · ext i j
          change (t : ℂ) * (((2 : ℂ)⁻¹) * (X (Sum.inl i) (Sum.inr j) + star (X (Sum.inl j) (Sum.inr i)))) =
            ((2 : ℂ)⁻¹) * ((t : ℂ) * X (Sum.inl i) (Sum.inr j) + star ((t : ℂ) * X (Sum.inl j) (Sum.inr i)))
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          ring
    have hlt := hfK (t • skewLiftProj X) htMem
    rw [map_smul, smul_eq_mul] at hlt
    have hEval : t * f (skewLiftProj X) = u - 1 := by
      dsimp only [t]; field_simp [hNeg.ne]
    linarith
  -- Step 3: Extract dual Hermitian matrices `(U, V, W)` and show `fromBlocks U W W V ⪰ 0`.
  let φ₁ : CMatrix α α →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp (LinearMap.inl ℝ (CMatrix α α) (CMatrix α α × CMatrix α α))
  let φ₂ : CMatrix α α →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp ((LinearMap.inr ℝ (CMatrix α α) (CMatrix α α × CMatrix α α)).comp
      (LinearMap.inl ℝ (CMatrix α α) (CMatrix α α)))
  let φ₃ : CMatrix α α →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp ((LinearMap.inr ℝ (CMatrix α α) (CMatrix α α × CMatrix α α)).comp
      (LinearMap.inr ℝ (CMatrix α α) (CMatrix α α)))
  obtain ⟨U, hU_herm, hU_repr⟩ := exists_hermitian_repr_real_linear φ₁
  obtain ⟨V, hV_herm, hV_repr⟩ := exists_hermitian_repr_real_linear φ₂
  obtain ⟨W₀, hW0_herm, hW0_repr⟩ := exists_hermitian_repr_real_linear φ₃
  let W : CMatrix α α := ((2 : ℂ)⁻¹) • W₀
  have hW_herm : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hW0_herm.eq]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  have hf_eq : ∀ X Y Z : CMatrix α α,
      X.IsHermitian → Y.IsHermitian → Z.IsHermitian →
      f (X, Y, Z) = ((U * X).trace).re + ((V * Y).trace).re + 2 * ((W * Z).trace).re := by
    intro X Y Z hX hY hZ
    have hSplit : (X, Y, Z) = (X, 0, 0) + ((0, Y, 0) + (0, 0, Z)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    have hEval : f (X, Y, Z) = φ₁ X + φ₂ Y + φ₃ Z := by
      conv_lhs => rw [hSplit]
      rw [map_add, map_add]
      change f (X, (0, 0)) + (f (0, (Y, 0)) + f (0, (0, Z))) =
        f (X, (0, 0)) + f (0, (Y, 0)) + f (0, (0, Z))
      ring
    rw [hEval, ← hU_repr X hX, ← hV_repr Y hY, ← hW0_repr Z hZ]
    have hW2 : 2 * ((W * Z).trace).re = ((W₀ * Z).trace).re := by
      have hTrW : (W * Z).trace = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (W₀ * Z).trace := by
        have hHalf : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
        rw [show W * Z = ((2 : ℂ)⁻¹) • (W₀ * Z) by simp [W], Matrix.trace_smul, smul_eq_mul, hHalf]
      rw [hTrW, Complex.re_ofReal_mul]
      ring
    rw [hW2]
  let Q : CMatrix (α ⊕ α) (α ⊕ α) := Matrix.fromBlocks U W W V
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Q, Matrix.fromBlocks_conjTranspose, hU_herm.eq, hV_herm.eq, hW_herm.eq]
  have hQ_psd : Q.PosSemidef := by
    refine posSemidef_of_hermitian_re_nonneg Q hQ_herm fun v => ?_
    let X : CMatrix (α ⊕ α) (α ⊕ α) := Matrix.vecMulVec v (star v)
    have hX_psd : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hX11_herm : (X.submatrix Sum.inl Sum.inl).IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      simpa [Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hX_psd.isHermitian.eq (Sum.inl i)) (Sum.inl j)
    have hX22_herm : (X.submatrix Sum.inr Sum.inr).IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      simpa [Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hX_psd.isHermitian.eq (Sum.inr i)) (Sum.inr j)
    have hSym12_herm : (((2 : ℂ)⁻¹) • (X.submatrix Sum.inl Sum.inr +
        (X.submatrix Sum.inl Sum.inr)ᴴ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm]
      have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      rw [h2]
    have hFNonneg := hfK_nonneg (skewLiftProj X) ⟨X, hX_psd, rfl⟩
    dsimp only [skewLiftProj] at hFNonneg
    rw [hf_eq _ _ _ hX11_herm hX22_herm hSym12_herm] at hFNonneg
    have hQuadEq : (star v ⬝ᵥ Q.mulVec v).re =
        ((U * X.submatrix Sum.inl Sum.inl).trace).re +
        ((V * X.submatrix Sum.inr Sum.inr).trace).re +
        2 * ((W * (((2 : ℂ)⁻¹) • (X.submatrix Sum.inl Sum.inr +
          (X.submatrix Sum.inl Sum.inr)ᴴ))).trace).re := by
      have hTrQX : (Q * X).trace = star v ⬝ᵥ Q.mulVec v := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [← hTrQX]
      have hQX_blocks : (Q * X).trace =
          (U * X.submatrix Sum.inl Sum.inl).trace + (W * X.submatrix Sum.inr Sum.inl).trace +
          (W * X.submatrix Sum.inl Sum.inr).trace + (V * X.submatrix Sum.inr Sum.inr).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Q, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply,
          Finset.sum_add_distrib]
        ring
      have h21 : X.submatrix Sum.inr Sum.inl = (X.submatrix Sum.inl Sum.inr)ᴴ := by
        ext i j
        simpa [Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
          (congrFun (congrFun hX_psd.isHermitian.eq (Sum.inr i)) (Sum.inl j)).symm
      rw [hQX_blocks, h21]
      have hHalfTr :
          (W * (((2 : ℂ)⁻¹) • (X.submatrix Sum.inl Sum.inr + (X.submatrix Sum.inl Sum.inr)ᴴ))).trace =
            (((2 : ℝ)⁻¹ : ℝ) : ℂ) *
              ((W * X.submatrix Sum.inl Sum.inr).trace + (W * (X.submatrix Sum.inl Sum.inr)ᴴ).trace) := by
        have hHalf : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
        rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, hHalf]
      rw [hHalfTr, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.add_re]
      ring
    rwa [hQuadEq]
  -- Step 4: Apply `skewLift_spectral_pairing_nonneg` at `ε = δ / (2 * (Tr(A).re + 1))`!
  let δ : ℝ := -f (A, D, B)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hTrA_nonneg : 0 ≤ (A.trace).re := (posSemidef_norm_le_trace_re A hA_psd).1
  let ε : ℝ := δ / (2 * ((A.trace).re + 1))
  have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
  have hPairNonneg :=
    skewLift_spectral_pairing_nonneg A B D U V W hU_herm hV_herm hW_herm hQ_psd hPencil ε hε_pos
  have hExpand :
      (((U + (ε : ℂ) • (1 : CMatrix α α)) * A).trace).re + ((V * D).trace).re +
        2 * ((W * B).trace).re = f (A, D, B) + ε * (A.trace).re := by
    rw [hf_eq A D B hA hD hB]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    ring
  rw [hExpand] at hPairNonneg
  have hEpsSmall : ε * (A.trace).re < δ / 2 := by
    dsimp only [ε]
    have hDen : 0 < 2 * ((A.trace).re + 1) := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hDen]
    nlinarith
  have hFNeg : f (A, D, B) = -δ := by dsimp only [δ]; ring
  linarith

/-- **EXACT BIDIRECTIONAL `8 × 8` SKEW-HERMITIAN PSD LIFT EQUIVALENCE (Arbitrary `α`,
Unconditionally Including Singular `A` and `D`!):** -/
theorem realSlope_pencil_posSemidef_iff_exists_skewLift
    (A B D : CMatrix α α)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hD : D.IsHermitian) :
    (∀ a b : ℝ,
      (((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • B + ((b * b : ℝ) : ℂ) • D).PosSemidef) ↔
    ∃ S : CMatrix α α, Sᴴ = -S ∧ (Matrix.fromBlocks A (B + S) (B - S) D).PosSemidef :=
  ⟨exists_skewLift_of_realSlope_pencil_posSemidef A B D hA hB hD,
   realSlope_pencil_posSemidef_of_exists_skewLift A B D hA hB hD⟩

end SkewLiftEquivalence

/-! ## Section 5: Direct Consumer Wiring to `HeadlineShadowGQuantumB2R3EqTiltedNonPureClose` -/

section PacketGramConsumer

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Exact `8 × 8` Skew-Hermitian Lift Equivalence Specialized to `shiftedEdgePencil` at the
Actual Preparation `ω` (Arbitrary Finite Nonempty `B`, Faithful AND Singular `ω`!):** -/
theorem shiftedEdgePencil_posSemidef_iff_exists_skewLift
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hNe : H ≠ 0)
    (i j : Bus B) (η : ℝ) :
    (∀ a b : ℝ, (shiftedEdgePencil ctx H i j η a b).PosSemidef) ↔
      ∃ S : Matter, Sᴴ = -S ∧
        (Matrix.fromBlocks
          (terminalPT ctx (Matrix.single i i 1) + (η : ℂ) • (1 : Matter))
          (edgeCouplingPT ctx H i j + S)
          (edgeCouplingPT ctx H i j - S)
          ((Complex.normSq (H i j) : ℂ) •
            (terminalPT ctx (Matrix.single j j 1) + (η : ℂ) • (1 : Matter)))).PosSemidef := by
  let A : Matter := terminalPT ctx (Matrix.single i i 1) + (η : ℂ) • (1 : Matter)
  let Bmat : Matter := edgeCouplingPT ctx H i j
  let D : Matter := (Complex.normSq (H i j) : ℂ) •
    (terminalPT ctx (Matrix.single j j 1) + (η : ℂ) • (1 : Matter))
  have hSingleHerm : ∀ k : Bus B, (Matrix.single k k (1 : ℂ) : CMatrix (Bus B) (Bus B)).IsHermitian := by
    intro k
    rw [Matrix.IsHermitian]
    ext r s
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : k = r ∧ k = s
    · simp [h1.1, h1.2.symm]
    · have h2 : ¬ (k = s ∧ k = r) := fun ⟨hs, hr⟩ => h1 ⟨hr, hs⟩
      simp [h1, h2]
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [A, (terminalPT_isHermitian ctx _ (hSingleHerm i)).eq]
  have hB : Bmat.IsHermitian := edgeCouplingPT_isHermitian ctx H hH hNe i j
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [D, (terminalPT_isHermitian ctx _ (hSingleHerm j)).eq]
  have hPencilEq : ∀ a b : ℝ,
      shiftedEdgePencil ctx H i j η a b =
        ((a * a : ℝ) : ℂ) • A + ((2 * a * b : ℝ) : ℂ) • Bmat + ((b * b : ℝ) : ℂ) • D := by
    intro a b
    simp only [shiftedEdgePencil, A, Bmat, D, smul_smul]
    congr 1
    push_cast
    rfl
  simp_rw [hPencilEq]
  exact realSlope_pencil_posSemidef_iff_exists_skewLift A Bmat D hA hB hD

/-- **Packet-Gram Master Consumer Return for `V2.V.ROWS.Q.3.EQ_TILTED` at Literal `η = 11/1000`:**
Directly wires into `HeadlineShadowGQuantumB2R3EqTiltedNonPureClose.quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin` (`L1762`):
- **Unconditionally (ZERO extra premises!)** whenever every admitted Alice lift satisfies
  `IsPureChoiA h.H` (Module #117);
- **Via exact `8 × 8` skew-Hermitian PSD lifts at the ACTUAL preparation `ω`** (`Sᴴ = -S`) +
  singleton shifted PSD at literal `η = 11/1000` on the remaining non-`PureChoiA` branch
  (arbitrary finite nonempty bus `B`, faithful AND singular `ω`, zero universal-Choi extension!). -/
theorem quantum_strict_b2_r3_eq_tilted_packetGram_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPureChoiA h.H g) →
          (∀ i : Bus (Fin rest), (∀ j, h.H i j = 0) →
            (terminalPT ctx (Matrix.single i i 1) + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) ∧
          (∀ (ed : Qubit ↪ Bus (Fin rest)), h.H (ed 0) (ed 1) ≠ 0 →
            ∃ S : Matter, Sᴴ = -S ∧
              (Matrix.fromBlocks
                (terminalPT ctx (Matrix.single (ed 0) (ed 0) 1) + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter))
                (edgeCouplingPT ctx h.H (ed 0) (ed 1) + S)
                (edgeCouplingPT ctx h.H (ed 0) (ed 1) - S)
                ((Complex.normSq (h.H (ed 0) (ed 1)) : ℂ) •
                  (terminalPT ctx (Matrix.single (ed 1) (ed 1) 1) + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)))).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin
    kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx hLayout hω hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hNonPure⟩ := hCtx rest hrest e ctx hLayout hω hCirc
  refine ⟨h, fun hExists => ?_⟩
  obtain ⟨hSing, hLifts⟩ := hNonPure hExists
  refine ⟨hSing, fun ed hed => ?_⟩
  exact (shiftedEdgePencil_posSemidef_iff_exists_skewLift ctx h.H h.hermitian h.nonzero
    (ed 0) (ed 1) (11 / 1000 : ℝ)).mpr (hLifts ed hed)

end PacketGramConsumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedPacketGram
