import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonPureClose

/-!
# Full-Admission Correlated Crossed-Block Trace Transport, Regularized Bob-Block Schur
Contraction Margin Criterion, Canonical Coalesced Alternating Run Reduction, and
Unified `V2.V.ROWS.Q.3.EQ_TILTED` Crossed-Gram Assembly

Route: `ROUTE-B2-R3-EQTILTED-FULL-ADMISSION-CROSSED-GRAM`
Wave:  `WAVE-20261201-EQTILTED-FULL-ADMISSION-CROSSED-GRAM-NEON`

Contents (100% uniform over arbitrary finite nonempty bus `B`, zero edits to frozen modules,
ZERO product-`ω` assumptions, ZERO `ω`-invertibility assumptions, ZERO singular-endpoint
exclusions):

1. **Section 1 — Unconditional Correlated Crossed-Block Trace Transport Law:**
   - Defines Bob bus blocks `bobBusBlock gB s c` (`V_{s,c}`) and correlated prefix crossed
     blocks `prefixCrossedBlock ctx W X a₁ a₂ c d` (`R_{a₁,a₂;c,d}` of `W (ω ⊗ X) Wᴴ`).
   - Proves `bob_pureChoi_busBlock_mul_inStrictB2L`: from `eq_tilted_localB_pureChoi`,
     `V_{td}ᴴ * V_{sc} ∈ Diag + ℂ • h.H` for every admitted Bob gate `gB` and all `s,t,c,d`.
   - Proves `eq_tilted_correlated_crossed_block_trace_zero` (unconditionally for ANY correlated
     or singular `ctx.ω`, ANY `W ∈ ctx.G`, ANY `localLiftB gB ∈ ctx.G`, ANY `X` in the shadow
     kernel):
       `∑ c, ∑ d, ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c * prefixCrossedBlock ctx W X a₁ a₂ c d).trace = 0`.
   - Proves `eq_tilted_correlated_crossed_block_component_trace_zero`: decomposes the vanishing
     trace sum explicitly across `|C| ≤ 2` matching components `GraphComp h.H h.hermitian`.
   - Proves `eq_tilted_correlated_bob_pop_trace_zero`: full Bob-population correlated transport
     law from `(ctx.hAnn).2`.

2. **Section 2 — Regularized Bob-Block Schur Contraction Margin Criterion & Exact Packet Identity:**
   - Extracts Bob blocks `bobBlockA`, `bobBlockL`, `bobBlockB : Matter → QMat` and proves
     exact quadratic-form decomposition of `Classification.partialTranspose M + δ • 1`.
   - Proves `shifted_partialTranspose_posSemidef_of_gram_contraction` (ZERO matrix inversion;
     works cleanly for singular `A, B` and all `0 ≤ δ`):
     if `(A - G_Aᴴ G_A) ⪰ 0`, `(B - G_Bᴴ G_B) ⪰ 0`, `(1 - Qᴴ Q) ⪰ 0`, `(δ² • 1 - Eᴴ E) ⪰ 0`,
     and `Lᴴ = G_Aᴴ Q G_B + E`, then `(Classification.partialTranspose M + δ • 1).PosSemidef`.
   - Proves `shifted_partialTranspose_posSemidef_iff_regularized_schur` (for `0 < δ`, `A ⪰ 0`,
     `B ⪰ 0`): exact bidirectional equivalence with the regularized Bob-block Schur complement
     `((A + δ • 1) - Lᴴ * (B + δ • 1)⁻¹ * L).PosSemidef`.
   - Defines pure mediator packet `edgePacket H i j a b` (`a e_i + b star(H_{ij}) e_j`) and
     proves the exact algebraic identity `terminalPT_edgePacket_add_shift_eq_shiftedEdgePencil`:
       `terminalPT ctx (|v⟩⟨v|) + (η ‖v‖²) • 1 = shiftedEdgePencil ctx H i j η a b`.

3. **Section 3 — Canonical Coalesced Strictly Alternating Same-Site Run Reduction:**
   - Defines `coalesceLetters : List (LocalLetter B) → List (LocalLetter B)` merging adjacent
     same-site letters (`localLiftA g₂ * localLiftA g₁ = localLiftA (g₂ * g₁)` and similarly
     for Bob).
   - Proves `localCircuit_coalesceLetters`, `coalesceLetters_mem_G`, `coalesceLetters_isAlternating`,
     `coalesceLetters_bob_pureChoi`, and `coalesceLetters_alice_structural_dichotomy`.

4. **Section 4 — Unified Crossed-Gram Assembly Feeding Original `V2.V.ROWS.Q.3.EQ_TILTED` Consumer:**
   - Proves `eq_tilted_coalesced_alternating_packet_package` and
     `quantum_strict_b2_r3_eq_tilted_crossedGram_not_gie`, wiring Sections 1–3 directly into
     `quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin` (`EqTiltedNonPureClose.lean:1762`).
   - Honestly exposes the sole remaining uniform alternating-word pairing derivation on the
     non-`PureChoiA` branch (`HasRegularizedPacketMargin` on singleton & edge packets), while
     keeping the `PureChoiA` branch 100% unconditional.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCrossedGram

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

open private embedMatrix embedMatrix_image embedMatrix_off_range from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private embedMatrix_terminalPT_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeGram

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev WholeGate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Unconditional Correlated Crossed-Block Trace Transport Law -/

/-- Bus-space operator block `V_{s, c}` of a Bob (or site) gate `g : SiteGate B`:
`(bobBusBlock g s c) r i = g (s, r) (c, i)`. -/
def bobBusBlock (g : SiteGate B) (s c : Qubit) : CMatrix (Bus B) (Bus B) :=
  fun r i => g (s, r) (c, i)

/-- Correlated prefix crossed-block `R_{a₁, a₂; c, d}` of `W (ω ⊗ X) Wᴴ`:
`(prefixCrossedBlock ctx W X a₁ a₂ c d) i j = (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) ((a₁, c), i) ((a₂, d), j)`.
Works for ANY correlated or singular `ctx.ω` with ZERO product-state assumption! -/
def prefixCrossedBlock (ctx : QuantumContext B) (W : WholeGate B)
    (X : CMatrix (Bus B) (Bus B)) (a₁ a₂ c d : Qubit) : CMatrix (Bus B) (Bus B) :=
  fun i j => (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) ((a₁, c), i) ((a₂, d), j)

/-- Orthogonal bus projector onto a single connected component `C : GraphComp H hH`. -/
def compProj (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (C : GraphComp H hH) : CMatrix (Bus B) (Bus B) :=
  Matrix.diagonal (fun i => if compOf H hH i = C then (1 : ℂ) else 0)

omit [Fintype B] [Nonempty B] in
theorem compProj_isHermitian (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (C : GraphComp H hH) : (compProj H hH C).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [compProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hc : compOf H hH i = C <;> simp [hc]
  · simp [hij, Ne.symm hij]

omit [Nonempty B] in
theorem compProj_mul_self (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (C : GraphComp H hH) : compProj H hH C * compProj H hH C = compProj H hH C := by
  ext i j
  simp only [compProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hc : compOf H hH i = C <;> simp [hc]
  · simp [hij]

omit [Nonempty B] in
theorem compProj_sum_eq_one (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) :
    (∑ C : GraphComp H hH, compProj H hH C) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, compProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (compOf H hH i)]
    · simp
    · intro C _ hC; simp [Ne.symm hC]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp [hij]

omit [Nonempty B] in
/-- Every matrix `A ∈ Diag + ℂ • H` (`InStrictB2L H A`) is block-diagonal across connected
components of `H`: `A = ∑ C, P_C * A * P_C`. -/
theorem inStrictB2L_compProj_decomp (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    {A : CMatrix (Bus B) (Bus B)} (hA : InStrictB2L H A) :
    A = ∑ C : GraphComp H hH, compProj H hH C * A * compProj H hH C := by
  rcases hA with ⟨d, c, rfl⟩
  ext i j
  have hTerm (C : GraphComp H hH) :
      (compProj H hH C * (Matrix.diagonal d + c • H) * compProj H hH C) i j =
        if compOf H hH i = C ∧ compOf H hH j = C then (Matrix.diagonal d + c • H) i j else 0 := by
    simp only [compProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : compOf H hH i = C <;> by_cases hj : compOf H hH j = C <;> simp [hi, hj]
  have hSum :
      (∑ C : GraphComp H hH,
        (compProj H hH C * (Matrix.diagonal d + c • H) * compProj H hH C) i j) =
      if compOf H hH i = compOf H hH j then (Matrix.diagonal d + c • H) i j else 0 := by
    simp_rw [hTerm]
    by_cases hEq : compOf H hH i = compOf H hH j
    · rw [if_pos hEq, Finset.sum_eq_single (compOf H hH i)]
      · simp [hEq]
      · intro C _ hC; simp [Ne.symm hC]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [if_neg hEq]
      refine Finset.sum_eq_zero fun C _ => ?_
      have hNot : ¬ (compOf H hH i = C ∧ compOf H hH j = C) :=
        fun ⟨h1, h2⟩ => hEq (h1.trans h2.symm)
      simp [hNot]
  rw [Matrix.sum_apply, hSum]
  by_cases hEq : compOf H hH i = compOf H hH j
  · rw [if_pos hEq]
  · rw [if_neg hEq]
    have hij : i ≠ j := fun h => hEq (congrArg (compOf H hH) h)
    have hHij : H i j = 0 := by
      by_contra hne
      exact hEq ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hne⟩))
    simp [Matrix.add_apply, hij, Matrix.smul_apply, hHij]

omit [Nonempty B] in
/-- Exact algebraic identity: `(bobBusBlock g t d)ᴴ * bobBusBlock g s c` is literally the `(d, c)`
bus block of the site pullback `gᴴ * (E_{t, s} ⊗ₖ 1) * g`. -/
theorem bobBusBlock_conjTranspose_mul_eq_pullback (g : SiteGate B) (s t c d : Qubit) :
    (bobBusBlock g t d)ᴴ * bobBusBlock g s c =
      fun i j => (gᴴ * (Matrix.single t s (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (d, i) (c, j) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobBusBlock,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro p _ hp
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro q _ hq
    refine Finset.sum_eq_zero fun m _ => ?_
    have hZero :
        (∑ p : Qubit, ∑ k : Bus B,
          star (g (p, k) (d, i)) *
            (Matrix.single t s (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p, k) (q, m)) = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hq]
    rw [hZero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Bob Pure-Choi Bus-Block Product Membership (`V_{td}ᴴ * V_{sc} ∈ Diag + ℂ • h.H`):**
Unconditional consequence of `eq_tilted_localB_pureChoi` (`EqMatchFinal.lean:450`) for EVERY
admitted Bob gate `gB` (`localLiftB gB ∈ ctx.G`) and ALL `s, t, c, d : Qubit`. -/
theorem bob_pureChoi_busBlock_mul_inStrictB2L (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) (s t c d : Qubit) :
    InStrictB2L h.H ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) := by
  rw [bobBusBlock_conjTranspose_mul_eq_pullback]
  exact eq_tilted_localB_pureChoi ctx h gB hgB (Matrix.single t s (1 : ℂ)) d c

/-- **Exact Partial-Trace Expansion for Left-Applied Bob Gate on Arbitrary Correlated State:**
For ANY `W : WholeGate B`, ANY `gB : SiteGate B`, ANY `X : CMatrix (Bus B) (Bus B)`, and ANY
`a₁, a₂, s, t : Qubit`:
`partialTraceRight ((localLiftB gB * W) * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gB * W)ᴴ) (a₁, s) (a₂, t)`
equals `∑ c, ∑ d, ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c * prefixCrossedBlock ctx W X a₁ a₂ c d).trace`.
Zero product-`ω` or `ω`-invertibility assumptions! -/
theorem partialTraceRight_localLiftB_mul_eq_crossed_trace (ctx : QuantumContext B)
    (W : WholeGate B) (gB : SiteGate B) (X : CMatrix (Bus B) (Bus B))
    (a₁ a₂ s t : Qubit) :
    partialTraceRight
      ((localLiftB gB * W) * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gB * W)ᴴ) (a₁, s) (a₂, t) =
      ∑ c : Qubit, ∑ d : Qubit,
        ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c *
          prefixCrossedBlock ctx W X a₁ a₂ c d).trace := by
  let Y : WholeGate B := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hAssoc :
      (localLiftB gB * W) * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gB * W)ᴴ =
        localLiftB gB * Y * (localLiftB gB)ᴴ := by
    simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  simp only [partialTraceRight]
  have hTerm (m : Bus B) :
      (localLiftB gB * Y * (localLiftB gB)ᴴ) ((a₁, s), m) ((a₂, t), m) =
        ∑ d : Qubit, ∑ j : Bus B, ∑ c : Qubit, ∑ i : Bus B,
          star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a₂]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
      rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
      simp only [↓reduceIte]
      have hInner :
          (∑ a'' : Qubit, ∑ c : Qubit, ∑ i : Bus B,
            localLiftB gB ((a₁, s), m) ((a'', c), i) * Y ((a'', c), i) ((a₂, d), j)) =
          ∑ c : Qubit, ∑ i : Bus B, gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j := by
        rw [Finset.sum_eq_single a₁]
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
          simp [prefixCrossedBlock, Y]
        · intro a'' _ ha''
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => ?_
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
          simp [Ne.symm ha'']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hInner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j _ => ?_
      rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
      simp [Ne.symm ha']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hTerm]
  have hRHS (c d : Qubit) :
      ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c *
        prefixCrossedBlock ctx W X a₁ a₂ c d).trace =
      ∑ m : Bus B, ∑ j : Bus B, ∑ i : Bus B,
        star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      bobBusBlock, Finset.sum_mul]
    calc
      ∑ j : Bus B, ∑ i : Bus B, ∑ m : Bus B,
          star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j
          = ∑ j : Bus B, ∑ m : Bus B, ∑ i : Bus B,
              star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ m : Bus B, ∑ j : Bus B, ∑ i : Bus B,
            star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j :=
          Finset.sum_comm
  simp_rw [hRHS]
  calc
    ∑ m : Bus B, ∑ d : Qubit, ∑ j : Bus B, ∑ c : Qubit, ∑ i : Bus B,
        star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j
        = ∑ d : Qubit, ∑ m : Bus B, ∑ j : Bus B, ∑ c : Qubit, ∑ i : Bus B,
            star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j :=
          Finset.sum_comm
    _ = ∑ d : Qubit, ∑ m : Bus B, ∑ c : Qubit, ∑ j : Bus B, ∑ i : Bus B,
          star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ d : Qubit, ∑ c : Qubit, ∑ m : Bus B, ∑ j : Bus B, ∑ i : Bus B,
          star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ c : Qubit, ∑ d : Qubit, ∑ m : Bus B, ∑ j : Bus B, ∑ i : Bus B,
          star (gB (t, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a₁ a₂ c d i j :=
        Finset.sum_comm

/-- **Unconditional Correlated Crossed-Block Trace Transport Law (ZERO product-`ω` assumption!):**
For ANY `ctx : QuantumContext B` (correlated or singular `ctx.ω`), ANY admitted prefix `W ∈ ctx.G`,
ANY admitted Bob local gate `gB` (`localLiftB gB ∈ ctx.G`), ANY terminal-kernel probe
`X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`, and ANY `a₁, a₂, s, t : Qubit`:
$$\sum_{c, d} \operatorname{tr}\!\left(V_{td}^\dagger V_{sc}\, R_{a_1, a_2; c, d}\right) = 0.$$ -/
theorem eq_tilted_correlated_crossed_block_trace_zero (ctx : QuantumContext B)
    (W : WholeGate B) (hW : W ∈ ctx.G)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a₁ a₂ s t : Qubit) :
    ∑ c : Qubit, ∑ d : Qubit,
      ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c *
        prefixCrossedBlock ctx W X a₁ a₂ c d).trace = 0 := by
  have hMem : localLiftB gB * W ∈ ctx.G := ctx.hG_mul _ hgB _ hW
  have hAnnMat := (ctx.hAnn _ hMem X hX).1
  have hEntry := congrFun (congrFun hAnnMat (a₁, s)) (a₂, t)
  rw [partialTraceRight_localLiftB_mul_eq_crossed_trace] at hEntry
  exact hEntry

/-- **Component-Local Correlated Crossed-Block Trace Transport Law (`|C| ≤ 2` Components):**
Combining `eq_tilted_correlated_crossed_block_trace_zero` with Bob pure-Choi
`V_{td}ᴴ V_{sc} ∈ Diag + ℂ • h.H` decomposes the vanishing trace sum into pure `|C| ≤ 2`
matching-component blocks `P_C * (V_{td}ᴴ V_{sc}) * P_C` paired with `P_C * R_{a₁,a₂;c,d} * P_C`! -/
theorem eq_tilted_correlated_crossed_block_component_trace_zero (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (W : WholeGate B) (hW : W ∈ ctx.G)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a₁ a₂ s t : Qubit) :
    ∑ C : GraphComp h.H h.hermitian, ∑ c : Qubit, ∑ d : Qubit,
      ((compProj h.H h.hermitian C * ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) *
          compProj h.H h.hermitian C) *
        (compProj h.H h.hermitian C * prefixCrossedBlock ctx W X a₁ a₂ c d *
          compProj h.H h.hermitian C)).trace = 0 := by
  have hTerm (c d : Qubit) :
      ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c *
        prefixCrossedBlock ctx W X a₁ a₂ c d).trace =
      ∑ C : GraphComp h.H h.hermitian,
        ((compProj h.H h.hermitian C * ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) *
            compProj h.H h.hermitian C) *
          (compProj h.H h.hermitian C * prefixCrossedBlock ctx W X a₁ a₂ c d *
            compProj h.H h.hermitian C)).trace := by
    have hInL := bob_pureChoi_busBlock_mul_inStrictB2L ctx h gB hgB s t c d
    conv_lhs => rw [inStrictB2L_compProj_decomp h.H h.hermitian hInL]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hSq := compProj_mul_self h.H h.hermitian C
    let P := compProj h.H h.hermitian C
    let A := (bobBusBlock gB t d)ᴴ * bobBusBlock gB s c
    let R := prefixCrossedBlock ctx W X a₁ a₂ c d
    change (P * A * P * R).trace = (P * A * P * (P * R * P)).trace
    have hPA : P * (P * A * P) = P * A * P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSq]
    have hPR : P * (P * R * P) = P * R * P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSq]
    calc
      (P * A * P * R).trace = (P * (P * A * P) * R).trace := by rw [hPA]
      _ = ((P * A * P) * R * P).trace := by
        rw [Matrix.mul_assoc P (P * A * P) R, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (P * A * P * (R * P)).trace := by simp only [Matrix.mul_assoc]
      _ = (P * A * P * (P * R * P)).trace := by
        have hEq : P * A * P * (P * R * P) = P * A * P * (R * P) := by
          calc
            P * A * P * (P * R * P) = (P * A) * (P * P) * (R * P) := by simp only [Matrix.mul_assoc]
            _ = P * A * P * (R * P) := by rw [hSq]
        rw [hEq]
  have hZero := eq_tilted_correlated_crossed_block_trace_zero ctx W hW gB hgB X hX a₁ a₂ s t
  simp_rw [hTerm] at hZero
  calc
    ∑ C : GraphComp h.H h.hermitian, ∑ c : Qubit, ∑ d : Qubit,
        ((compProj h.H h.hermitian C * ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) *
            compProj h.H h.hermitian C) *
          (compProj h.H h.hermitian C * prefixCrossedBlock ctx W X a₁ a₂ c d *
            compProj h.H h.hermitian C)).trace
        = ∑ c : Qubit, ∑ C : GraphComp h.H h.hermitian, ∑ d : Qubit,
            ((compProj h.H h.hermitian C * ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) *
                compProj h.H h.hermitian C) *
              (compProj h.H h.hermitian C * prefixCrossedBlock ctx W X a₁ a₂ c d *
                compProj h.H h.hermitian C)).trace := Finset.sum_comm
    _ = ∑ c : Qubit, ∑ d : Qubit, ∑ C : GraphComp h.H h.hermitian,
          ((compProj h.H h.hermitian C * ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) *
              compProj h.H h.hermitian C) *
            (compProj h.H h.hermitian C * prefixCrossedBlock ctx W X a₁ a₂ c d *
              compProj h.H h.hermitian C)).trace :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = 0 := hZero

/-- **Unconditional Correlated Bob-Population Trace Transport Law (`(ctx.hAnn).2`):**
For every bus outcome `m : Bus B`, admitted prefix `W ∈ ctx.G`, admitted Bob gate `gB`, and
shadow-kernel probe `X`, the population readout at `m` vanishes as a correlated sum over
`(a, s, c, d)` of `rowGram(gB, m, s, c, d)` paired with `R_{a, a; c, d}`! -/
theorem eq_tilted_correlated_bob_pop_trace_zero (ctx : QuantumContext B)
    (W : WholeGate B) (hW : W ∈ ctx.G)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (m : Bus B) :
    ∑ a : Qubit, ∑ s : Qubit, ∑ c : Qubit, ∑ d : Qubit,
      ∑ i : Bus B, ∑ j : Bus B,
        star (gB (s, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a a c d i j = 0 := by
  have hMem : localLiftB gB * W ∈ ctx.G := ctx.hG_mul _ hgB _ hW
  have hPop := (ctx.hAnn _ hMem X hX).2 m
  rw [compressedEffect_trace_eq_diag_sum] at hPop
  let Y : WholeGate B := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hAssoc :
      (localLiftB gB * W) * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gB * W)ᴴ =
        localLiftB gB * Y * (localLiftB gB)ᴴ := by
    simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc] at hPop
  simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hPop
  have hEntry (a s : Qubit) :
      (localLiftB gB * Y * (localLiftB gB)ᴴ) ((a, s), m) ((a, s), m) =
        ∑ c : Qubit, ∑ d : Qubit, ∑ i : Bus B, ∑ j : Bus B,
          star (gB (s, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a a c d i j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a]
    · have hStep1 :
          (∑ d : Qubit, ∑ j : Bus B,
            (∑ a'' : Qubit, ∑ c : Qubit, ∑ i : Bus B,
              localLiftB gB ((a, s), m) ((a'', c), i) * Y ((a'', c), i) ((a, d), j)) *
            star (localLiftB gB ((a, s), m) ((a, d), j))) =
          ∑ d : Qubit, ∑ j : Bus B, ∑ c : Qubit, ∑ i : Bus B,
            star (gB (s, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a a c d i j := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
        rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
          simp only [↓reduceIte, prefixCrossedBlock, Y]
          ring
        · intro a'' _ ha''
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => ?_
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
          simp [Ne.symm ha'']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hStep1]
      calc
        ∑ d : Qubit, ∑ j : Bus B, ∑ c : Qubit, ∑ i : Bus B,
            star (gB (s, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a a c d i j
            = ∑ d : Qubit, ∑ c : Qubit, ∑ j : Bus B, ∑ i : Bus B,
                star (gB (s, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a a c d i j :=
              Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ c : Qubit, ∑ d : Qubit, ∑ j : Bus B, ∑ i : Bus B,
              star (gB (s, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a a c d i j :=
            Finset.sum_comm
        _ = ∑ c : Qubit, ∑ d : Qubit, ∑ i : Bus B, ∑ j : Bus B,
              star (gB (s, m) (d, j)) * gB (s, m) (c, i) * prefixCrossedBlock ctx W X a a c d i j :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j _ => ?_
      rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
      simp [Ne.symm ha']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hEntry] at hPop
  exact hPop

/-! ## Section 2: Regularized Bob-Block Schur Contraction Margin Criterion & Exact Packet Identity -/

/-- Upper-left (`b₁ = 0, b₂ = 0`) Bob block `A : QMat` of a two-qubit matter matrix `M : Matter`. -/
def bobBlockA (M : Matter) : QMat := fun a₁ a₂ => M (a₁, 0) (a₂, 0)

/-- Upper-right (`b₁ = 0, b₂ = 1`) Bob block `L : QMat` of a two-qubit matter matrix `M : Matter`. -/
def bobBlockL (M : Matter) : QMat := fun a₁ a₂ => M (a₁, 0) (a₂, 1)

/-- Lower-right (`b₁ = 1, b₂ = 1`) Bob block `B : QMat` of a two-qubit matter matrix `M : Matter`. -/
def bobBlockB (M : Matter) : QMat := fun a₁ a₂ => M (a₁, 1) (a₂, 1)

theorem bobBlockA_isHermitian {M : Matter} (hM : M.IsHermitian) :
    (bobBlockA M).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a₁ a₂
  simpa [bobBlockA, Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq (a₁, 0)) (a₂, 0)

theorem bobBlockB_isHermitian {M : Matter} (hM : M.IsHermitian) :
    (bobBlockB M).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a₁ a₂
  simpa [bobBlockB, Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq (a₁, 1)) (a₂, 1)

theorem bobBlockA_posSemidef {M : Matter} (hM : M.PosSemidef) :
    (bobBlockA M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨bobBlockA_isHermitian hM.isHermitian, fun u => ?_⟩
  let y : Path → ℂ := fun p => if p.2 = 0 then u p.1 else 0
  have hEq : star u ⬝ᵥ (bobBlockA M *ᵥ u) = star y ⬝ᵥ (M *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, bobBlockA,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, Fin.isValue, y,
      one_ne_zero, ↓reduceIte, star_zero, mul_zero, zero_mul, add_zero]
  rw [hEq]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 y

theorem bobBlockB_posSemidef {M : Matter} (hM : M.PosSemidef) :
    (bobBlockB M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨bobBlockB_isHermitian hM.isHermitian, fun v => ?_⟩
  let y : Path → ℂ := fun p => if p.2 = 1 then v p.1 else 0
  have hEq : star v ⬝ᵥ (bobBlockB M *ᵥ v) = star y ⬝ᵥ (M *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, bobBlockB,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, Fin.isValue, y,
      zero_ne_one, ↓reduceIte, star_zero, mul_zero, zero_mul, zero_add]
  rw [hEq]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 y

theorem partialTranspose_isHermitian_of_isHermitian {M : Matter} (hM : M.IsHermitian) :
    (Classification.partialTranspose M).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using
    congrFun (congrFun hM.eq (a₁, b₂)) (a₂, b₁)

/-- Exact Bob-block quadratic-form decomposition of `Classification.partialTranspose M + δ • 1`:
splitting `y : Path → ℂ` into `u a = y (a, 0)` and `v a = y (a, 1)` gives
`⟨u, (A + δ I) u⟩ + ⟨v, (B + δ I) v⟩ + ⟨u, Lᴴ v⟩ + ⟨v, L u⟩`. -/
theorem partialTranspose_add_shift_quadForm {M : Matter} (hM : M.IsHermitian)
    (δ : ℝ) (y : Path → ℂ) :
    let u : Qubit → ℂ := fun a => y (a, 0)
    let v : Qubit → ℂ := fun a => y (a, 1)
    star y ⬝ᵥ ((Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)) *ᵥ y) =
      star u ⬝ᵥ ((bobBlockA M + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ u) +
      star v ⬝ᵥ ((bobBlockB M + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ v) +
      star u ⬝ᵥ ((bobBlockL M)ᴴ *ᵥ v) +
      star v ⬝ᵥ (bobBlockL M *ᵥ u) := by
  intro u v
  have h10 (a₁ a₂ : Qubit) : M (a₁, 1) (a₂, 0) = (bobBlockL M)ᴴ a₁ a₂ := by
    have hH := congrFun (congrFun hM.eq (a₁, 1)) (a₂, 0)
    simpa [bobBlockL, Matrix.conjTranspose_apply] using hH.symm
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Classification.partialTranspose,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, Fin.isValue]
  simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_true,
    ↓reduceIte, mul_zero, add_zero, h10, bobBlockA, bobBlockB, bobBlockL, u, v]
  ring

private theorem star_mul_self_eq_normSq (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private theorem dotProduct_star_self_re_nonneg {n : Type*} [Fintype n] (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ x).re ∧ 0 = (star x ⬝ᵥ x).im := by
  have hEq : star x ⬝ᵥ x = ∑ i : n, ((Complex.normSq (x i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_normSq (x i)
  rw [hEq]
  constructor
  · simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)
  · simp

private theorem dotProduct_star_self_eq_zero_iff {n : Type*} [Fintype n] (x : n → ℂ) :
    (star x ⬝ᵥ x).re = 0 ↔ x = 0 := by
  have hEq : (star x ⬝ᵥ x).re = ∑ i : n, Complex.normSq (x i) := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [star_mul_self_eq_normSq, Complex.ofReal_re]
  rw [hEq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x i))]
  constructor
  · intro h; ext i; exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _; simp [h]

private theorem dotProduct_mulVec_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : CMatrix m n) (x : m → ℂ) (y : n → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem dotProduct_mulVec_self {m n : Type*} [Fintype m] [Fintype n]
    (A : CMatrix m n) (y : n → ℂ) :
    star (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = star y ⬝ᵥ ((Aᴴ * A) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_conjTranspose Aᴴ y (A *ᵥ y),
    Matrix.conjTranspose_conjTranspose]

private theorem contraction_square_identity {m n : Type*} [Fintype m] [Fintype n]
    (Q : CMatrix m n) (x : m → ℂ) (z : n → ℂ) :
    star x ⬝ᵥ x + star z ⬝ᵥ z + star x ⬝ᵥ (Q *ᵥ z) + star (Q *ᵥ z) ⬝ᵥ x =
      star (x + Q *ᵥ z) ⬝ᵥ (x + Q *ᵥ z) + star z ⬝ᵥ (((1 : CMatrix n n) - Qᴴ * Q) *ᵥ z) := by
  have hQ := dotProduct_mulVec_self Q z
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hQ, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub]
  ring

/-- **Zero-Inversion Regularized Bob-Block Gram+Error Contraction Margin Theorem:**
For ANY Hermitian two-qubit matrix `M : Matter` and ANY slack `0 ≤ δ` (handling singular
`A = bobBlockA M` and singular `B = bobBlockB M` with ZERO matrix inversion or square-root
branch choices!):
If there exist `G_A, G_B, Q, E : QMat` satisfying
- `(bobBlockA M - G_Aᴴ * G_A).PosSemidef`,
- `(bobBlockB M - G_Bᴴ * G_B).PosSemidef`,
- `(1 - Qᴴ * Q).PosSemidef` (`‖Q‖ ≤ 1`),
- `(((δ * δ : ℝ) : ℂ) • 1 - Eᴴ * E).PosSemidef` (`‖E‖ ≤ δ`), and
- `(bobBlockL M)ᴴ = G_Aᴴ * Q * G_B + E`,
then `(Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).PosSemidef`! -/
theorem shifted_partialTranspose_posSemidef_of_gram_contraction
    {M : Matter} (hM : M.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ)
    (G_A G_B Q E : QMat)
    (hA : (bobBlockA M - G_Aᴴ * G_A).PosSemidef)
    (hB : (bobBlockB M - G_Bᴴ * G_B).PosSemidef)
    (hQ : ((1 : QMat) - Qᴴ * Q).PosSemidef)
    (hE : ((((δ * δ : ℝ) : ℂ) • (1 : QMat)) - Eᴴ * E).PosSemidef)
    (hL : (bobBlockL M)ᴴ = G_Aᴴ * Q * G_B + E) :
    (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  have hHerm : (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).IsHermitian := by
    refine (partialTranspose_isHermitian_of_isHermitian hM).add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    have hS : star ((δ : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := Complex.conj_ofReal δ
    rw [hS]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun y => ?_⟩
  let u : Qubit → ℂ := fun a => y (a, 0)
  let v : Qubit → ℂ := fun a => y (a, 1)
  have hQuad := partialTranspose_add_shift_quadForm hM δ y
  dsimp only at hQuad
  rw [hQuad]
  have hL_eq : bobBlockL M = G_Bᴴ * Qᴴ * G_A + Eᴴ := by
    have h := congrArg Matrix.conjTranspose hL
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.mul_assoc] at h
    simpa only [Matrix.mul_assoc] using h
  have hCross1 :
      star u ⬝ᵥ ((bobBlockL M)ᴴ *ᵥ v) =
        star (G_A *ᵥ u) ⬝ᵥ (Q *ᵥ (G_B *ᵥ v)) + star u ⬝ᵥ (E *ᵥ v) := by
    rw [hL, Matrix.add_mulVec, dotProduct_add]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_conjTranspose]
    simp only [Matrix.conjTranspose_conjTranspose]
  have hCross2 :
      star v ⬝ᵥ (bobBlockL M *ᵥ u) =
        star (Q *ᵥ (G_B *ᵥ v)) ⬝ᵥ (G_A *ᵥ u) + star (E *ᵥ v) ⬝ᵥ u := by
    rw [hL_eq, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_conjTranspose, dotProduct_mulVec_conjTranspose]
      simp only [Matrix.conjTranspose_conjTranspose]
    · rw [dotProduct_mulVec_conjTranspose]
      simp only [Matrix.conjTranspose_conjTranspose]
  have hA_split :
      star u ⬝ᵥ ((bobBlockA M + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ u) =
        star u ⬝ᵥ ((bobBlockA M - G_Aᴴ * G_A) *ᵥ u) +
        star (G_A *ᵥ u) ⬝ᵥ (G_A *ᵥ u) + ((δ : ℝ) : ℂ) * (star u ⬝ᵥ u) := by
    have hGG := dotProduct_mulVec_self G_A u
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hGG]
    ring
  have hB_split :
      star v ⬝ᵥ ((bobBlockB M + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ v) =
        star v ⬝ᵥ ((bobBlockB M - G_Bᴴ * G_B) *ᵥ v) +
        star (G_B *ᵥ v) ⬝ᵥ (G_B *ᵥ v) + ((δ : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    have hGG := dotProduct_mulVec_self G_B v
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hGG]
    ring
  rw [hA_split, hB_split, hCross1, hCross2]
  have hRearr :
      (star u ⬝ᵥ ((bobBlockA M - G_Aᴴ * G_A) *ᵥ u) +
        star (G_A *ᵥ u) ⬝ᵥ (G_A *ᵥ u) + ((δ : ℝ) : ℂ) * (star u ⬝ᵥ u)) +
      (star v ⬝ᵥ ((bobBlockB M - G_Bᴴ * G_B) *ᵥ v) +
        star (G_B *ᵥ v) ⬝ᵥ (G_B *ᵥ v) + ((δ : ℝ) : ℂ) * (star v ⬝ᵥ v)) +
      (star (G_A *ᵥ u) ⬝ᵥ (Q *ᵥ (G_B *ᵥ v)) + star u ⬝ᵥ (E *ᵥ v)) +
      (star (Q *ᵥ (G_B *ᵥ v)) ⬝ᵥ (G_A *ᵥ u) + star (E *ᵥ v) ⬝ᵥ u) =
      star u ⬝ᵥ ((bobBlockA M - G_Aᴴ * G_A) *ᵥ u) +
      star v ⬝ᵥ ((bobBlockB M - G_Bᴴ * G_B) *ᵥ v) +
      (star (G_A *ᵥ u + Q *ᵥ (G_B *ᵥ v)) ⬝ᵥ (G_A *ᵥ u + Q *ᵥ (G_B *ᵥ v)) +
        star (G_B *ᵥ v) ⬝ᵥ (((1 : QMat) - Qᴴ * Q) *ᵥ (G_B *ᵥ v))) +
      (((δ : ℝ) : ℂ) * (star u ⬝ᵥ u) + ((δ : ℝ) : ℂ) * (star v ⬝ᵥ v) +
        star u ⬝ᵥ (E *ᵥ v) + star (E *ᵥ v) ⬝ᵥ u) := by
    simp only [star_add, add_dotProduct, dotProduct_add,
      dotProduct_mulVec_self Q (G_B *ᵥ v), Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    ring
  rw [hRearr]
  have h1 : 0 ≤ star u ⬝ᵥ ((bobBlockA M - G_Aᴴ * G_A) *ᵥ u) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 u
  have h2 : 0 ≤ star v ⬝ᵥ ((bobBlockB M - G_Bᴴ * G_B) *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v
  have h3 : 0 ≤ star (G_A *ᵥ u + Q *ᵥ (G_B *ᵥ v)) ⬝ᵥ (G_A *ᵥ u + Q *ᵥ (G_B *ᵥ v)) :=
    Complex.nonneg_iff.mpr (dotProduct_star_self_re_nonneg _)
  have h4 : 0 ≤ star (G_B *ᵥ v) ⬝ᵥ (((1 : QMat) - Qᴴ * Q) *ᵥ (G_B *ᵥ v)) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 (G_B *ᵥ v)
  have h5 : 0 ≤ (((δ : ℝ) : ℂ) * (star u ⬝ᵥ u) + ((δ : ℝ) : ℂ) * (star v ⬝ᵥ v) +
      star u ⬝ᵥ (E *ᵥ v) + star (E *ᵥ v) ⬝ᵥ u) := by
    rcases eq_or_lt_of_le hδ with rfl | hδPos
    · -- Case `δ = 0`: `0 - Eᴴ E ⪰ 0` forces `E *ᵥ v = 0`!
      have hEv0 : E *ᵥ v = 0 := by
        have hEnn := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hE).2 v)).1
        have hEqE : star v ⬝ᵥ (((((0 * 0 : ℝ) : ℂ) • (1 : QMat)) - Eᴴ * E) *ᵥ v) =
            -(star (E *ᵥ v) ⬝ᵥ (E *ᵥ v)) := by
          have hEE := dotProduct_mulVec_self E v
          rw [show ((((0 * 0 : ℝ) : ℂ) • (1 : QMat)) - Eᴴ * E) = -(Eᴴ * E) by simp,
            Matrix.neg_mulVec, dotProduct_neg, ← hEE]
        rw [hEqE, Complex.neg_re] at hEnn
        have hNN := (dotProduct_star_self_re_nonneg (E *ᵥ v)).1
        exact (dotProduct_star_self_eq_zero_iff (E *ᵥ v)).mp (by linarith)
      simp [hEv0]
    · -- Case `δ > 0`: multiply by `δ > 0` to get `‖δ u + E v‖² + ⟨v, (δ² I - Eᴴ E) v⟩ ≥ 0`!
      have hScaled :
          ((δ : ℝ) : ℂ) * (((δ : ℝ) : ℂ) * (star u ⬝ᵥ u) + ((δ : ℝ) : ℂ) * (star v ⬝ᵥ v) +
            star u ⬝ᵥ (E *ᵥ v) + star (E *ᵥ v) ⬝ᵥ u) =
          star (((δ : ℝ) : ℂ) • u + E *ᵥ v) ⬝ᵥ (((δ : ℝ) : ℂ) • u + E *ᵥ v) +
          star v ⬝ᵥ (((((δ * δ : ℝ) : ℂ) • (1 : QMat)) - Eᴴ * E) *ᵥ v) := by
        have hEE := dotProduct_mulVec_self E v
        have hS : star ((δ : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := Complex.conj_ofReal δ
        rw [star_add, star_smul, hS, add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, hEE,
          Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul]
        simp only [smul_eq_mul, Complex.ofReal_mul]
        ring
      have hRHS_nn :
          0 ≤ star (((δ : ℝ) : ℂ) • u + E *ᵥ v) ⬝ᵥ (((δ : ℝ) : ℂ) • u + E *ᵥ v) +
            star v ⬝ᵥ (((((δ * δ : ℝ) : ℂ) • (1 : QMat)) - Eᴴ * E) *ᵥ v) :=
        add_nonneg (Complex.nonneg_iff.mpr (dotProduct_star_self_re_nonneg _))
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hE).2 v)
      rw [← hScaled] at hRHS_nn
      have hPairs := Complex.nonneg_iff.mp hRHS_nn
      refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
      · have hRe := hPairs.1
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
        exact nonneg_of_mul_nonneg_right hRe hδPos
      · have hIm := hPairs.2.symm
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hIm
        exact ((mul_eq_zero.mp hIm).resolve_left hδPos.ne').symm
  exact add_nonneg (add_nonneg (add_nonneg h1 h2) (add_nonneg h3 h4)) h5

/-- For any PSD matrix `B₀ : QMat` and `0 < δ`, the regularized matrix `B₀ + δ • 1` has
invertible determinant (`IsUnit (B₀ + δ • 1).det`). -/
theorem posSemidef_add_pos_smul_one_isUnit_det {B₀ : QMat} (hB : B₀.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (B₀ + ((δ : ℝ) : ℂ) • (1 : QMat)).det := by
  have hInj : Function.Injective (B₀ + ((δ : ℝ) : ℂ) • (1 : QMat)).mulVec := by
    intro x y hxy
    have hZero : (B₀ + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hDot : star (x - y) ⬝ᵥ ((B₀ + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ (x - y)) = 0 := by
      rw [hZero, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hDot
    have hRe := congrArg Complex.re hDot
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hRe
    have hBnn : 0 ≤ (star (x - y) ⬝ᵥ (B₀ *ᵥ (x - y))).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (x - y))).1
    have hXnn : 0 ≤ (star (x - y) ⬝ᵥ (x - y)).re := (dotProduct_star_self_re_nonneg (x - y)).1
    have hX0 : (star (x - y) ⬝ᵥ (x - y)).re = 0 := by nlinarith
    exact sub_eq_zero.mp ((dotProduct_star_self_eq_zero_iff (x - y)).mp hX0)
  have hDetNe : (B₀ + ((δ : ℝ) : ℂ) • (1 : QMat)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvNe, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hEq : (B₀ + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ v = (B₀ + ((δ : ℝ) : ℂ) • (1 : QMat)) *ᵥ 0 := by
      rw [hv0, Matrix.mulVec_zero]
    exact hvNe (hInj hEq)
  exact isUnit_iff_ne_zero.mpr hDetNe

/-- **Exact Bidirectional Regularized Bob-Block Schur Complement Equivalence (`0 < δ`):**
For ANY Hermitian `M : Matter` with `(bobBlockB M).PosSemidef` and ANY `0 < δ`, the matrix
`B_δ = bobBlockB M + δ • 1` is strictly positive definite (hence invertible even when
`bobBlockB M` is singular!), and
`(Classification.partialTranspose M + δ • 1).PosSemidef` holds **if and only if**
the regularized Bob-block Schur complement
`((bobBlockA M + δ • 1) - (bobBlockL M)ᴴ * (bobBlockB M + δ • 1)⁻¹ * bobBlockL M).PosSemidef`! -/
theorem shifted_partialTranspose_posSemidef_iff_regularized_schur
    {M : Matter} (hM : M.IsHermitian)
    (hB : (bobBlockB M).PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).PosSemidef ↔
      ((bobBlockA M + ((δ : ℝ) : ℂ) • (1 : QMat)) -
        (bobBlockL M)ᴴ * (bobBlockB M + ((δ : ℝ) : ℂ) • (1 : QMat))⁻¹ *
          bobBlockL M).PosSemidef := by
  let A_δ : QMat := bobBlockA M + ((δ : ℝ) : ℂ) • (1 : QMat)
  let B_δ : QMat := bobBlockB M + ((δ : ℝ) : ℂ) • (1 : QMat)
  let L : QMat := bobBlockL M
  let S : QMat := A_δ - Lᴴ * B_δ⁻¹ * L
  have hUnit : IsUnit B_δ.det := posSemidef_add_pos_smul_one_isUnit_det hB hδ
  have hMulR : B_δ * B_δ⁻¹ = 1 := Matrix.mul_nonsing_inv B_δ hUnit
  have hMulL : B_δ⁻¹ * B_δ = 1 := Matrix.nonsing_inv_mul B_δ hUnit
  have hδ1_H : (((δ : ℝ) : ℂ) • (1 : QMat)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    have hS : star ((δ : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := Complex.conj_ofReal δ
    rw [hS]
  have hAδ_H : A_δ.IsHermitian := (bobBlockA_isHermitian hM).add hδ1_H
  have hBδ_H : B_δ.IsHermitian := (bobBlockB_isHermitian hM).add hδ1_H
  have hBδ_PSD : B_δ.PosSemidef := by
    refine hB.add ?_
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hδ1_H, fun v => ?_⟩
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hV := dotProduct_star_self_re_nonneg v
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hδ.le hV.1
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        ← hV.2, mul_zero]
  have hBδInv_H : B_δ⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian]
    calc
      (B_δ⁻¹)ᴴ = (B_δ⁻¹)ᴴ * (B_δ * B_δ⁻¹) := by rw [hMulR, Matrix.mul_one]
      _ = ((B_δ⁻¹)ᴴ * B_δᴴ) * B_δ⁻¹ := by rw [hBδ_H.eq, Matrix.mul_assoc]
      _ = (B_δ * B_δ⁻¹)ᴴ * B_δ⁻¹ := by rw [← Matrix.conjTranspose_mul]
      _ = B_δ⁻¹ := by rw [hMulR, Matrix.conjTranspose_one, Matrix.one_mul]
  have hS_H : S.IsHermitian := by
    refine hAδ_H.sub ?_
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hBδInv_H.eq,
      Matrix.mul_assoc]
  have hPT_H : (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).IsHermitian := by
    refine (partialTranspose_isHermitian_of_isHermitian hM).add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    have hStar : star ((δ : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := Complex.conj_ofReal δ
    rw [hStar]
  -- Exact Schur completing-the-square identity for EVERY `y = (u, v)`!
  have hSchurId (y : Path → ℂ) :
      let u : Qubit → ℂ := fun a => y (a, 0)
      let v : Qubit → ℂ := fun a => y (a, 1)
      let w : Qubit → ℂ := v + B_δ⁻¹ *ᵥ (L *ᵥ u)
      star y ⬝ᵥ ((Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)) *ᵥ y) =
        star u ⬝ᵥ (S *ᵥ u) + star w ⬝ᵥ (B_δ *ᵥ w) := by
    intro u v w
    have hQ := partialTranspose_add_shift_quadForm hM δ y
    dsimp only at hQ
    rw [hQ]
    have hBw : B_δ *ᵥ w = B_δ *ᵥ v + L *ᵥ u := by
      dsimp only [w]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMulR, Matrix.one_mulVec]
    have hCross1 : star (B_δ⁻¹ *ᵥ (L *ᵥ u)) ⬝ᵥ (B_δ *ᵥ v) = star u ⬝ᵥ (Lᴴ *ᵥ v) := by
      have h1 : star (B_δ⁻¹ *ᵥ (L *ᵥ u)) ⬝ᵥ (B_δ *ᵥ v) =
          star (L *ᵥ u) ⬝ᵥ (B_δ⁻¹ *ᵥ (B_δ *ᵥ v)) := by
        calc
          star (B_δ⁻¹ *ᵥ (L *ᵥ u)) ⬝ᵥ (B_δ *ᵥ v)
              = star ((B_δ⁻¹)ᴴ *ᵥ (L *ᵥ u)) ⬝ᵥ (B_δ *ᵥ v) := by rw [hBδInv_H.eq]
          _ = star (L *ᵥ u) ⬝ᵥ (B_δ⁻¹ *ᵥ (B_δ *ᵥ v)) :=
              (dotProduct_mulVec_conjTranspose B_δ⁻¹ (L *ᵥ u) (B_δ *ᵥ v)).symm
      rw [h1, Matrix.mulVec_mulVec, hMulL, Matrix.one_mulVec]
      calc
        star (L *ᵥ u) ⬝ᵥ v = star ((Lᴴ)ᴴ *ᵥ u) ⬝ᵥ v := by rw [Matrix.conjTranspose_conjTranspose]
        _ = star u ⬝ᵥ (Lᴴ *ᵥ v) := (dotProduct_mulVec_conjTranspose Lᴴ u v).symm
    have hCross2 : star (B_δ⁻¹ *ᵥ (L *ᵥ u)) ⬝ᵥ (L *ᵥ u) = star u ⬝ᵥ ((Lᴴ * B_δ⁻¹ * L) *ᵥ u) := by
      calc
        star (B_δ⁻¹ *ᵥ (L *ᵥ u)) ⬝ᵥ (L *ᵥ u)
            = star ((B_δ⁻¹)ᴴ *ᵥ (L *ᵥ u)) ⬝ᵥ (L *ᵥ u) := by rw [hBδInv_H.eq]
        _ = star (L *ᵥ u) ⬝ᵥ (B_δ⁻¹ *ᵥ (L *ᵥ u)) :=
            (dotProduct_mulVec_conjTranspose B_δ⁻¹ (L *ᵥ u) (L *ᵥ u)).symm
        _ = star ((Lᴴ)ᴴ *ᵥ u) ⬝ᵥ (B_δ⁻¹ *ᵥ (L *ᵥ u)) := by rw [Matrix.conjTranspose_conjTranspose]
        _ = star u ⬝ᵥ (Lᴴ *ᵥ (B_δ⁻¹ *ᵥ (L *ᵥ u))) :=
            (dotProduct_mulVec_conjTranspose Lᴴ u (B_δ⁻¹ *ᵥ (L *ᵥ u))).symm
        _ = star u ⬝ᵥ ((Lᴴ * B_δ⁻¹ * L) *ᵥ u) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change star u ⬝ᵥ (A_δ *ᵥ u) + star v ⬝ᵥ (B_δ *ᵥ v) + star u ⬝ᵥ (Lᴴ *ᵥ v) +
        star v ⬝ᵥ (L *ᵥ u) =
      star u ⬝ᵥ ((A_δ - Lᴴ * B_δ⁻¹ * L) *ᵥ u) + star w ⬝ᵥ (B_δ *ᵥ w)
    rw [hBw, Matrix.sub_mulVec, dotProduct_sub]
    dsimp only [w]
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hCross1, hCross2]
    ring
  constructor
  · intro hPT
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hS_H, fun u => ?_⟩
    let v : Qubit → ℂ := -(B_δ⁻¹ *ᵥ (L *ᵥ u))
    let y : Path → ℂ := fun p => if p.2 = 0 then u p.1 else v p.1
    have hId := hSchurId y
    have hy0 : (fun a => y (a, 0)) = u := by ext a; simp [y]
    have hy1 : (fun a => y (a, 1)) = v := by ext a; simp [y]
    have hw0 : v + B_δ⁻¹ *ᵥ (L *ᵥ u) = 0 := by simp [v]
    dsimp only at hId
    rw [hy0, hy1, hw0, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hId
    rw [← hId]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPT).2 y
  · intro hS_PSD
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hPT_H, fun y => ?_⟩
    rw [hSchurId y]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_PSD).2 _)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hBδ_PSD).2 _)

/-- Explicit pure mediator edge packet `v = a • e_i + (b * star (H i j)) • e_j` on a phase edge `(i, j)`. -/
def edgePacket (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (a b : ℝ) : Bus B → ℂ :=
  fun k => (if k = i then (a : ℂ) else 0) + (if k = j then (b : ℂ) * star (H i j) else 0)

/-- Exact squared Euclidean norm `‖edgePacket H i j a b‖² = a² + b² |H_{ij}|²` (for `i ≠ j`). -/
def edgePacketNormSq (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (a b : ℝ) : ℝ :=
  a * a + b * b * Complex.normSq (H i j)

/-- Rank-1 PSD mediator matrix `|v⟩⟨v|` of `edgePacket H i j a b`. -/
def edgePacketProj (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (a b : ℝ) :
    CMatrix (Bus B) (Bus B) :=
  Matrix.vecMulVec (edgePacket H i j a b) (star (edgePacket H i j a b))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem edgePacketNormSq_nonneg (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (a b : ℝ) :
    0 ≤ edgePacketNormSq H i j a b :=
  add_nonneg (mul_self_nonneg a) (mul_nonneg (mul_self_nonneg b) (Complex.normSq_nonneg _))

private theorem vecMulVec_star_posSemidef {n : Type*} [Fintype n] (v : n → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  have hH : (Matrix.vecMulVec v (star v)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext r c
    simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun y => ?_⟩
  have hEq : star y ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ y) =
      star (star v ⬝ᵥ y) * (star v ⬝ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hEq, star_mul_self_eq_normSq]
  exact Complex.nonneg_iff.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩

omit [Nonempty B] in
theorem edgePacketProj_posSemidef (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (a b : ℝ) :
    (edgePacketProj H i j a b).PosSemidef :=
  vecMulVec_star_posSemidef (edgePacket H i j a b)

/-- **Exact Pure-Packet Algebraic Identity (`terminalPT (|v⟩⟨v|) + (η ‖v‖²) I = shiftedEdgePencil`):**
For EVERY phase edge `e : Qubit ↪ Bus B` (`H (e 0) (e 1) ≠ 0`), EVERY `η, a, b : ℝ`, the
shifted partial transpose of the terminal output on the explicit pure packet `edgePacketProj`
equals `shiftedEdgePencil ctx H (e 0) (e 1) η a b` IDENTICALLY! -/
theorem terminalPT_edgePacket_add_shift_eq_shiftedEdgePencil (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ k, H k k = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Bus B) (hEdge : H (e 0) (e 1) ≠ 0) (η a b : ℝ) :
    terminalPT ctx (edgePacketProj H (e 0) (e 1) a b) +
      ((η * edgePacketNormSq H (e 0) (e 1) a b : ℝ) : ℂ) • (1 : Matter) =
      shiftedEdgePencil ctx H (e 0) (e 1) η a b := by
  have hNe01 : e 0 ≠ e 1 := fun h => by
    have h01 : (0 : Qubit) = 1 := e.injective h
    exact zero_ne_one h01
  let ρ₂ : QMat := fun p q =>
    match p, q with
    | 0, 0 => ((a * a : ℝ) : ℂ)
    | 0, 1 => ((a * b : ℝ) : ℂ) * H (e 0) (e 1)
    | 1, 0 => ((a * b : ℝ) : ℂ) * star (H (e 0) (e 1))
    | 1, 1 => ((b * b * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ)
  have hEmbed : edgePacketProj H (e 0) (e 1) a b = embedMatrix e ρ₂ := by
    ext r c
    by_cases hr0 : r = e 0
    · subst hr0
      by_cases hc0 : c = e 0
      · subst hc0
        rw [embedMatrix_image]
        simp [edgePacketProj, edgePacket, Matrix.vecMulVec_apply, hNe01, ρ₂]
      · by_cases hc1 : c = e 1
        · subst hc1
          rw [embedMatrix_image]
          have hStarB : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
          simp only [edgePacketProj, edgePacket, Matrix.vecMulVec_apply, Pi.star_apply,
            ↓reduceIte, hNe01, hNe01.symm, add_zero, zero_add, star_mul', star_star, hStarB, ρ₂]
          push_cast; ring
        · have hcNot : c ∉ Set.range e := by
            rintro ⟨q, rfl⟩
            fin_cases q
            · exact hc0 rfl
            · exact hc1 rfl
          rw [embedMatrix_off_range e ρ₂ (e 0) c (Or.inr hcNot)]
          simp [edgePacketProj, edgePacket, Matrix.vecMulVec_apply, hc0, hc1]
    · by_cases hr1 : r = e 1
      · subst hr1
        by_cases hc0 : c = e 0
        · subst hc0
          rw [embedMatrix_image]
          have hStarA : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
          simp only [edgePacketProj, edgePacket, Matrix.vecMulVec_apply, Pi.star_apply,
            ↓reduceIte, hNe01, hNe01.symm, add_zero, zero_add, hStarA, ρ₂]
          push_cast; ring
        · by_cases hc1 : c = e 1
          · subst hc1
            rw [embedMatrix_image]
            have hNorm : star (H (e 0) (e 1)) * H (e 0) (e 1) =
                ((Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) :=
              star_mul_self_eq_normSq (H (e 0) (e 1))
            have hStarB : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
            simp only [edgePacketProj, edgePacket, Matrix.vecMulVec_apply, Pi.star_apply,
              ↓reduceIte, hNe01.symm, zero_add, star_mul', star_star, hStarB, ρ₂]
            calc
              (b : ℂ) * star (H (e 0) (e 1)) * ((b : ℂ) * H (e 0) (e 1))
                  = ((b : ℂ) * (b : ℂ)) * (star (H (e 0) (e 1)) * H (e 0) (e 1)) := by ring
              _ = ((b * b * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) := by
                  rw [hNorm]; push_cast; ring
          · have hcNot : c ∉ Set.range e := by
              rintro ⟨q, rfl⟩
              fin_cases q
              · exact hc0 rfl
              · exact hc1 rfl
            rw [embedMatrix_off_range e ρ₂ (e 1) c (Or.inr hcNot)]
            simp [edgePacketProj, edgePacket, Matrix.vecMulVec_apply, hc0, hc1]
      · have hrNot : r ∉ Set.range e := by
          rintro ⟨q, rfl⟩
          fin_cases q
          · exact hr0 rfl
          · exact hr1 rfl
        rw [embedMatrix_off_range e ρ₂ r c (Or.inl hrNot)]
        simp [edgePacketProj, edgePacket, Matrix.vecMulVec_apply, hr0, hr1]
  rw [hEmbed, embedMatrix_terminalPT_eq ctx H hH hDiag hNe hKer e hEdge ρ₂]
  have hNormNe : (Complex.normSq (H (e 0) (e 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hEdge).ne'
  have hCoeff :
      (H (e 0) (e 1) * ρ₂ 1 0 + star (H (e 0) (e 1)) * ρ₂ 0 1) /
        (Complex.normSq (H (e 0) (e 1)) : ℂ) = ((2 * a * b : ℝ) : ℂ) := by
    have h1 : H (e 0) (e 1) * star (H (e 0) (e 1)) = (Complex.normSq (H (e 0) (e 1)) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have h2 : star (H (e 0) (e 1)) * H (e 0) (e 1) = (Complex.normSq (H (e 0) (e 1)) : ℂ) :=
      star_mul_self_eq_normSq (H (e 0) (e 1))
    change (H (e 0) (e 1) * (((a * b : ℝ) : ℂ) * star (H (e 0) (e 1))) +
        star (H (e 0) (e 1)) * (((a * b : ℝ) : ℂ) * H (e 0) (e 1))) /
        (Complex.normSq (H (e 0) (e 1)) : ℂ) = ((2 * a * b : ℝ) : ℂ)
    have hNum :
        H (e 0) (e 1) * (((a * b : ℝ) : ℂ) * star (H (e 0) (e 1))) +
          star (H (e 0) (e 1)) * (((a * b : ℝ) : ℂ) * H (e 0) (e 1)) =
        ((2 * a * b : ℝ) : ℂ) * (Complex.normSq (H (e 0) (e 1)) : ℂ) := by
      calc
        H (e 0) (e 1) * (((a * b : ℝ) : ℂ) * star (H (e 0) (e 1))) +
            star (H (e 0) (e 1)) * (((a * b : ℝ) : ℂ) * H (e 0) (e 1))
            = ((a * b : ℝ) : ℂ) * (H (e 0) (e 1) * star (H (e 0) (e 1))) +
              ((a * b : ℝ) : ℂ) * (star (H (e 0) (e 1)) * H (e 0) (e 1)) := by ring
        _ = ((2 * a * b : ℝ) : ℂ) * (Complex.normSq (H (e 0) (e 1)) : ℂ) := by
            rw [h1, h2]; push_cast; ring
    rw [hNum, mul_div_cancel_right₀ _ hNormNe]
  rw [hCoeff]
  dsimp only [shiftedEdgePencil, edgePacketNormSq, ρ₂]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Helper: `terminalMatter ctx ρ` is PSD whenever `ρ : CMatrix (Bus B) (Bus B)` is PSD. -/
theorem terminalMatter_posSemidef_of_posSemidef (ctx : QuantumContext B)
    {ρ : CMatrix (Bus B) (Bus B)} (hρ : ρ.PosSemidef) :
    (terminalMatter ctx ρ).PosSemidef := by
  have hKron : (ctx.ω.matrix ⊗ₖ ρ).PosSemidef := ctx.ω.positive.kronecker hρ
  have hConj : (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ).PosSemidef := by
    have h1 := hKron.mul_mul_conjTranspose_same ctx.T
    simpa [Matrix.mul_assoc] using h1
  exact partialTraceRight_posSemidef hConj

/-- Direct corollary: zero-inversion Gram+Error contraction on `terminalMatter ctx (edgePacketProj ...)`
immediately discharges `shiftedEdgePencil ctx H (e 0) (e 1) η a b ⪰ 0`! -/
theorem shiftedEdgePencil_posSemidef_of_gram_contraction (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ k, H k k = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Bus B) (hEdge : H (e 0) (e 1) ≠ 0) {η : ℝ} (hη : 0 ≤ η) (a b : ℝ)
    (G_A G_B Q E : QMat)
    (hA : (bobBlockA (terminalMatter ctx (edgePacketProj H (e 0) (e 1) a b)) - G_Aᴴ * G_A).PosSemidef)
    (hB : (bobBlockB (terminalMatter ctx (edgePacketProj H (e 0) (e 1) a b)) - G_Bᴴ * G_B).PosSemidef)
    (hQ : ((1 : QMat) - Qᴴ * Q).PosSemidef)
    (hE : (((( (η * edgePacketNormSq H (e 0) (e 1) a b) *
        (η * edgePacketNormSq H (e 0) (e 1) a b) : ℝ) : ℂ) • (1 : QMat)) - Eᴴ * E).PosSemidef)
    (hL : (bobBlockL (terminalMatter ctx (edgePacketProj H (e 0) (e 1) a b)))ᴴ =
      G_Aᴴ * Q * G_B + E) :
    (shiftedEdgePencil ctx H (e 0) (e 1) η a b).PosSemidef := by
  rw [← terminalPT_edgePacket_add_shift_eq_shiftedEdgePencil ctx H hH hDiag hNe hKer e hEdge η a b]
  have hM := (terminalMatter_posSemidef_of_posSemidef ctx (edgePacketProj_posSemidef H (e 0) (e 1) a b)).isHermitian
  exact shifted_partialTranspose_posSemidef_of_gram_contraction hM
    (mul_nonneg hη (edgePacketNormSq_nonneg H (e 0) (e 1) a b)) G_A G_B Q E hA hB hQ hE hL

/-! ## Section 3: Canonical Coalesced Strictly Alternating Same-Site Run Reduction -/

/-- Site tag of a local letter (`true` for Alice `.siteA`, `false` for Bob `.siteB`). -/
def letterIsSiteA {B : Type*} : LocalLetter B → Bool
  | .siteA _ => true
  | .siteB _ => false

/-- Strict alternation predicate on a list of local letters: no two adjacent letters act on
the same site. -/
def IsAlternatingLetters {B : Type*} : List (LocalLetter B) → Prop
  | [] => True
  | [_] => True
  | l₁ :: l₂ :: rest => letterIsSiteA l₁ ≠ letterIsSiteA l₂ ∧ IsAlternatingLetters (l₂ :: rest)

/-- Canonical same-site run coalescing: merges consecutive `.siteA` letters via
`localLiftA g₂ * localLiftA g₁ = localLiftA (g₂ * g₁)` and consecutive `.siteB` letters via
`localLiftB g₂ * localLiftB g₁ = localLiftB (g₂ * g₁)` (matching `localCircuit`'s rightmost-first
product order!). Terminates structurally by strictly decreasing list length. -/
def coalesceLetters : List (LocalLetter B) → List (LocalLetter B)
  | [] => []
  | [l] => [l]
  | .siteA g₁ :: .siteA g₂ :: rest => coalesceLetters (.siteA (g₂ * g₁) :: rest)
  | .siteB g₁ :: .siteB g₂ :: rest => coalesceLetters (.siteB (g₂ * g₁) :: rest)
  | .siteA g₁ :: .siteB g₂ :: rest => .siteA g₁ :: coalesceLetters (.siteB g₂ :: rest)
  | .siteB g₁ :: .siteA g₂ :: rest => .siteB g₁ :: coalesceLetters (.siteA g₂ :: rest)
termination_by word => word.length

omit [DecidableEq B] [Nonempty B] in
/-- `coalesceLetters` preserves the head site on every nonempty word. -/
theorem coalesceLetters_head_site :
    ∀ (l : LocalLetter B) (rest : List (LocalLetter B)),
      ∃ l' tail', coalesceLetters (l :: rest) = l' :: tail' ∧
        letterIsSiteA l' = letterIsSiteA l := by
  intro l rest
  have hLen : ∀ n : ℕ, ∀ (l : LocalLetter B) (rest : List (LocalLetter B)),
      rest.length = n →
      ∃ l' tail', coalesceLetters (l :: rest) = l' :: tail' ∧
        letterIsSiteA l' = letterIsSiteA l := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l rest hlen
      cases rest with
      | nil =>
        refine ⟨l, [], ?_, rfl⟩
        simp [coalesceLetters]
      | cons l₂ tail =>
        cases l with
        | siteA g₁ =>
          cases l₂ with
          | siteA g₂ =>
            have hRec := ih tail.length (by simp [← hlen]) (.siteA (g₂ * g₁)) tail rfl
            rcases hRec with ⟨l', tail', hEq, hSite⟩
            refine ⟨l', tail', ?_, hSite⟩
            simpa [coalesceLetters] using hEq
          | siteB g₂ =>
            refine ⟨.siteA g₁, coalesceLetters (.siteB g₂ :: tail), ?_, rfl⟩
            simp [coalesceLetters]
        | siteB g₁ =>
          cases l₂ with
          | siteA g₂ =>
            refine ⟨.siteB g₁, coalesceLetters (.siteA g₂ :: tail), ?_, rfl⟩
            simp [coalesceLetters]
          | siteB g₂ =>
            have hRec := ih tail.length (by simp [← hlen]) (.siteB (g₂ * g₁)) tail rfl
            rcases hRec with ⟨l', tail', hEq, hSite⟩
            refine ⟨l', tail', ?_, hSite⟩
            simpa [coalesceLetters] using hEq
  exact hLen rest.length l rest rfl

omit [DecidableEq B] [Nonempty B] in
/-- `coalesceLetters word` is strictly alternating for EVERY `word : List (LocalLetter B)`. -/
theorem coalesceLetters_isAlternating (word : List (LocalLetter B)) :
    IsAlternatingLetters (coalesceLetters word) := by
  have hLen : ∀ n : ℕ, ∀ w : List (LocalLetter B), w.length = n →
      IsAlternatingLetters (coalesceLetters w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen
      cases w with
      | nil => simp [coalesceLetters, IsAlternatingLetters]
      | cons l₁ r₁ =>
        cases r₁ with
        | nil => simp [coalesceLetters, IsAlternatingLetters]
        | cons l₂ tail =>
          cases l₁ with
          | siteA g₁ =>
            cases l₂ with
            | siteA g₂ =>
              simpa [coalesceLetters] using ih (tail.length + 1) (by simp [← hlen])
                (.siteA (g₂ * g₁) :: tail) rfl
            | siteB g₂ =>
              rw [coalesceLetters]
              have hTail := ih (tail.length + 1) (by simp [← hlen]) (.siteB g₂ :: tail) rfl
              obtain ⟨l', tail', hEq, hSite⟩ := coalesceLetters_head_site (.siteB g₂) tail
              rw [hEq] at hTail ⊢
              exact ⟨by rw [hSite]; simp [letterIsSiteA], hTail⟩
          | siteB g₁ =>
            cases l₂ with
            | siteA g₂ =>
              rw [coalesceLetters]
              have hTail := ih (tail.length + 1) (by simp [← hlen]) (.siteA g₂ :: tail) rfl
              obtain ⟨l', tail', hEq, hSite⟩ := coalesceLetters_head_site (.siteA g₂) tail
              rw [hEq] at hTail ⊢
              exact ⟨by rw [hSite]; simp [letterIsSiteA], hTail⟩
            | siteB g₂ =>
              simpa [coalesceLetters] using ih (tail.length + 1) (by simp [← hlen])
                (.siteB (g₂ * g₁) :: tail) rfl
  exact hLen word.length word rfl

omit [Nonempty B] in
/-- `coalesceLetters` preserves `localCircuit` IDENTICALLY! -/
theorem localCircuit_coalesceLetters (word : List (LocalLetter B)) :
    localCircuit (coalesceLetters word) = localCircuit word := by
  have hLen : ∀ n : ℕ, ∀ w : List (LocalLetter B), w.length = n →
      localCircuit (coalesceLetters w) = localCircuit w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen
      cases w with
      | nil => simp [coalesceLetters]
      | cons l₁ r₁ =>
        cases r₁ with
        | nil => simp [coalesceLetters]
        | cons l₂ tail =>
          cases l₁ with
          | siteA g₁ =>
            cases l₂ with
            | siteA g₂ =>
              rw [coalesceLetters, ih (tail.length + 1) (by simp [← hlen])
                (.siteA (g₂ * g₁) :: tail) rfl]
              simp only [localCircuit, LocalLetter.toMatrix,
                HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul, Matrix.mul_assoc]
            | siteB g₂ =>
              rw [coalesceLetters, localCircuit,
                ih (tail.length + 1) (by simp [← hlen]) (.siteB g₂ :: tail) rfl]
              rfl
          | siteB g₁ =>
            cases l₂ with
            | siteA g₂ =>
              rw [coalesceLetters, localCircuit,
                ih (tail.length + 1) (by simp [← hlen]) (.siteA g₂ :: tail) rfl]
              rfl
            | siteB g₂ =>
              rw [coalesceLetters, ih (tail.length + 1) (by simp [← hlen])
                (.siteB (g₂ * g₁) :: tail) rfl]
              simp only [localCircuit, LocalLetter.toMatrix,
                HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul, Matrix.mul_assoc]
  exact hLen word.length word rfl

/-- `coalesceLetters` preserves `ctx.G`-membership of every coalesced run (via `ctx.hG_mul`). -/
theorem coalesceLetters_mem_G (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∀ l ∈ coalesceLetters word, l.toMatrix ∈ ctx.G := by
  have hLen : ∀ n : ℕ, ∀ w : List (LocalLetter B), w.length = n →
      (∀ l ∈ w, l.toMatrix ∈ ctx.G) → ∀ l ∈ coalesceLetters w, l.toMatrix ∈ ctx.G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hw
      cases w with
      | nil =>
        intro l hl; simp [coalesceLetters] at hl
      | cons l₁ r₁ =>
        cases r₁ with
        | nil =>
          simpa [coalesceLetters] using hw
        | cons l₂ tail =>
          have h1 : l₁.toMatrix ∈ ctx.G := hw l₁ (by simp)
          have h2 : l₂.toMatrix ∈ ctx.G := hw l₂ (by simp)
          have hTail : ∀ l ∈ tail, l.toMatrix ∈ ctx.G := fun l hl => hw l (by simp [hl])
          cases l₁ with
          | siteA g₁ =>
            cases l₂ with
            | siteA g₂ =>
              rw [coalesceLetters]
              refine ih (tail.length + 1) (by simp [← hlen]) (.siteA (g₂ * g₁) :: tail) rfl ?_
              intro l hl
              simp only [List.mem_cons] at hl
              rcases hl with rfl | hl
              · change localLiftA (g₂ * g₁) ∈ ctx.G
                rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
                exact ctx.hG_mul _ h2 _ h1
              · exact hTail l hl
            | siteB g₂ =>
              rw [coalesceLetters]
              intro l hl
              simp only [List.mem_cons] at hl
              rcases hl with rfl | hl
              · exact h1
              · exact ih (tail.length + 1) (by simp [← hlen]) (.siteB g₂ :: tail) rfl
                  (fun x hx => hw x (by simp [hx])) l hl
          | siteB g₁ =>
            cases l₂ with
            | siteA g₂ =>
              rw [coalesceLetters]
              intro l hl
              simp only [List.mem_cons] at hl
              rcases hl with rfl | hl
              · exact h1
              · exact ih (tail.length + 1) (by simp [← hlen]) (.siteA g₂ :: tail) rfl
                  (fun x hx => hw x (by simp [hx])) l hl
            | siteB g₂ =>
              rw [coalesceLetters]
              refine ih (tail.length + 1) (by simp [← hlen]) (.siteB (g₂ * g₁) :: tail) rfl ?_
              intro l hl
              simp only [List.mem_cons] at hl
              rcases hl with rfl | hl
              · change localLiftB (g₂ * g₁) ∈ ctx.G
                rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]
                exact ctx.hG_mul _ h2 _ h1
              · exact hTail l hl
  exact hLen word.length word rfl hWord

/-- Every coalesced Bob run `.siteB gB ∈ coalesceLetters word` satisfies `IsPureChoiA h.H gB`
AND `InStrictB2L h.H ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c)` for all `s, t, c, d`. -/
theorem coalesceLetters_bob_pureChoi (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (gB : SiteGate B) (hgB : LocalLetter.siteB gB ∈ coalesceLetters word) :
    IsPureChoiA h.H gB ∧
      ∀ s t c d : Qubit, InStrictB2L h.H ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) := by
  have hMem : localLiftB gB ∈ ctx.G := coalesceLetters_mem_G ctx word hWord (.siteB gB) hgB
  exact ⟨eq_tilted_localB_pureChoi ctx h gB hMem,
    fun s t c d => bob_pureChoi_busBlock_mul_inStrictB2L ctx h gB hMem s t c d⟩

/-- Every coalesced Alice run `.siteA gA ∈ coalesceLetters word` satisfies EITHER
`IsPureChoiA h.H gA` OR has the unconditional bounded Type II local reducing space
`W_c` (`dim ≤ 4|C| ≤ 8`) whose orthogonal projector conjugates under `gA` to a bare bus
projector `1 ⊗ Q_bare` (`Module #122` §2)! -/
theorem coalesceLetters_alice_structural_dichotomy (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (gA : SiteGate B) (hgA : LocalLetter.siteA gA ∈ coalesceLetters word) :
    IsPureChoiA h.H gA ∨
      (¬ IsPureChoiA h.H gA ∧
        ∀ c : GraphComp h.H h.hermitian,
          Module.finrank ℂ (typeIIReducingSpace h.H h.hermitian gA c) ≤
            4 * (compSet h.H h.hermitian c).card ∧
          ∃ (P_W Q_bare : CMatrix (Bus B) (Bus B)),
            P_W.IsHermitian ∧ P_W * P_W = P_W ∧
            Q_bare.IsHermitian ∧ Q_bare * Q_bare = Q_bare ∧
            gA * ((1 : QMat) ⊗ₖ P_W) * gAᴴ = (1 : QMat) ⊗ₖ Q_bare) := by
  have hMem : localLiftA gA ∈ ctx.G := coalesceLetters_mem_G ctx word hWord (.siteA gA) hgA
  by_cases hP : IsPureChoiA h.H gA
  · exact Or.inl hP
  · refine Or.inr ⟨hP, fun c => ?_⟩
    refine ⟨(typeII_W_finrank_le ctx h gA hMem c).1, ?_⟩
    obtain ⟨P_W, Q_bare, hPH, hPsq, _, _, hConj, hQH, hQsq, _⟩ :=
      typeII_W_proj_conjugates_to_bare_bus_proj ctx h gA hMem c
    exact ⟨P_W, Q_bare, hPH, hPsq, hQH, hQsq, hConj⟩

/-! ## Section 4: Unified Crossed-Gram Assembly Feeding Original `V2.V.ROWS.Q.3.EQ_TILTED` Consumer -/

/-- Regularized shifted-PT margin certificate on a PSD two-qubit output `M : Matter` at slack `δ`:
satisfied by EITHER
1. a zero-inversion Bob-block Gram+Error contraction `Lᴴ = G_Aᴴ Q G_B + E` (`‖Q‖ ≤ 1, ‖E‖ ≤ δ`), OR
2. (when `0 < δ`) nonnegativity of the regularized Bob-block Schur complement
   `(bobBlockA M + δ • 1) - (bobBlockL M)ᴴ * (bobBlockB M + δ • 1)⁻¹ * bobBlockL M ⪰ 0`! -/
def HasRegularizedPacketMargin (M : Matter) (δ : ℝ) : Prop :=
  (0 ≤ δ ∧ ∃ G_A G_B Q E : QMat,
    (bobBlockA M - G_Aᴴ * G_A).PosSemidef ∧
    (bobBlockB M - G_Bᴴ * G_B).PosSemidef ∧
    ((1 : QMat) - Qᴴ * Q).PosSemidef ∧
    ((((δ * δ : ℝ) : ℂ) • (1 : QMat)) - Eᴴ * E).PosSemidef ∧
    (bobBlockL M)ᴴ = G_Aᴴ * Q * G_B + E) ∨
  (0 < δ ∧
    ((bobBlockA M + ((δ : ℝ) : ℂ) • (1 : QMat)) -
      (bobBlockL M)ᴴ * (bobBlockB M + ((δ : ℝ) : ℂ) • (1 : QMat))⁻¹ *
        bobBlockL M).PosSemidef)

theorem shifted_partialTranspose_posSemidef_of_hasRegularizedPacketMargin
    {M : Matter} (hM : M.PosSemidef) {δ : ℝ} (hReg : HasRegularizedPacketMargin M δ) :
    (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  rcases hReg with ⟨hδ, G_A, G_B, Q, E, hA, hB, hQ, hE, hL⟩ | ⟨hδ, hSchur⟩
  · exact shifted_partialTranspose_posSemidef_of_gram_contraction hM.isHermitian hδ
      G_A G_B Q E hA hB hQ hE hL
  · exact (shifted_partialTranspose_posSemidef_iff_regularized_schur hM.isHermitian
      (bobBlockB_posSemidef hM) hδ).mpr hSchur

/-- **Complete Unconditional Alternating Crossed-Gram Structural Package for `EQ_TILTED`:**
Bundles Sections 1, 2, and 3 unconditionally for ANY `EquatorialTiltedMatchingContext ctx`
realized by `ctx.T = localCircuit word` (zero product-`ω` or `ω`-invertibility assumptions!):
- Canonical strictly alternating coalesced word `word' = coalesceLetters word` with
  `localCircuit word' = ctx.T` and `∀ l ∈ word', l.toMatrix ∈ ctx.G`;
- Every Bob run `.siteB gB ∈ word'` satisfies `IsPureChoiA h.H gB`, `V_{td}ᴴ V_{sc} ∈ Diag + ℂ h.H`,
  and component-local correlated crossed-block trace vanishing for EVERY `W ∈ ctx.G` and shadow
  kernel probe `X`;
- Every phase edge `(e 0, e 1)` satisfies the exact pure-packet identity
  `terminalPT ctx (edgePacketProj ...) + (η ‖v‖²) I = shiftedEdgePencil ...`. -/
theorem eq_tilted_coalesced_alternating_packet_package (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word) :
    let word' := coalesceLetters word
    IsAlternatingLetters word' ∧
    ctx.T = localCircuit word' ∧
    (∀ l ∈ word', l.toMatrix ∈ ctx.G) ∧
    (∀ gB, LocalLetter.siteB gB ∈ word' →
      IsPureChoiA h.H gB ∧
      (∀ s t c d : Qubit, InStrictB2L h.H ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c)) ∧
      (∀ (W : WholeGate B), W ∈ ctx.G →
        ∀ (X : CMatrix (Bus B) (Bus B)), InQuantumShadowKernel ctx.ω.matrix ctx.T X →
          ∀ a₁ a₂ s t : Qubit,
            ∑ C : GraphComp h.H h.hermitian, ∑ c : Qubit, ∑ d : Qubit,
              ((compProj h.H h.hermitian C * ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c) *
                  compProj h.H h.hermitian C) *
                (compProj h.H h.hermitian C * prefixCrossedBlock ctx W X a₁ a₂ c d *
                  compProj h.H h.hermitian C)).trace = 0)) ∧
    (∀ (e : Qubit ↪ Bus B), h.H (e 0) (e 1) ≠ 0 → ∀ η a b : ℝ,
      terminalPT ctx (edgePacketProj h.H (e 0) (e 1) a b) +
        ((η * edgePacketNormSq h.H (e 0) (e 1) a b : ℝ) : ℂ) • (1 : Matter) =
        shiftedEdgePencil ctx h.H (e 0) (e 1) η a b) := by
  intro word'
  refine ⟨coalesceLetters_isAlternating word, hT.trans (localCircuit_coalesceLetters word).symm,
    coalesceLetters_mem_G ctx word hWord, ?_, ?_⟩
  · intro gB hgB
    have hMem : localLiftB gB ∈ ctx.G := coalesceLetters_mem_G ctx word hWord (.siteB gB) hgB
    obtain ⟨hPC, hInL⟩ := coalesceLetters_bob_pureChoi ctx h word hWord gB hgB
    exact ⟨hPC, hInL, fun W hW X hX a₁ a₂ s t =>
      eq_tilted_correlated_crossed_block_component_trace_zero ctx h W hW gB hMem X hX a₁ a₂ s t⟩
  · intro e hEdge η a b
    exact terminalPT_edgePacket_add_shift_eq_shiftedEdgePencil ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel e hEdge η a b

/-- **Unified Crossed-Gram Assembly for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Directly feeds the original Lean consumer `quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin`
(`EqTiltedNonPureClose.lean:1762`):
- **Branch 1 (`PureChoiA`):** 100% UNCONDITIONAL closure (ZERO extra premises!).
- **Branch 2 (Non-`PureChoiA`, Type I + Type II):** Discharged by `HasRegularizedPacketMargin`
  (either zero-inversion Bob-block Gram+Error contraction `Lᴴ = G_Aᴴ Q G_B + E` OR regularized
  Bob-block Schur complement `(A + δ I) - Lᴴ (B + δ I)⁻¹ L ⪰ 0`) on every isolated singleton
  packet `Matrix.single i i 1` (`δ = 11/1000`) and every phase-edge packet
  `edgePacketProj h.H (ed 0) (ed 1) a b` (`δ = (11/1000) * edgePacketNormSq h.H (ed 0) (ed 1) a b`).
  (At `(a, b) = (0, 0)`, `shiftedEdgePencil` vanishes identically so zero margin is required.) -/
theorem quantum_strict_b2_r3_eq_tilted_crossedGram_not_gie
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
            HasRegularizedPacketMargin
              (terminalMatter ctx (Matrix.single i i (1 : ℂ))) (11 / 1000 : ℝ)) ∧
          (∀ (ed : Qubit ↪ Bus (Fin rest)), h.H (ed 0) (ed 1) ≠ 0 →
            ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
              HasRegularizedPacketMargin
                (terminalMatter ctx (edgePacketProj h.H (ed 0) (ed 1) a b))
                ((11 / 1000 : ℝ) * edgePacketNormSq h.H (ed 0) (ed 1) a b))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin
    kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx hLayout hω hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hNonPure⟩ := hCtx rest hrest e ctx hLayout hω hCirc
  refine ⟨h, fun hExists => ?_⟩
  obtain ⟨hSingReg, hEdgeReg⟩ := hNonPure hExists
  refine ⟨?_, ?_⟩
  · intro i hIso
    have hSinglePSD : (Matrix.single i i (1 : ℂ) : CMatrix (Bus (Fin rest)) (Bus (Fin rest))).PosSemidef := by
      have hEq : (Matrix.single i i (1 : ℂ) : CMatrix (Bus (Fin rest)) (Bus (Fin rest))) =
          Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
        ext r c
        simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
        by_cases hr : i = r <;> by_cases hc : i = c
        · subst hr; subst hc; simp
        · subst hr; simp [hc, Ne.symm hc]
        · subst hc; simp [hr, Ne.symm hr]
        · simp [hr, hc, Ne.symm hr, Ne.symm hc]
      rw [hEq]
      exact vecMulVec_star_posSemidef (Pi.single i (1 : ℂ))
    exact shifted_partialTranspose_posSemidef_of_hasRegularizedPacketMargin
      (terminalMatter_posSemidef_of_posSemidef ctx hSinglePSD) (hSingReg i hIso)
  · intro ed hEdge a b
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hZero : shiftedEdgePencil ctx h.H (ed 0) (ed 1) (11 / 1000 : ℝ) 0 0 = 0 := by
        simp [shiftedEdgePencil]
      rw [hZero]
      exact Matrix.PosSemidef.zero
    · have hNe : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hab
      rw [← terminalPT_edgePacket_add_shift_eq_shiftedEdgePencil ctx h.H h.hermitian
        h.diagonal_zero h.nonzero h.kernel ed hEdge (11 / 1000 : ℝ) a b]
      exact shifted_partialTranspose_posSemidef_of_hasRegularizedPacketMargin
        (terminalMatter_posSemidef_of_posSemidef ctx (edgePacketProj_posSemidef h.H (ed 0) (ed 1) a b))
        (hEdgeReg ed hEdge a b hNe)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCrossedGram
