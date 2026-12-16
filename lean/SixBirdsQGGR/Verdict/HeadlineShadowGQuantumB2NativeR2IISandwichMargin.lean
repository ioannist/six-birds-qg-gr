import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIPhaseQuad
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift

/-!
# One-Site Local-Letter Sandwich Law, Label-Block Product-Unitary Obstruction,
and Exact Shifted Dual-Projection Endpoint (`Φ_T^*(P^{Γ_B}) + (11/1000) I ⪰ 0`)
for `V2.V.ROWS.Q.2.II` (`ROUTE-B2-R2-II-LOCAL-LETTER-SANDWICH-MARGIN`)

Strictly additive Lean 4 mechanization of `ROUTE-B2-R2-II-LOCAL-LETTER-SANDWICH-MARGIN`
over an **arbitrary finite nonempty bus** `{B : Type} [Fintype B] [DecidableEq B] [Nonempty B]`
(ZERO flatness, `|B| = 2`, opposite-order-only, or PPT-only narrowing):

1. **Section 1 — Primal/Dual `⟨T, D⟩` Orbits & Unconditional One-Site Local-Letter Sandwich Law:**
   - Defines `TDGroup ctx`, the primal strict-kernel orbit `primalTDOrbit ctx` (`N`), and the dual
     readout orbit `dualTDReadoutOrbit ctx` (`S`) generated from native matter (`M ⊗ 1`) and
     population (`1 ⊗ E_{jj}`) observables under conjugation by `⟨T, D⟩`.
   - Proves unconditionally from `ctx.hG_*` and `ctx.hAnn` that `S ⊥ N` and that every admitted
     operator `L ∈ ctx.G` (in particular every actual one-site letter `l ∈ wordLetters` of
     `ctx.T = localCircuit wordLetters`) satisfies `IsSandwichAdmissible ctx L`:
     `∀ A ∈ S, ∀ Y ∈ N, Tr(A * L * Y * Lᴴ) = 0 ∧ Tr(A * Lᴴ * Y * L) = 0`.
   - Extracts the steered one-site matter annihilation identity for both `localLiftA` and `localLiftB`.

2. **Section 2 — Universal Label-Block Product-Unitary Reduction & Full-Block Sandwich Dichotomy:**
   - Proves that if every letter `l ∈ word` commutes with `labelProj k = 1 ⊗ E_{kk}`, then
     `localCircuit word` commutes with `labelProj k` and restricts on label `k` to a local product
     unitary `(UA ⊗ₖ UB)`, making `terminalMatter ctx (E_{kk})` separable and PPT — immediately
     excluding any NPT block (`false_of_word_comm_labelProj_and_npt_block`).
   - Proves the general full-block sandwich dichotomy (`sandwich_labelProj_dichotomy_of_full_block`):
     whenever `S` contains `E_{kk} ⊗ M_4` and `N` contains rank-1 blocks `E_{j,k} ⊗ |p⟩⟨q|` covering
     both Alice states at a fixed Bob index and both Bob states at a fixed Alice index, EVERY
     sandwich-admissible one-site letter (`localLiftA` or `localLiftB`) satisfies
     `Commute l.toMatrix (labelProj k) ∨ labelProj k * l.toMatrix * labelProj k = 0`.
   - Mechanizes the exact label-block eviction obstruction (generalizing the Phase 0A exclusion of
     Codex's `|B| = 2` NPT swap witness and our `|B| = 3` same-order-only `T6` to every finite
     nonempty `B`).

3. **Section 3 — Dual Terminal Channel `Φ_T^*` & Exact Shifted Dual-Projection `11/1000` Endpoint:**
   - Defines `terminalMatterDual ctx M` (`Φ_T^*(M)`) and proves exact Hilbert–Schmidt adjointness
     `Tr(Φ_T^*(M) * X) = Tr(M * Φ_T(X))`, Hermiticity, unitality, and `partialTranspose` trace
     self-adjointness.
   - Proves over EVERY finite nonempty bus `B` the exact equivalence
     `(∀ P orth proj on Path, (Φ_T^*(P^{Γ_B}) + (ε : ℂ) • 1).PosSemidef) ↔
       (∀ ρ : Density (Label B), negativity (Φ_T(ρ)^{Γ_B}) ≤ ε)`
     and directly discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
     at the exact native `11/1000` margin via checked `two_qubit_partialTranspose_neg_part_le_of_quadForm_bound`
     (`IGGIMarginPencil.lean:422`) and `not_gie_of_posSemidef_add_margin` (`HeadlineShadowGDecision.lean:723`).

4. **Section 4 — Unified All-Bus & Literal Model-Level Master Returns:**
   - Wires `quantum_model_to_context`, `word_letters_sandwichAdmissible`, and `JointOrbitNormalizerSubgroup`
     into `quantum_strict_b2_r2_ii_sandwich_margin_not_gie` and
     `quantum_model_strict_b2_r2_ii_sandwich_margin_not_gie`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISandwichMargin

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift
open HeadlineShadowGQuantumB2NativeR2IIPhaseQuad

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev LocalMat (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Primal/Dual `⟨T, D⟩` Orbits & Unconditional One-Site Local-Letter Sandwich Law -/

/-- Exact signed subgroup `⟨T, D⟩ ⊆ ctx.G` generated by `ctx.T` and `sharedTemporalOp ctx.LA ctx.LB`. -/
inductive TDGroup (ctx : QuantumContext B) : Gate B → Prop
  | one : TDGroup ctx 1
  | genT : TDGroup ctx ctx.T
  | genD : TDGroup ctx (sharedTemporalOp ctx.LA ctx.LB)
  | mul {W₁ W₂ : Gate B} : TDGroup ctx W₁ → TDGroup ctx W₂ → TDGroup ctx (W₁ * W₂)
  | adj {W : Gate B} : TDGroup ctx W → TDGroup ctx Wᴴ

theorem TDGroup.mem_G {ctx : QuantumContext B} {W : Gate B} (hW : TDGroup ctx W) : W ∈ ctx.G := by
  induction hW with
  | one => exact ctx.hG_one
  | genT => exact ctx.hT_mem
  | genD => exact ctx.hD_mem
  | mul _ _ ih1 ih2 => exact ctx.hG_mul _ ih1 _ ih2
  | adj _ ih => exact ctx.hG_adj _ ih

omit [Nonempty B] in
/-- Trace identity `Tr((M ⊗ₖ 1) * A) = Tr(M * partialTraceRight A)` on `Whole (Label B)`. -/
theorem trace_kronecker_one_left_mul (M : Matter) (A : Gate B) :
    ((M ⊗ₖ (1 : BusMat B)) * A).trace = (M * partialTraceRight A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc
    ∑ m : Label B, ∑ x : Whole (Label B),
        (M p x.1 * if m = x.2 then (1 : ℂ) else 0) * A x (p, m)
      = ∑ m : Label B, ∑ q : Path, M p q * A (q, m) (p, m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single m]
          · simp
          · intro m' _ hm'; simp [Ne.symm hm']
          · intro h; exact (h (Finset.mem_univ m)).elim
    _ = ∑ q : Path, ∑ m : Label B, M p q * A (q, m) (p, m) := Finset.sum_comm
    _ = ∑ q : Path, M p q * ∑ m : Label B, A (q, m) (p, m) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]

/-- Primal `⟨T, D⟩` strict-kernel orbit `N := span_ℂ { W * (ω ⊗ X) * Wᴴ : W ∈ ⟨T, D⟩, X ∈ ker }`. -/
def primalTDOrbit (ctx : QuantumContext B) : Submodule ℂ (Gate B) :=
  Submodule.span ℂ
    { Y : Gate B | ∃ (W : Gate B) (X : BusMat B),
        TDGroup ctx W ∧ InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
        Y = W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ }

/-- Dual `⟨T, D⟩` readout orbit `S := span_ℂ { Wᴴ * (M ⊗ 1) * W, Wᴴ * (1 ⊗ E_{jj}) * W : W ∈ ⟨T, D⟩ }`. -/
def dualTDReadoutOrbit (ctx : QuantumContext B) : Submodule ℂ (Gate B) :=
  Submodule.span ℂ
    ({ A : Gate B | ∃ (W : Gate B) (M : Matter),
        TDGroup ctx W ∧ A = Wᴴ * (M ⊗ₖ (1 : BusMat B)) * W } ∪
     { A : Gate B | ∃ (W : Gate B) (j : Label B),
        TDGroup ctx W ∧ A = Wᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * W })

theorem mem_primalTDOrbit_seed (ctx : QuantumContext B) (X : BusMat B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (ctx.ω.matrix ⊗ₖ X) ∈ primalTDOrbit ctx := by
  apply Submodule.subset_span
  exact ⟨1, X, TDGroup.one, hX, by simp⟩

theorem mem_dualTDReadoutOrbit_matter_seed (ctx : QuantumContext B) (M : Matter) :
    (M ⊗ₖ (1 : BusMat B)) ∈ dualTDReadoutOrbit ctx := by
  apply Submodule.subset_span
  exact Or.inl ⟨1, M, TDGroup.one, by simp⟩

theorem mem_dualTDReadoutOrbit_pop_seed (ctx : QuantumContext B) (j : Label B) :
    ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) ∈ dualTDReadoutOrbit ctx := by
  apply Submodule.subset_span
  exact Or.inr ⟨1, j, TDGroup.one, by simp⟩

theorem primalTDOrbit_invariance (ctx : QuantumContext B) {W : Gate B} (hW : TDGroup ctx W)
    {Y : Gate B} (hY : Y ∈ primalTDOrbit ctx) :
    W * Y * Wᴴ ∈ primalTDOrbit ctx := by
  induction hY using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨W₀, X, hW₀, hX, rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨W * W₀, X, TDGroup.mul hW hW₀, hX, ?_⟩
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  | zero => simp
  | add x y _ _ ihx ihy =>
    simpa only [Matrix.mul_add, Matrix.add_mul] using Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c ihx

theorem dualTDReadoutOrbit_invariance (ctx : QuantumContext B) {W : Gate B} (hW : TDGroup ctx W)
    {A : Gate B} (hA : A ∈ dualTDReadoutOrbit ctx) :
    Wᴴ * A * W ∈ dualTDReadoutOrbit ctx := by
  induction hA using Submodule.span_induction with
  | mem a ha =>
    apply Submodule.subset_span
    rcases ha with ⟨W₀, M, hW₀, rfl⟩ | ⟨W₀, j, hW₀, rfl⟩
    · refine Or.inl ⟨W₀ * W, M, TDGroup.mul hW₀ hW, ?_⟩
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · refine Or.inr ⟨W₀ * W, j, TDGroup.mul hW₀ hW, ?_⟩
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  | zero => simp
  | add x y _ _ ihx ihy =>
    simpa only [Matrix.mul_add, Matrix.add_mul] using Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c ihx

/-- **Unconditional One-Site Local-Letter Sandwich Law (`Tr(A * L * Y * Lᴴ) = 0`):**
For EVERY admitted gate `L ∈ ctx.G` (in particular every actual one-site letter `l ∈ wordLetters`),
every `A ∈ dualTDReadoutOrbit ctx`, and every `Y ∈ primalTDOrbit ctx`,
`Tr(A * L * Y * Lᴴ) = 0` and `Tr(A * Lᴴ * Y * L) = 0`. -/
theorem oneSite_sandwich_trace_zero_fwd (ctx : QuantumContext B) {L : Gate B} (hL : L ∈ ctx.G)
    {A : Gate B} (hA : A ∈ dualTDReadoutOrbit ctx)
    {Y : Gate B} (hY : Y ∈ primalTDOrbit ctx) :
    (A * (L * Y * Lᴴ)).trace = 0 := by
  induction hA using Submodule.span_induction with
  | mem a ha =>
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨W₂, X, hW₂, hX, rfl⟩ := hy
      rcases ha with ⟨W₁, M, hW₁, rfl⟩ | ⟨W₁, j, hW₁, rfl⟩
      · have hProd : W₁ * L * W₂ ∈ ctx.G :=
          ctx.hG_mul _ (ctx.hG_mul _ hW₁.mem_G L hL) _ hW₂.mem_G
        have hMatter := (ctx.hAnn _ hProd X hX).1
        have hCyc : (W₁ᴴ * (M ⊗ₖ (1 : BusMat B)) * W₁ *
              (L * (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ) * Lᴴ)).trace =
            ((M ⊗ₖ (1 : BusMat B)) *
              ((W₁ * L * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * L * W₂)ᴴ)).trace := by
          calc
            (W₁ᴴ * (M ⊗ₖ (1 : BusMat B)) * W₁ *
                (L * (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ) * Lᴴ)).trace
              = (W₁ᴴ * ((M ⊗ₖ (1 : BusMat B)) *
                  (W₁ * L * W₂ * (ctx.ω.matrix ⊗ₖ X) * (W₂ᴴ * Lᴴ)))).trace := by
                simp only [Matrix.mul_assoc]
            _ = (((M ⊗ₖ (1 : BusMat B)) *
                  (W₁ * L * W₂ * (ctx.ω.matrix ⊗ₖ X) * (W₂ᴴ * Lᴴ))) * W₁ᴴ).trace :=
                Matrix.trace_mul_comm _ _
            _ = ((M ⊗ₖ (1 : BusMat B)) *
                  ((W₁ * L * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * L * W₂)ᴴ)).trace := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hCyc, trace_kronecker_one_left_mul, hMatter, Matrix.mul_zero, Matrix.trace_zero]
      · have hProd : W₁ * L * W₂ ∈ ctx.G :=
          ctx.hG_mul _ (ctx.hG_mul _ hW₁.mem_G L hL) _ hW₂.mem_G
        have hPop := (ctx.hAnn _ hProd X hX).2 j
        have hCyc : (W₁ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * W₁ *
              (L * (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ) * Lᴴ)).trace =
            (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
              ((W₁ * L * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * L * W₂)ᴴ)).trace := by
          calc
            (W₁ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * W₁ *
                (L * (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ) * Lᴴ)).trace
              = (W₁ᴴ * (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                  (W₁ * L * W₂ * (ctx.ω.matrix ⊗ₖ X) * (W₂ᴴ * Lᴴ)))).trace := by
                simp only [Matrix.mul_assoc]
            _ = ((((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                  (W₁ * L * W₂ * (ctx.ω.matrix ⊗ₖ X) * (W₂ᴴ * Lᴴ))) * W₁ᴴ).trace :=
                Matrix.trace_mul_comm _ _
            _ = (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                  ((W₁ * L * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * L * W₂)ᴴ)).trace := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hCyc, ← compressedEffect_trace_duality, hPop]
    | zero => simp
    | add y₁ y₂ _ _ ih1 ih2 =>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, ih1, ih2, add_zero]
    | smul c y _ ihy =>
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, ihy, smul_zero]
  | zero => simp
  | add a₁ a₂ _ _ ih1 ih2 =>
    simp only [Matrix.add_mul, Matrix.trace_add, ih1, ih2, add_zero]
  | smul c a _ iha =>
    simp only [Matrix.smul_mul, Matrix.trace_smul, iha, smul_zero]

/-- Both forward and adjoint 1-insertion sandwich identities for any `L ∈ ctx.G`. -/
theorem oneSite_sandwich_trace_zero (ctx : QuantumContext B) {L : Gate B} (hL : L ∈ ctx.G)
    {A : Gate B} (hA : A ∈ dualTDReadoutOrbit ctx)
    {Y : Gate B} (hY : Y ∈ primalTDOrbit ctx) :
    (A * (L * Y * Lᴴ)).trace = 0 ∧ (A * (Lᴴ * Y * L)).trace = 0 := by
  refine ⟨oneSite_sandwich_trace_zero_fwd ctx hL hA hY, ?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using
    oneSite_sandwich_trace_zero_fwd ctx (ctx.hG_adj L hL) hA hY

/-- Exact orthogonality `S ⊥ N` between `dualTDReadoutOrbit ctx` and `primalTDOrbit ctx`. -/
theorem dualTDReadoutOrbit_orth_primalTDOrbit (ctx : QuantumContext B)
    {A : Gate B} (hA : A ∈ dualTDReadoutOrbit ctx)
    {Y : Gate B} (hY : Y ∈ primalTDOrbit ctx) :
    (A * Y).trace = 0 := by
  simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using
    oneSite_sandwich_trace_zero_fwd ctx ctx.hG_one hA hY

/-- **One-Site Sandwich Admissibility Predicate:** a unitary `L` satisfying both forward and
adjoint bilinear sandwich identities against `dualTDReadoutOrbit ctx` (`S`) and
`primalTDOrbit ctx` (`N`). -/
def IsSandwichAdmissible (ctx : QuantumContext B) (L : Gate B) : Prop :=
  (Lᴴ * L = 1 ∧ L * Lᴴ = 1) ∧
  ∀ A ∈ dualTDReadoutOrbit ctx, ∀ Y ∈ primalTDOrbit ctx,
    (A * (L * Y * Lᴴ)).trace = 0 ∧ (A * (Lᴴ * Y * L)).trace = 0

theorem isSandwichAdmissible_of_mem_G (ctx : QuantumContext B) {L : Gate B} (hL : L ∈ ctx.G) :
    IsSandwichAdmissible ctx L :=
  ⟨ctx.hG_unit L hL, fun _ hA _ hY => oneSite_sandwich_trace_zero ctx hL hA hY⟩

/-- Every actual one-site letter in `word` (`∀ l ∈ word, l.toMatrix ∈ ctx.G`) is unconditionally
sandwich-admissible. -/
theorem word_letters_sandwichAdmissible (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∀ l ∈ word, IsSandwichAdmissible ctx l.toMatrix :=
  fun l hl => isSandwichAdmissible_of_mem_G ctx (hWord l hl)

/-- Adjoint symmetry of `IsSandwichAdmissible`. -/
theorem IsSandwichAdmissible.conjTranspose {ctx : QuantumContext B} {L : Gate B}
    (hL : IsSandwichAdmissible ctx L) : IsSandwichAdmissible ctx Lᴴ := by
  refine ⟨⟨by simpa using hL.1.2, by simpa using hL.1.1⟩, ?_⟩
  intro A hA Y hY
  have h := hL.2 A hA Y hY
  exact ⟨by simpa only [Matrix.conjTranspose_conjTranspose] using h.2,
    by simpa only [Matrix.conjTranspose_conjTranspose] using h.1⟩

/-- Helper: a matter matrix orthogonal to all `M : Matter` under Hilbert–Schmidt trace is zero. -/
private theorem matter_eq_zero_of_trace_mul_zero (R : Matter)
    (hR : ∀ M : Matter, (M * R).trace = 0) : R = 0 := by
  ext p q
  have h0 := hR (Matrix.single q p (1 : ℂ))
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply] at h0
  rw [Finset.sum_eq_single q] at h0
  · rw [Finset.sum_eq_single p] at h0
    · simpa using h0
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ p)).elim
  · intro r _ hr
    apply Finset.sum_eq_zero; intro s _
    simp [Ne.symm hr]
  · intro h; exact (h (Finset.mem_univ q)).elim

/-- **Steered One-Site Matter Annihilation (Site A):** any sandwich-admissible Site-A gate
`localLiftA U` annihilates `partialTraceRight` on every kernel input `ω ⊗ X` (`X ∈ ker`)
in both forward and adjoint directions. -/
theorem localLiftA_steered_kernel_annihilation (ctx : QuantumContext B) (U : LocalMat B)
    (hAdm : IsSandwichAdmissible ctx (localLiftA U))
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    partialTraceRight (localLiftA U * (ctx.ω.matrix ⊗ₖ X) * (localLiftA U)ᴴ) = 0 ∧
    partialTraceRight ((localLiftA U)ᴴ * (ctx.ω.matrix ⊗ₖ X) * localLiftA U) = 0 := by
  refine ⟨matter_eq_zero_of_trace_mul_zero _ fun M => ?_,
    matter_eq_zero_of_trace_mul_zero _ fun M => ?_⟩
  · rw [← trace_kronecker_one_left_mul]
    exact (hAdm.2 _ (mem_dualTDReadoutOrbit_matter_seed ctx M) _
      (mem_primalTDOrbit_seed ctx X hX)).1
  · rw [← trace_kronecker_one_left_mul]
    exact (hAdm.2 _ (mem_dualTDReadoutOrbit_matter_seed ctx M) _
      (mem_primalTDOrbit_seed ctx X hX)).2

/-- **Steered One-Site Matter Annihilation (Site B):** symmetric statement for `localLiftB U`. -/
theorem localLiftB_steered_kernel_annihilation (ctx : QuantumContext B) (U : LocalMat B)
    (hAdm : IsSandwichAdmissible ctx (localLiftB U))
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    partialTraceRight (localLiftB U * (ctx.ω.matrix ⊗ₖ X) * (localLiftB U)ᴴ) = 0 ∧
    partialTraceRight ((localLiftB U)ᴴ * (ctx.ω.matrix ⊗ₖ X) * localLiftB U) = 0 := by
  refine ⟨matter_eq_zero_of_trace_mul_zero _ fun M => ?_,
    matter_eq_zero_of_trace_mul_zero _ fun M => ?_⟩
  · rw [← trace_kronecker_one_left_mul]
    exact (hAdm.2 _ (mem_dualTDReadoutOrbit_matter_seed ctx M) _
      (mem_primalTDOrbit_seed ctx X hX)).1
  · rw [← trace_kronecker_one_left_mul]
    exact (hAdm.2 _ (mem_dualTDReadoutOrbit_matter_seed ctx M) _
      (mem_primalTDOrbit_seed ctx X hX)).2

/-! ## Section 2: Universal Label-Block Product-Unitary Reduction & Full-Block Sandwich Dichotomy -/

omit [Nonempty B] in
private theorem single_diag_mul_self (k : Label B) :
    Matrix.single k k (1 : ℂ) * Matrix.single k k (1 : ℂ) = Matrix.single k k (1 : ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hik : k = i
  · subst hik
    rw [Finset.sum_eq_single k]
    · by_cases hkj : k = j <;> simp [hkj]
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · simp [hik]

omit [Fintype B] [Nonempty B] in
private theorem single_diag_conjTranspose (k : Label B) :
    (Matrix.single k k (1 : ℂ))ᴴ = Matrix.single k k (1 : ℂ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]

/-- Orthogonal projection `P_k := 1_Path ⊗ E_{kk}` onto a single mediator label `k : Label B`. -/
def labelProj (k : Label B) : Gate B :=
  (1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)

omit [Fintype B] [Nonempty B] in
@[simp] theorem labelProj_apply (k : Label B) (x y : Whole (Label B)) :
    labelProj k x y = (if x.1 = y.1 then (1 : ℂ) else 0) *
      (if k = x.2 ∧ k = y.2 then (1 : ℂ) else 0) := by
  simp [labelProj, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]

omit [Fintype B] [Nonempty B] in
theorem labelProj_isHermitian (k : Label B) : (labelProj k).IsHermitian := by
  rw [Matrix.IsHermitian, labelProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    single_diag_conjTranspose]

omit [Nonempty B] in
theorem labelProj_idem (k : Label B) : labelProj k * labelProj k = labelProj k := by
  simp only [labelProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, single_diag_mul_self]

omit [Nonempty B] in
/-- Entrywise characterization of `Commute L (labelProj k)`: `L` has zero off-diagonal entries
connecting label `k` to any `j ≠ k`. -/
theorem commute_labelProj_iff (L : Gate B) (k : Label B) :
    Commute L (labelProj k) ↔
      (∀ (p q : Path) (j : Label B), j ≠ k → L (p, k) (q, j) = 0 ∧ L (p, j) (q, k) = 0) := by
  have hLP : ∀ (p q : Path) (i j : Label B),
      (L * labelProj k) (p, i) (q, j) = if k = j then L (p, i) (q, k) else 0 := by
    intro p q i j
    simp only [Matrix.mul_apply, labelProj_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single k]
      · by_cases hjk : k = j <;> simp [hjk]
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro r _ hrq
      apply Finset.sum_eq_zero; intro m _
      simp [hrq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  have hPL : ∀ (p q : Path) (i j : Label B),
      (labelProj k * L) (p, i) (q, j) = if k = i then L (p, k) (q, j) else 0 := by
    intro p q i j
    simp only [Matrix.mul_apply, labelProj_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single k]
      · by_cases hik : k = i <;> simp [hik]
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro r _ hrp
      apply Finset.sum_eq_zero; intro m _
      simp [Ne.symm hrp]
    · intro h; exact (h (Finset.mem_univ p)).elim
  constructor
  · intro hC p q j hjk
    have h1 := congrFun (congrFun hC.eq (p, k)) (q, j)
    have h2 := congrFun (congrFun hC.eq (p, j)) (q, k)
    rw [hLP, hPL] at h1 h2
    simp only [Ne.symm hjk, ↓reduceIte] at h1 h2
    exact ⟨h1.symm, h2⟩
  · intro hZero
    rw [Commute, SemiconjBy]
    ext ⟨p, i⟩ ⟨q, j⟩
    rw [hLP, hPL]
    by_cases hik : k = i <;> by_cases hjk : k = j
    · subst hik; subst hjk; simp
    · subst hik; simp [hjk, (hZero p q j (Ne.symm hjk)).1]
    · subst hjk; simp [hik, (hZero p q i (Ne.symm hik)).2]
    · simp [hik, hjk]

omit [Nonempty B] in
/-- A unitary Site-A gate commuting with `labelProj k` restricts on label `k` to `uA ⊗ₖ 1`
with `uA` a `2 × 2` Alice unitary. -/
theorem localLiftA_comm_labelProj_restrict (U : LocalMat B) (k : Label B)
    (hUnit : (localLiftA U)ᴴ * localLiftA U = 1 ∧ localLiftA U * (localLiftA U)ᴴ = 1)
    (hComm : Commute (localLiftA U) (labelProj k)) :
    ∃ uA : QMat, (uAᴴ * uA = 1 ∧ uA * uAᴴ = 1) ∧
      localLiftA U * labelProj k = (uA ⊗ₖ (1 : QMat)) ⊗ₖ Matrix.single k k (1 : ℂ) := by
  let uA : QMat := fun a₁ a₂ => U (a₁, k) (a₂, k)
  have hZero := (commute_labelProj_iff (localLiftA U) k).mp hComm
  have hOffU : ∀ (a₁ a₂ : Qubit) (j : Label B), j ≠ k →
      U (a₁, k) (a₂, j) = 0 ∧ U (a₁, j) (a₂, k) = 0 := by
    intro a₁ a₂ j hjk
    have h := hZero (a₁, 0) (a₂, 0) j hjk
    simpa [localLiftA_apply] using h
  have huL : uAᴴ * uA = 1 := by
    ext a₁ a₂
    have h1 := congrFun (congrFun hUnit.1 ((a₁, 0), k)) ((a₂, 0), k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
    simp only [localLiftA_apply] at h1
    have hSum : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
        star ((if b = 0 then (1 : ℂ) else 0) * U (a, m) (a₁, k)) *
          ((if b = 0 then (1 : ℂ) else 0) * U (a, m) (a₂, k)) =
        ∑ a : Qubit, star (U (a, k) (a₁, k)) * U (a, k) (a₂, k) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [(hOffU a a₁ m hmk).2]
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro b _ hb
        apply Finset.sum_eq_zero; intro m _; simp [hb]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hSum] at h1
    simpa [uA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have huR : uA * uAᴴ = 1 := mul_eq_one_comm.mp huL
  refine ⟨uA, ⟨huL, huR⟩, ?_⟩
  ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
  simp only [Matrix.mul_apply, labelProj_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Finset.sum_eq_single (a₂, b₂)]
  · rw [Finset.sum_eq_single k]
    · simp only [localLiftA_apply]
      by_cases hkj : k = j
      · subst hkj
        by_cases hki : k = i
        · subst hki
          by_cases hb : b₁ = b₂ <;> simp [uA, hb, mul_comm]
        · simp [hki, (hOffU a₁ a₂ i (Ne.symm hki)).2]
      · simp [hkj]
    · intro m _ hmk; simp [Ne.symm hmk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · intro r _ hr
    apply Finset.sum_eq_zero; intro m _; simp [hr]
  · intro h; exact (h (Finset.mem_univ (a₂, b₂))).elim

omit [Nonempty B] in
/-- A unitary Site-B gate commuting with `labelProj k` restricts on label `k` to `1 ⊗ₖ uB`
with `uB` a `2 × 2` Bob unitary. -/
theorem localLiftB_comm_labelProj_restrict (U : LocalMat B) (k : Label B)
    (hUnit : (localLiftB U)ᴴ * localLiftB U = 1 ∧ localLiftB U * (localLiftB U)ᴴ = 1)
    (hComm : Commute (localLiftB U) (labelProj k)) :
    ∃ uB : QMat, (uBᴴ * uB = 1 ∧ uB * uBᴴ = 1) ∧
      localLiftB U * labelProj k = ((1 : QMat) ⊗ₖ uB) ⊗ₖ Matrix.single k k (1 : ℂ) := by
  let uB : QMat := fun b₁ b₂ => U (b₁, k) (b₂, k)
  have hZero := (commute_labelProj_iff (localLiftB U) k).mp hComm
  have hOffU : ∀ (b₁ b₂ : Qubit) (j : Label B), j ≠ k →
      U (b₁, k) (b₂, j) = 0 ∧ U (b₁, j) (b₂, k) = 0 := by
    intro b₁ b₂ j hjk
    have h := hZero (0, b₁) (0, b₂) j hjk
    simpa [localLiftB_apply] using h
  have huL : uBᴴ * uB = 1 := by
    ext b₁ b₂
    have h1 := congrFun (congrFun hUnit.1 ((0, b₁), k)) ((0, b₂), k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
    simp only [localLiftB_apply] at h1
    have hSum : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
        star ((if a = 0 then (1 : ℂ) else 0) * U (b, m) (b₁, k)) *
          ((if a = 0 then (1 : ℂ) else 0) * U (b, m) (b₂, k)) =
        ∑ b : Qubit, star (U (b, k) (b₁, k)) * U (b, k) (b₂, k) := by
      rw [Finset.sum_eq_single (0 : Qubit)]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [(hOffU b b₁ m hmk).2]
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _
        apply Finset.sum_eq_zero; intro m _; simp [ha]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hSum] at h1
    simpa [uB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have huR : uB * uBᴴ = 1 := mul_eq_one_comm.mp huL
  refine ⟨uB, ⟨huL, huR⟩, ?_⟩
  ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
  simp only [Matrix.mul_apply, labelProj_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Finset.sum_eq_single (a₂, b₂)]
  · rw [Finset.sum_eq_single k]
    · simp only [localLiftB_apply]
      by_cases hkj : k = j
      · subst hkj
        by_cases hki : k = i
        · subst hki
          by_cases ha : a₁ = a₂ <;> simp [uB, ha]
        · simp [hki, (hOffU b₁ b₂ i (Ne.symm hki)).2]
      · simp [hkj]
    · intro m _ hmk; simp [Ne.symm hmk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · intro r _ hr
    apply Finset.sum_eq_zero; intro m _; simp [hr]
  · intro h; exact (h (Finset.mem_univ (a₂, b₂))).elim

omit [Nonempty B] in
/-- **Universal Local-Word Label-Block Product-Unitary Theorem:**
If EVERY one-site letter `l ∈ word` is unitary and commutes with `labelProj k`, then
`localCircuit word` commutes with `labelProj k` AND restricts on label `k` to a local product
unitary `(UA ⊗ₖ UB)`! -/
theorem localCircuit_comm_labelProj_restrict_product_unitary
    (word : List (LocalLetter B)) (k : Label B)
    (hUnit : ∀ l ∈ word, l.toMatrixᴴ * l.toMatrix = 1 ∧ l.toMatrix * l.toMatrixᴴ = 1)
    (hComm : ∀ l ∈ word, Commute l.toMatrix (labelProj k)) :
    Commute (localCircuit word) (labelProj k) ∧
    ∃ UA UB : QMat, (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) ∧
      localCircuit word * labelProj k = (UA ⊗ₖ UB) ⊗ₖ Matrix.single k k (1 : ℂ) := by
  induction word with
  | nil =>
    refine ⟨Commute.one_left _, 1, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_⟩
    simp only [localCircuit, Matrix.one_mul, labelProj]
    congr 1
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  | cons l s ih =>
    have hUnitS : ∀ l' ∈ s, l'.toMatrixᴴ * l'.toMatrix = 1 ∧ l'.toMatrix * l'.toMatrixᴴ = 1 :=
      fun l' hl' => hUnit l' (List.mem_cons_of_mem l hl')
    have hCommS : ∀ l' ∈ s, Commute l'.toMatrix (labelProj k) :=
      fun l' hl' => hComm l' (List.mem_cons_of_mem l hl')
    obtain ⟨hCS, UA, UB, hUA, hUB, hRestS⟩ := ih hUnitS hCommS
    have hCl : Commute l.toMatrix (labelProj k) := hComm l List.mem_cons_self
    have hUl := hUnit l List.mem_cons_self
    have hCprod : Commute (localCircuit (l :: s)) (labelProj k) := by
      simpa only [localCircuit] using hCS.mul_left hCl
    cases l with
    | siteA U =>
      change Commute (localLiftA U) (labelProj k) at hCl
      change (localLiftA U)ᴴ * localLiftA U = 1 ∧ localLiftA U * (localLiftA U)ᴴ = 1 at hUl
      obtain ⟨uA, huA, hRestA⟩ := localLiftA_comm_labelProj_restrict U k hUl hCl
      refine ⟨hCprod, UA * uA, UB, ?_, hUB, ?_⟩
      · refine ⟨?_, ?_⟩
        · calc
            (UA * uA)ᴴ * (UA * uA) = uAᴴ * (UAᴴ * UA) * uA := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUA.1, Matrix.mul_one, huA.1]
        · calc
            (UA * uA) * (UA * uA)ᴴ = UA * (uA * uAᴴ) * UAᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [huA.2, Matrix.mul_one, hUA.2]
      · calc
          localCircuit (LocalLetter.siteA U :: s) * labelProj k
            = localCircuit s * (localLiftA U * labelProj k) := by
              simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_assoc]
          _ = localCircuit s * (labelProj k * (localLiftA U * labelProj k)) := by
              rw [← Matrix.mul_assoc (labelProj k), ← hCl.eq, Matrix.mul_assoc, labelProj_idem]
          _ = (localCircuit s * labelProj k) * (localLiftA U * labelProj k) := by
              simp only [Matrix.mul_assoc]
          _ = ((UA ⊗ₖ UB) ⊗ₖ Matrix.single k k (1 : ℂ)) *
                ((uA ⊗ₖ (1 : QMat)) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
              rw [hRestS, hRestA]
          _ = ((UA * uA) ⊗ₖ UB) ⊗ₖ Matrix.single k k (1 : ℂ) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
                single_diag_mul_self]
    | siteB U =>
      change Commute (localLiftB U) (labelProj k) at hCl
      change (localLiftB U)ᴴ * localLiftB U = 1 ∧ localLiftB U * (localLiftB U)ᴴ = 1 at hUl
      obtain ⟨uB, huB, hRestB⟩ := localLiftB_comm_labelProj_restrict U k hUl hCl
      refine ⟨hCprod, UA, UB * uB, hUA, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · calc
            (UB * uB)ᴴ * (UB * uB) = uBᴴ * (UBᴴ * UB) * uB := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUB.1, Matrix.mul_one, huB.1]
        · calc
            (UB * uB) * (UB * uB)ᴴ = UB * (uB * uBᴴ) * UBᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [huB.2, Matrix.mul_one, hUB.2]
      · calc
          localCircuit (LocalLetter.siteB U :: s) * labelProj k
            = localCircuit s * (localLiftB U * labelProj k) := by
              simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_assoc]
          _ = localCircuit s * (labelProj k * (localLiftB U * labelProj k)) := by
              rw [← Matrix.mul_assoc (labelProj k), ← hCl.eq, Matrix.mul_assoc, labelProj_idem]
          _ = (localCircuit s * labelProj k) * (localLiftB U * labelProj k) := by
              simp only [Matrix.mul_assoc]
          _ = ((UA ⊗ₖ UB) ⊗ₖ Matrix.single k k (1 : ℂ)) *
                (((1 : QMat) ⊗ₖ uB) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
              rw [hRestS, hRestB]
          _ = (UA ⊗ₖ (UB * uB)) ⊗ₖ Matrix.single k k (1 : ℂ) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
                single_diag_mul_self]

/-- Conjugating a separable two-qubit matrix by a local product unitary `UA ⊗ₖ UB` preserves
separability (`Classification.SeparableMatrix`). -/
theorem separableMatrix_conj_local_product (ω : Matter) (hSep : Classification.SeparableMatrix ω)
    (UA UB : QMat) (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1) :
    Classification.SeparableMatrix ((UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ) := by
  obtain ⟨n, p, α, β, hp, hsum, hω⟩ := hSep
  let α' : Fin n → Density Qubit := fun i =>
    ⟨UA * (α i).matrix * UAᴴ, (α i).positive.mul_mul_conjTranspose_same UA, by
      rw [Matrix.trace_mul_cycle, hUA, Matrix.one_mul, (α i).trace_one]⟩
  let β' : Fin n → Density Qubit := fun i =>
    ⟨UB * (β i).matrix * UBᴴ, (β i).positive.mul_mul_conjTranspose_same UB, by
      rw [Matrix.trace_mul_cycle, hUB, Matrix.one_mul, (β i).trace_one]⟩
  refine ⟨n, p, α', β', hp, hsum, ?_⟩
  rw [hω, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [α', β', Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- **Single-Label Block PPT Theorem:** if every letter of `word` (`localCircuit word = ctx.T`)
is unitary and commutes with `labelProj k`, then `terminalMatter ctx (Matrix.single k k 1)` is
separable and PPT (`partialTranspose.PosSemidef`). -/
theorem terminalMatter_single_label_ppt_of_word_comm_labelProj
    (ctx : QuantumContext B) (word : List (LocalLetter B)) (k : Label B)
    (hT : localCircuit word = ctx.T)
    (hUnit : ∀ l ∈ word, l.toMatrixᴴ * l.toMatrix = 1 ∧ l.toMatrix * l.toMatrixᴴ = 1)
    (hComm : ∀ l ∈ word, Commute l.toMatrix (labelProj k)) :
    (Classification.partialTranspose (terminalMatter ctx (Matrix.single k k (1 : ℂ)))).PosSemidef := by
  obtain ⟨_, UA, UB, hUA, hUB, hRest⟩ :=
    localCircuit_comm_labelProj_restrict_product_unitary word k hUnit hComm
  rw [hT] at hRest
  have hS3 : Matrix.single k k (1 : ℂ) * Matrix.single k k (1 : ℂ) *
      (Matrix.single k k (1 : ℂ))ᴴ = Matrix.single k k (1 : ℂ) := by
    rw [single_diag_conjTranspose, single_diag_mul_self, single_diag_mul_self]
  have hEq : terminalMatter ctx (Matrix.single k k (1 : ℂ)) =
      (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ := by
    have hMid : ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.Tᴴ =
        ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ Matrix.single k k (1 : ℂ) := by
      have hAbsorb : labelProj k * (ctx.ω.matrix ⊗ₖ Matrix.single k k (1 : ℂ)) * labelProj k =
          ctx.ω.matrix ⊗ₖ Matrix.single k k (1 : ℂ) := by
        simp only [labelProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          single_diag_mul_self]
      calc
        ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.Tᴴ
          = ctx.T * (labelProj k * (ctx.ω.matrix ⊗ₖ Matrix.single k k (1 : ℂ)) * labelProj k) *
              ctx.Tᴴ := by rw [hAbsorb]
        _ = (ctx.T * labelProj k) * (ctx.ω.matrix ⊗ₖ Matrix.single k k (1 : ℂ)) *
              (ctx.T * labelProj k)ᴴ := by
              rw [Matrix.conjTranspose_mul, (labelProj_isHermitian k).eq]
              simp only [Matrix.mul_assoc]
        _ = (((UA ⊗ₖ UB) ⊗ₖ Matrix.single k k (1 : ℂ)) *
              (ctx.ω.matrix ⊗ₖ Matrix.single k k (1 : ℂ))) *
              ((UA ⊗ₖ UB) ⊗ₖ Matrix.single k k (1 : ℂ))ᴴ := by
              rw [hRest]
        _ = ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ Matrix.single k k (1 : ℂ) := by
              rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, hS3]
    unfold terminalMatter
    rw [hMid]
    ext p q
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [Ne.symm hmk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hEq]
  exact Classification.separable_partialTranspose_positive _
    (separableMatrix_conj_local_product ctx.ω.matrix ctx.hSep UA UB hUA.1 hUB.1)

/-- **Contradiction Form (`false_of_word_comm_labelProj_and_npt_block`):**
No local circuit `localCircuit word = ctx.T` whose letters all commute with `labelProj k` can
produce an NPT block `terminalMatter ctx (Matrix.single k k 1)`. -/
theorem false_of_word_comm_labelProj_and_npt_block
    (ctx : QuantumContext B) (word : List (LocalLetter B)) (k : Label B)
    (hT : localCircuit word = ctx.T)
    (hUnit : ∀ l ∈ word, l.toMatrixᴴ * l.toMatrix = 1 ∧ l.toMatrix * l.toMatrixᴴ = 1)
    (hComm : ∀ l ∈ word, Commute l.toMatrix (labelProj k))
    (hNPT : ¬ (Classification.partialTranspose (terminalMatter ctx (Matrix.single k k (1 : ℂ)))).PosSemidef) :
    False :=
  hNPT (terminalMatter_single_label_ppt_of_word_comm_labelProj ctx word k hT hUnit hComm)

/-- **Full-Block Sandwich Annihilation:** whenever `dualTDReadoutOrbit ctx` contains the full
label-`k` matter algebra `M ⊗ E_{kk}` (`∀ M : Matter, M ⊗ₖ Matrix.single k k 1 ∈ S`), every
sandwich-admissible gate `L` satisfies `P_k * (L * Y * Lᴴ) * P_k = 0` and
`P_k * (Lᴴ * Y * L) * P_k = 0` for EVERY `Y ∈ primalTDOrbit ctx`. -/
theorem sandwich_labelProj_annihilation_of_full_block
    (ctx : QuantumContext B) (k : Label B)
    (hFullS : ∀ M : Matter, (M ⊗ₖ Matrix.single k k (1 : ℂ)) ∈ dualTDReadoutOrbit ctx)
    {L : Gate B} (hAdm : IsSandwichAdmissible ctx L)
    {Y : Gate B} (hY : Y ∈ primalTDOrbit ctx) :
    labelProj k * (L * Y * Lᴴ) * labelProj k = 0 ∧
    labelProj k * (Lᴴ * Y * L) * labelProj k = 0 := by
  have hAux : ∀ Z : Gate B, (∀ M : Matter, ((M ⊗ₖ Matrix.single k k (1 : ℂ)) * Z).trace = 0) →
      labelProj k * Z * labelProj k = 0 := by
    intro Z hZ
    ext ⟨p, i⟩ ⟨q, j⟩
    have hEntry : (labelProj k * Z * labelProj k) (p, i) (q, j) =
        if k = i ∧ k = j then Z (p, k) (q, k) else 0 := by
      simp only [Matrix.mul_apply, labelProj_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single k]
        · rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single k]
            · by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]
            · intro m _ hm; simp [Ne.symm hm]
            · intro h; exact (h (Finset.mem_univ k)).elim
          · intro r _ hr
            apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hr]
          · intro h; exact (h (Finset.mem_univ p)).elim
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro r _ hr
        apply Finset.sum_eq_zero; intro m _; simp [hr]
      · intro h; exact (h (Finset.mem_univ q)).elim
    rw [hEntry]
    split_ifs with h
    · have h0 := hZ (Matrix.single q p (1 : ℂ))
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply] at h0
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h0
      rw [Finset.sum_eq_single q] at h0
      · rw [Finset.sum_eq_single k] at h0
        · rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h0
          rw [Finset.sum_eq_single p] at h0
          · rw [Finset.sum_eq_single k] at h0
            · simpa using h0
            · intro m _ hm; simp [Ne.symm hm]
            · intro h'; exact (h' (Finset.mem_univ k)).elim
          · intro r _ hr
            apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hr]
          · intro h'; exact (h' (Finset.mem_univ p)).elim
        · intro m _ hm
          apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hm]
        · intro h'; exact (h' (Finset.mem_univ k)).elim
      · intro r _ hr
        apply Finset.sum_eq_zero; intro m _
        apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hr]
      · intro h'; exact (h' (Finset.mem_univ q)).elim
    · rfl
  exact ⟨hAux _ fun M => (hAdm.2 _ (hFullS M) _ hY).1,
    hAux _ fun M => (hAdm.2 _ (hFullS M) _ hY).2⟩

omit [Nonempty B] in
/-- Helper: entry computation for `L * (single p q 1 ⊗ₖ single j k 1) * Lᴴ`. -/
private theorem conj_single_kronecker_apply (L : Gate B) (p q : Path) (j k : Label B)
    (x y : Whole (Label B)) :
    (L * (Matrix.single p q (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) * Lᴴ) x y =
      L x (p, j) * star (L y (q, k)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single k]
    · rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro r _ hr
        apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hr]
      · intro h; exact (h (Finset.mem_univ p)).elim
    · intro m _ hm
      simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · intro r _ hr
    apply Finset.sum_eq_zero; intro m _
    simp [Ne.symm hr]
  · intro h; exact (h (Finset.mem_univ q)).elim

/-- **General Full-Block One-Site Sandwich Dichotomy (Arbitrary Finite Nonempty `B`):**
Mechanizes Step 1 of the exact Phase 0A exclusion of Codex's `|B| = 2` NPT swap witness and
our `|B| = 3` same-order-only `T6`:
whenever `S = dualTDReadoutOrbit ctx` contains `E_{kk} ⊗ M_4`, and `N = primalTDOrbit ctx`
contains rank-1 blocks `E_{j,k} ⊗ |p⟩⟨q|` (`j ≠ k`, all `p : Path`) for a Bob-fixed Alice pair
`q ∈ {(0, b₀), (1, b₀)}` and an Alice-fixed Bob pair `q ∈ {(a₀, 0), (a₀, 1)}`,
EVERY sandwich-admissible one-site letter `l : LocalLetter B` satisfies:
`Commute l.toMatrix (labelProj k) ∨ labelProj k * l.toMatrix * labelProj k = 0`! -/
theorem sandwich_labelProj_dichotomy_of_full_block
    (ctx : QuantumContext B) (k : Label B)
    (hFullS : ∀ M : Matter, (M ⊗ₖ Matrix.single k k (1 : ℂ)) ∈ dualTDReadoutOrbit ctx)
    (b₀ a₀ : Qubit)
    (hRankA : ∀ (j : Label B), j ≠ k → ∀ (p : Path) (a : Qubit),
      (Matrix.single p (a, b₀) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx)
    (hRankB : ∀ (j : Label B), j ≠ k → ∀ (p : Path) (b : Qubit),
      (Matrix.single p (a₀, b) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx)
    (l : LocalLetter B) (hAdm : IsSandwichAdmissible ctx l.toMatrix) :
    Commute l.toMatrix (labelProj k) ∨ labelProj k * l.toMatrix * labelProj k = 0 := by
  have hPair : ∀ (L : Gate B), IsSandwichAdmissible ctx L →
      ∀ (j : Label B) (p q : Path),
      (Matrix.single p q (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx →
      ∀ (r₁ r₂ : Path), L (r₁, k) (p, j) = 0 ∨ L (r₂, k) (q, k) = 0 := by
    intro L hL j p q hMem r₁ r₂
    have h0 := (sandwich_labelProj_annihilation_of_full_block ctx k hFullS hL hMem).1
    have hEntry := congrFun (congrFun h0 (r₁, k)) (r₂, k)
    have hEval : (labelProj k * (L * (Matrix.single p q (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) * Lᴴ) *
        labelProj k) (r₁, k) (r₂, k) = L (r₁, k) (p, j) * star (L (r₂, k) (q, k)) := by
      simp only [Matrix.mul_apply, labelProj_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      rw [Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single k]
        · rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte, and_self, mul_one, one_mul]
              exact conj_single_kronecker_apply L p q j k (r₁, k) (r₂, k)
            · intro m _ hm; simp [Ne.symm hm]
            · intro h; exact (h (Finset.mem_univ k)).elim
          · intro r _ hr
            apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hr]
          · intro h; exact (h (Finset.mem_univ r₁)).elim
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro r _ hr
        apply Finset.sum_eq_zero; intro m _; simp [hr]
      · intro h; exact (h (Finset.mem_univ r₂)).elim
    rw [hEval, Matrix.zero_apply] at hEntry
    rcases mul_eq_zero.mp hEntry with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (star_eq_zero.mp h2)
  have hEvictOf : ∀ (L : Gate B), (∀ r₁ r₂ : Path, L (r₁, k) (r₂, k) = 0) →
      labelProj k * L * labelProj k = 0 := by
    intro L hL0
    ext ⟨r₁, i⟩ ⟨r₂, j⟩
    simp only [Matrix.mul_apply, labelProj_apply, Matrix.zero_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single k]
      · rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single k]
          · by_cases hi : k = i
            · subst hi
              by_cases hj : k = j
              · subst hj; simp [hL0]
              · simp [hj]
            · simp [hi]
          · intro m _ hm; simp [Ne.symm hm]
          · intro h; exact (h (Finset.mem_univ k)).elim
        · intro r _ hr; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hr]
        · intro h; exact (h (Finset.mem_univ r₁)).elim
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro r _ hr; apply Finset.sum_eq_zero; intro m _; simp [hr]
    · intro h; exact (h (Finset.mem_univ r₂)).elim
  have hStarMulRe : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  cases l with
  | siteA U =>
    change IsSandwichAdmissible ctx (localLiftA U) at hAdm
    change Commute (localLiftA U) (labelProj k) ∨
      labelProj k * localLiftA U * labelProj k = 0
    by_cases hAllOff : ∀ (a₁ a₂ : Qubit) (j : Label B), j ≠ k → U (a₁, k) (a₂, j) = 0
    · left
      have hColOff : ∀ (a₁ a₂ : Qubit) (j : Label B), j ≠ k → U (a₁, j) (a₂, k) = 0 := by
        let uA : QMat := fun a₁ a₂ => U (a₁, k) (a₂, k)
        have huR : uA * uAᴴ = 1 := by
          ext a₁ a₂
          have h1 := congrFun (congrFun hAdm.1.2 ((a₁, 0), k)) ((a₂, 0), k)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h1
          rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
          simp only [localLiftA_apply] at h1
          have hS : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
              ((if 0 = b then (1 : ℂ) else 0) * U (a₁, k) (a, m)) *
                star ((if 0 = b then (1 : ℂ) else 0) * U (a₂, k) (a, m)) =
              ∑ a : Qubit, U (a₁, k) (a, k) * star (U (a₂, k) (a, k)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (0 : Qubit)]
            · rw [Finset.sum_eq_single k]
              · simp
              · intro m _ hmk; simp [hAllOff a₁ a m hmk]
              · intro h; exact (h (Finset.mem_univ k)).elim
            · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hb]
            · intro h; exact (h (Finset.mem_univ 0)).elim
          rw [hS] at h1
          simpa [uA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
        have huL : uAᴴ * uA = 1 := mul_eq_one_comm.mp huR
        intro a₁ a₂ j hjk
        have hTot := congrFun (congrFun hAdm.1.1 ((a₂, 0), k)) ((a₂, 0), k)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hTot
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at hTot
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hTot
        simp only [localLiftA_apply] at hTot
        have hSimp : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
            star ((if b = 0 then (1 : ℂ) else 0) * U (a, m) (a₂, k)) *
              ((if b = 0 then (1 : ℂ) else 0) * U (a, m) (a₂, k)) =
            ∑ a : Qubit, ∑ m : Label B, star (U (a, m) (a₂, k)) * U (a, m) (a₂, k) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (0 : Qubit)]
          · simp
          · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [hb]
          · intro h; exact (h (Finset.mem_univ 0)).elim
        rw [hSimp] at hTot
        have hPart := congrFun (congrFun huL a₂) a₂
        simp only [uA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          ↓reduceIte] at hPart
        have hReTot := congrArg Complex.re hTot
        have hRePart := congrArg Complex.re hPart
        simp only [Complex.re_sum, Complex.one_re] at hReTot hRePart
        have hNN : ∀ (a : Qubit) (m : Label B),
            0 ≤ (star (U (a, m) (a₂, k)) * U (a, m) (a₂, k)).re := fun a m => by
          rw [hStarMulRe]; exact Complex.normSq_nonneg _
        have hZeroRest : ∑ a : Qubit, ∑ m ∈ Finset.univ.erase k,
            (star (U (a, m) (a₂, k)) * U (a, m) (a₂, k)).re = 0 := by
          have hSplit : ∀ a : Qubit,
              ∑ m : Label B, (star (U (a, m) (a₂, k)) * U (a, m) (a₂, k)).re =
              (star (U (a, k) (a₂, k)) * U (a, k) (a₂, k)).re +
              ∑ m ∈ Finset.univ.erase k, (star (U (a, m) (a₂, k)) * U (a, m) (a₂, k)).re :=
            fun a => (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
          simp_rw [hSplit, Finset.sum_add_distrib] at hReTot
          linarith
        have hA1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun m _ => hNN a m)).mp hZeroRest a₁ (Finset.mem_univ a₁)
        have hJ := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hNN a₁ m)).mp hA1 j
          (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
        rw [hStarMulRe] at hJ
        exact Complex.normSq_eq_zero.mp hJ
      rw [commute_labelProj_iff]
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ j hjk
      simp only [localLiftA_apply, hAllOff a₁ a₂ j hjk, hColOff a₁ a₂ j hjk, mul_zero, and_self]
    · right
      push_neg at hAllOff
      obtain ⟨a₁, a₂, j, hjk, hNe⟩ := hAllOff
      apply hEvictOf
      intro ⟨r₁a, r₁b⟩ ⟨r₂a, r₂b⟩
      simp only [localLiftA_apply]
      by_cases hb : r₁b = r₂b
      · subst hb
        have h := hPair (localLiftA U) hAdm j (a₂, b₀) (r₂a, b₀)
          (hRankA j hjk (a₂, b₀) r₂a) (a₁, b₀) (r₁a, b₀)
        simp only [localLiftA_apply, ↓reduceIte, one_mul] at h
        rcases h with h1 | h2
        · exact (hNe h1).elim
        · simp [h2]
      · simp [hb]
  | siteB U =>
    change IsSandwichAdmissible ctx (localLiftB U) at hAdm
    change Commute (localLiftB U) (labelProj k) ∨
      labelProj k * localLiftB U * labelProj k = 0
    by_cases hAllOff : ∀ (b₁ b₂ : Qubit) (j : Label B), j ≠ k → U (b₁, k) (b₂, j) = 0
    · left
      have hColOff : ∀ (b₁ b₂ : Qubit) (j : Label B), j ≠ k → U (b₁, j) (b₂, k) = 0 := by
        let uB : QMat := fun b₁ b₂ => U (b₁, k) (b₂, k)
        have huR : uB * uBᴴ = 1 := by
          ext b₁ b₂
          have h1 := congrFun (congrFun hAdm.1.2 ((0, b₁), k)) ((0, b₂), k)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h1
          rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
          simp only [localLiftB_apply] at h1
          have hS : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
              ((if 0 = a then (1 : ℂ) else 0) * U (b₁, k) (b, m)) *
                star ((if 0 = a then (1 : ℂ) else 0) * U (b₂, k) (b, m)) =
              ∑ b : Qubit, U (b₁, k) (b, k) * star (U (b₂, k) (b, k)) := by
            rw [Finset.sum_eq_single (0 : Qubit)]
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single k]
              · simp
              · intro m _ hmk; simp [hAllOff b₁ b m hmk]
              · intro h; exact (h (Finset.mem_univ k)).elim
            · intro a _ ha; apply Finset.sum_eq_zero; intro b _
              apply Finset.sum_eq_zero; intro m _; simp [Ne.symm ha]
            · intro h; exact (h (Finset.mem_univ 0)).elim
          rw [hS] at h1
          simpa [uB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
        have huL : uBᴴ * uB = 1 := mul_eq_one_comm.mp huR
        intro b₁ b₂ j hjk
        have hTot := congrFun (congrFun hAdm.1.1 ((0, b₂), k)) ((0, b₂), k)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hTot
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at hTot
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hTot
        simp only [localLiftB_apply] at hTot
        have hSimp : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
            star ((if a = 0 then (1 : ℂ) else 0) * U (b, m) (b₂, k)) *
              ((if a = 0 then (1 : ℂ) else 0) * U (b, m) (b₂, k)) =
            ∑ b : Qubit, ∑ m : Label B, star (U (b, m) (b₂, k)) * U (b, m) (b₂, k) := by
          rw [Finset.sum_eq_single (0 : Qubit)]
          · simp
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _
            apply Finset.sum_eq_zero; intro m _; simp [ha]
          · intro h; exact (h (Finset.mem_univ 0)).elim
        rw [hSimp] at hTot
        have hPart := congrFun (congrFun huL b₂) b₂
        simp only [uB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          ↓reduceIte] at hPart
        have hReTot := congrArg Complex.re hTot
        have hRePart := congrArg Complex.re hPart
        simp only [Complex.re_sum, Complex.one_re] at hReTot hRePart
        have hNN : ∀ (b : Qubit) (m : Label B),
            0 ≤ (star (U (b, m) (b₂, k)) * U (b, m) (b₂, k)).re := fun b m => by
          rw [hStarMulRe]; exact Complex.normSq_nonneg _
        have hZeroRest : ∑ b : Qubit, ∑ m ∈ Finset.univ.erase k,
            (star (U (b, m) (b₂, k)) * U (b, m) (b₂, k)).re = 0 := by
          have hSplit : ∀ b : Qubit,
              ∑ m : Label B, (star (U (b, m) (b₂, k)) * U (b, m) (b₂, k)).re =
              (star (U (b, k) (b₂, k)) * U (b, k) (b₂, k)).re +
              ∑ m ∈ Finset.univ.erase k, (star (U (b, m) (b₂, k)) * U (b, m) (b₂, k)).re :=
            fun b => (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
          simp_rw [hSplit, Finset.sum_add_distrib] at hReTot
          linarith
        have hB1 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          Finset.sum_nonneg fun m _ => hNN b m)).mp hZeroRest b₁ (Finset.mem_univ b₁)
        have hJ := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hNN b₁ m)).mp hB1 j
          (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
        rw [hStarMulRe] at hJ
        exact Complex.normSq_eq_zero.mp hJ
      rw [commute_labelProj_iff]
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ j hjk
      simp only [localLiftB_apply, hAllOff b₁ b₂ j hjk, hColOff b₁ b₂ j hjk, mul_zero, and_self]
    · right
      push_neg at hAllOff
      obtain ⟨b₁, b₂, j, hjk, hNe⟩ := hAllOff
      apply hEvictOf
      intro ⟨r₁a, r₁b⟩ ⟨r₂a, r₂b⟩
      simp only [localLiftB_apply]
      by_cases ha : r₁a = r₂a
      · subst ha
        have h := hPair (localLiftB U) hAdm j (a₀, b₂) (a₀, r₂b)
          (hRankB j hjk (a₀, b₂) r₂b) (a₀, b₁) (a₀, r₁b)
        simp only [localLiftB_apply, ↓reduceIte, one_mul] at h
        rcases h with h1 | h2
        · exact (hNe h1).elim
        · simp [h2]
      · simp [ha]

/-- **Full-Block Sandwich Obstruction Corollary (Arbitrary Finite Nonempty `B`):**
Combines `sandwich_labelProj_dichotomy_of_full_block` with `false_of_word_comm_labelProj_and_npt_block`:
if `S` contains `E_{kk} ⊗ M_4`, `N` contains the spanning rank-1 blocks `E_{j,k} ⊗ |p⟩⟨q|`,
no sandwich-admissible letter in `word` evicts label `k` (`labelProj k * l * labelProj k ≠ 0`),
and `terminalMatter ctx (E_{kk})` is NPT, then `False`! -/
theorem false_of_sandwich_full_block_and_npt_block
    (ctx : QuantumContext B) (word : List (LocalLetter B)) (k : Label B)
    (hT : localCircuit word = ctx.T)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hFullS : ∀ M : Matter, (M ⊗ₖ Matrix.single k k (1 : ℂ)) ∈ dualTDReadoutOrbit ctx)
    (b₀ a₀ : Qubit)
    (hRankA : ∀ (j : Label B), j ≠ k → ∀ (p : Path) (a : Qubit),
      (Matrix.single p (a, b₀) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx)
    (hRankB : ∀ (j : Label B), j ≠ k → ∀ (p : Path) (b : Qubit),
      (Matrix.single p (a₀, b) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx)
    (hNoEvict : ∀ l ∈ word, labelProj k * l.toMatrix * labelProj k ≠ 0)
    (hNPT : ¬ (Classification.partialTranspose (terminalMatter ctx (Matrix.single k k (1 : ℂ)))).PosSemidef) :
    False := by
  have hAdm := word_letters_sandwichAdmissible ctx word hWord
  have hComm : ∀ l ∈ word, Commute l.toMatrix (labelProj k) := fun l hl =>
    (sandwich_labelProj_dichotomy_of_full_block ctx k hFullS b₀ a₀ hRankA hRankB l
      (hAdm l hl)).resolve_right (hNoEvict l hl)
  exact false_of_word_comm_labelProj_and_npt_block ctx word k hT
    (fun l hl => (hAdm l hl).1) hComm hNPT

/-! ## Section 3: Exact Dual Terminal Channel `Φ_T^*` & Shifted Dual-Projection `11/1000` Endpoint -/

/-- Exact Hilbert–Schmidt dual of `terminalMatter ctx` (`Φ_T^* : Matter → BusMat B`):
`(Φ_T^*(M)) i j = ∑ p q, ω q p * (Tᴴ * (M ⊗ 1) * T) (p, i) (q, j)`. -/
def terminalMatterDual (ctx : QuantumContext B) (M : Matter) : BusMat B :=
  fun i j => ∑ p : Path, ∑ q : Path,
    ctx.ω.matrix q p * (ctx.Tᴴ * (M ⊗ₖ (1 : BusMat B)) * ctx.T) (p, i) (q, j)

/-- **Exact Adjoint Duality:** `Tr(Φ_T^*(M) * X) = Tr(M * Φ_T(X))` for all `M : Matter` and
`X : BusMat B`. -/
theorem terminalMatterDual_trace_duality (ctx : QuantumContext B) (M : Matter) (X : BusMat B) :
    (terminalMatterDual ctx M * X).trace = (M * terminalMatter ctx X).trace := by
  unfold terminalMatter
  rw [← trace_kronecker_one_left_mul]
  have hCyc : ((M ⊗ₖ (1 : BusMat B)) * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace =
      ((ctx.Tᴴ * (M ⊗ₖ (1 : BusMat B)) * ctx.T) * (ctx.ω.matrix ⊗ₖ X)).trace := by
    calc
      ((M ⊗ₖ (1 : BusMat B)) * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace
        = (((M ⊗ₖ (1 : BusMat B)) * ctx.T * (ctx.ω.matrix ⊗ₖ X)) * ctx.Tᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (ctx.Tᴴ * ((M ⊗ₖ (1 : BusMat B)) * ctx.T * (ctx.ω.matrix ⊗ₖ X))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((ctx.Tᴴ * (M ⊗ₖ (1 : BusMat B)) * ctx.T) * (ctx.ω.matrix ⊗ₖ X)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hCyc]
  let A : Gate B := ctx.Tᴴ * (M ⊗ₖ (1 : BusMat B)) * ctx.T
  change (terminalMatterDual ctx M * X).trace = (A * (ctx.ω.matrix ⊗ₖ X)).trace
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, terminalMatterDual,
    Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ∑ j : Label B, (∑ p : Path, ∑ q : Path, ctx.ω.matrix q p * A (p, i) (q, j)) * X j i
      = ∑ j : Label B, ∑ p : Path, ∑ q : Path, ctx.ω.matrix q p * A (p, i) (q, j) * X j i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
    _ = ∑ p : Path, ∑ j : Label B, ∑ q : Path, ctx.ω.matrix q p * A (p, i) (q, j) * X j i :=
          Finset.sum_comm
    _ = ∑ p : Path, ∑ x : Whole (Label B), A (p, i) x * (ctx.ω.matrix x.1 p * X x.2 i) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring

/-- `terminalMatterDual ctx` preserves Hermiticity. -/
theorem terminalMatterDual_isHermitian (ctx : QuantumContext B) {M : Matter}
    (hM : M.IsHermitian) : (terminalMatterDual ctx M).IsHermitian := by
  let A : Gate B := ctx.Tᴴ * (M ⊗ₖ (1 : BusMat B)) * ctx.T
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hK : (M ⊗ₖ (1 : BusMat B))ᴴ = M ⊗ₖ (1 : BusMat B) := by
      rw [Matrix.conjTranspose_kronecker, hM.eq, Matrix.conjTranspose_one]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK,
      Matrix.mul_assoc]
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, terminalMatterDual, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hω := congrFun (congrFun ctx.ω.positive.isHermitian.eq q) p
  have hAe := congrFun (congrFun hA.eq (p, i)) (q, j)
  simp only [Matrix.conjTranspose_apply] at hω hAe
  change star (ctx.ω.matrix p q) * star (A (q, j) (p, i)) = ctx.ω.matrix q p * A (p, i) (q, j)
  rw [hω, hAe]

/-- `terminalMatterDual ctx` is unital: `Φ_T^*(1) = 1`. -/
theorem terminalMatterDual_one (ctx : QuantumContext B) :
    terminalMatterDual ctx 1 = 1 := by
  have hOne : ((1 : Matter) ⊗ₖ (1 : BusMat B)) = (1 : Gate B) := by
    ext ⟨p1, i1⟩ ⟨p2, i2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hp : p1 = p2 <;> by_cases hi : i1 = i2 <;> simp [hp, hi]
  have hT := (ctx.hG_unit ctx.T ctx.hT_mem).1
  ext i j
  simp only [terminalMatterDual, hOne, Matrix.mul_one, hT, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hTr := ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag_apply] at hTr
    have hS : ∑ p : Path, ∑ q : Path,
        ctx.ω.matrix q p * (if (p, i) = (q, i) then (1 : ℂ) else 0) =
        ∑ p : Path, ctx.ω.matrix p p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Ne.symm hqp]
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hS, hTr]
    simp
  · simp [hij]

/-- Partial transpose on Bob is self-adjoint under the Hilbert–Schmidt trace:
`Tr(A^{Γ_B} * C) = Tr(A * C^{Γ_B})`. -/
theorem partialTranspose_trace_mul (A C : Matter) :
    (Classification.partialTranspose A * C).trace =
      (A * Classification.partialTranspose C).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Classification.partialTranspose]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  calc
    ∑ b₁ : Qubit, ∑ p : Path, A (a₁, p.2) (p.1, b₁) * C p (a₁, b₁)
      = ∑ b₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit, A (a₁, b₂) (a₂, b₁) * C (a₂, b₂) (a₁, b₁) := by
          refine Finset.sum_congr rfl fun b₁ _ =>
            Fintype.sum_prod_type (fun p : Path => A (a₁, p.2) (p.1, b₁) * C p (a₁, b₁))
    _ = ∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ b₂ : Qubit, A (a₁, b₂) (a₂, b₁) * C (a₂, b₂) (a₁, b₁) :=
          Finset.sum_comm
    _ = ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ b₁ : Qubit, A (a₁, b₂) (a₂, b₁) * C (a₂, b₂) (a₁, b₁) := by
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
    _ = ∑ b₂ : Qubit, ∑ a₂ : Qubit, ∑ b₁ : Qubit, A (a₁, b₂) (a₂, b₁) * C (a₂, b₂) (a₁, b₁) :=
          Finset.sum_comm
    _ = ∑ b₂ : Qubit, ∑ p : Path, A (a₁, b₂) p * C (p.1, b₂) (a₁, p.2) := by
          refine Finset.sum_congr rfl fun b₂ _ =>
            (Fintype.sum_prod_type (fun p : Path => A (a₁, b₂) p * C (p.1, b₂) (a₁, p.2))).symm

/-- Trace of `|v⟩⟨v| * N` equals the quadratic form `star v ⬝ᵥ (N *ᵥ v)`. -/
theorem trace_vecMulVec_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (N : CMatrix ι ι) :
    (Matrix.vecMulVec v (star v) * N).trace = star v ⬝ᵥ (N *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact dual-projection quadratic form identity for rank-1 `P_v = |v⟩⟨v|`:
`Tr(Φ_T^*(|v⟩⟨v|^{Γ_B}) * ρ) = star v ⬝ᵥ ((Φ_T(ρ))^{Γ_B} *ᵥ v)`. -/
theorem terminalMatterDual_pt_rankOne_trace (ctx : QuantumContext B)
    (v : Path → ℂ) (ρ : BusMat B) :
    (terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) *
        ρ).trace =
      star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ) *ᵥ v) := by
  rw [terminalMatterDual_trace_duality, partialTranspose_trace_mul, trace_vecMulVec_mul]

/-- Trace of a product of two PSD matrices has nonnegative real part. -/
theorem posSemidef_trace_mul_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : CMatrix ι ι} (hA : A.PosSemidef) (hC : C.PosSemidef) :
    0 ≤ (A * C).trace.re := by
  let U : CMatrix ι ι := hC.isHermitian.eigenvectorUnitary
  let ev : ι → ℝ := hC.isHermitian.eigenvalues
  have hSpec : C = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hC.isHermitian.spectral_theorem
  have hTr : (A * C).trace =
      ∑ i : ι, (ev i : ℂ) * (Uᴴ * A * U) i i := by
    calc
      (A * C).trace
        = (A * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)).trace := by rw [hSpec]
      _ = ((A * U * Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (A * U * Matrix.diagonal (fun i => (ev i : ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * A * U) * Matrix.diagonal (fun i => (ev i : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (ev i : ℂ) * (Uᴴ * A * U) i i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [mul_comm]
          · intro j _ hji; simp [hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hTr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hev : 0 ≤ ev i := hC.eigenvalues_nonneg i
  have hUAU : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  have hDiag : 0 ≤ ((Uᴴ * A * U) i i).re :=
    (Complex.nonneg_iff.mp (hUAU.diag_nonneg (i := i))).1
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    mul_nonneg hev hDiag

/-- Rank-1 `|v⟩⟨v|` for a unit vector `v` (`star v ⬝ᵥ v = 1`) is an orthogonal projection. -/
theorem rankOne_isOrthProj {v : Path → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (Matrix.vecMulVec v (star v)).IsHermitian ∧
    Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) = Matrix.vecMulVec v (star v) := by
  refine ⟨?_, ?_⟩
  · ext p q
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · ext p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hFactor : ∑ r : Path, v p * star (v r) * (v r * star (v q)) =
        (v p * star (v q)) * ∑ r : Path, star (v r) * v r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hFactor]
    have hv' : ∑ r : Path, star (v r) * v r = 1 := by
      simpa [dotProduct, Pi.star_apply] using hv
    rw [hv', mul_one]

/-- Helper: quadratic form `star u ⬝ᵥ (S *ᵥ u)` of a Hermitian matrix has zero imaginary part. -/
private theorem hermitian_quadForm_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : CMatrix ι ι} (hS : S.IsHermitian) (u : ι → ℂ) :
    (star u ⬝ᵥ (S *ᵥ u)).im = 0 := by
  have hConj : (starRingEnd ℂ) (star u ⬝ᵥ (S *ᵥ u)) = star u ⬝ᵥ (S *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have h1 : ∑ x : ι, u x * ∑ y : ι, (starRingEnd ℂ) (S x y) * (starRingEnd ℂ) (u y) =
        ∑ y : ι, (starRingEnd ℂ) (u y) * ∑ x : ι, S y x * u x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have hEntry : (starRingEnd ℂ) (S x y) = S y x := by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hS.eq y) x
      rw [hEntry]; ring
    exact h1
  exact Complex.conj_eq_iff_im.mp hConj

/-- **Uniform Quadratic-Form Lower Bound from Shifted Dual-Projection Positivity:**
If `(Φ_T^*(|v⟩⟨v|^{Γ_B}) + (ε : ℂ) • 1).PosSemidef`, then for EVERY normalized density
`ρ : Density (Label B)`, `-ε ≤ Re(vᴴ Φ_T(ρ)^{Γ_B} v)`. -/
theorem quadForm_lower_bound_of_dual_pt_shifted_posSemidef (ctx : QuantumContext B)
    (ε : ℝ) (v : Path → ℂ)
    (hShift : (terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) +
      (ε : ℂ) • (1 : BusMat B)).PosSemidef)
    (ρ : Density (Label B)) :
    -ε ≤ (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)).re := by
  have hNN := posSemidef_trace_mul_re_nonneg hShift ρ.positive
  have hExpand : ((terminalMatterDual ctx
      (Classification.partialTranspose (Matrix.vecMulVec v (star v))) +
      (ε : ℂ) • (1 : BusMat B)) * ρ.matrix).trace =
      (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)) +
        (ε : ℂ) := by
    rw [Matrix.add_mul, Matrix.trace_add, terminalMatterDual_pt_rankOne_trace,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, ρ.trace_one, smul_eq_mul, mul_one]
  rw [hExpand, Complex.add_re, Complex.ofReal_re] at hNN
  linarith

/-- **Rank-1 Dual-Projection Margin ⇒ Exact Negativity Bound (Every Finite Nonempty `B`):**
If `(Φ_T^*(|v⟩⟨v|^{Γ_B}) + (ε : ℂ) • 1).PosSemidef` for every unit `v : Path → ℂ`, then for
EVERY normalized density `ρ : Density (Label B)`,
`negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) ≤ ε`. -/
theorem negativity_le_of_terminalMatterDual_rankOne_margin (ctx : QuantumContext B)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hDual : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      (terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) +
        (ε : ℂ) • (1 : BusMat B)).PosSemidef)
    (ρ : Density (Label B)) :
    negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) ≤ ε := by
  have hM : (terminalMatter ctx ρ.matrix).PosSemidef :=
    partialTraceRight_positive _ ((ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same _)
  have hTrM : (terminalMatter ctx ρ.matrix).trace = 1 := by
    unfold terminalMatter
    rw [trace_partialTraceRight, Matrix.trace_mul_cycle, (ctx.hG_unit ctx.T ctx.hT_mem).1,
      Matrix.one_mul, Matrix.trace_kronecker, ctx.ω.trace_one, ρ.trace_one, one_mul]
  have hPtHerm : (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have h := congrFun (congrFun hM.isHermitian.eq (a1, b2)) (a2, b1)
    simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using h
  have hPtTr : (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).trace = 1 := by
    rw [partialTranspose_trace, hTrM]
  obtain ⟨E, hE, hME, hTrE⟩ :=
    two_qubit_partialTranspose_neg_part_le_of_quadForm_bound (terminalMatter ctx ρ.matrix) hM ε hε
      (fun v hv => quadForm_lower_bound_of_dual_pt_shifted_posSemidef ctx ε v (hDual v hv) ρ)
  exact le_trans (negativity_le_trace_of_posSemidef_add _ E hPtHerm hPtTr hE hME) hTrE

/-- **Orthogonal-Projection Dual Margin ⇒ Exact Negativity Bound (Every Finite Nonempty `B`):** -/
theorem negativity_le_of_terminalMatterDual_orthProj_margin (ctx : QuantumContext B)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hDual : ∀ P : Matter, P.IsHermitian → P * P = P →
      (terminalMatterDual ctx (Classification.partialTranspose P) +
        (ε : ℂ) • (1 : BusMat B)).PosSemidef)
    (ρ : Density (Label B)) :
    negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) ≤ ε := by
  refine negativity_le_of_terminalMatterDual_rankOne_margin ctx ε hε (fun v hv => ?_) ρ
  have hvDot : star v ⬝ᵥ v = 1 := by simpa [dotProduct, Pi.star_apply] using hv
  obtain ⟨hH, hPP⟩ := rankOne_isOrthProj hvDot
  exact hDual _ hH hPP

/-- **Exact Converse (`negativity ≤ ε` on all densities ⇒ `Φ_T^*(P^{Γ_B}) + ε I ⪰ 0` on all
orthogonal projections `P`):** proves zero loss of strength in the dual-projection reformulation! -/
theorem terminalMatterDual_orthProj_margin_of_all_density_negativity_le (ctx : QuantumContext B)
    (ε : ℝ)
    (hNeg : ∀ ρ : Density (Label B),
      negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) ≤ ε)
    (P : Matter) (hPH : P.IsHermitian) (hPP : P * P = P) :
    (terminalMatterDual ctx (Classification.partialTranspose P) +
      (ε : ℂ) • (1 : BusMat B)).PosSemidef := by
  let S : BusMat B :=
    terminalMatterDual ctx (Classification.partialTranspose P) + (ε : ℂ) • (1 : BusMat B)
  have hPtP : (Classification.partialTranspose P).IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have h := congrFun (congrFun hPH.eq (a1, b2)) (a2, b1)
    simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using h
  have hSHerm : S.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [S, Matrix.conjTranspose_add, (terminalMatterDual_isHermitian ctx hPtP).eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hPpos : P.PosSemidef := by
    have hEq : P = Pᴴ * P := by rw [hPH.eq, hPP]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have h1mPpos : ((1 : Matter) - P).PosSemidef := by
    have hEq : (1 : Matter) - P = ((1 : Matter) - P)ᴴ * ((1 : Matter) - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hPP]
      abel
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hSHerm, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hNormPos : 0 < ∑ i : Label B, Complex.normSq (x i) := by
      have hEx : ∃ i : Label B, x i ≠ 0 := by
        by_contra hAll; push_neg at hAll; exact hx (funext hAll)
      obtain ⟨i₀, hi₀⟩ := hEx
      exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
    let r : ℝ := Real.sqrt (∑ i : Label B, Complex.normSq (x i))
    have hrPos : 0 < r := Real.sqrt_pos.mpr hNormPos
    have hrSq : r * r = ∑ i : Label B, Complex.normSq (x i) := Real.mul_self_sqrt hNormPos.le
    let u : Label B → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * x i
    have huDot : star u ⬝ᵥ u = 1 := by
      simp only [dotProduct, Pi.star_apply, u, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hFact : ∑ i : Label B,
          ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (x i) * (((r⁻¹ : ℝ) : ℂ) * x i) =
          (((r⁻¹ * r⁻¹ : ℝ) : ℂ)) * ∑ i : Label B, (Complex.normSq (x i) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hN : (starRingEnd ℂ) (x i) * x i = (Complex.normSq (x i) : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj (x i)
        rw [Complex.ofReal_mul]
        calc
          ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (x i) * (((r⁻¹ : ℝ) : ℂ) * x i)
            = ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (x i) * x i) := by ring
          _ = ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * (Complex.normSq (x i) : ℂ) := by rw [hN]
      rw [hFact, ← Complex.ofReal_sum, ← hrSq, ← Complex.ofReal_mul]
      have hCancel : r⁻¹ * r⁻¹ * (r * r) = 1 := by
        field_simp [hrPos.ne']
      rw [hCancel, Complex.ofReal_one]
    let ρMat : BusMat B := Matrix.vecMulVec u (star u)
    have hρPos : ρMat.PosSemidef := by
      let C : Matrix (Label B) (Fin 1) ℂ := Matrix.of fun i _ => u i
      have hEq : ρMat = C * Cᴴ := by
        ext i j
        simp [ρMat, C, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
      rw [hEq]
      exact Matrix.posSemidef_self_mul_conjTranspose C
    have hρTr : ρMat.trace = 1 := by
      have h1 : (ρMat * (1 : BusMat B)).trace = star u ⬝ᵥ ((1 : BusMat B) *ᵥ u) :=
        trace_vecMulVec_mul u 1
      simpa only [Matrix.mul_one, Matrix.one_mulVec, huDot] using h1
    let ρ : Density (Label B) := ⟨ρMat, hρPos, hρTr⟩
    let A : Matter := Classification.partialTranspose (terminalMatter ctx ρ.matrix)
    have hM : (terminalMatter ctx ρ.matrix).PosSemidef :=
      partialTraceRight_positive _ ((ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same _)
    have hAHerm : A.IsHermitian := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have h := congrFun (congrFun hM.isHermitian.eq (a1, b2)) (a2, b1)
      simpa [A, Classification.partialTranspose, Matrix.conjTranspose_apply] using h
    have hATr : A.trace = 1 := by
      rw [partialTranspose_trace]
      unfold terminalMatter
      rw [trace_partialTraceRight, Matrix.trace_mul_cycle, (ctx.hG_unit ctx.T ctx.hT_mem).1,
        Matrix.one_mul, Matrix.trace_kronecker, ctx.ω.trace_one, ρ.trace_one, one_mul]
    let U : Matter := hAHerm.eigenvectorUnitary
    let ev : Path → ℝ := hAHerm.eigenvalues
    have hSpec : A = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by
      simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hAHerm.spectral_theorem
    have hTrPA : (P * A).trace = ∑ p : Path, (ev p : ℂ) * (Uᴴ * P * U) p p := by
      calc
        (P * A).trace
          = (P * (U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ)).trace := by rw [hSpec]
        _ = ((P * U * Matrix.diagonal (fun p => (ev p : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (P * U * Matrix.diagonal (fun p => (ev p : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * P * U) * Matrix.diagonal (fun p => (ev p : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ∑ p : Path, (ev p : ℂ) * (Uᴴ * P * U) p p := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p]
            · simp [mul_comm]
            · intro q _ hqp; simp [hqp]
            · intro h; exact (h (Finset.mem_univ p)).elim
    have hUPU : (Uᴴ * P * U).PosSemidef := hPpos.conjTranspose_mul_mul_same U
    have hU1mPU : (Uᴴ * ((1 : Matter) - P) * U).PosSemidef := h1mPpos.conjTranspose_mul_mul_same U
    have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hAHerm.eigenvectorUnitary
    have hDiagRange : ∀ p : Path, 0 ≤ ((Uᴴ * P * U) p p).re ∧ ((Uᴴ * P * U) p p).re ≤ 1 := by
      intro p
      have h0 := (Complex.nonneg_iff.mp (hUPU.diag_nonneg (i := p))).1
      have h1 := (Complex.nonneg_iff.mp (hU1mPU.diag_nonneg (i := p))).1
      have hSub : Uᴴ * ((1 : Matter) - P) * U = 1 - Uᴴ * P * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUl]
      rw [hSub, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h1
      exact ⟨h0, by linarith⟩
    have hRePA : -negativity A ≤ (P * A).trace.re := by
      rw [negativity_eq_sum_negative A hAHerm hATr, hTrPA, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have hR := hDiagRange p
      have hTerm : ((ev p : ℂ) * (Uᴴ * P * U) p p).re = ev p * ((Uᴴ * P * U) p p).re := by
        simp [Complex.mul_re]
      rw [hTerm]
      by_cases hev : 0 ≤ ev p
      · have hMax : max (0 : ℝ) (-ev p) = 0 := max_eq_left (by linarith)
        rw [hMax, neg_zero]
        exact mul_nonneg hev hR.1
      · push_neg at hev
        have hMax : max (0 : ℝ) (-ev p) = -ev p := max_eq_right (by linarith)
        rw [hMax, neg_neg]
        nlinarith
    have hNegLe : negativity A ≤ ε := hNeg ρ
    have hQuadU : star u ⬝ᵥ (S *ᵥ u) = (P * A).trace + (ε : ℂ) := by
      rw [← trace_vecMulVec_mul u S, Matrix.trace_mul_comm]
      change (S * ρ.matrix).trace = _
      simp only [S, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, ρ.trace_one, smul_eq_mul, mul_one]
      rw [terminalMatterDual_trace_duality, partialTranspose_trace_mul]
    have hQuadU_re : 0 ≤ (star u ⬝ᵥ (S *ᵥ u)).re := by
      rw [hQuadU, Complex.add_re, Complex.ofReal_re]
      linarith
    have hQuadU_im : (star u ⬝ᵥ (S *ᵥ u)).im = 0 := hermitian_quadForm_im_zero hSHerm u
    have hScale : star x ⬝ᵥ (S *ᵥ x) = ((r * r : ℝ) : ℂ) * (star u ⬝ᵥ (S *ᵥ u)) := by
      have hxEq : x = (r : ℂ) • u := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, u]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrPos.ne', Complex.ofReal_one,
          one_mul]
      conv_lhs => rw [hxEq]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        star_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      push_cast; ring
    rw [Complex.nonneg_iff, hScale]
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (mul_nonneg hrPos.le hrPos.le) hQuadU_re
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        hQuadU_im, mul_zero]

/-- **Exact Equivalence Over Every Finite Nonempty Bus `B`:**
`(∀ P orth proj on Path, Φ_T^*(P^{Γ_B}) + ε I ⪰ 0) ↔
  (∀ ρ : Density (Label B), negativity (Φ_T(ρ)^{Γ_B}) ≤ ε)` for every `0 ≤ ε`. -/
theorem terminalMatterDual_orthProj_margin_iff_all_density_negativity_le (ctx : QuantumContext B)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ P : Matter, P.IsHermitian → P * P = P →
      (terminalMatterDual ctx (Classification.partialTranspose P) +
        (ε : ℂ) • (1 : BusMat B)).PosSemidef) ↔
    (∀ ρ : Density (Label B),
      negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) ≤ ε) :=
  ⟨fun hDual ρ => negativity_le_of_terminalMatterDual_orthProj_margin ctx ε hε hDual ρ,
    fun hNeg P hPH hPP =>
      terminalMatterDual_orthProj_margin_of_all_density_negativity_le ctx ε hNeg P hPH hPP⟩

/-- **Exact Native `11/1000` Shifted Dual-Projection Endpoint (Rank-1 Form, Every Finite Nonempty `B`):** -/
theorem not_gie_of_terminalMatterDual_rankOne_margin (m : Model) (ctx : QuantumContext B)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hDual : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      (terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : BusMat B)).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hM : (terminalMatter ctx ρ.matrix).PosSemidef :=
    partialTraceRight_positive _ ((ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same _)
  obtain ⟨E, hE, hME, hTrE⟩ :=
    two_qubit_partialTranspose_neg_part_le_of_quadForm_bound (terminalMatter ctx ρ.matrix) hM
      (11 / 1000 : ℝ) (by norm_num)
      (fun v hv => quadForm_lower_bound_of_dual_pt_shifted_posSemidef ctx (11 / 1000) v (hDual v hv) ρ)
  rw [← hOut] at hME
  exact not_gie_of_posSemidef_add_margin m E hE hME hTrE

/-- **Exact Native `11/1000` Shifted Dual-Projection Endpoint (Orthogonal-Projection Form,
Every Finite Nonempty `B`):** retains the exact native `1/100 + 1/1000 = 11/1000` GIE threshold
with ZERO support, flatness, edge-location, or PPT-only narrowing! -/
theorem not_gie_of_terminalMatterDual_orthProj_margin (m : Model) (ctx : QuantumContext B)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hDual : ∀ P : Matter, P.IsHermitian → P * P = P →
      (terminalMatterDual ctx (Classification.partialTranspose P) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : BusMat B)).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine not_gie_of_terminalMatterDual_rankOne_margin m ctx ρ hOut fun v hv => ?_
  have hvDot : star v ⬝ᵥ v = 1 := by simpa [dotProduct, Pi.star_apply] using hv
  obtain ⟨hH, hPP⟩ := rankOne_isOrthProj hvDot
  exact hDual _ hH hPP

/-! ## Section 4: Unified All-Bus & Literal Model-Level Master Returns -/

/-- **Unified All-Bus Sandwich-Margin Return (`quantum_strict_b2_r2_ii_sandwich_margin_not_gie`):**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` over EVERY
finite nonempty bus `B` from EITHER:
- **(Exit A — One-Site Sandwich Label-Block Contradiction):** a label `k : Label B` where the
  full-block sandwich hypotheses + no-eviction hold while `terminalMatter ctx (E_{kk})` is NPT, OR
- **(Exit B — Shifted `11/1000` Dual-Projection Margin):** `Φ_T^*(P^{Γ_B}) + (11/1000) I ⪰ 0`
  holds for every orthogonal projection `P` on `Path`. -/
theorem quantum_strict_b2_r2_ii_sandwich_margin_not_gie
    (m : Model) (ctx : QuantumContext B)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hExit :
      (∃ (k : Label B) (b₀ a₀ : Qubit),
        (∀ M : Matter, (M ⊗ₖ Matrix.single k k (1 : ℂ)) ∈ dualTDReadoutOrbit ctx) ∧
        (∀ (j : Label B), j ≠ k → ∀ (p : Path) (a : Qubit),
          (Matrix.single p (a, b₀) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx) ∧
        (∀ (j : Label B), j ≠ k → ∀ (p : Path) (b : Qubit),
          (Matrix.single p (a₀, b) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx) ∧
        (∀ l ∈ word, labelProj k * l.toMatrix * labelProj k ≠ 0) ∧
        ¬ (Classification.partialTranspose (terminalMatter ctx (Matrix.single k k (1 : ℂ)))).PosSemidef)
      ∨
      (∀ P : Matter, P.IsHermitian → P * P = P →
        (terminalMatterDual ctx (Classification.partialTranspose P) +
          ((11 / 1000 : ℝ) : ℂ) • (1 : BusMat B)).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hExit with ⟨k, b₀, a₀, hFullS, hRankA, hRankB, hNoEvict, hNPT⟩ | hDual
  · exact (false_of_sandwich_full_block_and_npt_block ctx word k hT hWord hFullS b₀ a₀
      hRankA hRankB hNoEvict hNPT).elim
  · exact not_gie_of_terminalMatterDual_orthProj_margin m ctx ρ hOut hDual

/-- **Literal `.quantum` Model-Level Consumer (`quantum_model_strict_b2_r2_ii_sandwich_margin_not_gie`):**
Wires any literal `.quantum` headline model `m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa)`
with `ShadowGPredicate m` via `quantum_model_to_context`, automatically proving BOTH:
1. every actual one-site letter `l ∈ wordLetters` satisfies `IsSandwichAdmissible ctx l.toMatrix`, AND
2. existence of the common joint-orbit Hilbert–Schmidt reducing projector `Q` (`Module #119`)
   normalized by every letter `l ∈ wordLetters`, `ctx.T`, and `sharedTemporalOp ctx.LA ctx.LB`,
and passes directly to `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
once the remaining uniform bridge supplies either Exit A or Exit B! -/
theorem quantum_model_strict_b2_r2_ii_sandwich_margin_not_gie
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m)
    (hBg : m.core.background = .quantum)
    (hBridge :
      ∀ (rest : ℕ) (hrest : 0 < rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest)) (wordLetters : List (LocalLetter (Fin rest))),
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          (∀ l ∈ wordLetters, IsSandwichAdmissible ctx l.toMatrix) →
          (∃ Q : Gate (Fin rest) →ₗ[ℂ] Gate (Fin rest),
            IsHSOrthProj Q ∧
            (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
              Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X) ∧
            (∀ M : Matter, Q (M ⊗ₖ (1 : BusMat (Fin rest))) = 0) ∧
            (∀ j : Label (Fin rest), Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0) ∧
            (∀ l ∈ wordLetters, IsJointOrbitNormalizer Q l.toMatrix) ∧
            IsJointOrbitNormalizer Q ctx.T ∧
            IsJointOrbitNormalizer Q (sharedTemporalOp ctx.LA ctx.LB)) →
          (∃ (k : Label (Fin rest)) (b₀ a₀ : Qubit),
            (∀ M : Matter, (M ⊗ₖ Matrix.single k k (1 : ℂ)) ∈ dualTDReadoutOrbit ctx) ∧
            (∀ (j : Label (Fin rest)), j ≠ k → ∀ (p : Path) (a : Qubit),
              (Matrix.single p (a, b₀) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx) ∧
            (∀ (j : Label (Fin rest)), j ≠ k → ∀ (p : Path) (b : Qubit),
              (Matrix.single p (a₀, b) (1 : ℂ) ⊗ₖ Matrix.single j k (1 : ℂ)) ∈ primalTDOrbit ctx) ∧
            (∀ l ∈ wordLetters, labelProj k * l.toMatrix * labelProj k ≠ 0) ∧
            ¬ (Classification.partialTranspose (terminalMatter ctx (Matrix.single k k (1 : ℂ)))).PosSemidef)
          ∨
          (∀ P : Matter, P.IsHermitian → P * P = P →
            (terminalMatterDual ctx (Classification.partialTranspose P) +
              ((11 / 1000 : ℝ) : ℂ) • (1 : BusMat (Fin rest))).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, hωEq, hWord, hT, _, hOut⟩ :=
    quantum_model_to_context kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hAdm := word_letters_sandwichAdmissible ctx wordLetters hWord
  let Sset : Set (Gate (Fin rest)) :=
    { W | W = ctx.T ∨ (∃ l ∈ wordLetters, W = l.toMatrix) ∨ W = sharedTemporalOp ctx.LA ctx.LB }
  have hSsub : Sset ⊆ ctx.G := by
    intro W hW
    rcases hW with rfl | ⟨l, hl, rfl⟩ | rfl
    · exact ctx.hT_mem
    · exact hWord l hl
    · exact ctx.hD_mem
  obtain ⟨Q, hQproj, hQU, _, _, hQM, hQP, hQNorm⟩ :=
    exists_common_reducing_projector_of_ctx_subset ctx Sset hSsub (Or.inl rfl) (Or.inr (Or.inr rfl))
  have hQPack : ∃ Q : Gate (Fin rest) →ₗ[ℂ] Gate (Fin rest),
      IsHSOrthProj Q ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X) ∧
      (∀ M : Matter, Q (M ⊗ₖ (1 : BusMat (Fin rest))) = 0) ∧
      (∀ j : Label (Fin rest), Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0) ∧
      (∀ l ∈ wordLetters, IsJointOrbitNormalizer Q l.toMatrix) ∧
      IsJointOrbitNormalizer Q ctx.T ∧
      IsJointOrbitNormalizer Q (sharedTemporalOp ctx.LA ctx.LB) :=
    ⟨Q, hQproj, hQU, hQM, hQP,
      fun l hl => hQNorm l.toMatrix (SignedWordSubgroup.gen (Or.inr (Or.inl ⟨l, hl, rfl⟩))),
      hQNorm ctx.T (SignedWordSubgroup.gen (Or.inl rfl)),
      hQNorm (sharedTemporalOp ctx.LA ctx.LB) (SignedWordSubgroup.gen (Or.inr (Or.inr rfl)))⟩
  have hExit := hBridge rest hrest ctx wordLetters hωEq hWord hT hAdm hQPack
  exact quantum_strict_b2_r2_ii_sandwich_margin_not_gie m ctx wordLetters hWord hT
    (m.point.mediator.reindex e) hOut.symm hExit

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISandwichMargin
