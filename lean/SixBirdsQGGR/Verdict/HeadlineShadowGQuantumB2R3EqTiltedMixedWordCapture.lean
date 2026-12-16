import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedPacketGram

/-!
# Mixed-Word Signed-Orbit Kernel Capture (`Z_A ⊗ ker_T ⊆ MixedWordAliceSpan`)
for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261201F-EQTILTED-MIXED-WORD-CAPTURE-NEON`

Contents (100% uniform over arbitrary finite nonempty bus `B`, faithful AND singular
preparations `ω`, zero edits to frozen modules, zero extra axioms):

1. **Section 1 — Mixed-Word Alice Span (`MixedWordAliceSpan ctx`) & Universal Pullback Orthogonality:**
   Defines `partialTraceB`, `mixedWordAliceRow ctx V QB Y := Tr_B[(1_A ⊗ Q_B ⊗ 1_M) V (ω ⊗ Y) Vᴴ]`,
   and `MixedWordAliceSpan ctx : Submodule ℂ (SiteGate B)`. Proves unconditionally via
   `ctx.hG_mul` and `ctx.hAnn` on `localLiftA g * V` that EVERY admitted Alice Heisenberg pullback
   `gᴴ (O ⊗ 1) g` is Hilbert–Schmidt orthogonal to EVERY element of `MixedWordAliceSpan ctx`.

2. **Section 2 — Exact Two-Generator `IsPureChoiA` Criterion:**
   Proves `eq_tilted_isPureChoiA_of_mixedWord_Z_capture` and its sharp two-generator reduction
   `eq_tilted_isPureChoiA_of_mixedWord_Z_capture_generators`: capturing `pauliZ ⊗ₖ X` inside
   `MixedWordAliceSpan ctx` on (i) off-phase units `Matrix.single j i 1` (`i ≠ j, H i j = 0`) and
   (ii) phase-edge differences `H u₀ v₀ • Matrix.single j i 1 - H i j • Matrix.single v₀ u₀ 1`
   relative to one fixed nonzero edge `H u₀ v₀ ≠ 0` (including reversed orientations) forces
   `IsPureChoiA h.H g` for EVERY admitted Alice gate `g`.

3. **Section 3 — Unconditional Identity & Clock (`V ∈ {1, D}`) Capture Laws:**
   - Proves `eq_tilted_identity_row_in_mixedWordAliceSpan` (`V = 1` supplies `sliceA ⊗ ker_T`) and
     `eq_tilted_clock_row_in_mixedWordAliceSpan` (`V = D` supplies `(LA j.1 * S * (LA i.1)ᴴ) ⊗ E_{ji}`).
   - Proves **`eq_tilted_clock_captures_Z_offPhase`**: whenever `(LA i.1)ᴴ * pauliZ * LA j.1 ∉ ℂ • pauliZ`,
     `pauliZ ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx` unconditionally via `{1, D}` alone!
   - Proves **`eq_tilted_clock_captures_crossOrder_or_sameOrder_Z`**: via `ctx.hTO_not_prop.1`,
     `{1, D}` alone unconditionally captures `pauliZ ⊗ₖ Matrix.single j i 1` on EITHER ALL
     cross-order off-phase pairs OR ALL same-order off-phase pairs!

4. **Section 4 — Unconditional Conjugated Mixed-Word `V = Wᴴ * D * W` Product-Ray Capture Law:**
   Proves `eq_tilted_mixedWord_conj_clock_captures_Z_offPhase`: for ANY signed word `W ∈ ctx.G`
   carrying coordinate rays `i ↦ i'` via `(UA_i ⊗ UB_i)` and `j ↦ j'` via `(UA_j ⊗ UB_j)`
   (with unitaries `UA_i, UB_i, UA_j, UB_j : QMat`), the legal mixed word `Wᴴ * D * W ∈ ctx.G`
   captures `pauliZ ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx` whenever
   `(UA_iᴴ * LA i'.1 * UA_i)ᴴ * pauliZ * (UA_jᴴ * LA j'.1 * UA_j) ∉ ℂ • pauliZ`!

5. **Section 5 — Target Export `eq_tilted_signed_mixed_word_kernel_capture` & Headline Composition:**
   Exports `eq_tilted_signed_mixed_word_kernel_capture` (automatically discharging all
   clock-non-invariant off-phase pairs via Section 3, and supporting both the `MixedWordAliceSpan`
   `IsPureChoiA` return and the direct `orderProj 0 ∈ span{D_k(T)}` `False` return) and composes
   it cleanly with `quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie` (`EqTiltedSignedOrbit.lean:1401`)
   to return literal `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture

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
open HeadlineShadowGQuantumB2R3EqTiltedPacketGram
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Mixed-Word Alice Span & Universal Pullback-Orthogonality Law -/

section MixedWordAliceSpan

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Partial trace over Bob's qubit `B`, sending a whole-system operator on `(A × B) × M`
to an Alice-mediator operator on `A × M`. -/
def partialTraceB (M : Gate (Bus B)) : SiteGate B :=
  fun x y => ∑ b : Qubit, M ((x.1, b), x.2) ((y.1, b), y.2)

omit [Nonempty B] in
/-- The Bob-contracted mixed-word Alice-mediator row
`Tr_B[(1_A ⊗ Q_B ⊗ 1_M) * V * (ω ⊗ Y) * Vᴴ]` for a signed word `V`, Bob test matrix `Q_B`,
and mediator operator `Y`. -/
def mixedWordAliceRow (ctx : QuantumContext B) (V : Gate (Bus B)) (QB : QMat)
    (Y : CMatrix (Bus B) (Bus B)) : SiteGate B :=
  partialTraceB
    ((((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
      V * (ctx.ω.matrix ⊗ₖ Y) * Vᴴ)

/-- The complex linear span of all Bob-contracted mixed-word rows generated by signed words
`V ∈ ctx.G` acting on the actual native kernel `InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
def MixedWordAliceSpan (ctx : QuantumContext B) : Submodule ℂ (SiteGate B) :=
  Submodule.span ℂ
    { M : SiteGate B |
      ∃ V ∈ ctx.G, ∃ QB : QMat, ∃ Y : CMatrix (Bus B) (Bus B),
        InQuantumShadowKernel ctx.ω.matrix ctx.T Y ∧ M = mixedWordAliceRow ctx V QB Y }

omit [DecidableEq B] [Nonempty B] in
private theorem trace_localLiftA_mul_eq_partialTraceB (A : SiteGate B) (M : Gate (Bus B)) :
    (localLiftA A * M).trace = (A * partialTraceB M).trace := by
  have hLHS :
      (localLiftA A * M).trace =
        ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : Bus B,
          ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : Bus B,
            localLiftA A ((a1, b1), m1) ((a2, b2), m2) * M ((a2, b2), m2) ((a1, b1), m1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
      ∑ y : Whole (Bus B), localLiftA A x y * M y x)]
    rw [Fintype.sum_prod_type (f := fun p1 : Path =>
      ∑ m1 : Bus B, ∑ y : Whole (Bus B), localLiftA A (p1, m1) y * M y (p1, m1))]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun m1 _ => ?_
    rw [Fintype.sum_prod_type (f := fun y : Whole (Bus B) =>
      localLiftA A ((a1, b1), m1) y * M y ((a1, b1), m1))]
    rw [Fintype.sum_prod_type (f := fun p2 : Path =>
      ∑ m2 : Bus B, localLiftA A ((a1, b1), m1) (p2, m2) * M (p2, m2) ((a1, b1), m1))]
  have hRHS :
      (A * partialTraceB M).trace =
        ∑ a1 : Qubit, ∑ m1 : Bus B, ∑ a2 : Qubit, ∑ m2 : Bus B, ∑ b1 : Qubit,
          A (a1, m1) (a2, m2) * M ((a2, b1), m2) ((a1, b1), m1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceB, Finset.mul_sum]
    rw [Fintype.sum_prod_type (f := fun x : Qubit × Bus B =>
      ∑ y : Qubit × Bus B, ∑ b1 : Qubit, A x y * M ((y.1, b1), y.2) ((x.1, b1), x.2))]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun m1 _ => ?_
    rw [Fintype.sum_prod_type (f := fun y : Qubit × Bus B =>
      ∑ b1 : Qubit, A (a1, m1) y * M ((y.1, b1), y.2) ((a1, b1), m1))]
  rw [hLHS, hRHS]
  calc
    ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : Bus B,
        ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : Bus B,
          localLiftA A ((a1, b1), m1) ((a2, b2), m2) * M ((a2, b2), m2) ((a1, b1), m1)
        = ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : Bus B,
            ∑ a2 : Qubit, ∑ m2 : Bus B,
              A (a1, m1) (a2, m2) * M ((a2, b1), m2) ((a1, b1), m1) := by
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_eq_single b1]
          · refine Finset.sum_congr rfl fun m2 _ => ?_
            simp
          · intro b2 _ hb2
            refine Finset.sum_eq_zero fun m2 _ => ?_
            simp [Ne.symm hb2]
          · intro hm; exact (hm (Finset.mem_univ b1)).elim
    _ = ∑ a1 : Qubit, ∑ m1 : Bus B, ∑ a2 : Qubit, ∑ m2 : Bus B, ∑ b1 : Qubit,
          A (a1, m1) (a2, m2) * M ((a2, b1), m2) ((a1, b1), m1) := by
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_comm]

omit [Nonempty B] in
private theorem localLiftA_kron_comm_bob (g : SiteGate B) (OA QB : QMat) :
    (localLiftA g)ᴴ * ((OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g =
      localLiftA (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
        (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
  have hSplit :
      (OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
        localLiftA (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
        localLiftA (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b1), m1) x *
          (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x ((a2, b2), m2)),
      Fintype.sum_prod_type (f := fun p : Path =>
        ∑ m : Bus B, localLiftA (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b1), m1) (p, m) *
          (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p, m) ((a2, b2), m2))]
    rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single m1]
        · simp [Matrix.kroneckerMap_apply]
          ring
        · intro m _ hm
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hComm :
      (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g =
        localLiftA g * (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
        (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b1), m1) x *
          localLiftA g x ((a2, b2), m2)),
      Fintype.sum_prod_type (f := fun p : Path =>
        ∑ m : Bus B, (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b1), m1) (p, m) *
          localLiftA g (p, m) ((a2, b2), m2)),
      Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
        localLiftA g ((a1, b1), m1) x *
          (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x ((a2, b2), m2)),
      Fintype.sum_prod_type (f := fun p : Path =>
        ∑ m : Bus B, localLiftA g ((a1, b1), m1) (p, m) *
          (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p, m) ((a2, b2), m2))]
    rw [Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single b2]
      · rw [Finset.sum_eq_single m1]
        · symm
          rw [Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single b1]
            · rw [Finset.sum_eq_single m2]
              · simp [Matrix.kroneckerMap_apply, mul_comm]
              · intro m _ hm
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro b _ hb
              refine Finset.sum_eq_zero fun m _ => ?_
              simp [Ne.symm hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m _ hm
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hSplit, Matrix.mul_assoc, Matrix.mul_assoc, hComm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
    ← HeadlineShadowGQFTExclusion.localLiftA_mul,
    ← HeadlineShadowGQFTExclusion.localLiftA_mul]

omit [Nonempty B] in
private theorem trace_kron_one_right (O : Matter) (M : Gate (Bus B)) :
    ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M).trace = (O * partialTraceRight M).trace := by
  have hLHS :
      ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M).trace =
        ∑ p1 : Path, ∑ m1 : Bus B, ∑ p2 : Path, ∑ m2 : Bus B,
          (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p1, m1) (p2, m2) * M (p2, m2) (p1, m1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
      ∑ y : Whole (Bus B), (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y * M y x)]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun m1 _ => ?_
    rw [Fintype.sum_prod_type (f := fun y : Whole (Bus B) =>
      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p1, m1) y * M y (p1, m1))]
  have hRHS :
      (O * partialTraceRight M).trace =
        ∑ p1 : Path, ∑ p2 : Path, ∑ m1 : Bus B, O p1 p2 * M (p2, m1) (p1, m1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight, Finset.mul_sum]
  rw [hLHS, hRHS]
  calc
    ∑ p1 : Path, ∑ m1 : Bus B, ∑ p2 : Path, ∑ m2 : Bus B,
        (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p1, m1) (p2, m2) * M (p2, m2) (p1, m1)
        = ∑ p1 : Path, ∑ m1 : Bus B, ∑ p2 : Path, O p1 p2 * M (p2, m1) (p1, m1) := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun m1 _ =>
            Finset.sum_congr rfl fun p2 _ => ?_
          rw [Finset.sum_eq_single m1]
          · simp [Matrix.kroneckerMap_apply]
          · intro m2 _ hm2
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm2)]
          · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ p1 : Path, ∑ p2 : Path, ∑ m1 : Bus B, O p1 p2 * M (p2, m1) (p1, m1) := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_comm

/-- **Universal Mixed-Word Pullback-Orthogonality Law (Generator Form):**
For EVERY admitted Alice gate `g` (`localLiftA g ∈ ctx.G`), EVERY signed word `V ∈ ctx.G`,
EVERY `OA, QB : QMat`, and EVERY kernel probe `Y ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`:
`Tr((gᴴ (OA ⊗ 1) g) * mixedWordAliceRow ctx V QB Y) = 0`. -/
theorem eq_tilted_mixedWordAliceRow_orth_localA_pullback
    (ctx : QuantumContext B)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (V : Gate (Bus B)) (hV : V ∈ ctx.G)
    (OA QB : QMat) (Y : CMatrix (Bus B) (Bus B))
    (hY : InQuantumShadowKernel ctx.ω.matrix ctx.T Y) :
    ((gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
      mixedWordAliceRow ctx V QB Y).trace = 0 := by
  have hAnnW := (ctx.hAnn (localLiftA g * V) (ctx.hG_mul _ hg _ hV) Y hY).1
  have hZero :
      (((OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        ((localLiftA g * V) * (ctx.ω.matrix ⊗ₖ Y) * (localLiftA g * V)ᴴ)).trace = 0 := by
    rw [trace_kron_one_right, hAnnW, Matrix.mul_zero, Matrix.trace_zero]
  have hRewrite :
      (((OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        ((localLiftA g * V) * (ctx.ω.matrix ⊗ₖ Y) * (localLiftA g * V)ᴴ)).trace =
      ((gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
        mixedWordAliceRow ctx V QB Y).trace := by
    calc
      (((OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          ((localLiftA g * V) * (ctx.ω.matrix ⊗ₖ Y) * (localLiftA g * V)ᴴ)).trace
          = (((localLiftA g)ᴴ * ((OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
              (V * (ctx.ω.matrix ⊗ₖ Y) * Vᴴ)).trace := by
            simp only [Matrix.conjTranspose_mul]
            rw [show ((OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                (localLiftA g * V * (ctx.ω.matrix ⊗ₖ Y) * (Vᴴ * (localLiftA g)ᴴ)) =
                (((OA ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                  (localLiftA g * V * (ctx.ω.matrix ⊗ₖ Y) * Vᴴ)) * (localLiftA g)ᴴ by
              simp only [Matrix.mul_assoc]]
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = (localLiftA (gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
            ((((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              V * (ctx.ω.matrix ⊗ₖ Y) * Vᴴ)).trace := by
            rw [localLiftA_kron_comm_bob]
            simp only [Matrix.mul_assoc]
      _ = ((gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
            mixedWordAliceRow ctx V QB Y).trace :=
            trace_localLiftA_mul_eq_partialTraceB _ _
  rw [← hRewrite]
  exact hZero

/-- **Universal Mixed-Word Pullback-Orthogonality Law (Full Submodule Form):**
Every admitted Alice Heisenberg pullback `gᴴ (OA ⊗ 1) g` is Hilbert–Schmidt orthogonal to
the entire `MixedWordAliceSpan ctx`. -/
theorem eq_tilted_mixedWordAliceSpan_orth_localA_pullback
    (ctx : QuantumContext B)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (OA : QMat) (M : SiteGate B) (hM : M ∈ MixedWordAliceSpan ctx) :
    ((gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * M).trace = 0 := by
  let P : SiteGate B := gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  change (P * M).trace = 0
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨V, hV, QB, Y, hY, rfl⟩
    exact eq_tilted_mixedWordAliceRow_orth_localA_pullback ctx g hg V hV OA QB Y hY
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

end MixedWordAliceSpan

/-! ## Section 2: Exact Two-Generator `IsPureChoiA` Criterion from `MixedWordAliceSpan` -/

section PureChoiACriterion

omit [Nonempty B] in
private theorem trace_pullback_mul_pauliZ_kron (g : SiteGate B) (OA : QMat)
    (X : CMatrix (Bus B) (Bus B)) :
    ((gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * (pauliZ ⊗ₖ X)).trace =
      (2 : ℂ) * (localAHeisenbergZPart g OA * X).trace := by
  let P : SiteGate B := gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  have hL :
      (P * (pauliZ ⊗ₖ X)).trace =
        ∑ i : Bus B, ∑ j : Bus B, (P (0, i) (0, j) - P (1, i) (1, j)) * X j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type (f := fun x : Qubit × Bus B =>
      ∑ y : Qubit × Bus B, P x y * (pauliZ ⊗ₖ X) y x)]
    have hIn (a : Qubit) (i : Bus B) :
        (∑ y : Qubit × Bus B, P (a, i) y * (pauliZ ⊗ₖ X) y (a, i)) =
          ∑ b : Qubit, ∑ j : Bus B, P (a, i) (b, j) * (pauliZ b a * X j i) := by
      rw [Fintype.sum_prod_type (f := fun y : Qubit × Bus B => P (a, i) y * (pauliZ ⊗ₖ X) y (a, i))]
      rfl
    simp_rw [hIn, Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul,
      Finset.sum_const_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR :
      (2 : ℂ) * (localAHeisenbergZPart g OA * X).trace =
        ∑ i : Bus B, ∑ j : Bus B, (P (0, i) (0, j) - P (1, i) (1, j)) * X j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, localAHeisenbergZPart,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change (2 : ℂ) * ((2 : ℂ)⁻¹ * (P (0, i) (0, j) - P (1, i) (1, j)) * X j i) = _
      ring
  exact hL.trans hR.symm

/-- **Exact `IsPureChoiA` Return from `MixedWordAliceSpan` Kernel Capture:**
In any `EquatorialTiltedMatchingContext ctx` (arbitrary finite nonempty `B`, faithful or
singular `ω`), if `pauliZ ⊗ₖ X ∈ MixedWordAliceSpan ctx` for every `X ∈ ker_T`, then
EVERY admitted Alice lift `g` satisfies `IsPureChoiA h.H g`! -/
theorem eq_tilted_isPureChoiA_of_mixedWord_Z_capture
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCap : ∀ X : CMatrix (Bus B) (Bus B),
      InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      pauliZ ⊗ₖ X ∈ MixedWordAliceSpan ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    IsPureChoiA h.H g := by
  intro OA a1 a2
  obtain ⟨C, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg OA
  have hZ_orth : ∀ X : CMatrix (Bus B) (Bus B),
      (∀ i, X i i = 0) → (h.H * X).trace = 0 → (localAHeisenbergZPart g OA * X).trace = 0 := by
    intro X hDiag hTrH
    have hKerX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (h.kernel X).mpr ⟨hDiag, hTrH⟩
    have h0 := eq_tilted_mixedWordAliceSpan_orth_localA_pullback ctx g hg OA
      (pauliZ ⊗ₖ X) (hCap X hKerX)
    rw [trace_pullback_mul_pauliZ_kron] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
    by_contra hc; push_neg at hc; exact h.nonzero (Matrix.ext hc)
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
  let cZ : ℂ := localAHeisenbergZPart g OA u₀ v₀ / h.H u₀ v₀
  have hZ_off : ∀ i j : Bus B, i ≠ j → localAHeisenbergZPart g OA i j = cZ * h.H i j := by
    intro i j hij
    let Xc : CMatrix (Bus B) (Bus B) :=
      h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
    have hXc_diag : ∀ k, Xc k k = 0 := by
      intro k
      simp only [Xc, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      have h2 : ¬ (v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
      simp [h1, h2]
    have hXc_H : (h.H * Xc).trace = 0 := by
      simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
      ring
    have hXc_Z := hZ_orth Xc hXc_diag hXc_H
    simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hXc_Z
    dsimp only [cZ]
    field_simp [hH0]
    linear_combination hXc_Z
  let P : SiteGate B := gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  let cShift : ℂ := cZ - ((2 : ℂ)⁻¹) * (C 0 0 - C 1 1)
  refine ⟨fun i => P (a1, i) (a2, i), C a1 a2 + cShift * pauliZ a1 a2, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, h.diagonal_zero, mul_zero, add_zero]
    rfl
  · simp only [if_neg hij, zero_add]
    obtain ⟨z, hz⟩ := hC i j hij
    have hz_entry := congrFun (congrFun hz a1) a2
    have hz00 := congrFun (congrFun hz 0) 0
    have hz11 := congrFun (congrFun hz 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz00 hz11
    have hz_val : z = cShift * h.H i j := by
      have hZg : localAHeisenbergZPart g OA i j = ((2 : ℂ)⁻¹) * (P (0, i) (0, j) - P (1, i) (1, j)) := rfl
      rw [hZ_off i j hij] at hZg
      change P (0, i) (0, j) = h.H i j * C 0 0 + z * 1 at hz00
      change P (1, i) (1, j) = h.H i j * C 1 1 + z * (-1) at hz11
      rw [hz00, hz11] at hZg
      dsimp only [cShift]
      linear_combination -hZg
    change P (a1, i) (a2, j) = (C a1 a2 + cShift * pauliZ a1 a2) * h.H i j
    change P (a1, i) (a2, j) = h.H i j * C a1 a2 + z * pauliZ a1 a2 at hz_entry
    rw [hz_entry, hz_val]
    ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem pauliZ_kron_add (X₁ X₂ : CMatrix (Bus B) (Bus B)) :
    pauliZ ⊗ₖ (X₁ + X₂) = pauliZ ⊗ₖ X₁ + pauliZ ⊗ₖ X₂ := by
  ext ⟨a1, i1⟩ ⟨a2, i2⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem pauliZ_kron_smul (c : ℂ) (X : CMatrix (Bus B) (Bus B)) :
    pauliZ ⊗ₖ (c • X) = c • (pauliZ ⊗ₖ X) := by
  ext ⟨a1, i1⟩ ⟨a2, i2⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem pauliZ_kron_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → CMatrix (Bus B) (Bus B)) :
    pauliZ ⊗ₖ (∑ x ∈ s, f x) = ∑ x ∈ s, pauliZ ⊗ₖ f x := by
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨a1, i1⟩ ⟨a2, i2⟩
    simp [Matrix.kroneckerMap_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pauliZ_kron_add, ih]

/-- **Sharp Two-Generator `IsPureChoiA` Reduction:**
Fix ANY single nonzero phase edge `u₀, v₀ : Bus B` (`h.H u₀ v₀ ≠ 0`).
To force `∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g`, it suffices to capture `pauliZ ⊗ₖ X`
inside `MixedWordAliceSpan ctx` on the two generator families:
1. **Off-phase units:** `Matrix.single j i 1` for every `i ≠ j` with `h.H i j = 0`, AND
2. **Phase-edge proportionality differences:**
   `h.H u₀ v₀ • Matrix.single j i 1 - h.H i j • Matrix.single v₀ u₀ 1` for every `i, j`
   with `h.H i j ≠ 0` (including the reversed orientation `(v₀, u₀)`!). -/
theorem eq_tilted_isPureChoiA_of_mixedWord_Z_capture_generators
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (u₀ v₀ : Bus B) (hH0 : h.H u₀ v₀ ≠ 0)
    (hOffCap : ∀ i j : Bus B, i ≠ j → h.H i j = 0 →
      pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx)
    (hPhaseCap : ∀ i j : Bus B, h.H i j ≠ 0 →
      pauliZ ⊗ₖ (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
        h.H i j • Matrix.single v₀ u₀ (1 : ℂ)) ∈ MixedWordAliceSpan ctx) :
    ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g := by
  intro g hg
  refine eq_tilted_isPureChoiA_of_mixedWord_Z_capture ctx h (fun X hX => ?_) g hg
  obtain ⟨hDiag, hTrH⟩ := (h.kernel X).mp hX
  let term : Bus B → Bus B → CMatrix (Bus B) (Bus B) := fun i j =>
    if i = j then 0
    else if h.H i j = 0 then X j i • Matrix.single j i (1 : ℂ)
    else (X j i / h.H u₀ v₀) •
      (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
        h.H i j • Matrix.single v₀ u₀ (1 : ℂ))
  have hX_decomp : X = ∑ i : Bus B, ∑ j : Bus B, term i j := by
    ext r s
    simp only [Matrix.sum_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [hDiag r]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      dsimp only [term]
      by_cases hij : i = j
      · simp [hij]
      · by_cases hH : h.H i j = 0
        · simp only [hij, ↓reduceIte, hH, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          have hne : ¬ (j = r ∧ i = r) := fun ⟨a, b⟩ => hij (b.trans a.symm)
          simp [hne]
        · simp only [hij, ↓reduceIte, hH, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
            smul_eq_mul]
          have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
          have h1 : ¬ (j = r ∧ i = r) := fun ⟨a, b⟩ => hij (b.trans a.symm)
          have h2 : ¬ (v₀ = r ∧ u₀ = r) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
          simp [h1, h2]
    · by_cases hRef : r = v₀ ∧ s = u₀
      · rcases hRef with ⟨hr, hs⟩
        rw [hr, hs]
        have hSumH : ∑ i : Bus B, ∑ j : Bus B, h.H i j * X j i = 0 := by
          simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using hTrH
        have hInner (i j : Bus B) :
            term i j v₀ u₀ =
              (if i = u₀ ∧ j = v₀ then X v₀ u₀ else 0) - (h.H u₀ v₀)⁻¹ * (h.H i j * X j i) := by
          dsimp only [term]
          by_cases hij : i = j
          · subst hij
            have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
            have hne : ¬ (i = u₀ ∧ i = v₀) := fun ⟨a, b⟩ => huv₀ (a.symm.trans b)
            simp [hne, h.diagonal_zero]
          · by_cases hH : h.H i j = 0
            · have hne : ¬ (i = u₀ ∧ j = v₀) := fun ⟨a, b⟩ => hH0 (a ▸ b ▸ hH)
              have hne2 : ¬ (j = v₀ ∧ i = u₀) := fun ⟨a, b⟩ => hne ⟨b, a⟩
              simp [hij, hH, hne, hne2]
            · simp only [hij, ↓reduceIte, hH, Matrix.smul_apply, Matrix.sub_apply,
                Matrix.single_apply, smul_eq_mul, and_self, mul_one]
              by_cases hMatch : i = u₀ ∧ j = v₀
              · rcases hMatch with ⟨hi, hj⟩
                rw [hi, hj]
                simp only [↓reduceIte, and_self, mul_one]
                field_simp [hH0]
              · have hne2 : ¬ (j = v₀ ∧ i = u₀) := fun ⟨a, b⟩ => hMatch ⟨b, a⟩
                simp only [hne2, ↓reduceIte, mul_zero, zero_sub, hMatch]
                field_simp [hH0]
        have hEval :
            (∑ i : Bus B, ∑ j : Bus B, term i j v₀ u₀) =
              X v₀ u₀ - (h.H u₀ v₀)⁻¹ * (∑ i : Bus B, ∑ j : Bus B, h.H i j * X j i) := by
          simp_rw [hInner, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_eq_single u₀]
          · rw [Finset.sum_eq_single v₀]
            · simp
            · intro j _ hj; simp [hj]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hEval, hSumH, mul_zero, sub_zero]
      · symm
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single r]
          · have hsr : s ≠ r := Ne.symm hrs
            dsimp only [term]
            by_cases hH : h.H s r = 0
            · simp [hsr, hH]
            · simp only [hsr, ↓reduceIte, hH, Matrix.smul_apply, Matrix.sub_apply,
                Matrix.single_apply, smul_eq_mul, and_self, mul_one]
              have hne : ¬ (v₀ = r ∧ u₀ = s) := fun ⟨a, b⟩ => hRef ⟨a.symm, b.symm⟩
              simp only [hne, ↓reduceIte, mul_zero, sub_zero]
              field_simp [hH0]
          · intro j _ hj
            dsimp only [term]
            by_cases hsj : s = j
            · simp [hsj]
            · by_cases hH : h.H s j = 0
              · simp [hsj, hH, hj]
              · have hne : ¬ (v₀ = r ∧ u₀ = s) := fun ⟨a, b⟩ => hRef ⟨a.symm, b.symm⟩
                simp [hsj, hH, hj, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [term]
          by_cases hij : i = j
          · simp [hij]
          · by_cases hH : h.H i j = 0
            · simp [hij, hH, hi]
            · have hne : ¬ (v₀ = r ∧ u₀ = s) := fun ⟨a, b⟩ => hRef ⟨a.symm, b.symm⟩
              simp [hij, hH, hi, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hX_decomp, pauliZ_kron_finset_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [pauliZ_kron_finset_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  dsimp only [term]
  by_cases h1 : i = j
  · simp only [h1, ↓reduceIte]
    have h0 : pauliZ ⊗ₖ (0 : CMatrix (Bus B) (Bus B)) = 0 := by
      ext ⟨a1, i1⟩ ⟨a2, i2⟩; simp [Matrix.kroneckerMap_apply]
    rw [h0]
    exact Submodule.zero_mem _
  · by_cases h2 : h.H i j = 0
    · simp only [h1, ↓reduceIte, h2, pauliZ_kron_smul]
      exact Submodule.smul_mem _ _ (hOffCap i j h1 h2)
    · simp only [h1, ↓reduceIte, h2, pauliZ_kron_smul]
      exact Submodule.smul_mem _ _ (hPhaseCap i j h2)

end PureChoiACriterion

/-! ## Section 3: Unconditional Identity & Clock (`V ∈ {1, D}`) Capture Laws -/

section ClockCapture

omit [Nonempty B] in
private theorem sliceA_eq_partialTraceB_kron (ω : Matter) (QB : QMat)
    (Y : CMatrix (Bus B) (Bus B)) :
    partialTraceB
      ((((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (ω ⊗ₖ Y)) =
      sliceA_r3 ω QB ⊗ₖ Y := by
  ext ⟨a1, i1⟩ ⟨a2, i2⟩
  change (∑ b : Qubit, ∑ x : Whole (Bus B),
      (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b), i1) x *
        (ω ⊗ₖ Y) x ((a2, b), i2)) =
    (∑ b1 : Qubit, ∑ b2 : Qubit, ω (a1, b1) (a2, b2) * QB b2 b1) * Y i1 i2
  have hEach (b : Qubit) :
      (∑ x : Whole (Bus B),
        (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b), i1) x *
          (ω ⊗ₖ Y) x ((a2, b), i2)) =
      (∑ b' : Qubit, ω (a1, b') (a2, b) * QB b b') * Y i1 i2 := by
    rw [Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
      (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b), i1) x *
        (ω ⊗ₖ Y) x ((a2, b), i2)),
      Fintype.sum_prod_type (f := fun p : Path =>
        ∑ m' : Bus B, (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b), i1) (p, m') *
          (ω ⊗ₖ Y) (p, m') ((a2, b), i2))]
    rw [Finset.sum_eq_single a1]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single i1]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_one]
        ring
      · intro m' _ hm'
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm')]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha')]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hEach, ← Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Unconditional Identity-Word Supply (`V = 1`):**
For every `S ∈ sliceSubspaceA_r3 ctx.ω.matrix` and every `Y ∈ ker_T`,
`S ⊗ₖ Y ∈ MixedWordAliceSpan ctx`. -/
theorem eq_tilted_identity_row_in_mixedWordAliceSpan
    (ctx : QuantumContext B)
    (S : QMat) (hS : S ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (Y : CMatrix (Bus B) (Bus B)) (hY : InQuantumShadowKernel ctx.ω.matrix ctx.T Y) :
    S ⊗ₖ Y ∈ MixedWordAliceSpan ctx := by
  obtain ⟨QB, rfl⟩ := hS
  refine Submodule.subset_span ⟨1, ctx.hG_one, QB, Y, hY, ?_⟩
  simp only [mixedWordAliceRow, Matrix.mul_one, Matrix.conjTranspose_one]
  exact (sliceA_eq_partialTraceB_kron ctx.ω.matrix QB Y).symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem sliceA_r3_conj_unitary (ω : Matter) (UA1 UA2 UB1 UB2 QB : QMat) :
    sliceA_r3 ((UA2 ⊗ₖ UB2) * ω * (UA1 ⊗ₖ UB1)ᴴ) QB =
      UA2 * sliceA_r3 ω (UB1ᴴ * QB * UB2) * UA1ᴴ := by
  ext a1 a2
  simp only [sliceA_r3, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, star_mul']
  ring

omit [Nonempty B] in
private theorem sharedTemporalOp_conj_single (LA LB : Qubit → QMat)
    (ω : Matter) (i j : Bus B) :
    sharedTemporalOp (B := B) LA LB * (ω ⊗ₖ Matrix.single j i (1 : ℂ)) *
      (sharedTemporalOp (B := B) LA LB)ᴴ =
      ((LA j.1 ⊗ₖ LB j.1) * ω * (LA i.1 ⊗ₖ LB i.1)ᴴ) ⊗ₖ Matrix.single j i (1 : ℂ) := by
  have hD_entry (p q : Path) (m1 m2 : Bus B) :
      sharedTemporalOp (B := B) LA LB (p, m1) (q, m2) =
        if m1 = m2 then (LA m1.1 ⊗ₖ LB m1.1) p q else 0 := by
    simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply]
    by_cases hm : m1 = m2
    · subst hm
      rw [Finset.sum_eq_single m1.1]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ => by simp
  ext ⟨p, m1⟩ ⟨q, m2⟩
  rw [Matrix.mul_apply,
    Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
      (sharedTemporalOp (B := B) LA LB * (ω ⊗ₖ Matrix.single j i (1 : ℂ))) (p, m1) x *
        (sharedTemporalOp (B := B) LA LB)ᴴ x (q, m2))]
  have hStep (r : Path) (m : Bus B) :
      (sharedTemporalOp (B := B) LA LB * (ω ⊗ₖ Matrix.single j i (1 : ℂ))) (p, m1) (r, m) =
        if m1 = j ∧ m = i then ((LA j.1 ⊗ₖ LB j.1) * ω) p r else 0 := by
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
        sharedTemporalOp (B := B) LA LB (p, m1) x * (ω ⊗ₖ Matrix.single j i (1 : ℂ)) x (r, m))]
    have hIn :
        (∑ s : Path, ∑ k : Bus B,
          sharedTemporalOp (B := B) LA LB (p, m1) (s, k) *
            (ω ⊗ₖ Matrix.single j i (1 : ℂ)) (s, k) (r, m)) =
        ∑ s : Path, (LA m1.1 ⊗ₖ LB m1.1) p s *
          (ω s r * if j = m1 ∧ i = m then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single m1]
      · simp [hD_entry, Matrix.kroneckerMap_apply, Matrix.single_apply]
      · intro k _ hk; simp [hD_entry, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hIn]
    by_cases hm : m1 = j ∧ m = i
    · rcases hm with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_one, Matrix.mul_apply]
    · rw [if_neg hm]
      have hne : ¬ (j = m1 ∧ i = m) := fun ⟨a, b⟩ => hm ⟨a.symm, b.symm⟩
      exact Finset.sum_eq_zero fun s _ => by simp [hne]
  simp_rw [hStep, Matrix.conjTranspose_apply, hD_entry]
  simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases hmj : m1 = j
  · by_cases hmi : m2 = i
    · rw [hmj, hmi]
      simp only [↓reduceIte, and_self, true_and, mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hne : ¬ (j = m1 ∧ i = m2) := fun ⟨_, b⟩ => hmi b.symm
      rw [if_neg hne, mul_zero]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m = i
      · subst hm; simp [hmi]
      · simp [hm]
  · have hne : ¬ (j = m1 ∧ i = m2) := fun ⟨a, _⟩ => hmj a.symm
    rw [if_neg hne, mul_zero]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => by simp [hmj]

/-- **Unconditional Clock-Word Supply (`V = D`):**
For any off-phase pair `(i, j)` (`i ≠ j, h.H i j = 0`) and any `S ∈ sliceSubspaceA_r3 ctx.ω.matrix`,
`(ctx.LA j.1 * S * (ctx.LA i.1)ᴴ) ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx`. -/
theorem eq_tilted_clock_row_in_mixedWordAliceSpan
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (S : QMat) (hS : S ∈ sliceSubspaceA_r3 ctx.ω.matrix) :
    (ctx.LA j.1 * S * (ctx.LA i.1)ᴴ) ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx := by
  obtain ⟨Q₀, rfl⟩ := hS
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    apply (h.kernel _).mpr
    refine ⟨fun k => ?_, ?_⟩
    · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      simp [hne]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  let QB : QMat := ctx.LB i.1 * Q₀ * (ctx.LB j.1)ᴴ
  refine Submodule.subset_span ⟨sharedTemporalOp ctx.LA ctx.LB, ctx.hD_mem, QB,
    Matrix.single j i (1 : ℂ), hKer, ?_⟩
  have hAssoc :
      (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        sharedTemporalOp ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) *
        (sharedTemporalOp ctx.LA ctx.LB)ᴴ =
      (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (sharedTemporalOp ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) *
          (sharedTemporalOp ctx.LA ctx.LB)ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [mixedWordAliceRow, hAssoc, sharedTemporalOp_conj_single, sliceA_eq_partialTraceB_kron,
    sliceA_r3_conj_unitary]
  have hQB : (ctx.LB i.1)ᴴ * QB * ctx.LB j.1 = Q₀ := by
    dsimp only [QB]
    calc
      (ctx.LB i.1)ᴴ * (ctx.LB i.1 * Q₀ * (ctx.LB j.1)ᴴ) * ctx.LB j.1
          = ((ctx.LB i.1)ᴴ * ctx.LB i.1) * Q₀ * ((ctx.LB j.1)ᴴ * ctx.LB j.1) := by
            simp only [Matrix.mul_assoc]
      _ = Q₀ := by rw [(ctx.hLB_unit i.1).1, (ctx.hLB_unit j.1).1, Matrix.one_mul, Matrix.mul_one]
  rw [hQB]
  rfl

private theorem trace_pauliZ_mul_eq_diff (A : QMat) :
    (pauliZ * A).trace = A 0 0 - A 1 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Elementary `2 × 2` equatorial slice capture lemma: for ANY `U₁, U₂ : QMat` with
`∀ w : ℂ, U₁ᴴ * pauliZ * U₂ ≠ w • pauliZ`, there exist `S₁, S₂ ∈ sliceSubspaceA_r3 ctx.ω.matrix`
such that `S₁ + U₂ * S₂ * U₁ᴴ = pauliZ`. -/
private theorem pauliZ_eq_sliceA_add_conj
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (U₁ U₂ : QMat) (hNotZ : ∀ w : ℂ, U₁ᴴ * pauliZ * U₂ ≠ w • pauliZ) :
    ∃ S₁ S₂ : QMat,
      S₁ ∈ sliceSubspaceA_r3 ctx.ω.matrix ∧
      S₂ ∈ sliceSubspaceA_r3 ctx.ω.matrix ∧
      S₁ + U₂ * S₂ * U₁ᴴ = pauliZ := by
  let M : QMat := U₁ᴴ * pauliZ * U₂
  have hDiff (S : QMat) :
      (U₂ * S * U₁ᴴ) 0 0 - (U₂ * S * U₁ᴴ) 1 1 = (M * S).trace := by
    rw [← trace_pauliZ_mul_eq_diff (U₂ * S * U₁ᴴ)]
    rw [show pauliZ * (U₂ * S * U₁ᴴ) = (pauliZ * U₂ * S) * U₁ᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [M, Matrix.mul_assoc]
  have hExists : ∃ S₀ : QMat, S₀ ∈ sliceSubspaceA_r3 ctx.ω.matrix ∧ (M * S₀).trace ≠ 0 := by
    by_cases h01 : M 0 1 ≠ 0
    · refine ⟨Matrix.single 1 0 (1 : ℂ), (h.sliceA _).mpr (by simp), ?_⟩
      simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using h01
    · push_neg at h01
      by_cases h10 : M 1 0 ≠ 0
      · refine ⟨Matrix.single 0 1 (1 : ℂ), (h.sliceA _).mpr (by simp), ?_⟩
        simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using h10
      · push_neg at h10
        by_cases hTr : M 0 0 + M 1 1 ≠ 0
        · refine ⟨(1 : QMat), (h.sliceA _).mpr (by simp), ?_⟩
          simpa only [Matrix.mul_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTr
        · push_neg at hTr
          exfalso
          apply hNotZ (M 0 0)
          change M = M 0 0 • pauliZ
          ext a b
          fin_cases a <;> fin_cases b
          · simp [pauliZ]
          · simp [pauliZ, h01]
          · simp [pauliZ, h10]
          · change M 1 1 = (M 0 0 • pauliZ) 1 1
            simp [pauliZ]
            linear_combination hTr
  obtain ⟨S₀, hS₀, hα⟩ := hExists
  let α : ℂ := (M * S₀).trace
  let S₂ : QMat := ((2 : ℂ) / α) • S₀
  have hS₂ : S₂ ∈ sliceSubspaceA_r3 ctx.ω.matrix := Submodule.smul_mem _ _ hS₀
  let T : QMat := U₂ * S₂ * U₁ᴴ
  have hT_diff : T 0 0 - T 1 1 = 2 := by
    have hD := hDiff S₂
    change T 0 0 - T 1 1 = (M * (((2 : ℂ) / α) • S₀)).trace at hD
    rw [hD, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    change (2 / α) * α = 2
    exact div_mul_cancel₀ 2 hα
  let S₁ : QMat := pauliZ - T
  have hS₁ : S₁ ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    apply (h.sliceA S₁).mpr
    simp only [S₁, Matrix.sub_apply, pauliZ, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -hT_diff
  exact ⟨S₁, S₂, hS₁, hS₂, by dsimp only [S₁, T]; abel⟩

/-- **UNCONDITIONAL CLOCK-INDUCED `Z_A` OFF-PHASE CAPTURE THEOREM (Phase 0A Suite 2):**
For ANY `EquatorialTiltedMatchingContext ctx` (arbitrary finite nonempty `B`, faithful OR
singular `ω`) and ANY off-phase pair `(i, j)` (`i ≠ j, h.H i j = 0`):
whenever `∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ`,
`pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx` using `V ∈ {1, D}` ALONE! -/
theorem eq_tilted_clock_captures_Z_offPhase
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hNotZ : ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ) :
    pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hEq⟩ := pauliZ_eq_sliceA_add_conj ctx h (ctx.LA i.1) (ctx.LA j.1) hNotZ
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    apply (h.kernel _).mpr
    refine ⟨fun k => ?_, ?_⟩
    · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      simp [hne]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  have h1 := eq_tilted_identity_row_in_mixedWordAliceSpan ctx S₁ hS₁ (Matrix.single j i (1 : ℂ)) hKer
  have h2 := eq_tilted_clock_row_in_mixedWordAliceSpan ctx h i j hij hOff S₂ hS₂
  have hAdd : S₁ ⊗ₖ Matrix.single j i (1 : ℂ) +
      (ctx.LA j.1 * S₂ * (ctx.LA i.1)ᴴ) ⊗ₖ Matrix.single j i (1 : ℂ) =
      pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) := by
    rw [← hEq]
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [← hAdd]
  exact Submodule.add_mem _ h1 h2

private theorem pauliZ_sq_local : pauliZ * pauliZ = (1 : QMat) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ]

private theorem pauliZ_herm_local : pauliZᴴ = pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZ]

private theorem clock_not_both_same_and_cross_Z
    (ctx : QuantumContext B) (c : Qubit) (w₁ w₂ : ℂ)
    (hSame : (ctx.LA c)ᴴ * pauliZ * ctx.LA c = w₁ • pauliZ)
    (hCross : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w₂ • pauliZ) : False := by
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hSame
    have hZ : pauliZ = 0 := by
      calc
        pauliZ = (ctx.LA c * (ctx.LA c)ᴴ) * pauliZ * (ctx.LA c * (ctx.LA c)ᴴ) := by
          rw [(ctx.hLA_unit c).2, Matrix.one_mul, Matrix.mul_one]
        _ = ctx.LA c * ((ctx.LA c)ᴴ * pauliZ * ctx.LA c) * (ctx.LA c)ᴴ := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hSame, Matrix.mul_zero, Matrix.zero_mul]
    have h00 := congrFun (congrFun hZ 0) 0
    simp [pauliZ] at h00
  fin_cases c
  · change (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w₁ • pauliZ at hSame
    have hS : pauliZ * ctx.LA 0 = w₁ • (ctx.LA 0 * pauliZ) := by
      calc
        pauliZ * ctx.LA 0 = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * ctx.LA 0 := by
          rw [(ctx.hLA_unit 0).2, Matrix.one_mul]
        _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
        _ = w₁ • (ctx.LA 0 * pauliZ) := by rw [hSame, Matrix.mul_smul]
    have hC : pauliZ * ctx.LA 1 = w₂ • (ctx.LA 0 * pauliZ) := by
      calc
        pauliZ * ctx.LA 1 = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * ctx.LA 1 := by
          rw [(ctx.hLA_unit 0).2, Matrix.one_mul]
        _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
        _ = w₂ • (ctx.LA 0 * pauliZ) := by rw [hCross, Matrix.mul_smul]
    have hw₂_ne : w₂ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hC
      have h1 : ctx.LA 1 = 0 := by
        calc
          ctx.LA 1 = (pauliZ * pauliZ) * ctx.LA 1 := by rw [pauliZ_sq_local, Matrix.one_mul]
          _ = pauliZ * (pauliZ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hC, Matrix.mul_zero]
      have hU := (ctx.hLA_unit 1).1
      rw [h1, Matrix.mul_zero] at hU
      have h00 := congrFun (congrFun hU 0) 0
      simp at h00
    have hProp : ctx.LA 0 = (w₁ / w₂) • ctx.LA 1 := by
      calc
        ctx.LA 0 = pauliZ * (pauliZ * ctx.LA 0) := by
          rw [← Matrix.mul_assoc, pauliZ_sq_local, Matrix.one_mul]
        _ = w₁ • (pauliZ * (ctx.LA 0 * pauliZ)) := by rw [hS, Matrix.mul_smul]
        _ = (w₁ / w₂) • (pauliZ * (w₂ • (ctx.LA 0 * pauliZ))) := by
          rw [Matrix.mul_smul, smul_smul, div_mul_cancel₀ _ hw₂_ne]
        _ = (w₁ / w₂) • (pauliZ * (pauliZ * ctx.LA 1)) := by rw [← hC]
        _ = (w₁ / w₂) • ctx.LA 1 := by rw [← Matrix.mul_assoc, pauliZ_sq_local, Matrix.one_mul]
    exact ctx.hTO_not_prop.1 (w₁ / w₂) hProp
  · change (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w₁ • pauliZ at hSame
    have hCrossRev : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 = star w₂ • pauliZ := by
      have hH := congrArg Matrix.conjTranspose hCross
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_herm_local, Matrix.mul_assoc] using hH
    have hS : pauliZ * ctx.LA 1 = w₁ • (ctx.LA 1 * pauliZ) := by
      calc
        pauliZ * ctx.LA 1 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * pauliZ * ctx.LA 1 := by
          rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
        _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
        _ = w₁ • (ctx.LA 1 * pauliZ) := by rw [hSame, Matrix.mul_smul]
    have hC : pauliZ * ctx.LA 0 = star w₂ • (ctx.LA 1 * pauliZ) := by
      calc
        pauliZ * ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * pauliZ * ctx.LA 0 := by
          rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
        _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
        _ = star w₂ • (ctx.LA 1 * pauliZ) := by rw [hCrossRev, Matrix.mul_smul]
    have hProp : ctx.LA 0 = (star w₂ / w₁) • ctx.LA 1 := by
      calc
        ctx.LA 0 = pauliZ * (pauliZ * ctx.LA 0) := by
          rw [← Matrix.mul_assoc, pauliZ_sq_local, Matrix.one_mul]
        _ = star w₂ • (pauliZ * (ctx.LA 1 * pauliZ)) := by rw [hC, Matrix.mul_smul]
        _ = (star w₂ / w₁) • (pauliZ * (w₁ • (ctx.LA 1 * pauliZ))) := by
          rw [Matrix.mul_smul, smul_smul, div_mul_cancel₀ _ hw₁_ne]
        _ = (star w₂ / w₁) • (pauliZ * (pauliZ * ctx.LA 1)) := by rw [← hS]
        _ = (star w₂ / w₁) • ctx.LA 1 := by rw [← Matrix.mul_assoc, pauliZ_sq_local, Matrix.one_mul]
    exact ctx.hTO_not_prop.1 (star w₂ / w₁) hProp

/-- **UNCONDITIONAL ALL-CROSS-ORDER OR ALL-SAME-ORDER `{1, D}` CAPTURE DICHOTOMY:**
In EVERY `EquatorialTiltedMatchingContext ctx` (from `ctx.hTO_not_prop.1` alone), `{1, D}`
automatically captures `pauliZ ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx` on EITHER
ALL cross-order off-phase pairs OR ALL same-order off-phase pairs! -/
theorem eq_tilted_clock_captures_crossOrder_or_sameOrder_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    (∀ i j : Bus B, i ≠ j → h.H i j = 0 → i.1 ≠ j.1 →
      pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx) ∨
    (∀ i j : Bus B, i ≠ j → h.H i j = 0 → i.1 = j.1 →
      pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx) := by
  by_cases hCrossZ : ∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ
  · obtain ⟨w₂, hw₂⟩ := hCrossZ
    refine Or.inr (fun i j hij hOff hSame => ?_)
    refine eq_tilted_clock_captures_Z_offPhase ctx h i j hij hOff (fun w₁ hw₁ => ?_)
    rw [← hSame] at hw₁
    exact clock_not_both_same_and_cross_Z ctx i.1 w₁ w₂ hw₁ hw₂
  · push_neg at hCrossZ
    refine Or.inl (fun i j hij hOff hCross => ?_)
    refine eq_tilted_clock_captures_Z_offPhase ctx h i j hij hOff (fun w hw => ?_)
    have hBit (q : Qubit) : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hBit i.1 with hi | hi <;> rcases hBit j.1 with hj | hj
    · exact hCross (hi.trans hj.symm)
    · rw [hi, hj] at hw; exact hCrossZ w hw
    · rw [hi, hj] at hw
      have hH := congrArg Matrix.conjTranspose hw
      have hw' : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = star w • pauliZ := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_smul, pauliZ_herm_local, Matrix.mul_assoc] using hH
      exact hCrossZ (star w) hw'
    · exact hCross (hi.trans hj.symm)

end ClockCapture

/-! ## Section 4: Unconditional Conjugated Mixed-Word `V = Wᴴ * D * W` Capture Law -/

section MixedWordConjugatedClock

omit [Nonempty B] in
private theorem unitary_col_product_ray_adj
    (W : Gate (Bus B)) (hWL : Wᴴ * W = 1) (hWR : W * Wᴴ = 1)
    (i i' : Bus B) (U : Matter) (hUR : U * Uᴴ = 1)
    (hCol : ∀ (p q : Path) (m : Bus B), W (p, m) (q, i) = if m = i' then U p q else 0) :
    ∀ (p q : Path) (m : Bus B), Wᴴ (p, m) (q, i') = if m = i then Uᴴ p q else 0 := by
  have hRowZero : ∀ (q p : Path) (m : Bus B), m ≠ i → W (q, i') (p, m) = 0 := by
    intro q p m hm
    have hNorm : ∑ x : Whole (Bus B), Complex.normSq (W (q, i') x) = 1 := by
      have h1 := congrFun (congrFun hWR (q, i')) (q, i')
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      rw [Complex.one_re, Complex.re_sum] at hRe
      refine (Finset.sum_congr rfl fun x _ => ?_).symm.trans hRe
      change (W (q, i') x * starRingEnd ℂ (W (q, i') x)).re = Complex.normSq (W (q, i') x)
      rw [Complex.mul_conj]; simp
    have hSub : ∑ r : Path, Complex.normSq (W (q, i') (r, i)) = 1 := by
      have h1 := congrFun (congrFun hUR q) q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      rw [Complex.one_re, Complex.re_sum] at hRe
      refine (Finset.sum_congr rfl fun r _ => ?_).symm.trans hRe
      rw [hCol q r i', if_pos rfl]
      change (U q r * starRingEnd ℂ (U q r)).re = Complex.normSq (U q r)
      rw [Complex.mul_conj]; simp
    rw [Fintype.sum_prod_type] at hNorm
    have hSplit :
        (∑ r : Path, ∑ m' : Bus B, Complex.normSq (W (q, i') (r, m'))) =
          (∑ r : Path, Complex.normSq (W (q, i') (r, i))) +
          (∑ r : Path, ∑ m' ∈ Finset.univ.erase i, Complex.normSq (W (q, i') (r, m'))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hSplit, hSub] at hNorm
    have hRest0 :
        ∑ r : Path, ∑ m' ∈ Finset.univ.erase i, Complex.normSq (W (q, i') (r, m')) = 0 := by
      linarith
    have hNonneg : ∀ r ∈ (Finset.univ : Finset Path),
        0 ≤ ∑ m' ∈ Finset.univ.erase i, Complex.normSq (W (q, i') (r, m')) :=
      fun r _ => Finset.sum_nonneg fun m' _ => Complex.normSq_nonneg _
    have hP0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hRest0 p (Finset.mem_univ p)
    have hM0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ => Complex.normSq_nonneg _)).mp hP0
      m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    exact Complex.normSq_eq_zero.mp hM0
  intro p q m
  have _ := hWL
  rw [Matrix.conjTranspose_apply]
  by_cases hm : m = i
  · rw [hm, if_pos rfl, hCol q p i', if_pos rfl, Matrix.conjTranspose_apply]
  · rw [if_neg hm, hRowZero q p m hm, star_zero]

omit [Nonempty B] in
private theorem conj_product_ray_single
    (W : Gate (Bus B)) (hWL : Wᴴ * W = 1) (hWR : W * Wᴴ = 1)
    (i j i' j' : Bus B) (Ui Uj : Matter) (hUi : Ui * Uiᴴ = 1) (hUj : Uj * Ujᴴ = 1)
    (hColI : ∀ (p q : Path) (m : Bus B), W (p, m) (q, i) = if m = i' then Ui p q else 0)
    (hColJ : ∀ (p q : Path) (m : Bus B), W (p, m) (q, j) = if m = j' then Uj p q else 0)
    (M : Matter) :
    W * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ =
      (Uj * M * Uiᴴ) ⊗ₖ Matrix.single j' i' (1 : ℂ) := by
  have _ := hWL; have _ := hWR; have _ := hUi; have _ := hUj
  ext ⟨p, m1⟩ ⟨q, m2⟩
  rw [Matrix.mul_apply,
    Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
      (W * (M ⊗ₖ Matrix.single j i (1 : ℂ))) (p, m1) x * Wᴴ x (q, m2))]
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  have hStep (r : Path) (m : Bus B) :
      (W * (M ⊗ₖ Matrix.single j i (1 : ℂ))) (p, m1) (r, m) =
        if m = i then (if m1 = j' then (Uj * M) p r else 0) else 0 := by
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun x : Whole (Bus B) =>
        W (p, m1) x * (M ⊗ₖ Matrix.single j i (1 : ℂ)) x (r, m))]
    by_cases hmi : m = i
    · rw [hmi, if_pos rfl]
      have hInner :
          (∑ s : Path, ∑ k : Bus B,
            W (p, m1) (s, k) * (M ⊗ₖ Matrix.single j i (1 : ℂ)) (s, k) (r, i)) =
          ∑ s : Path, W (p, m1) (s, j) * M s r := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single j]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hInner]
      by_cases hm1 : m1 = j'
      · rw [hm1, if_pos rfl, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun s _ => by rw [hColJ p s j', if_pos rfl]
      · rw [if_neg hm1]
        exact Finset.sum_eq_zero fun s _ => by rw [hColJ p s m1, if_neg hm1, zero_mul]
    · rw [if_neg hmi]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hmi]
  simp_rw [hStep]
  have hSumI :
      (∑ r : Path, ∑ m : Bus B,
        (if m = i then if m1 = j' then (Uj * M) p r else 0 else 0) * star (W (q, m2) (r, m))) =
      ∑ r : Path, (if m1 = j' then (Uj * M) p r else 0) * star (W (q, m2) (r, i)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hSumI]
  by_cases hm1 : m1 = j'
  · by_cases hm2 : m2 = i'
    · rw [hm1, hm2]
      simp only [↓reduceIte, and_self, mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by rw [hColI q r i', if_pos rfl]
    · have hne : ¬ (j' = m1 ∧ i' = m2) := fun ⟨_, b⟩ => hm2 b.symm
      rw [if_neg hne, mul_zero]
      exact Finset.sum_eq_zero fun r _ => by rw [hColI q r m2, if_neg hm2, star_zero, mul_zero]
  · have hne : ¬ (j' = m1 ∧ i' = m2) := fun ⟨a, _⟩ => hm1 a.symm
    rw [if_neg hne, mul_zero]
    exact Finset.sum_eq_zero fun r _ => by rw [if_neg hm1, zero_mul]

/-- **UNCONDITIONAL CONJUGATED MIXED-WORD `V = Wᴴ * D * W` ROW SUPPLY:**
For ANY signed word `W ∈ ctx.G` carrying coordinate rays `i ↦ i'` via `(UA_i ⊗ UB_i)` and
`j ↦ j'` via `(UA_j ⊗ UB_j)` (with unitaries `UA_i, UB_i, UA_j, UB_j : QMat`), any off-phase
pair `(i, j)` (`i ≠ j, h.H i j = 0`), and any `S ∈ sliceSubspaceA_r3 ctx.ω.matrix`:
`((UA_jᴴ * LA j'.1 * UA_j) * S * (UA_iᴴ * LA i'.1 * UA_i)ᴴ) ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx`. -/
theorem eq_tilted_mixedWord_conj_clock_row_in_mixedWordAliceSpan
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (W : Gate (Bus B)) (hW : W ∈ ctx.G)
    (i j i' j' : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (UA_i UB_i UA_j UB_j : QMat)
    (hUAi : UA_iᴴ * UA_i = 1) (hUBi : UB_iᴴ * UB_i = 1)
    (hUAj : UA_jᴴ * UA_j = 1) (hUBj : UB_jᴴ * UB_j = 1)
    (hColI : ∀ (p q : Path) (m : Bus B),
      W (p, m) (q, i) = if m = i' then (UA_i ⊗ₖ UB_i) p q else 0)
    (hColJ : ∀ (p q : Path) (m : Bus B),
      W (p, m) (q, j) = if m = j' then (UA_j ⊗ₖ UB_j) p q else 0)
    (S : QMat) (hS : S ∈ sliceSubspaceA_r3 ctx.ω.matrix) :
    ((UA_jᴴ * ctx.LA j'.1 * UA_j) * S * (UA_iᴴ * ctx.LA i'.1 * UA_i)ᴴ) ⊗ₖ
      Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx := by
  obtain ⟨Q₀, rfl⟩ := hS
  have hWL := (ctx.hG_unit W hW).1
  have hWR := (ctx.hG_unit W hW).2
  have hUAiR : UA_i * UA_iᴴ = 1 := mul_eq_one_comm.mp hUAi
  have hUBiR : UB_i * UB_iᴴ = 1 := mul_eq_one_comm.mp hUBi
  have hUAjR : UA_j * UA_jᴴ = 1 := mul_eq_one_comm.mp hUAj
  have hUBjR : UB_j * UB_jᴴ = 1 := mul_eq_one_comm.mp hUBj
  have hUiR : (UA_i ⊗ₖ UB_i) * (UA_i ⊗ₖ UB_i)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAiR, hUBiR,
      Matrix.one_kronecker_one]
  have hUjR : (UA_j ⊗ₖ UB_j) * (UA_j ⊗ₖ UB_j)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAjR, hUBjR,
      Matrix.one_kronecker_one]
  have hUiL : (UA_i ⊗ₖ UB_i)ᴴ * (UA_i ⊗ₖ UB_i) = 1 := mul_eq_one_comm.mp hUiR
  have hUjL : (UA_j ⊗ₖ UB_j)ᴴ * (UA_j ⊗ₖ UB_j) = 1 := mul_eq_one_comm.mp hUjR
  have hAdjI := unitary_col_product_ray_adj W hWL hWR i i' (UA_i ⊗ₖ UB_i) hUiR hColI
  have hAdjJ := unitary_col_product_ray_adj W hWL hWR j j' (UA_j ⊗ₖ UB_j) hUjR hColJ
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    apply (h.kernel _).mpr
    refine ⟨fun k => ?_, ?_⟩
    · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      simp [hne]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  let D : Gate (Bus B) := sharedTemporalOp ctx.LA ctx.LB
  let V : Gate (Bus B) := Wᴴ * D * W
  have hV : V ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hW) _ ctx.hD_mem) _ hW
  let Bi : QMat := UB_iᴴ * ctx.LB i'.1 * UB_i
  let Bj : QMat := UB_jᴴ * ctx.LB j'.1 * UB_j
  have hBiL : Biᴴ * Bi = 1 := by
    dsimp only [Bi]
    calc
      (UB_iᴴ * ctx.LB i'.1 * UB_i)ᴴ * (UB_iᴴ * ctx.LB i'.1 * UB_i)
          = UB_iᴴ * ((ctx.LB i'.1)ᴴ * ((UB_i * UB_iᴴ) * ctx.LB i'.1)) * UB_i := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
            rw [hUBiR, Matrix.one_mul, (ctx.hLB_unit i'.1).1, Matrix.mul_one, hUBi]
  have hBjL : Bjᴴ * Bj = 1 := by
    dsimp only [Bj]
    calc
      (UB_jᴴ * ctx.LB j'.1 * UB_j)ᴴ * (UB_jᴴ * ctx.LB j'.1 * UB_j)
          = UB_jᴴ * ((ctx.LB j'.1)ᴴ * ((UB_j * UB_jᴴ) * ctx.LB j'.1)) * UB_j := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
            rw [hUBjR, Matrix.one_mul, (ctx.hLB_unit j'.1).1, Matrix.mul_one, hUBj]
  let QB : QMat := Bi * Q₀ * Bjᴴ
  have hConjV :
      V * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Vᴴ =
        (((UA_jᴴ * ctx.LA j'.1 * UA_j) ⊗ₖ Bj) * ctx.ω.matrix *
          ((UA_iᴴ * ctx.LA i'.1 * UA_i) ⊗ₖ Bi)ᴴ) ⊗ₖ Matrix.single j i (1 : ℂ) := by
    have hVstep :
        V * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Vᴴ =
          Wᴴ * (D * (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ) * Dᴴ) * (Wᴴ)ᴴ := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hVstep,
      conj_product_ray_single W hWL hWR i j i' j' (UA_i ⊗ₖ UB_i) (UA_j ⊗ₖ UB_j) hUiR hUjR
        hColI hColJ ctx.ω.matrix,
      sharedTemporalOp_conj_single ctx.LA ctx.LB _ i' j',
      conj_product_ray_single Wᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hWR)
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hWL)
        i' j' i j (UA_i ⊗ₖ UB_i)ᴴ (UA_j ⊗ₖ UB_j)ᴴ
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hUiL)
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hUjL)
        hAdjI hAdjJ _]
    congr 1
    have hLeft :
        (UA_j ⊗ₖ UB_j)ᴴ * ((ctx.LA j'.1 ⊗ₖ ctx.LB j'.1) * (UA_j ⊗ₖ UB_j)) =
          (UA_jᴴ * ctx.LA j'.1 * UA_j) ⊗ₖ Bj := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Bj, Matrix.mul_assoc]
    have hRight :
        ((UA_i ⊗ₖ UB_i)ᴴ * (ctx.LA i'.1 ⊗ₖ ctx.LB i'.1)ᴴ) * (UA_i ⊗ₖ UB_i)ᴴᴴ =
          ((UA_iᴴ * ctx.LA i'.1 * UA_i) ⊗ₖ Bi)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Bi, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc
      (UA_j ⊗ₖ UB_j)ᴴ *
          ((ctx.LA j'.1 ⊗ₖ ctx.LB j'.1) * ((UA_j ⊗ₖ UB_j) * ctx.ω.matrix * (UA_i ⊗ₖ UB_i)ᴴ) *
            (ctx.LA i'.1 ⊗ₖ ctx.LB i'.1)ᴴ) * (UA_i ⊗ₖ UB_i)ᴴᴴ
          = ((UA_j ⊗ₖ UB_j)ᴴ * ((ctx.LA j'.1 ⊗ₖ ctx.LB j'.1) * (UA_j ⊗ₖ UB_j))) *
              ctx.ω.matrix *
              (((UA_i ⊗ₖ UB_i)ᴴ * (ctx.LA i'.1 ⊗ₖ ctx.LB i'.1)ᴴ) * (UA_i ⊗ₖ UB_i)ᴴᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ((UA_jᴴ * ctx.LA j'.1 * UA_j) ⊗ₖ Bj) * ctx.ω.matrix *
            ((UA_iᴴ * ctx.LA i'.1 * UA_i) ⊗ₖ Bi)ᴴ := by
            rw [hLeft, hRight]
  refine Submodule.subset_span ⟨V, hV, QB, Matrix.single j i (1 : ℂ), hKer, ?_⟩
  have hAssoc :
      (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * V *
        (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Vᴴ =
      (((1 : QMat) ⊗ₖ QB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (V * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Vᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [mixedWordAliceRow, hAssoc, hConjV, sliceA_eq_partialTraceB_kron, sliceA_r3_conj_unitary]
  have hQB : Biᴴ * QB * Bj = Q₀ := by
    dsimp only [QB]
    calc
      Biᴴ * (Bi * Q₀ * Bjᴴ) * Bj = (Biᴴ * Bi) * Q₀ * (Bjᴴ * Bj) := by
        simp only [Matrix.mul_assoc]
      _ = Q₀ := by rw [hBiL, hBjL, Matrix.one_mul, Matrix.mul_one]
  rw [hQB]
  rfl

/-- **UNCONDITIONAL CONJUGATED MIXED-WORD `V = Wᴴ * D * W` `Z_A` CAPTURE THEOREM:**
For ANY signed word `W ∈ ctx.G` carrying coordinate rays `i ↦ i'` via `(UA_i ⊗ UB_i)` and
`j ↦ j'` via `(UA_j ⊗ UB_j)` (such as `T`, `Tᴴ`, `T²`, or any prefix word!), if the
conjugated clock operator fails to preserve `ℂ • pauliZ`, then `Wᴴ * D * W` captures
`pauliZ ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx` unconditionally! -/
theorem eq_tilted_mixedWord_conj_clock_captures_Z_offPhase
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (W : Gate (Bus B)) (hW : W ∈ ctx.G)
    (i j i' j' : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (UA_i UB_i UA_j UB_j : QMat)
    (hUAi : UA_iᴴ * UA_i = 1) (hUBi : UB_iᴴ * UB_i = 1)
    (hUAj : UA_jᴴ * UA_j = 1) (hUBj : UB_jᴴ * UB_j = 1)
    (hColI : ∀ (p q : Path) (m : Bus B),
      W (p, m) (q, i) = if m = i' then (UA_i ⊗ₖ UB_i) p q else 0)
    (hColJ : ∀ (p q : Path) (m : Bus B),
      W (p, m) (q, j) = if m = j' then (UA_j ⊗ₖ UB_j) p q else 0)
    (hNotZ : ∀ w : ℂ,
      (UA_iᴴ * ctx.LA i'.1 * UA_i)ᴴ * pauliZ * (UA_jᴴ * ctx.LA j'.1 * UA_j) ≠ w • pauliZ) :
    pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hEq⟩ :=
    pauliZ_eq_sliceA_add_conj ctx h (UA_iᴴ * ctx.LA i'.1 * UA_i) (UA_jᴴ * ctx.LA j'.1 * UA_j) hNotZ
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    apply (h.kernel _).mpr
    refine ⟨fun k => ?_, ?_⟩
    · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      simp [hne]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  have h1 := eq_tilted_identity_row_in_mixedWordAliceSpan ctx S₁ hS₁ (Matrix.single j i (1 : ℂ)) hKer
  have h2 := eq_tilted_mixedWord_conj_clock_row_in_mixedWordAliceSpan ctx h W hW i j i' j'
    hij hOff UA_i UB_i UA_j UB_j hUAi hUBi hUAj hUBj hColI hColJ S₂ hS₂
  have hAdd : S₁ ⊗ₖ Matrix.single j i (1 : ℂ) +
      ((UA_jᴴ * ctx.LA j'.1 * UA_j) * S₂ * (UA_iᴴ * ctx.LA i'.1 * UA_i)ᴴ) ⊗ₖ
        Matrix.single j i (1 : ℂ) =
      pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) := by
    rw [← hEq]
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [← hAdd]
  exact Submodule.add_mem _ h1 h2

end MixedWordConjugatedClock

/-! ## Section 5: Target Export `eq_tilted_signed_mixed_word_kernel_capture` & Headline Composition -/

section TargetExportAndReturn

/-- **Target Mixed-Word Signed-Orbit Kernel Capture Theorem (`eq_tilted_signed_mixed_word_kernel_capture`):**
On any `EquatorialTiltedMatchingContext ctx` (arbitrary finite nonempty `B`, faithful OR
singular `ω`):
- All off-phase pairs `(i, j)` where the clock breaks `ℂ • pauliZ` (`∀ w, (LA i.1)ᴴ Z (LA j.1) ≠ w • Z`)
  are captured **AUTOMATICALLY** inside `MixedWordAliceSpan ctx` by `{1, D}` (Section 3, which
  unconditionally covers either ALL cross-order or ALL same-order off-phase pairs!).
- Consequently, supplying EITHER:
  1. `MixedWordAliceSpan ctx` capture of `pauliZ ⊗ₖ X` on ONLY the remaining clock-invariant
     off-phase pairs (`∃ w, (LA i.1)ᴴ Z (LA j.1) = w • Z`) and the phase-edge proportionality
     differences `H u₀ v₀ • Matrix.single j i 1 - H i j • Matrix.single v₀ u₀ 1`, OR
  2. a complex terminal population-span representation `orderProj 0 = ∑ k, α k • D_k(T)`,
  forces `∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g`! -/
theorem eq_tilted_signed_mixed_word_kernel_capture
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hDisj :
      (∃ (u₀ v₀ : Bus B), h.H u₀ v₀ ≠ 0 ∧
        (∀ i j : Bus B, i ≠ j → h.H i j = 0 →
          (∃ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = w • pauliZ) →
          pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx) ∧
        (∀ i j : Bus B, h.H i j ≠ 0 →
          pauliZ ⊗ₖ (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
            h.H i j • Matrix.single v₀ u₀ (1 : ℂ)) ∈ MixedWordAliceSpan ctx)) ∨
      (∃ α : Bus B → ℂ,
        orderProj (B := B) 0 = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k)) :
    ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g := by
  rcases hDisj with ⟨u₀, v₀, hH0, hClockInvOff, hPhaseCap⟩ | ⟨α, hPopSpan⟩
  · refine eq_tilted_isPureChoiA_of_mixedWord_Z_capture_generators ctx h u₀ v₀ hH0 ?_ hPhaseCap
    intro i j hij hOff
    by_cases hInv : ∃ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = w • pauliZ
    · exact hClockInvOff i j hij hOff hInv
    · push_neg at hInv
      exact eq_tilted_clock_captures_Z_offPhase ctx h i j hij hOff hInv
  · exact (false_of_orderProj0_in_terminalPopSpan ctx h.H h.diagonal_zero h.nonzero
      h.kernel α hPopSpan).elim

/-- **Headline Literal GIE Exclusion Return via Mixed-Word Kernel Capture:**
Composes `eq_tilted_signed_mixed_word_kernel_capture` directly with the verified all-edge
`PureChoiA` closure `quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie`
(`HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit.lean:1401`) on the very same extracted
`QuantumContext (Fin rest)`, returning literal
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`! -/
theorem quantum_strict_b2_r3_eq_tilted_mixedWordCapture_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∃ (u₀ v₀ : Bus (Fin rest)), h.H u₀ v₀ ≠ 0 ∧
            (∀ i j : Bus (Fin rest), i ≠ j → h.H i j = 0 →
              (∃ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = w • pauliZ) →
              pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              pauliZ ⊗ₖ (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
                h.H i j • Matrix.single v₀ u₀ (1 : ℂ)) ∈ MixedWordAliceSpan ctx)) ∨
          (∃ α : Bus (Fin rest) → ℂ,
            orderProj (B := Fin rest) 0 =
              ∑ k : Bus (Fin rest), α k • compressedEffect ctx.ω.matrix ctx.T k)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx hLayout hω hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hDisj⟩ := hCtx rest hrest e ctx hLayout hω hCirc
  exact ⟨h, eq_tilted_signed_mixed_word_kernel_capture ctx h hDisj⟩

end TargetExportAndReturn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
