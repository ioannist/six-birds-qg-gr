import chunk_equator_stepA_clock_gram

/-!
# Frozen 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.B1_CASE4`
(`B1_CASE4_SUPP_BALANCED_3CELL_V1`)

Proves an exact, mutually disjoint, exhaustive 3-cell partition over ALL uncovered
Case-4 columns `col : Qubit × B` of EVERY originally admitted diagonal-B1 `r = 3`
literal terminal `ctx.T = localCircuit word` across EVERY finite nonempty bus `B`
(`[Fintype B] [DecidableEq B] [Nonempty B]`) and EVERY faithful or singular
`ctx.ω.matrix`:
- Cases 1–3 are dispatched automatically inside `quantum_diagonal_b1_r3_terminal_not_gie_of_case4`.
- All `Case4ClockGramColumnCovered ctx' word' col` columns (sole columns,
  `Case4DetTransferColumnCovered`, X-state `IsDiagColumnBlockUpToLocal`, and
  non-X-state `IsCoherentKrausColumnA/B` & `IsDiagEqualCoherenceA/B`) are ALREADY
  discharged unconditionally inside this partition theorem.
- By unitarity of `ctx'.T`, every uncovered column satisfies `2 ≤ case4SuppCard ctx'.T col`,
  partitioning disjointly and exhaustively into 3 cells:
  1. `B1_CASE4_C1_SUPP2_COL`: `¬ Case4ClockGramColumnCovered ctx' word' col ∧ case4SuppCard ctx'.T col = 2`
  2. `B1_CASE4_C2_BALANCED_SUPP_GE3_COL`: `¬ Case4ClockGramColumnCovered ctx' word' col ∧ 3 ≤ case4SuppCard ctx'.T col ∧ IsBalancedEquatorialCase4 ctx'.ω.matrix`
  3. `B1_CASE4_C3_NONBALANCED_SUPP_GE3_COL`: `¬ Case4ClockGramColumnCovered ctx' word' col ∧ 3 ≤ case4SuppCard ctx'.T col ∧ ¬ IsBalancedEquatorialCase4 ctx'.ω.matrix`

Wired directly into frozen `quantum_diagonal_b1_r3_terminal_not_gie_of_case4`,
matching the exact inputs and literal `11/1000` No-GIE return of frozen consumer
`quantum_diagonal_b1_r3_terminal_not_gie_of_clock_gram`.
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

section B1Case4FinitePartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- Number of output mediator rows `r : Bus B` receiving a nonzero `4×4`
matter block `case4Block W r col` from input column `col`. -/
def case4SuppCard (W : Circuit B) (col : Bus B) : ℕ :=
  (Finset.univ.filter fun r : Bus B => case4Block W r col ≠ 0).card

/-- Balanced double-equator preparation (`ω(00,01) = 0 ∧ ω(00,10) = 0`),
matching `IsBalancedEquatorial` in `chunk_equator_stepA_pt_schur_close.lean`. -/
def IsBalancedEquatorialCase4 (ω : CMatrix Path Path) : Prop :=
  EquatorA ω ∧ EquatorB ω ∧ ω (0, 0) (0, 1) = 0 ∧ ω (0, 0) (1, 0) = 0

omit [Nonempty B] in
/-- Cell 1 (`B1_CASE4_C1_SUPP2_COL`): 2-output uncovered Case-4 columns. -/
def Case4Cell_C1_SUPP2_COL (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (col : Bus B) : Prop :=
  ¬ Case4ClockGramColumnCovered ctx word col ∧ case4SuppCard ctx.T col = 2

omit [Nonempty B] in
/-- Cell 2 (`B1_CASE4_C2_BALANCED_SUPP_GE3_COL`): `≥ 3`-output uncovered columns on
balanced double-equator preparations. -/
def Case4Cell_C2_BALANCED_SUPP_GE3_COL (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (col : Bus B) : Prop :=
  ¬ Case4ClockGramColumnCovered ctx word col ∧
  3 ≤ case4SuppCard ctx.T col ∧
  IsBalancedEquatorialCase4 ctx.ω.matrix

omit [Nonempty B] in
/-- Cell 3 (`B1_CASE4_C3_NONBALANCED_SUPP_GE3_COL`): `≥ 3`-output uncovered columns on
non-balanced double-equator preparations. -/
def Case4Cell_C3_NONBALANCED_SUPP_GE3_COL (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (col : Bus B) : Prop :=
  ¬ Case4ClockGramColumnCovered ctx word col ∧
  3 ≤ case4SuppCard ctx.T col ∧
  ¬ IsBalancedEquatorialCase4 ctx.ω.matrix

lemma case4_cells_disjoint (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (col : Bus B) :
    (Case4Cell_C1_SUPP2_COL ctx word col → ¬ Case4Cell_C2_BALANCED_SUPP_GE3_COL ctx word col) ∧
    (Case4Cell_C1_SUPP2_COL ctx word col → ¬ Case4Cell_C3_NONBALANCED_SUPP_GE3_COL ctx word col) ∧
    (Case4Cell_C2_BALANCED_SUPP_GE3_COL ctx word col → ¬ Case4Cell_C3_NONBALANCED_SUPP_GE3_COL ctx word col) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2; have := h1.2; have := h2.2.1; omega
  · intro h1 h3; have := h1.2; have := h3.2.1; omega
  · intro h2 h3; exact h3.2.2 h2.2.2

omit [Nonempty B] in
lemma case4SuppCard_pos_of_unitary {W : Circuit B} (hU : Wᴴ * W = 1) (col : Bus B) :
    1 ≤ case4SuppCard W col := by
  by_contra hLe
  have hZero : case4SuppCard W col = 0 := by omega
  unfold case4SuppCard at hZero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hZero
  have hDiag : (Wᴴ * W) ((0, 0), col) ((0, 0), col) = 1 := by
    rw [hU]; simp
  have hCalc : (Wᴴ * W) ((0, 0), col) ((0, 0), col) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro idx _
    have hBlk : case4Block W idx.2 col = 0 := by
      have hr := hZero (Finset.mem_univ idx.2)
      exact not_not.mp hr
    have hEntry : W idx ((0, 0), col) = 0 := by
      have := congr_fun (congr_fun hBlk idx.1) (0, 0)
      simpa [case4Block] using this
    simp [hEntry]
  rw [hCalc] at hDiag
  exact zero_ne_one hDiag

omit [DecidableEq B] [Nonempty B] in
lemma case4SoleOutput_of_suppCard_eq_one {W : Circuit B} {col : Bus B}
    (hCard : case4SuppCard W col = 1) : Case4SoleOutput W col := by
  unfold case4SuppCard at hCard
  rcases Finset.card_eq_one.mp hCard with ⟨k, hk⟩
  rw [case4SoleOutput_iff_blocks]
  refine ⟨k, fun r hr => ?_⟩
  by_contra hNe
  have hMem : r ∈ Finset.univ.filter (fun s : Bus B => case4Block W s col ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hNe⟩
  rw [hk, Finset.mem_singleton] at hMem
  exact hr hMem

lemma case4_col_exhaustive (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word) (col : Bus B) :
    Case4ClockGramColumnCovered ctx word col ∨
    Case4Cell_C1_SUPP2_COL ctx word col ∨
    Case4Cell_C2_BALANCED_SUPP_GE3_COL ctx word col ∨
    Case4Cell_C3_NONBALANCED_SUPP_GE3_COL ctx word col := by
  by_cases hCov : Case4ClockGramColumnCovered ctx word col
  · exact Or.inl hCov
  · have hPos : 1 ≤ case4SuppCard ctx.T col :=
      case4SuppCard_pos_of_unitary (ctx.hG_unit _ ctx.hT_mem).1 col
    have hNotOne : case4SuppCard ctx.T col ≠ 1 := by
      intro h1
      have hSole : Case4SoleOutput ctx.T col := case4SoleOutput_of_suppCard_eq_one h1
      rw [hT] at hSole
      exact hCov (Or.inl (Or.inl hSole))
    by_cases h2 : case4SuppCard ctx.T col = 2
    · exact Or.inr (Or.inl ⟨hCov, h2⟩)
    · have hGe3 : 3 ≤ case4SuppCard ctx.T col := by omega
      by_cases hBal : IsBalancedEquatorialCase4 ctx.ω.matrix
      · exact Or.inr (Or.inr (Or.inl ⟨hCov, hGe3, hBal⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hCov, hGe3, hBal⟩))

private lemma case4_col_ppt_of_clockGramCovered
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hEqA : EquatorA ctx.ω.matrix) (hEqB : EquatorB ctx.ω.matrix)
    (hr : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word) (col : Bus B)
    (hCov : Case4ClockGramColumnCovered ctx word col) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit col col) * ctx.Tᴴ))).PosSemidef := by
  have hRF : Case4RankFiltColumnCovered ctx word col := by
    rcases hCov with hR | hA | hB | hDA | hDB
    · exact hR
    · have hD := case4PauliDet_zero_of_coherentKrausA ctx.T col ctx.ω.matrix hEqA hA
      rw [hT] at hD
      exact Or.inr (Or.inl (Or.inl hD))
    · have hD := case4PauliDet_zero_of_coherentKrausB ctx.T col ctx.ω.matrix hEqB hB
      rw [hT] at hD
      exact Or.inr (Or.inl (Or.inl hD))
    · have hD := case4PauliDet_zero_of_coherentKrausA ctx.T col ctx.ω.matrix hEqA
        (isCoherentKrausColumnA_of_diagEqualCoherenceA ctx.T (ctx.hG_unit _ ctx.hT_mem).1
          col ctx.ω.matrix hDA)
      rw [hT] at hD
      exact Or.inr (Or.inl (Or.inl hD))
    · have hD := case4PauliDet_zero_of_coherentKrausB ctx.T col ctx.ω.matrix hEqB
        (isCoherentKrausColumnB_of_diagEqualCoherenceB ctx.T (ctx.hG_unit _ ctx.hT_mem).1
          col ctx.ω.matrix hDB)
      rw [hT] at hD
      exact Or.inr (Or.inl (Or.inl hD))
  exact case4_column_ppt_of_rankFiltColumnCovered ctx hB1 hEqA hEqB hr word hWord hT col hRF

/-- **FROZEN 3-CELL FINITE EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.B1_CASE4`
(NATIVE `11/1000` NO-GIE RETURN):**
Matches the exact admitted domain and literal `11/1000` No-GIE return of frozen consumer
`quantum_diagonal_b1_r3_terminal_not_gie_of_clock_gram` (via `quantum_diagonal_b1_r3_terminal_not_gie_of_case4`)
across EVERY finite nonempty bus `B`, EVERY admitted diagonal-B1 `r = 3` context,
and EVERY arbitrary-depth literal word `word`. -/
theorem b1_case4_3cell_partition
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word)
    (hC1 : ∀ (ctx' : QuantumContext B), IsDiagonalB1 ctx' →
      Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3 →
      EquatorA ctx'.ω.matrix → EquatorB ctx'.ω.matrix →
      (∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h) →
      ∀ (word' : List (LocalLetter B)), (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      ctx'.T = localCircuit word' →
      ∀ col : Bus B, Case4Cell_C1_SUPP2_COL ctx' word' col →
        (Classification.partialTranspose (partialTraceRight
          (ctx'.T * (ctx'.ω.matrix ⊗ₖ matUnit col col) * ctx'.Tᴴ))).PosSemidef)
    (hC2 : ∀ (ctx' : QuantumContext B), IsDiagonalB1 ctx' →
      Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3 →
      EquatorA ctx'.ω.matrix → EquatorB ctx'.ω.matrix →
      (∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h) →
      ∀ (word' : List (LocalLetter B)), (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      ctx'.T = localCircuit word' →
      ∀ col : Bus B, Case4Cell_C2_BALANCED_SUPP_GE3_COL ctx' word' col →
        (Classification.partialTranspose (partialTraceRight
          (ctx'.T * (ctx'.ω.matrix ⊗ₖ matUnit col col) * ctx'.Tᴴ))).PosSemidef)
    (hC3 : ∀ (ctx' : QuantumContext B), IsDiagonalB1 ctx' →
      Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3 →
      EquatorA ctx'.ω.matrix → EquatorB ctx'.ω.matrix →
      (∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h) →
      ∀ (word' : List (LocalLetter B)), (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      ctx'.T = localCircuit word' →
      ∀ col : Bus B, Case4Cell_C3_NONBALANCED_SUPP_GE3_COL ctx' word' col →
        (Classification.partialTranspose (partialTraceRight
          (ctx'.T * (ctx'.ω.matrix ⊗ₖ matUnit col col) * ctx'.Tᴴ))).PosSemidef)
    (ρM : Density (Bus B))
    (m : Model) (hRead : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM.matrix) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_diagonal_b1_r3_terminal_not_gie_of_case4 ctx hB1 hr3 word hWord hT
    (fun ctx' hB1' hr3' hEqA' hEqB' hGenA' hGenB' word' hWord' hT' col => ?_) ρM m hRead
  rcases case4_col_exhaustive ctx' word' hT' col with hCov | h1 | h2 | h3
  · exact case4_col_ppt_of_clockGramCovered ctx' hB1' hEqA' hEqB' hr3' word' hWord' hT' col hCov
  · exact hC1 ctx' hB1' hr3' hEqA' hEqB' hGenA' hGenB' word' hWord' hT' col h1
  · exact hC2 ctx' hB1' hr3' hEqA' hEqB' hGenA' hGenB' word' hWord' hT' col h2
  · exact hC3 ctx' hB1' hr3' hEqA' hEqB' hGenA' hGenB' word' hWord' hT' col h3

end B1Case4FinitePartition

end SixBirdsQGGR.Verdict
