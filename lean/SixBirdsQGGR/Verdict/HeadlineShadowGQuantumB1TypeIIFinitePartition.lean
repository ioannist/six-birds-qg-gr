import chunk_r2_typeII_order_zero_gram_quartic

/-!
# Frozen 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.B1_TYPEII`
(`B1_TYPEII_SUPP_CARD_3CELL_V1`)

Proves an exact, mutually disjoint, exhaustive 3-cell partition over ALL admitted
non-sole columns `m : Qubit × B` of EVERY originally admitted literal Type-II B1
terminal `ctx.T = localCircuit word` across EVERY finite nonempty bus `B`
(`[Fintype B] [DecidableEq B] [Nonempty B]`) and EVERY faithful or singular
`ctx.ω.matrix`:
- Unitarity forces `1 ≤ typeIISuppCard ctx.T m`.
- `typeIISuppCard ctx.T m = 1` is `IsSoleColumn ctx.T m`, ALREADY CLOSED
  unconditionally inside this theorem via frozen `typeII_reached_solePPT`.
- Every remaining non-sole column (`2 ≤ typeIISuppCard ctx.T m`) lands in
  EXACTLY ONE of three disjoint cells:
  1. `B1_TYPEII_C1_SUPP2_COL`: `typeIISuppCard ctx.T m = 2`
  2. `B1_TYPEII_C2_SUPP3_4_COL`: `typeIISuppCard ctx.T m = 3 ∨ typeIISuppCard ctx.T m = 4`
  3. `B1_TYPEII_C3_SUPP_GE5_COL`: `5 ≤ typeIISuppCard ctx.T m`

Wired directly into `b1_output_eq_diag_sum` and `not_gie_of_ppt`, matching the
exact native PPT & literal `11/1000` No-GIE returns of frozen consumer
`typeII_terminal_ppt_of_quartic_gramDefect_zero` / `typeII_terminal_not_gie_of_quartic_gramDefect_zero`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIFinitePartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)

omit [Nonempty B] in
/-- Number of output mediator rows `r : Qubit × B` receiving a nonzero `4×4`
matter block from input column `m`. -/
def typeIISuppCard (W : JointMat) (m : Bus) : ℕ :=
  (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0).card

omit [Nonempty B] in
/-- Cell 1 (`B1_TYPEII_C1_SUPP2_COL`): exact 2-output non-sole columns. -/
def TypeIICell_C1_SUPP2_COL (W : JointMat) (m : Bus) : Prop :=
  typeIISuppCard W m = 2

omit [Nonempty B] in
/-- Cell 2 (`B1_TYPEII_C2_SUPP3_4_COL`): 3- or 4-output non-sole columns. -/
def TypeIICell_C2_SUPP3_4_COL (W : JointMat) (m : Bus) : Prop :=
  typeIISuppCard W m = 3 ∨ typeIISuppCard W m = 4

omit [Nonempty B] in
/-- Cell 3 (`B1_TYPEII_C3_SUPP_GE5_COL`): high-support (`≥ 5`) non-sole columns. -/
def TypeIICell_C3_SUPP_GE5_COL (W : JointMat) (m : Bus) : Prop :=
  5 ≤ typeIISuppCard W m

omit [DecidableEq B] [Nonempty B] in
lemma typeII_cells_disjoint (W : JointMat) (m : Bus) :
    (TypeIICell_C1_SUPP2_COL W m → ¬ TypeIICell_C2_SUPP3_4_COL W m) ∧
    (TypeIICell_C1_SUPP2_COL W m → ¬ TypeIICell_C3_SUPP_GE5_COL W m) ∧
    (TypeIICell_C2_SUPP3_4_COL W m → ¬ TypeIICell_C3_SUPP_GE5_COL W m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2
    unfold TypeIICell_C1_SUPP2_COL at h1
    rcases h2 with h3 | h4 <;> omega
  · intro h1 h3
    unfold TypeIICell_C1_SUPP2_COL at h1
    unfold TypeIICell_C3_SUPP_GE5_COL at h3
    omega
  · intro h2 h3
    unfold TypeIICell_C3_SUPP_GE5_COL at h3
    rcases h2 with h2a | h2b <;> omega

omit [Nonempty B] in
lemma typeIISuppCard_pos_of_unitary {W : JointMat} (hU : Wᴴ * W = 1) (m : Bus) :
    1 ≤ typeIISuppCard W m := by
  by_contra hLe
  have hZero : typeIISuppCard W m = 0 := by omega
  unfold typeIISuppCard at hZero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hZero
  have hSum : ∑ r : Bus, occProbReal W r m = 1 := occProbReal_col_sum_eq_one hU m
  have hSumZero : ∑ r : Bus, occProbReal W r m = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    have hBlk : mediatorBlock W r m = 0 := by
      have hr := hZero (Finset.mem_univ r)
      exact not_not.mp hr
    simp [occProbReal, hBlk]
  linarith

omit [DecidableEq B] [Nonempty B] in
lemma isSoleColumn_of_typeIISuppCard_eq_one {W : JointMat} {m : Bus}
    (hCard : typeIISuppCard W m = 1) : IsSoleColumn W m := by
  unfold typeIISuppCard at hCard
  rcases Finset.card_eq_one.mp hCard with ⟨k, hk⟩
  refine ⟨k, fun r hr => ?_⟩
  by_contra hNe
  have hMem : r ∈ Finset.univ.filter (fun s : Bus => mediatorBlock W s m ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hNe⟩
  rw [hk, Finset.mem_singleton] at hMem
  exact hr hMem

omit [Nonempty B] in
lemma typeII_col_exhaustive {W : JointMat} (hU : Wᴴ * W = 1) (m : Bus) :
    IsSoleColumn W m ∨
    TypeIICell_C1_SUPP2_COL W m ∨
    TypeIICell_C2_SUPP3_4_COL W m ∨
    TypeIICell_C3_SUPP_GE5_COL W m := by
  have hPos : 1 ≤ typeIISuppCard W m := typeIISuppCard_pos_of_unitary hU m
  by_cases h1 : typeIISuppCard W m = 1
  · exact Or.inl (isSoleColumn_of_typeIISuppCard_eq_one h1)
  · by_cases h2 : typeIISuppCard W m = 2
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : typeIISuppCard W m = 3
      · exact Or.inr (Or.inr (Or.inl (Or.inl h3)))
      · by_cases h4 : typeIISuppCard W m = 4
        · exact Or.inr (Or.inr (Or.inl (Or.inr h4)))
        · exact Or.inr (Or.inr (Or.inr (show 5 ≤ typeIISuppCard W m by omega)))

/-- **FROZEN 3-CELL FINITE EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.B1_TYPEII` (PPT RETURN):**
Matches the exact admitted domain and PPT return of frozen consumer
`typeII_terminal_ppt_of_quartic_gramDefect_zero` across EVERY finite nonempty bus `B`,
EVERY admitted Type-II `QuantumContext`, EVERY literal `word`, and EVERY positive
mediator input `ρ`. Sole columns (`suppCard = 1`) are discharged unconditionally;
every remaining non-sole column is routed to its unique cell `C1`, `C2`, or `C3`. -/
theorem b1_typeII_3cell_partition
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hC1 : ∀ m : Bus, TypeIICell_C1_SUPP2_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (hC2 : ∀ m : Bus, TypeIICell_C2_SUPP3_4_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (hC3 : ∀ m : Bus, TypeIICell_C3_SUPP_GE5_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (ρ : CMatrix Bus Bus) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  rw [b1_output_eq_diag_sum ctx data.hB1 ctx.T ctx.hT_mem ρ hρ,
    Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro m _
  rw [Classification.partialTranspose_smul]
  refine Matrix.PosSemidef.smul ?_ (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := m))).1
  have hUnit : ctx.Tᴴ * ctx.T = 1 := (ctx.hG_unit _ ctx.hT_mem).1
  rcases typeII_col_exhaustive hUnit m with hSole | h1 | h2 | h3
  · rw [hT] at hSole ⊢
    exact (typeII_reached_solePPT data word hWord m hSole).ppt
  · exact hC1 m h1
  · exact hC2 m h2
  · exact hC3 m h3

/-- **FROZEN 3-CELL FINITE EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.B1_TYPEII`
(NATIVE `11/1000` NO-GIE RETURN):** -/
theorem b1_typeII_3cell_partition_not_gie
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hC1 : ∀ m : Bus, TypeIICell_C1_SUPP2_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (hC2 : ∀ m : Bus, TypeIICell_C2_SUPP3_4_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (hC3 : ∀ m : Bus, TypeIICell_C3_SUPP_GE5_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (ρ : CMatrix Bus Bus) (hρ : ρ.PosSemidef)
    (m : Model) (hRead : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt m
  rw [hRead]
  exact b1_typeII_3cell_partition data word hT hWord hC1 hC2 hC3 ρ hρ

end B1TypeIIFinitePartition

end SixBirdsQGGR.Verdict
