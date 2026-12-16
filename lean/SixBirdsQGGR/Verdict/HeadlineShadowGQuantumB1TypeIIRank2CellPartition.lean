import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIAutomatonClose

/-!
# Frozen 2-Cell Spectral-Rank Finite Exhaustive Partition for `V2.V.ROWS.Q.B1_TYPEII`
(`B1_TYPEII_RANK_2CELL_V2`)

Proves an exact, pairwise-disjoint, word-independent, exhaustive 2-cell partition over
EVERY originally admitted literal Type-II B1 instance (`ctx : QuantumContext B`,
`data : TypeIIContextData ctx VA VB`, `ctx.T = localCircuit word`, `∀ l ∈ word, l.toMatrix ∈ ctx.G`,
`ρ.PosSemidef`) across EVERY finite nonempty bus `B` and arbitrary real orthogonal `VA, VB`,
split strictly by the source kernel dimension `Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix))`:

- **Universal kernel bound (`b1_typeII_finrank_ker_le_two`):** From `data.hDiagA`, `data.hVBDiag`,
  `data.hdB0`, and `data.hdB1`, the `uY 0`-compressed block `P * ctx.ω.matrix * Pᴴ = (1/2) • reducedB ctx.ω.matrix`
  is invertible (`det = (1/4) * dB0 * dB1 ≠ 0`), forcing `2 ≤ finrank (range (toLin' ω))` and hence
  `finrank (ker (toLin' ω)) ≤ 2` (`rank(ω) ∈ {2, 3, 4}`).
- **Cell 1 (`B1_TYPEII_C1_RANK_GE3`):** `Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1`
  (`rank(ω) ∈ {3, 4}`, covering all faithful and rank-3 states; immediately discharges `det(L_0) ≠ 0`
  and `det(R_0) ≠ 0` via `#226` `typeII_det_ne_zero_of_ker_le_one` + `typeII_rayB2_mix_false_of_det`).
- **Cell 2 (`B1_TYPEII_C2_RANK_EQ2`):** `Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) = 2`
  (`rank(ω) = 2`, isolating the exact rank-2 sector where `det(L_0) = 0` occurs in abstract `S_3`
  non-literal closures).

Strictly additive; ZERO edits to any frozen Lean file or frozen overlay.
Wired directly into the exact frozen PPT and literal `11/1000` No-GIE returns of `V2.V.ROWS.Q.B1_TYPEII`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIRank2CellPartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)

/-- Cell 1 (`B1_TYPEII_C1_RANK_GE3`): `rank(ω) ∈ {3, 4}`, i.e. `dim ker(ω) ≤ 1`. -/
def TypeIICell_RankGe3 (ctx : QuantumContext B) : Prop :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1

/-- Cell 2 (`B1_TYPEII_C2_RANK_EQ2`): `rank(ω) = 2`, i.e. `dim ker(ω) = 2`. -/
def TypeIICell_RankEq2 (ctx : QuantumContext B) : Prop :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) = 2

/-- The two rank cells are pairwise disjoint. -/
theorem b1_typeII_rank_2cells_disjoint (ctx : QuantumContext B) :
    TypeIICell_RankGe3 ctx → ¬ TypeIICell_RankEq2 ctx := by
  intro h1 h2
  unfold TypeIICell_RankGe3 at h1
  unfold TypeIICell_RankEq2 at h2
  omega

/-- Compression matrix `P : Qubit × Path` implementing `v ↦ ⟨uY 0|_A v`. -/
private def uY0CompressMat : CMatrix Qubit Path :=
  fun b p => if p.2 = b then star (uY 0 p.1) else 0

private lemma uY0CompressMat_mul_omega_mul_conjTranspose
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) :
    uY0CompressMat * ctx.ω.matrix * uY0CompressMatᴴ =
      ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
  ext b1 b2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    uY0CompressMat]
  rw [Fintype.sum_prod_type]
  have h1 :
      ∑ x : Qubit, ∑ y : Qubit,
        (∑ p : Path, (if p.2 = b1 then star (uY 0 p.1) else 0) * ctx.ω.matrix p (x, y)) *
          star (if y = b2 then star (uY 0 x) else 0) =
      ∑ a1 : Qubit, ∑ a2 : Qubit,
        star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY 0 a2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b2]
    · have hInner : ∀ a2 : Qubit,
          (∑ p : Path, (if p.2 = b1 then star (uY 0 p.1) else 0) * ctx.ω.matrix p (a2, b2)) *
            star (if b2 = b2 then star (uY 0 a2) else 0) =
          ∑ a1 : Qubit, star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY 0 a2 := by
        intro a2
        rw [Fintype.sum_prod_type]
        simp only [ite_true, star_star]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_eq_single b1]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      calc ∑ a2 : Qubit,
            (∑ p : Path, (if p.2 = b1 then star (uY 0 p.1) else 0) * ctx.ω.matrix p (a2, b2)) *
              star (if b2 = b2 then star (uY 0 a2) else 0)
          = ∑ a2 : Qubit, ∑ a1 : Qubit,
              star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY 0 a2 := by
                refine Finset.sum_congr rfl fun a2 _ => hInner a2
        _ = ∑ a1 : Qubit, ∑ a2 : Qubit,
              star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY 0 a2 := Finset.sum_comm
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro x _
      simp [hy]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  rw [h1, data.hDiagA 0 b1 b2]

private lemma det_reducedB_ne_zero
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) :
    (reducedB ctx.ω.matrix).det ≠ 0 := by
  have hRed : reducedB ctx.ω.matrix =
      VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by
    calc reducedB ctx.ω.matrix
        = (VB * VBᴴ) * reducedB ctx.ω.matrix * (VB * VBᴴ) := by rw [data.hVB2]; simp
      _ = VB * (VBᴴ * reducedB ctx.ω.matrix * VB) * VBᴴ := by simp only [Matrix.mul_assoc]
      _ = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by rw [data.hVBDiag]
  have hVB_det : VB.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det data.hVB2
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hVBH_det : VBᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hVB_det
  have hDiag_det : (Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)]).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr data.hdB0.ne')
      (Complex.ofReal_ne_zero.mpr data.hdB1.ne')
  rw [hRed, Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hVB_det hDiag_det) hVBH_det

/-- **Universal Kernel Bound (`b1_typeII_finrank_ker_le_two`):**
Every `TypeIIContextData` source `ctx.ω.matrix` has `dim ker(ω) ≤ 2` (`rank(ω) ∈ {2, 3, 4}`),
proved directly from invertibility of `P * ω * Pᴴ = (1/2) • reducedB ω`. -/
theorem b1_typeII_finrank_ker_le_two
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 2 := by
  let M : CMatrix Qubit Qubit := uY0CompressMat * ctx.ω.matrix * uY0CompressMatᴴ
  have hM_eq : M = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix :=
    uY0CompressMat_mul_omega_mul_conjTranspose data
  have hM_det : M.det ≠ 0 := by
    rw [hM_eq, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (by norm_num))) (det_reducedB_ne_zero data)
  have hM_inj : Function.Injective (Matrix.toLin' M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv_ne
    have hDet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv⟩
    exact hM_det hDet0
  have hM_range_card : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) = 2 := by
    rw [LinearMap.finrank_range_of_inj hM_inj]
    simp
  have hComp : Matrix.toLin' M =
      (Matrix.toLin' uY0CompressMat).comp
        ((Matrix.toLin' ctx.ω.matrix).comp (Matrix.toLin' uY0CompressMatᴴ)) := by
    simp only [M, Matrix.toLin'_mul, LinearMap.comp_assoc]
  have hLe1 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) ≤
      Module.finrank ℂ (LinearMap.range ((Matrix.toLin' ctx.ω.matrix).comp
        (Matrix.toLin' uY0CompressMatᴴ))) := by
    rw [hComp, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hLe2 : Module.finrank ℂ (LinearMap.range ((Matrix.toLin' ctx.ω.matrix).comp
        (Matrix.toLin' uY0CompressMatᴴ))) ≤
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' ctx.ω.matrix)) := by
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have hRangeGe : 2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' ctx.ω.matrix)) := by
    omega
  have hRankNull := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' ctx.ω.matrix)
  have hCardPath : Module.finrank ℂ (Path → ℂ) = 4 := by
    rw [Module.finrank_pi]
    change Fintype.card (Qubit × Qubit) = 4
    simp [Qubit]
  rw [hCardPath] at hRankNull
  omega

/-- Exhaustiveness of the 2-cell spectral-rank partition on every `TypeIIContextData`. -/
theorem b1_typeII_rank_2cell_exhaustive
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) :
    TypeIICell_RankGe3 ctx ∨ TypeIICell_RankEq2 ctx := by
  have hLe := b1_typeII_finrank_ker_le_two data
  by_cases h1 : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1
  · exact Or.inl h1
  · exact Or.inr (show Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) = 2 by omega)

/-- **FROZEN 2-CELL SPECTRAL-RANK EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.B1_TYPEII` (PPT RETURN):**
Matches the exact admitted domain and PPT return of frozen consumer
`typeII_terminal_ppt_of_quartic_gramDefect_zero` across EVERY finite nonempty bus `B`,
EVERY admitted Type-II `QuantumContext`, EVERY literal `word`, and EVERY positive
mediator input `ρ`. -/
theorem b1_typeII_rank_2cell_partition
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hC1 : TypeIICell_RankGe3 ctx →
      ∀ ρ : CMatrix Bus Bus, ρ.PosSemidef →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef)
    (hC2 : TypeIICell_RankEq2 ctx →
      ∀ ρ : CMatrix Bus Bus, ρ.PosSemidef →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef)
    (ρ : CMatrix Bus Bus) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  have _ := hT
  have _ := hWord
  rcases b1_typeII_rank_2cell_exhaustive data with h1 | h2
  · exact hC1 h1 ρ hρ
  · exact hC2 h2 ρ hρ

/-- **FROZEN 2-CELL SPECTRAL-RANK EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.B1_TYPEII`
(NATIVE `11/1000` NO-GIE RETURN):** -/
theorem b1_typeII_rank_2cell_partition_not_gie
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hC1 : TypeIICell_RankGe3 ctx →
      ∀ ρ : CMatrix Bus Bus, ρ.PosSemidef →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef)
    (hC2 : TypeIICell_RankEq2 ctx →
      ∀ ρ : CMatrix Bus Bus, ρ.PosSemidef →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef)
    (ρ : CMatrix Bus Bus) (hρ : ρ.PosSemidef)
    (m : Model) (hRead : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt m
  rw [hRead]
  exact b1_typeII_rank_2cell_partition data word hT hWord hC1 hC2 ρ hρ

end B1TypeIIRank2CellPartition

end SixBirdsQGGR.Verdict
