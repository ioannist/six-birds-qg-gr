import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMarginal2CellPartition

/-!
# Cell-1 (`EQEQ_C1_NONMAXMIX_MARGINAL_V2`) Spectral Rigidity, Universal Max-2 `ρ`-Orthogonal Unitary Law,
Rank-2 Adjoint Exclusion, Coordinate-Free `O3` Destruction, and Honest Marginal-Spectral Dispatcher

**Wave:** `WAVE-20261205A-EQEQ-CELL1-NONMAXMIX-WHOLE-CELL-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-EQEQ-LITERAL-PREFIX-CLOCK-FIBRE-RIGIDITY`
**Target Cell:** `EQEQ_C1_NONMAXMIX_MARGINAL_V2`
(`reducedA_r3 ctx'.ω.matrix ≠ (1/2) • 1 ∨ reducedA_r3 ctx'.swap.ω.matrix ≠ (1/2) • 1`) inside frozen
2-cell partition `EQ_EQ_MARGINAL_2CELL_V2` (`SixBirdsQGGR.Verdict.eq_eq_marginal_2cell_partition`).
**Strict Additive Child of Frozen `HeadlineShadowGQuantumB2R3EqEqMarginal2CellPartition.lean`:**
ZERO edits to any frozen upstream file; strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Honest Scope Notice (FS6 Honesty Rule)
Exact `ℚ(i)` Phase 0A simultaneous verification
(`physics_atlas/wp5_mediation/eq_eq_cell1_nonmaxmix/phase0a_eqeq_c1_strict.py`) established:
1. **100% `O3` Destruction on `EQEQ_C1_NONMAXMIX_MARGINAL_V2`:** Every cross-order `H`-edge `O3`-type
   gate dies (`70/70` across asymmetric `ρ_A ≠ I/2, ρ_B = I/2`, symmetric non-maxmix, and rank-3
   singular states across all 7 similar non-proportional clock families, vs `BothMaxMix` control
   `om_c3` surviving at `dim = 60, stab = True, res = None`), governed by the exact coordinate-free
   identity `Tr_B([N ⊗ 1, ω(U_Aᴴ ⊗ U_Bᴴ) - (U_A ⊗ U_B)ω] * (U_A ⊗ B₀)) = 4 δ² N A₀ ≠ 0`.
2. **Universal Max-2 `ρ`-Orthogonal Unitary Law & Rank-2 Adjoint Exclusion:** On any PSD trace-1
   `ρ ≠ (1/2) • 1`, no 3 unitaries can be pairwise `ρ`-orthogonal, and any 2 `ρ`-orthogonal unitaries
   have `O ↦ U₁ O U₁ᴴ - U₂ O U₂ᴴ` of rank `≥ 2` (never landing in `ℂ • pauliZ`), immediately killing
   rank-1 off-phase mixers (`iso12_Y`, `iso12_Z`) and 4-term Hadamard gates (`H4`) on `gᴴ`.
3. **Four Exact Single-Letter Active Obstructions Inside `EQEQ_C1_NONMAXMIX_MARGINAL_V2`:**
   - `O1` (`phaseExchange(0, 1)`): survives `<O1, D>` on `pi(X,X) = (Y, Z)` (`dim = 70, stab = True`)
     and `Z(Z,Z)` (`dim = 155, stab = True`);
   - `O2` (`|B| = 3`, `P_+ ⊗ SWAP(0, 1) + P_- ⊗ I_6`): commutes with `D`, survives `<O2, D>` (`dim = 76`);
   - `O4` (`cX_03 = P_{+x} ⊗ SWAP(0, 3) + P_{-x} ⊗ I_4`): survives `<cX_03, D>` on true similar
     `pi(X,X) = (Y, Z)` where `[U_A ⊗ U_B, ω] = 0` (`dim = 50, stab = True`);
   - `O5` (`I_2 ⊗ R_03`): survives `<R_03, D>` on true similar `pi(X,X) = (Y, Z)` (`dim = 38, stab = True`,
     `obs_rk = 5 = 2|B| + 1`, failing ONLY `hCompare'`).
   While all tested `hCompare'`-coupled full circuits die (`0` full-circuit survivors), `O1/O2/O4/O5`
   prove that single-letter `<g, D>` elimination alone cannot close `EQEQ_C1_NONMAXMIX_MARGINAL_V2`.

Accordingly, this module proves all unconditional non-maxmix spectral, max-2 unitary, rank-2 adjoint,
and coordinate-free `O3` exclusion theorems and exposes the honest Cell-1 dispatcher
`SixBirdsQGGR.Verdict.eq_eq_cell1_nonmaxmix_dispatch` with ONLY the remaining `hCompare'`-coupled
arbitrary-word callback `hNonMaxMixExit` explicit (zero hidden callbacks, zero faked closure).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.EqEqCell1NonMaxMix

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqZControl
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqObsGramian HeadlineShadowGQuantumB2R3EqEqMomentSep
open HeadlineShadowGQuantumB2R3EqEqQuotientCert
open HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity
open HeadlineShadowGQuantumB2R3EqEqActiveWordClose
open HeadlineShadowGQuantumB2R3EqEqRank1AndDispatchClose
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqFinitePartition
open HeadlineShadowGQuantumB2R3EqEqCell1Close
open HeadlineShadowGQuantumB2R3EqEqCell3Close
open HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose

open private swapMatching from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal
open private sharedTemporalOp_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private orderSliceRight_apply from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell1Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Spectral Decomposition of Non-Maximally-Mixed Equatorial Marginal (`ρ ≠ (1/2) • 1`) -/

/-- Exact spectral decomposition of a non-maximally-mixed equatorial 2×2 density matrix
`ρ = μ₁ • P₁ + μ₂ • P₂` with strictly distinct nonnegative eigenvalues `0 ≤ μ₂ < 1/2 < μ₁`. -/
structure NonMaxMixSpectral (ρ : QMat) where
  P₁ : QMat
  P₂ : QMat
  μ₁ : ℝ
  μ₂ : ℝ
  hμ_lt : μ₂ < μ₁
  hμ₂_nonneg : 0 ≤ μ₂
  hμ_sum : μ₁ + μ₂ = 1
  hP₁_herm : P₁.IsHermitian
  hP₂_herm : P₂.IsHermitian
  hP₁_sq : P₁ * P₁ = P₁
  hP₂_sq : P₂ * P₂ = P₂
  hP₁₂ : P₁ * P₂ = 0
  hP₂₁ : P₂ * P₁ = 0
  hSum : P₁ + P₂ = 1
  hP₁_tr : P₁.trace = 1
  hP₂_tr : P₂.trace = 1
  hP₁_rank1 : ∀ M : QMat, P₁ * M * P₁ = (P₁ * M).trace • P₁
  hP₂_rank1 : ∀ M : QMat, P₂ * M * P₂ = (P₂ * M).trace • P₂
  hDecomp : ρ = (μ₁ : ℂ) • P₁ + (μ₂ : ℂ) • P₂

/-- Constructive spectral decomposition for any PSD, trace-1, equatorial (`ρ 0 0 = ρ 1 1`),
non-maximally-mixed (`ρ ≠ (1/2) • 1`) 2×2 matrix `ρ`. -/
theorem nonMaxMixSpectral_of_equatorial (ρ : QMat)
    (hPos : ρ.PosSemidef) (hTr : ρ.trace = 1) (hEq : ρ 0 0 = ρ 1 1)
    (hNe : ρ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat)) :
    Nonempty (NonMaxMixSpectral ρ) := by
  have hHerm : ρ.IsHermitian := hPos.isHermitian
  have hSumDiag : ρ 0 0 + ρ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTr
  have h00 : ρ 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (hSumDiag + hEq) / 2
  have h11 : ρ 1 1 = ((1 / 2 : ℝ) : ℂ) := by rw [← hEq, h00]
  have h10 : ρ 1 0 = star (ρ 0 1) := (congrFun (congrFun hHerm.eq 1) 0).symm
  have h01_ne : ρ 0 1 ≠ 0 := by
    intro hz
    apply hNe
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h00, h11, hz, h10]
  let r : ℝ := ‖ρ 0 1‖
  have hr_pos : 0 < r := norm_pos_iff.mpr h01_ne
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  obtain ⟨u, hu_mul, hu_mul', h01_eq, h10_eq⟩ :
      ∃ u : ℂ, u * star u = 1 ∧ star u * u = 1 ∧ ρ 0 1 = (r : ℂ) * u ∧ ρ 1 0 = (r : ℂ) * star u := by
    have hns : Complex.normSq (ρ 0 1) = r ^ 2 := Complex.normSq_eq_norm_sq (ρ 0 1)
    have hmul : ρ 0 1 * star (ρ 0 1) = ((r : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj, hns]; push_cast; rfl
    refine ⟨ρ 0 1 / (r : ℂ), ?_, ?_, ?_, ?_⟩
    · rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        ← Complex.star_def, hmul, ← sq, div_self (pow_ne_zero 2 hr_ne)]
    · rw [mul_comm, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        ← Complex.star_def, hmul, ← sq, div_self (pow_ne_zero 2 hr_ne)]
    · exact (mul_div_cancel₀ _ hr_ne).symm
    · rw [h10, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        mul_div_cancel₀ _ hr_ne]
  let P₁ : QMat := Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ) * u], ![(1 / 2 : ℂ) * star u, (1 / 2 : ℂ)]]
  let P₂ : QMat := Matrix.of ![![(1 / 2 : ℂ), -((1 / 2 : ℂ) * u)], ![-((1 / 2 : ℂ) * star u), (1 / 2 : ℂ)]]
  have hP₁_herm : P₁.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [P₁, Matrix.conjTranspose_apply]
  have hP₂_herm : P₂.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [P₂, Matrix.conjTranspose_apply]
  have hP₁_sq : P₁ * P₁ = P₁ := by
    ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, P₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 / 4 : ℂ) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.mk_one, P₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 / 4 : ℂ) * hu_mul'
  have hP₂_sq : P₂ * P₂ = P₂ := by
    ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 / 4 : ℂ) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.mk_one, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 / 4 : ℂ) * hu_mul'
  have hP₁₂ : P₁ * P₂ = 0 := by
    ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      linear_combination (-(1 / 4 : ℂ)) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      ring
    · simp only [Fin.mk_one, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      linear_combination (-(1 / 4 : ℂ)) * hu_mul'
  have hP₂₁ : P₂ * P₁ = 0 := by
    ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      linear_combination (-(1 / 4 : ℂ)) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      ring
    · simp only [Fin.mk_one, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
      linear_combination (-(1 / 4 : ℂ)) * hu_mul'
  have hSum : P₁ + P₂ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [P₁, P₂] <;> norm_num
  have hP₁_tr : P₁.trace = 1 := by
    simp [P₁, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  have hP₂_tr : P₂.trace = 1 := by
    simp [P₂, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  have hP₁_rank1 : ∀ M : QMat, P₁ * M * P₁ = (P₁ * M).trace • P₁ := by
    intro M; ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, P₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (M 1 1 / 4) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (-(M 0 1 / 4)) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (-(M 1 0 / 4)) * hu_mul'
    · simp only [Fin.mk_one, P₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (M 0 0 / 4) * hu_mul'
  have hP₂_rank1 : ∀ M : QMat, P₂ * M * P₂ = (P₂ * M).trace • P₂ := by
    intro M; ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, P₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (M 1 1 / 4) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (-(M 0 1 / 4)) * hu_mul
    · simp only [Fin.zero_eta, Fin.mk_one, P₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (-(M 1 0 / 4)) * hu_mul'
    · simp only [Fin.mk_one, P₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      linear_combination (M 0 0 / 4) * hu_mul'
  have hDecomp : ρ = (((1 / 2 : ℝ) + r : ℝ) : ℂ) • P₁ + (((1 / 2 : ℝ) - r : ℝ) : ℂ) • P₂ := by
    ext a b; fin_cases a <;> fin_cases b
    · simp [P₁, P₂, h00]; ring
    · simp [P₁, P₂, h01_eq]; ring
    · simp [P₁, P₂, h10_eq]; ring
    · simp [P₁, P₂, h11]; ring
  have hμ₂_nonneg : 0 ≤ (1 / 2 : ℝ) - r := by
    let v : Qubit → ℂ := ![1, -star u]
    have hv := hPos.2 (Finsupp.equivFunOnFinite.symm v)
    have hQuadF :
        ((Finsupp.equivFunOnFinite.symm v).sum fun i xi =>
          (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * ρ i j * xj) =
        ((1 - 2 * r : ℝ) : ℂ) := by
      have hSumAll :
          ((Finsupp.equivFunOnFinite.symm v).sum fun i xi =>
            (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * ρ i j * xj) =
          ∑ i : Qubit, ∑ j : Qubit, star (v i) * ρ i j * v j := by
        rw [Finsupp.sum_fintype _ _ (by intro i; simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_fintype _ _ (by intro j; simp)]
        rfl
      rw [hSumAll]
      simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        h00, h11, h01_eq, h10_eq, star_neg, star_star, star_one]
      push_cast
      linear_combination (-(r : ℂ)) * hu_mul + ((1 / 2 : ℂ) - (r : ℂ)) * hu_mul'
    rw [hQuadF] at hv
    have hre : 0 ≤ (1 - 2 * r : ℝ) := by
      have := Complex.nonneg_iff.mp hv
      simpa using this.1
    linarith
  exact ⟨{
    P₁ := P₁
    P₂ := P₂
    μ₁ := (1 / 2 : ℝ) + r
    μ₂ := (1 / 2 : ℝ) - r
    hμ_lt := by linarith
    hμ₂_nonneg := hμ₂_nonneg
    hμ_sum := by ring
    hP₁_herm := hP₁_herm
    hP₂_herm := hP₂_herm
    hP₁_sq := hP₁_sq
    hP₂_sq := hP₂_sq
    hP₁₂ := hP₁₂
    hP₂₁ := hP₂₁
    hSum := hSum
    hP₁_tr := hP₁_tr
    hP₂_tr := hP₂_tr
    hP₁_rank1 := hP₁_rank1
    hP₂_rank1 := hP₂_rank1
    hDecomp := hDecomp
  }⟩

/-- Every `EquatorialMatchingContext ctx` with `reducedA_r3 ctx.ω.matrix ≠ (1/2) • 1` admits an
exact `NonMaxMixSpectral (reducedA_r3 ctx.ω.matrix)`. -/
theorem eqeq_nonmaxmix_spectral_decomp {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNe : reducedA_r3 ctx.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat)) :
    Nonempty (NonMaxMixSpectral (reducedA_r3 ctx.ω.matrix)) := by
  have hEq : reducedA_r3 ctx.ω.matrix 0 0 = reducedA_r3 ctx.ω.matrix 1 1 :=
    (h.sliceA _).mp ⟨1, (reducedA_r3_eq_sliceA_one ctx.ω.matrix).symm⟩
  exact nonMaxMixSpectral_of_equatorial (reducedA_r3 ctx.ω.matrix)
    (reducedA_r3_posSemidef ctx.ω) (reducedA_r3_trace_one ctx.ω) hEq hNe

/-! ## Section 2: Universal Max-2 Pairwise `ρ`-Orthogonal Unitary Law & Rank-2 Adjoint Exclusion -/

private lemma trace_proj_unitary_diag_norm_sq {ρ : QMat} (sp : NonMaxMixSpectral ρ)
    (V : QMat) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) :
    star (sp.P₁ * V).trace * (sp.P₁ * V).trace + (sp.P₁ * Vᴴ * sp.P₂ * V).trace = 1 ∧
    star (sp.P₂ * V).trace * (sp.P₂ * V).trace + (sp.P₁ * Vᴴ * sp.P₂ * V).trace = 1 := by
  have h1 : (sp.P₁ * Vᴴ * sp.P₁ * V).trace =
      star (sp.P₁ * V).trace * (sp.P₁ * V).trace := by
    have hA : (sp.P₁ * V * sp.P₁)ᴴ * (sp.P₁ * V * sp.P₁) =
        (star (sp.P₁ * V).trace * (sp.P₁ * V).trace) • sp.P₁ := by
      rw [sp.hP₁_rank1 V, Matrix.conjTranspose_smul, sp.hP₁_herm.eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, sp.hP₁_sq]
    have hB : ((sp.P₁ * V * sp.P₁)ᴴ * (sp.P₁ * V * sp.P₁)).trace =
        (sp.P₁ * Vᴴ * sp.P₁ * V).trace := by
      simp only [Matrix.conjTranspose_mul, sp.hP₁_herm.eq, Matrix.mul_assoc]
      calc (sp.P₁ * (Vᴴ * (sp.P₁ * (sp.P₁ * (V * sp.P₁))))).trace
          = (sp.P₁ * (Vᴴ * (sp.P₁ * (V * sp.P₁)))).trace := by
              rw [← Matrix.mul_assoc sp.P₁ sp.P₁, sp.hP₁_sq]
        _ = (sp.P₁ * (sp.P₁ * (Vᴴ * (sp.P₁ * V)))).trace := by
              simpa only [Matrix.mul_assoc] using
                (Matrix.trace_mul_comm (sp.P₁ * Vᴴ * sp.P₁ * V) sp.P₁)
        _ = (sp.P₁ * (Vᴴ * (sp.P₁ * V))).trace := by
              rw [← Matrix.mul_assoc sp.P₁ sp.P₁, sp.hP₁_sq]
    rw [← hB, hA, Matrix.trace_smul, sp.hP₁_tr, smul_eq_mul, mul_one]
  have h2 : (sp.P₂ * V * sp.P₂ * Vᴴ).trace =
      star (sp.P₂ * V).trace * (sp.P₂ * V).trace := by
    have hA : (sp.P₂ * V * sp.P₂) * (sp.P₂ * V * sp.P₂)ᴴ =
        (star (sp.P₂ * V).trace * (sp.P₂ * V).trace) • sp.P₂ := by
      rw [sp.hP₂_rank1 V, Matrix.conjTranspose_smul, sp.hP₂_herm.eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, sp.hP₂_sq, mul_comm]
    have hB : ((sp.P₂ * V * sp.P₂) * (sp.P₂ * V * sp.P₂)ᴴ).trace =
        (sp.P₂ * V * sp.P₂ * Vᴴ).trace := by
      simp only [Matrix.conjTranspose_mul, sp.hP₂_herm.eq, Matrix.mul_assoc]
      calc (sp.P₂ * (V * (sp.P₂ * (sp.P₂ * (Vᴴ * sp.P₂))))).trace
          = (sp.P₂ * (V * (sp.P₂ * (Vᴴ * sp.P₂)))).trace := by
              rw [← Matrix.mul_assoc sp.P₂ sp.P₂, sp.hP₂_sq]
        _ = (sp.P₂ * (sp.P₂ * (V * (sp.P₂ * Vᴴ)))).trace := by
              simpa only [Matrix.mul_assoc] using
                (Matrix.trace_mul_comm (sp.P₂ * V * sp.P₂ * Vᴴ) sp.P₂)
        _ = (sp.P₂ * (V * (sp.P₂ * Vᴴ))).trace := by
              rw [← Matrix.mul_assoc sp.P₂ sp.P₂, sp.hP₂_sq]
    rw [← hB, hA, Matrix.trace_smul, sp.hP₂_tr, smul_eq_mul, mul_one]
  have hCyc : (sp.P₂ * V * sp.P₁ * Vᴴ).trace = (sp.P₁ * Vᴴ * sp.P₂ * V).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (sp.P₂ * V) (sp.P₁ * Vᴴ)
  have hS1 : (sp.P₁ * Vᴴ * sp.P₁ * V).trace + (sp.P₁ * Vᴴ * sp.P₂ * V).trace = 1 := by
    rw [← Matrix.trace_add]
    have hEq : sp.P₁ * Vᴴ * sp.P₁ * V + sp.P₁ * Vᴴ * sp.P₂ * V = sp.P₁ * (Vᴴ * (sp.P₁ + sp.P₂) * V) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hEq, sp.hSum, Matrix.mul_one, hVl, Matrix.mul_one, sp.hP₁_tr]
  have hS2 : (sp.P₂ * V * sp.P₂ * Vᴴ).trace + (sp.P₂ * V * sp.P₁ * Vᴴ).trace = 1 := by
    rw [← Matrix.trace_add]
    have hEq : sp.P₂ * V * sp.P₂ * Vᴴ + sp.P₂ * V * sp.P₁ * Vᴴ = sp.P₂ * (V * (sp.P₁ + sp.P₂) * Vᴴ) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
    rw [hEq, sp.hSum, Matrix.mul_one, hVr, Matrix.mul_one, sp.hP₂_tr]
  exact ⟨by rw [← h1]; exact hS1, by rw [← h2, ← hCyc]; exact hS2⟩

/-- **UNIVERSAL `ρ`-ORTHOGONAL UNITARY ANTI-DIAGONALITY LAW:**
For any `NonMaxMixSpectral ρ` (`0 ≤ μ₂ < μ₁`), EVERY unitary `V : QMat` with `Tr(ρ * V) = 0` is
strictly anti-diagonal in `{P₁, P₂}`: `P₁ * V * P₁ = 0 ∧ P₂ * V * P₂ = 0`! -/
theorem unitary_rho_orth_antidiag {ρ : QMat} (sp : NonMaxMixSpectral ρ)
    (V : QMat) (hVl : Vᴴ * V = 1) (hOrth : (ρ * V).trace = 0) :
    sp.P₁ * V * sp.P₁ = 0 ∧ sp.P₂ * V * sp.P₂ = 0 := by
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  obtain ⟨hS1, hS2⟩ := trace_proj_unitary_diag_norm_sq sp V hVl hVr
  have hNormSqEq : star (sp.P₁ * V).trace * (sp.P₁ * V).trace =
      star (sp.P₂ * V).trace * (sp.P₂ * V).trace := by
    linear_combination hS1 - hS2
  have hNormEq : ‖(sp.P₁ * V).trace‖ = ‖(sp.P₂ * V).trace‖ := by
    have h1 : (Complex.normSq (sp.P₁ * V).trace : ℂ) = (Complex.normSq (sp.P₂ * V).trace : ℂ) := by
      rw [← Complex.mul_conj, ← Complex.mul_conj, mul_comm (sp.P₁ * V).trace,
        mul_comm (sp.P₂ * V).trace]
      simpa only [Complex.star_def] using hNormSqEq
    have h2 : ‖(sp.P₁ * V).trace‖ ^ 2 = ‖(sp.P₂ * V).trace‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_injective h1
    nlinarith [norm_nonneg (sp.P₁ * V).trace, norm_nonneg (sp.P₂ * V).trace]
  have hLin : (sp.μ₁ : ℂ) * (sp.P₁ * V).trace + (sp.μ₂ : ℂ) * (sp.P₂ * V).trace = 0 := by
    rw [sp.hDecomp, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hOrth
    exact hOrth
  have hEqNeg : (sp.μ₁ : ℂ) * (sp.P₁ * V).trace = -((sp.μ₂ : ℂ) * (sp.P₂ * V).trace) :=
    eq_neg_of_add_eq_zero_left hLin
  have hAbs := congrArg norm hEqNeg
  simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hAbs
  have hμ₁_pos : 0 < sp.μ₁ := by linarith [sp.hμ_lt, sp.hμ₂_nonneg]
  rw [abs_of_pos hμ₁_pos, abs_of_nonneg sp.hμ₂_nonneg, ← hNormEq] at hAbs
  have hN0 : ‖(sp.P₁ * V).trace‖ = 0 := by nlinarith [sp.hμ_lt]
  have ht1 : (sp.P₁ * V).trace = 0 := norm_eq_zero.mp hN0
  have ht2 : (sp.P₂ * V).trace = 0 := norm_eq_zero.mp (hNormEq.symm.trans hN0)
  exact ⟨by rw [sp.hP₁_rank1 V, ht1, zero_smul], by rw [sp.hP₂_rank1 V, ht2, zero_smul]⟩

/-- **UNIVERSAL MAX-2 PAIRWISE `ρ`-ORTHOGONAL UNITARY LAW (NO 3 UNITARIES!):**
On ANY non-maximally-mixed equatorial `2×2` state `ρ ≠ (1/2) • 1` (`NonMaxMixSpectral ρ`),
there do NOT exist 3 unitaries `U₀, U₁, U₂ : QMat` with `Tr(ρ * Uᵢᴴ * Uⱼ) = 0` for all `i ≠ j`!
(Sharp contrast with `BothMaxMix` `ρ = (1/2) • 1`, where `{I, X, Y, Z}` gives 4!) -/
theorem no_three_pairwise_rho_orth_unitaries {ρ : QMat} (sp : NonMaxMixSpectral ρ)
    (U₀ U₁ U₂ : QMat)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (h01 : (ρ * (U₀ᴴ * U₁)).trace = 0)
    (h02 : (ρ * (U₀ᴴ * U₂)).trace = 0)
    (h12 : (ρ * (U₁ᴴ * U₂)).trace = 0) : False := by
  have hU₀r : U₀ * U₀ᴴ = 1 := mul_eq_one_comm.mp hU₀
  let V₁ : QMat := U₀ᴴ * U₁
  let V₂ : QMat := U₀ᴴ * U₂
  have hV₁l : V₁ᴴ * V₁ = 1 := by
    simp only [V₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ U₀ᴴ, hU₀r, Matrix.one_mul, hU₁]
  have hV₂l : V₂ᴴ * V₂ = 1 := by
    simp only [V₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ U₀ᴴ, hU₀r, Matrix.one_mul, hU₂]
  have hW_eq : V₁ᴴ * V₂ = U₁ᴴ * U₂ := by
    simp only [V₁, V₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ U₀ᴴ, hU₀r, Matrix.one_mul]
  let W : QMat := V₁ᴴ * V₂
  have hWl : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [hW_eq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ U₁ᴴ, mul_eq_one_comm.mp hU₁, Matrix.one_mul, hU₂]
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hWl
  obtain ⟨h1_11, h1_22⟩ := unitary_rho_orth_antidiag sp V₁ hV₁l h01
  obtain ⟨h2_11, h2_22⟩ := unitary_rho_orth_antidiag sp V₂ hV₂l h02
  have hV₁_dec : V₁ = sp.P₁ * V₁ * sp.P₂ + sp.P₂ * V₁ * sp.P₁ := by
    calc V₁ = (sp.P₁ + sp.P₂) * V₁ * (sp.P₁ + sp.P₂) := by
          rw [sp.hSum, Matrix.one_mul, Matrix.mul_one]
      _ = sp.P₁ * V₁ * sp.P₁ + sp.P₁ * V₁ * sp.P₂ + sp.P₂ * V₁ * sp.P₁ + sp.P₂ * V₁ * sp.P₂ := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = sp.P₁ * V₁ * sp.P₂ + sp.P₂ * V₁ * sp.P₁ := by rw [h1_11, h1_22, zero_add, add_zero]
  have hV₂_dec : V₂ = sp.P₁ * V₂ * sp.P₂ + sp.P₂ * V₂ * sp.P₁ := by
    calc V₂ = (sp.P₁ + sp.P₂) * V₂ * (sp.P₁ + sp.P₂) := by
          rw [sp.hSum, Matrix.one_mul, Matrix.mul_one]
      _ = sp.P₁ * V₂ * sp.P₁ + sp.P₁ * V₂ * sp.P₂ + sp.P₂ * V₂ * sp.P₁ + sp.P₂ * V₂ * sp.P₂ := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = sp.P₁ * V₂ * sp.P₂ + sp.P₂ * V₂ * sp.P₁ := by rw [h2_11, h2_22, zero_add, add_zero]
  have hP₂WP₁ : sp.P₂ * W * sp.P₁ = 0 := by
    have hV₁h : V₁ᴴ = sp.P₂ * V₁ᴴ * sp.P₁ + sp.P₁ * V₁ᴴ * sp.P₂ := by
      conv_lhs => rw [hV₁_dec]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, sp.hP₁_herm.eq, sp.hP₂_herm.eq,
        Matrix.mul_assoc]
    change sp.P₂ * (V₁ᴴ * V₂) * sp.P₁ = 0
    rw [hV₁h, hV₂_dec]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have ha : sp.P₂ * (sp.P₁ * (V₁ᴴ * (sp.P₂ * (sp.P₁ * (V₂ * (sp.P₂ * sp.P₁)))))) = 0 := by
      rw [← Matrix.mul_assoc sp.P₂ sp.P₁, sp.hP₂₁, Matrix.zero_mul]
    have hb : sp.P₂ * (sp.P₁ * (V₁ᴴ * (sp.P₂ * (sp.P₂ * (V₂ * (sp.P₁ * sp.P₁)))))) = 0 := by
      rw [← Matrix.mul_assoc sp.P₂ sp.P₁, sp.hP₂₁, Matrix.zero_mul]
    have hc : sp.P₂ * (sp.P₂ * (V₁ᴴ * (sp.P₁ * (sp.P₁ * (V₂ * (sp.P₂ * sp.P₁)))))) = 0 := by
      rw [sp.hP₂₁, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero,
        Matrix.mul_zero, Matrix.mul_zero]
    have hd : sp.P₂ * (sp.P₂ * (V₁ᴴ * (sp.P₁ * (sp.P₂ * (V₂ * (sp.P₁ * sp.P₁)))))) = 0 := by
      rw [← Matrix.mul_assoc sp.P₁ sp.P₂, sp.hP₁₂, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_zero, Matrix.mul_zero]
    simp [ha, hb, hc, hd]
  have hCross0 : (sp.P₁ * Wᴴ * sp.P₂ * W).trace = 0 := by
    have hZ : sp.P₁ * Wᴴ * sp.P₂ * W = (sp.P₂ * W * sp.P₁)ᴴ * (sp.P₂ * W) := by
      simp only [Matrix.conjTranspose_mul, sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc sp.P₂ sp.P₂, sp.hP₂_sq]
    rw [hZ, hP₂WP₁, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero]
  obtain ⟨hS1, _⟩ := trace_proj_unitary_diag_norm_sq sp W hWl hWr
  rw [hCross0, add_zero] at hS1
  have hOrthW : (ρ * W).trace = 0 := by dsimp only [W]; rwa [hW_eq]
  obtain ⟨hW11, _⟩ := unitary_rho_orth_antidiag sp W hWl hOrthW
  have ht1 : (sp.P₁ * W).trace = 0 := by
    have h0 := congrArg Matrix.trace hW11
    rw [sp.hP₁_rank1 W, Matrix.trace_smul, sp.hP₁_tr, smul_eq_mul, mul_one, Matrix.trace_zero] at h0
    exact h0
  rw [ht1, star_zero, mul_zero] at hS1
  exact zero_ne_one hS1

/-- **DIRECT `EQ_EQ` CONSEQUENCE (MAX-2 RANK-1 OFF-PHASE SHARED FIBERS ON `ρ_A ≠ (1/2) • 1`):**
For ANY admitted Alice gate `g` (`localLiftA g ∈ ctx.G`) on `EquatorialMatchingContext ctx` with
`ρ_A ≠ (1/2) • 1`, at most TWO pairwise off-phase rank-1 columns `i` (`siteFiber g k i = c_k • U_i`)
can simultaneously hit the same output bus label `k` with nonzero amplitude! -/
theorem eqeq_nonmaxmix_max2_rank1_shared_fiber
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNe : reducedA_r3 ctx.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (k : Bus B)
    (i₀ i₁ i₂ : Bus B)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hOff01 : h.H i₀ i₁ = 0) (hOff02 : h.H i₀ i₂ = 0) (hOff12 : h.H i₁ i₂ = 0)
    (U₀ U₁ U₂ : QMat) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (c₀ c₁ c₂ : ℂ) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hF₀ : siteFiber g k i₀ = c₀ • U₀)
    (hF₁ : siteFiber g k i₁ = c₁ • U₁)
    (hF₂ : siteFiber g k i₂ = c₂ • U₂) : False := by
  obtain ⟨sp⟩ := eqeq_nonmaxmix_spectral_decomp ctx h hNe
  have hPair : ∀ {a b : Bus B} {Ua Ub : QMat} {ca cb : ℂ},
      a ≠ b → h.H a b = 0 → ca ≠ 0 → cb ≠ 0 →
      siteFiber g k a = ca • Ua → siteFiber g k b = cb • Ub →
      (reducedA_r3 ctx.ω.matrix * (Uaᴴ * Ub)).trace = 0 := by
    intro a b Ua Ub ca cb hab hOff hca hcb hFa hFb
    have hG := eqeq_localA_off_phase_weighted_fiber_gram_zero ctx h g hg a b hab hOff k
    change (reducedA_r3 ctx.ω.matrix * ((siteFiber g k a)ᴴ * siteFiber g k b)).trace = 0 at hG
    rw [hFa, hFb, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul] at hG
    exact (mul_eq_zero.mp hG).resolve_left (mul_ne_zero (star_ne_zero.mpr hca) hcb)
  exact no_three_pairwise_rho_orth_unitaries sp U₀ U₁ U₂ hU₀ hU₁ hU₂
    (hPair h01 hOff01 hc₀ hc₁ hF₀ hF₁)
    (hPair h02 hOff02 hc₀ hc₂ hF₀ hF₂)
    (hPair h12 hOff12 hc₁ hc₂ hF₁ hF₂)

/-- **3-LINE RANK-2 ADJOINT EXCLUSION FOR TWO `ρ`-ORTHOGONAL UNITARIES:**
For ANY `NonMaxMixSpectral ρ` and ANY two `ρ`-orthogonal unitaries `U₁, U₂ : QMat`
(`Tr(ρ * U₁ᴴ * U₂) = 0`), the difference of conjugations `O ↦ U₁ * O * U₁ᴴ - U₂ * O * U₂ᴴ` has
image of dimension `≥ 2`, so it CANNOT lie in the 1D line `ℂ • pauliZ`! -/
theorem two_rho_orth_unitaries_ad_diff_not_pauliZ {ρ : QMat} (sp : NonMaxMixSpectral ρ)
    (U₁ U₂ : QMat) (hU₁l : U₁ᴴ * U₁ = 1) (hU₂l : U₂ᴴ * U₂ = 1)
    (hOrth : (ρ * (U₁ᴴ * U₂)).trace = 0)
    (z : QMat → ℂ)
    (hLine : ∀ O : QMat, U₁ * O * U₁ᴴ - U₂ * O * U₂ᴴ = z O • pauliZ) : False := by
  have hU₁r : U₁ * U₁ᴴ = 1 := mul_eq_one_comm.mp hU₁l
  let W : QMat := U₁ᴴ * U₂
  have hWl : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ U₁ᴴ, hU₁r, Matrix.one_mul, hU₂l]
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hWl
  obtain ⟨hW11, hW22⟩ := unitary_rho_orth_antidiag sp W hWl hOrth
  have hW_dec : W = sp.P₁ * W * sp.P₂ + sp.P₂ * W * sp.P₁ := by
    calc W = (sp.P₁ + sp.P₂) * W * (sp.P₁ + sp.P₂) := by
          rw [sp.hSum, Matrix.one_mul, Matrix.mul_one]
      _ = sp.P₁ * W * sp.P₁ + sp.P₁ * W * sp.P₂ + sp.P₂ * W * sp.P₁ + sp.P₂ * W * sp.P₂ := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = sp.P₁ * W * sp.P₂ + sp.P₂ * W * sp.P₁ := by rw [hW11, hW22, zero_add, add_zero]
  have hW_swap : W * sp.P₁ = sp.P₂ * W := by
    have hL : W * sp.P₁ = sp.P₂ * W * sp.P₁ := by
      conv_lhs => rw [hW_dec]
      rw [Matrix.add_mul, Matrix.mul_assoc, sp.hP₂₁, Matrix.mul_zero, zero_add,
        Matrix.mul_assoc, sp.hP₁_sq]
    have hR : sp.P₂ * W = sp.P₂ * W * sp.P₁ := by
      conv_lhs => rw [hW_dec]
      rw [Matrix.mul_add, ← Matrix.mul_assoc sp.P₂, ← Matrix.mul_assoc sp.P₂, sp.hP₂₁,
        Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc sp.P₂,
        ← Matrix.mul_assoc sp.P₂, sp.hP₂_sq]
    exact hL.trans hR.symm
  have hWP₁Wh : W * sp.P₁ * Wᴴ = sp.P₂ := by
    calc W * sp.P₁ * Wᴴ = sp.P₂ * (W * Wᴴ) := by rw [hW_swap, Matrix.mul_assoc]
      _ = sp.P₂ := by rw [hWr, Matrix.mul_one]
  let V : QMat := U₁ᴴ * pauliZ * U₁
  have hVsq : V * V = 1 := by
    have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    calc V * V = U₁ᴴ * pauliZ * (U₁ * U₁ᴴ) * pauliZ * U₁ := by simp only [V, Matrix.mul_assoc]
      _ = U₁ᴴ * (pauliZ * pauliZ) * U₁ := by rw [hU₁r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hZsq, Matrix.mul_one, hU₁l]
  have hConj : ∀ O : QMat, O - W * O * Wᴴ = z O • V := by
    intro O
    have h0 := congrArg (fun M : QMat => U₁ᴴ * M * U₁) (hLine O)
    dsimp only at h0
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h0
    have hL1 : U₁ᴴ * (U₁ * O * U₁ᴴ) * U₁ = O := by
      calc _ = (U₁ᴴ * U₁) * O * (U₁ᴴ * U₁) := by simp only [Matrix.mul_assoc]
        _ = O := by rw [hU₁l, Matrix.one_mul, Matrix.mul_one]
    have hL2 : U₁ᴴ * (U₂ * O * U₂ᴴ) * U₁ = W * O * Wᴴ := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hL1, hL2] at h0
    exact h0
  let D : QMat := sp.P₁ - sp.P₂
  have hDsq : D * D = 1 := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, sp.hP₁_sq, sp.hP₂_sq, sp.hP₁₂, sp.hP₂₁,
      sub_zero, zero_sub, sub_neg_eq_add, sp.hSum]
  have hEq1 : D = z sp.P₁ • V := by
    simpa only [D, hWP₁Wh] using hConj sp.P₁
  have hEq2 : D * W = z (sp.P₁ * W) • V := by
    have h0 := hConj (sp.P₁ * W)
    have hM : W * (sp.P₁ * W) * Wᴴ = sp.P₂ * W := by
      calc W * (sp.P₁ * W) * Wᴴ = (W * sp.P₁) * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = sp.P₂ * W := by rw [hWr, Matrix.mul_one, hW_swap]
    rw [hM, ← Matrix.sub_mul] at h0
    exact h0
  have hz1 : z sp.P₁ ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hEq1
    have h1 := hDsq; rw [hEq1, Matrix.zero_mul] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hz2 : z (sp.P₁ * W) ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hEq2
    have h1 : (D * W) * Wᴴ = 0 := by rw [hEq2, Matrix.zero_mul]
    rw [Matrix.mul_assoc, hWr, Matrix.mul_one] at h1
    have h2 := hDsq; rw [h1, Matrix.zero_mul] at h2
    exact zero_ne_one (congrFun (congrFun h2 0) 0)
  have hTrW : W.trace = 0 := by
    calc W.trace = ((sp.P₁ + sp.P₂) * W).trace := by rw [sp.hSum, Matrix.one_mul]
      _ = (sp.P₁ * W).trace + (sp.P₂ * W).trace := by rw [Matrix.add_mul, Matrix.trace_add]
      _ = (sp.P₁ * W * sp.P₁).trace + (sp.P₂ * W * sp.P₂).trace := by
          rw [sp.hP₁_rank1 W, sp.hP₂_rank1 W, Matrix.trace_smul, Matrix.trace_smul,
            sp.hP₁_tr, sp.hP₂_tr, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      _ = 0 := by rw [hW11, hW22, Matrix.trace_zero, add_zero]
  have hTrLHS : (D * (D * W)).trace = 0 := by
    rw [← Matrix.mul_assoc, hDsq, Matrix.one_mul, hTrW]
  have hTrRHS : (D * (D * W)).trace = 2 * (z sp.P₁ * z (sp.P₁ * W)) := by
    rw [hEq2, hEq1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVsq, Matrix.trace_smul,
      smul_eq_mul]
    have hTr1 : (1 : QMat).trace = 2 := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [hTr1]; ring
  rw [hTrLHS] at hTrRHS
  exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero hz1 hz2) hTrRHS.symm

/-- **DIRECT `EQ_EQ` CONSEQUENCE (NO TWO-ISOLATED-RANK-1 TWO-OFFPHASE-FIBER MIXING):**
On `EquatorialMatchingContext ctx` with `ρ_A ≠ (1/2) • 1`, if two off-phase columns `i₁ ≠ i₂` of an
admitted Alice gate `g` are rank-1 (`F_k^{i_r} = c_{k,r} • U_r`) and are the ONLY columns hitting
two off-phase output labels `k ≠ l` (`H k l = 0`) with nonzero product `c_{k,1} conj(c_{l,1}) ≠ 0`,
then `gᴴ ∈ G_A` immediately yields `False`! (Direct formalization of the `iso12_Y`/`iso12_Z` kill!) -/
theorem eqeq_nonmaxmix_no_two_rank1_two_offphase_fibers
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNe : reducedA_r3 ctx.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i₁ i₂ k l : Bus B) (hi : i₁ ≠ i₂) (hOffIn : h.H i₁ i₂ = 0)
    (hkl : k ≠ l) (hOffOut : h.H k l = 0)
    (U₁ U₂ : QMat) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (ck1 cl1 ck2 cl2 : ℂ) (hck1 : ck1 ≠ 0) (hcl1 : cl1 ≠ 0) (hck2 : ck2 ≠ 0)
    (hFk1 : siteFiber g k i₁ = ck1 • U₁) (hFl1 : siteFiber g l i₁ = cl1 • U₁)
    (hFk2 : siteFiber g k i₂ = ck2 • U₂) (hFl2 : siteFiber g l i₂ = cl2 • U₂)
    (hOnly : ∀ m : Bus B, m ≠ i₁ → m ≠ i₂ → siteFiber g k m = 0 ∨ siteFiber g l m = 0) :
    False := by
  obtain ⟨sp⟩ := eqeq_nonmaxmix_spectral_decomp ctx h hNe
  have hOrth : (reducedA_r3 ctx.ω.matrix * (U₁ᴴ * U₂)).trace = 0 := by
    have hG := eqeq_localA_off_phase_weighted_fiber_gram_zero ctx h g hg i₁ i₂ hi hOffIn k
    change (reducedA_r3 ctx.ω.matrix * ((siteFiber g k i₁)ᴴ * siteFiber g k i₂)).trace = 0 at hG
    rw [hFk1, hFk2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul] at hG
    exact (mul_eq_zero.mp hG).resolve_left (mul_ne_zero (star_ne_zero.mpr hck1) hck2)
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  obtain ⟨z, hz1, hzLine⟩ := eqeq_localA_off_phase_kraus_line ctx h gᴴ hAdj k l hkl hOffOut
  have hFiberAdj (u v : Bus B) : siteFiber gᴴ u v = (siteFiber g v u)ᴴ := rfl
  have hSumTwo : ∀ O : QMat,
      (ck1 * star cl1) • (U₁ * O * U₁ᴴ) + (ck2 * star cl2) • (U₂ * O * U₂ᴴ) = z O • pauliZ := by
    intro O
    have hL := hzLine O
    have hSub : ∑ m : Bus B, (siteFiber gᴴ m k)ᴴ * O * siteFiber gᴴ m l =
        (siteFiber gᴴ i₁ k)ᴴ * O * siteFiber gᴴ i₁ l +
        (siteFiber gᴴ i₂ k)ᴴ * O * siteFiber gᴴ i₂ l := by
      calc _ = ∑ m ∈ ({i₁, i₂} : Finset (Bus B)), (siteFiber gᴴ m k)ᴴ * O * siteFiber gᴴ m l := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro m _ hm
            have hm1 : m ≠ i₁ := fun e => hm (by simp [e])
            have hm2 : m ≠ i₂ := fun e => hm (by simp [e])
            rw [hFiberAdj m k, hFiberAdj m l, Matrix.conjTranspose_conjTranspose]
            rcases hOnly m hm1 hm2 with h0 | h0 <;> simp [h0]
        _ = _ := Finset.sum_pair hi
    rw [hSub] at hL
    have hT1 : (siteFiber gᴴ i₁ k)ᴴ * O * siteFiber gᴴ i₁ l =
        (ck1 * star cl1) • (U₁ * O * U₁ᴴ) := by
      rw [hFiberAdj i₁ k, hFiberAdj i₁ l, Matrix.conjTranspose_conjTranspose,
        hFk1, hFl1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_comm]
    have hT2 : (siteFiber gᴴ i₂ k)ᴴ * O * siteFiber gᴴ i₂ l =
        (ck2 * star cl2) • (U₂ * O * U₂ᴴ) := by
      rw [hFiberAdj i₂ k, hFiberAdj i₂ l, Matrix.conjTranspose_conjTranspose,
        hFk2, hFl2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_comm]
    rw [hT1, hT2] at hL
    exact hL
  have hCoeffSum : ck1 * star cl1 + ck2 * star cl2 = 0 := by
    have h0 := hSumTwo 1
    rw [hz1, zero_smul, Matrix.mul_one, Matrix.mul_one, mul_eq_one_comm.mp hU₁,
      mul_eq_one_comm.mp hU₂, ← add_smul] at h0
    have h00 := congrFun (congrFun h0 0) 0
    simpa using h00
  have hCoeff2 : ck2 * star cl2 = -(ck1 * star cl1) := eq_neg_of_add_eq_zero_right hCoeffSum
  have hα_ne : ck1 * star cl1 ≠ 0 := mul_ne_zero hck1 (star_ne_zero.mpr hcl1)
  apply two_rho_orth_unitaries_ad_diff_not_pauliZ sp U₁ U₂ hU₁ hU₂ hOrth
    (fun O => (ck1 * star cl1)⁻¹ * z O)
  intro O
  have h0 := hSumTwo O
  rw [hCoeff2, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h0
  have h1 := congrArg ((ck1 * star cl1)⁻¹ • ·) h0
  dsimp only at h1
  rw [smul_smul, inv_mul_cancel₀ hα_ne, one_smul, smul_smul] at h1
  exact h1

/-! ## Section 3: Universal Coordinate-Free `O3` Cross-Order `H`-Edge Exclusion on `EQEQ_C1_NONMAXMIX_MARGINAL_V2` -/

/-- Exact `O3`-type cross-order `H`-edge Alice gate on edge `{i, j}`:
`(1 - P_{ij}) + c P_{ij} + i s (N ⊗ X_{ij})`. -/
def o3EdgeGate {B : Type} [DecidableEq B] (i j : Bus B) (c s : ℝ) (N : QMat) : SiteGate B :=
  fun x y =>
    if x.2 = i ∧ y.2 = i then (c : ℂ) * (1 : QMat) x.1 y.1
    else if x.2 = j ∧ y.2 = j then (c : ℂ) * (1 : QMat) x.1 y.1
    else if (x.2 = i ∧ y.2 = j) ∨ (x.2 = j ∧ y.2 = i) then (Complex.I * (s : ℂ)) * N x.1 y.1
    else if x.2 = y.2 ∧ x.2 ≠ i ∧ x.2 ≠ j then (1 : QMat) x.1 y.1
    else 0

private lemma o3EdgeGate_siteFiber {B : Type} [DecidableEq B] (i j : Bus B) (hij : i ≠ j)
    (c s : ℝ) (N : QMat) :
    siteFiber (o3EdgeGate i j c s N) i i = (c : ℂ) • (1 : QMat) ∧
    siteFiber (o3EdgeGate i j c s N) j j = (c : ℂ) • (1 : QMat) ∧
    siteFiber (o3EdgeGate i j c s N) i j = (Complex.I * (s : ℂ)) • N ∧
    siteFiber (o3EdgeGate i j c s N) j i = (Complex.I * (s : ℂ)) • N ∧
    (∀ k : Bus B, k ≠ i → k ≠ j → siteFiber (o3EdgeGate i j c s N) k i = 0 ∧
      siteFiber (o3EdgeGate i j c s N) k j = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b; simp [siteFiber, o3EdgeGate]
  · ext a b; simp [siteFiber, o3EdgeGate, hij.symm]
  · ext a b; simp [siteFiber, o3EdgeGate, hij, hij.symm]
  · ext a b; simp [siteFiber, o3EdgeGate, hij, hij.symm]
  · intro k hki hkj
    constructor <;> (ext a b; simp [siteFiber, o3EdgeGate, hki, hkj])

/-- Any trace-0 Hermitian `2×2` matrices `N, A` with `Tr(N * A) = 0` anticommute: `N * A = -(A * N)`. -/
private lemma qmat_anticomm_of_traceless_orth (N A : QMat)
    (hNtr : N.trace = 0) (hAtr : A.trace = 0) (hOrth : (N * A).trace = 0) :
    N * A = -(A * N) := by
  have hN11 : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hNtr)
  have hA11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hAtr)
  have hTr0 : N 0 0 * A 0 0 + N 0 1 * A 1 0 + (N 1 0 * A 0 1 + N 1 1 * A 1 1) = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two] using hOrth
  rw [hN11, hA11] at hTr0
  ext a b; fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]
    linear_combination hTr0
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, hN11, hA11]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, hN11, hA11]
    ring
  · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, hN11, hA11]
    linear_combination hTr0

/-- Any `2×2` matrix `U` commuting with a traceless involution `N` (`N.trace = 0, N * N = 1`)
lies in `span{1, N}`: `U = (U.trace / 2) • 1 + ((U * N).trace / 2) • N`. -/
private lemma qmat_in_span_one_N_of_comm (N U : QMat)
    (hNtr : N.trace = 0) (hNsq : N * N = 1) (hComm : U * N = N * U) :
    U = (U.trace / 2) • (1 : QMat) + ((U * N).trace / 2) • N := by
  have hN11 : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hNtr)
  have hSq00 : N 0 0 * N 0 0 + N 0 1 * N 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hNsq 0) 0
  have hC00 := congrFun (congrFun hComm 0) 0
  have hC01 := congrFun (congrFun hComm 0) 1
  have hC10 := congrFun (congrFun hComm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hN11] at hC00 hC01 hC10
  ext a b; fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Matrix.add_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, smul_eq_mul, hN11]
    linear_combination (-(U 0 0 - U 1 1) / 2) * hSq00 + (N 1 0 / 4) * hC01 - (N 0 1 / 4) * hC10
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, hN11,
      Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1), mul_zero, zero_add]
    linear_combination (-U 0 1) * hSq00 + (N 0 1 / 2) * hC00 - (N 0 0 / 2) * hC01
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, hN11,
      Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0), mul_zero, zero_add]
    linear_combination (-U 1 0) * hSq00 - (N 1 0 / 2) * hC00 + (N 0 0 / 2) * hC10
  · simp only [Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, smul_eq_mul, hN11]
    linear_combination ((U 0 0 - U 1 1) / 2) * hSq00 - (N 1 0 / 4) * hC01 + (N 0 1 / 4) * hC10

/-- If `U` is a non-scalar unitary (`∀ μ, U ≠ μ • 1`) with `U * N = N * U` (`N.trace = 0, N * N = 1`),
and `M` is a traceless involution commuting with `U`, then `M = 1 • N ∨ M = (-1) • N`. -/
private lemma qmat_comm_involution_eq_pm (N U M : QMat)
    (hNtr : N.trace = 0) (hNsq : N * N = 1)
    (hNonScalar : ∀ μ : ℂ, U ≠ μ • (1 : QMat))
    (hCommN : U * N = N * U)
    (hMtr : M.trace = 0) (hMsq : M * M = 1) (hCommM : U * M = M * U) :
    M = N ∨ M = -N := by
  have hU_N := qmat_in_span_one_N_of_comm N U hNtr hNsq hCommN
  have hU_M := qmat_in_span_one_N_of_comm M U hMtr hMsq hCommM
  have hβN : (U * N).trace / 2 ≠ 0 := by
    intro hz
    rw [hz, zero_smul, add_zero] at hU_N
    exact hNonScalar (U.trace / 2) hU_N
  have hEq : ((U * M).trace / 2) • M = ((U * N).trace / 2) • N := by
    have h0 := hU_M.symm.trans hU_N
    exact add_left_cancel h0
  let lam : ℂ := ((U * M).trace / 2) / ((U * N).trace / 2)
  have hMN : N = lam • M := by
    have h1 := congrArg (((U * N).trace / 2)⁻¹ • ·) hEq.symm
    dsimp only at h1
    rw [smul_smul, inv_mul_cancel₀ hβN, one_smul, smul_smul] at h1
    simpa only [lam, div_eq_inv_mul, mul_comm] using h1
  have hlam_sq : lam * lam = 1 := by
    have h1 := hNsq
    rw [hMN, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMsq] at h1
    simpa using congrFun (congrFun h1 0) 0
  rcases mul_self_eq_one_iff.mp hlam_sq with h1 | h1
  · left; rw [h1, one_smul] at hMN; exact hMN.symm
  · right; rw [h1, neg_one_smul] at hMN; simpa using congrArg Neg.neg hMN.symm

/-- Core 6-line coordinate-free algebraic obstruction behind `O3` destruction on `NonMaxMix`:
for ANY `ω : PMat` with `ρ_A = reducedA_r3 ω ≠ (1/2) • 1` (`Tr ρ_A = 1`), ANY trace-0 Hermitian
involution `N` orthogonal to `ρ_A`, ANY `SU(2)` matrix `U_A` commuting with `N`, and ANY non-scalar
`SU(2)` matrix `U_B`, `[N ⊗ 1, ω (U_Aᴴ ⊗ U_Bᴴ) - (U_A ⊗ U_B) ω] ≠ 0`! -/
theorem o3_coordinate_free_commutator_ne_zero (ω : PMat)
    (hTrρ : (reducedA_r3 ω).trace = 1)
    (hNe : reducedA_r3 ω ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
    (N : QMat) (hNtr : N.trace = 0) (hNsq : N * N = 1)
    (hOrth : (reducedA_r3 ω * N).trace = 0)
    (UA : QMat) (hUAl : UAᴴ * UA = 1) (hUA_det : UA.det = 1) (hUA_comm : UA * N = N * UA)
    (UB : QMat) (hUBl : UBᴴ * UB = 1) (hUB_det : UB.det = 1)
    (hUB_nonScalar : ∀ μ : ℂ, UB ≠ μ • (1 : QMat)) :
    let Mdiff : PMat := ω * (UAᴴ ⊗ₖ UBᴴ) - (UA ⊗ₖ UB) * ω
    (N ⊗ₖ (1 : QMat)) * Mdiff - Mdiff * (N ⊗ₖ (1 : QMat)) ≠ 0 := by
  intro Mdiff hK0
  -- Step 1: Decompose `UB = γ • 1 + B₀` (`B₀.trace = 0`, `B₀ ≠ 0`, `B₀ᴴ = -B₀`, `B₀ * B₀ = -dsq • 1`).
  obtain ⟨h11, h10⟩ := su2_entries_of_unitary_det_one UB hUBl hUB_det
  let γ : ℂ := UB.trace / 2
  let B₀ : QMat := UB - γ • (1 : QMat)
  have hB₀_ne : B₀ ≠ 0 := fun hz => hUB_nonScalar γ (sub_eq_zero.mp hz)
  have hγ_real : star γ = γ := by
    dsimp only [γ]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h11]; ring
  have hUB_eq : UB = γ • (1 : QMat) + B₀ := by simp [B₀]
  have hB₀_skew : B₀ᴴ = -B₀ := by
    ext a b; fin_cases a <;> fin_cases b <;>
    · simp [B₀, γ, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h11, h10]
      try ring
  have hUBh_eq : UBᴴ = γ • (1 : QMat) - B₀ := by
    rw [hUB_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hγ_real, hB₀_skew, sub_eq_add_neg]
  have hB₀_tr : B₀.trace = 0 := by
    simp [B₀, γ, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
  let dsq : ℂ := -(B₀ * B₀) 0 0
  have hB₀_sq : B₀ * B₀ = (-dsq) • (1 : QMat) := by
    have hB11 : B₀ 1 1 = -B₀ 0 0 := eq_neg_of_add_eq_zero_right
      (by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hB₀_tr)
    ext a b; fin_cases a <;> fin_cases b <;>
    · simp [dsq, Matrix.mul_apply, Fin.sum_univ_two, hB11]
      try ring
  have hdsq_ne : dsq ≠ 0 := by
    intro hz
    have hB0sq0 : B₀ * B₀ = 0 := by rw [hB₀_sq, hz, neg_zero, zero_smul]
    have hZ : B₀ᴴ * B₀ = 0 := by rw [hB₀_skew, Matrix.neg_mul, hB0sq0, neg_zero]
    exact hB₀_ne ((Matrix.conjTranspose_mul_self_eq_zero).mp hZ)
  have hUBhB₀ : UBᴴ * B₀ = γ • B₀ + dsq • (1 : QMat) := by
    rw [hUBh_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hB₀_sq, neg_smul, sub_neg_eq_add]
  have hB₀UB : B₀ * UB = γ • B₀ - dsq • (1 : QMat) := by
    rw [hUB_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hB₀_sq, neg_smul, sub_eq_add_neg]
  -- Step 2: `SU(2)` identity `UA + UAᴴ = UA.trace • 1` yields `UA * M = M * UAᴴ` for every `M`
  -- anticommuting with `N`, and hence `[N, S - UA * S * UA] = 0` for EVERY `S : QMat`!
  obtain ⟨hUA11, hUA10⟩ := su2_entries_of_unitary_det_one UA hUAl hUA_det
  have hUA_add_adj : UA + UAᴴ = UA.trace • (1 : QMat) := by
    ext a b; fin_cases a <;> fin_cases b <;>
    · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hUA11, hUA10]
      try ring
  have hUA_span := qmat_in_span_one_N_of_comm N UA hNtr hNsq hUA_comm
  have hUAh_span : UAᴴ = (UA.trace / 2) • (1 : QMat) - ((UA * N).trace / 2) • N := by
    have h1 : UAᴴ = UA.trace • (1 : QMat) - UA := eq_sub_of_add_eq' hUA_add_adj
    rw [h1]
    nth_rw 2 [hUA_span]
    ext a b; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  have hUA_anticomm : ∀ M : QMat, N * M = -(M * N) → UA * M = M * UAᴴ := by
    intro M hAnti
    conv_lhs => rw [hUA_span]
    conv_rhs => rw [hUAh_span]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAnti, smul_neg,
      sub_eq_add_neg]
  have hComm_S : ∀ S : QMat, N * (S - UA * S * UA) = (S - UA * S * UA) * N := by
    intro S
    let Splus : QMat := ((1 / 2 : ℝ) : ℂ) • (S + N * S * N)
    let Sminus : QMat := ((1 / 2 : ℝ) : ℂ) • (S - N * S * N)
    have hSdec : S = Splus + Sminus := by
      dsimp only [Splus, Sminus]
      ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    have hSp_comm : N * Splus = Splus * N := by
      dsimp only [Splus]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      congr 1
      have h1 : N * (N * S * N) = S * N := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hNsq, Matrix.one_mul]
      have h2 : N * S * N * N = N * S := by
        rw [Matrix.mul_assoc (N * S) N N, hNsq, Matrix.mul_one]
      rw [h1, h2, add_comm]
    have hSm_anti : N * Sminus = -(Sminus * N) := by
      dsimp only [Sminus]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← smul_neg]
      congr 1
      have h1 : N * (N * S * N) = S * N := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hNsq, Matrix.one_mul]
      have h2 : N * S * N * N = N * S := by
        rw [Matrix.mul_assoc (N * S) N N, hNsq, Matrix.mul_one]
      rw [h1, h2, neg_sub]
    have hSm_vanish : Sminus - UA * Sminus * UA = 0 := by
      rw [hUA_anticomm Sminus hSm_anti, Matrix.mul_assoc, hUAl, Matrix.mul_one, sub_self]
    have hSp_UA : N * (UA * Splus * UA) = (UA * Splus * UA) * N := by
      calc N * (UA * Splus * UA) = (N * UA) * Splus * UA := by simp only [Matrix.mul_assoc]
        _ = (UA * N) * Splus * UA := by rw [hUA_comm]
        _ = UA * (N * Splus) * UA := by simp only [Matrix.mul_assoc]
        _ = UA * (Splus * N) * UA := by rw [hSp_comm]
        _ = UA * Splus * (N * UA) := by simp only [Matrix.mul_assoc]
        _ = UA * Splus * (UA * N) := by rw [hUA_comm]
        _ = (UA * Splus * UA) * N := by simp only [Matrix.mul_assoc]
    have hDiff_eq : S - UA * S * UA = Splus - UA * Splus * UA := by
      rw [hSdec, Matrix.mul_add, Matrix.add_mul]
      have h1 : Splus + Sminus - (UA * Splus * UA + UA * Sminus * UA) =
          (Splus - UA * Splus * UA) + (Sminus - UA * Sminus * UA) := by abel
      rw [h1, hSm_vanish, add_zero]
    rw [hDiff_eq, Matrix.mul_sub, Matrix.sub_mul, hSp_comm, hSp_UA]
  -- Step 3: Evaluate `reducedA_r3 (K * (UA ⊗ₖ B₀)) = 0`!
  have hRedLeft (A : QMat) (X : PMat) :
      reducedA_r3 ((A ⊗ₖ (1 : QMat)) * X) = A * reducedA_r3 X := by
    ext a1 a2
    simp [reducedA_r3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply]
    ring
  have hRedRight (A : QMat) (X : PMat) :
      reducedA_r3 (X * (A ⊗ₖ (1 : QMat))) = reducedA_r3 X * A := by
    ext a1 a2
    simp [reducedA_r3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply]
    ring
  have hRedSub (X Y : PMat) : reducedA_r3 (X - Y) = reducedA_r3 X - reducedA_r3 Y := by
    ext a1 a2; simp [reducedA_r3, Finset.sum_sub_distrib]
  have hRedBob (X : PMat) (C : QMat) :
      reducedA_r3 (X * ((1 : QMat) ⊗ₖ C)) = sliceA_r3 X C := by
    ext a1 a2; fin_cases a1 <;> fin_cases a2 <;>
    · simp [reducedA_r3, sliceA_r3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply]
      try ring
  have hRedBobConj (C D : QMat) :
      reducedA_r3 (((1 : QMat) ⊗ₖ C) * ω * ((1 : QMat) ⊗ₖ D)) = sliceA_r3 ω (D * C) := by
    ext a1 a2; fin_cases a1 <;> fin_cases a2 <;>
    · simp [reducedA_r3, sliceA_r3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply]
      try ring
  have hSliceLin (c₁ c₂ : ℂ) (C₁ C₂ : QMat) :
      sliceA_r3 ω (c₁ • C₁ + c₂ • C₂) = c₁ • sliceA_r3 ω C₁ + c₂ • sliceA_r3 ω C₂ := by
    ext a1 a2
    simp only [sliceA_r3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
  have hSliceSub (c₁ c₂ : ℂ) (C₁ C₂ : QMat) :
      sliceA_r3 ω (c₁ • C₁ - c₂ • C₂) = c₁ • sliceA_r3 ω C₁ - c₂ • sliceA_r3 ω C₂ := by
    ext a1 a2
    simp only [sliceA_r3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
  -- Compute `R := reducedA_r3 (Mdiff * (UA ⊗ₖ B₀))`
  let S : QMat := sliceA_r3 ω B₀
  let ρ : QMat := reducedA_r3 ω
  have hR_eq : reducedA_r3 (Mdiff * (UA ⊗ₖ B₀)) =
      γ • (S - UA * S * UA) + dsq • (ρ + UA * ρ * UA) := by
    have hSplit1 : ω * (UAᴴ ⊗ₖ UBᴴ) * (UA ⊗ₖ B₀) = ω * ((1 : QMat) ⊗ₖ (UBᴴ * B₀)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hUAl]
    have hSplit2 : (UA ⊗ₖ UB) * ω * (UA ⊗ₖ B₀) =
        (UA ⊗ₖ (1 : QMat)) * (((1 : QMat) ⊗ₖ UB) * ω * ((1 : QMat) ⊗ₖ B₀)) * (UA ⊗ₖ (1 : QMat)) := by
      have h1 : (UA ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ UB) = UA ⊗ₖ UB := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      have h2 : ((1 : QMat) ⊗ₖ B₀) * (UA ⊗ₖ (1 : QMat)) = UA ⊗ₖ B₀ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      calc (UA ⊗ₖ UB) * ω * (UA ⊗ₖ B₀)
          = ((UA ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ UB)) * ω * (((1 : QMat) ⊗ₖ B₀) * (UA ⊗ₖ (1 : QMat))) := by
              rw [h1, h2]
        _ = (UA ⊗ₖ (1 : QMat)) * (((1 : QMat) ⊗ₖ UB) * ω * ((1 : QMat) ⊗ₖ B₀)) * (UA ⊗ₖ (1 : QMat)) := by
              simp only [Matrix.mul_assoc]
    dsimp only [Mdiff]
    rw [Matrix.sub_mul, hRedSub, hSplit1, hSplit2, hRedBob, hRedRight, hRedLeft, hRedBobConj,
      hUBhB₀, hB₀UB, hSliceLin, hSliceSub, ← reducedA_r3_eq_sliceA_one ω]
    change γ • S + dsq • ρ - UA * (γ • S - dsq • ρ) * UA = _
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
  -- Notice `(N ⊗ 1) * (UA ⊗ B₀) = (UA ⊗ B₀) * (N ⊗ 1)` because `N * UA = UA * N`!
  have hComm_NUA : (N ⊗ₖ (1 : QMat)) * (UA ⊗ₖ B₀) = (UA ⊗ₖ B₀) * (N ⊗ₖ (1 : QMat)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUA_comm, Matrix.one_mul, Matrix.mul_one]
  have hRedK0 : N * reducedA_r3 (Mdiff * (UA ⊗ₖ B₀)) - reducedA_r3 (Mdiff * (UA ⊗ₖ B₀)) * N = 0 := by
    have h0 : reducedA_r3 (((N ⊗ₖ (1 : QMat)) * Mdiff - Mdiff * (N ⊗ₖ (1 : QMat))) * (UA ⊗ₖ B₀)) = 0 := by
      rw [hK0, Matrix.zero_mul]; ext a b; simp [reducedA_r3]
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hComm_NUA, ← Matrix.mul_assoc Mdiff,
      hRedSub, hRedLeft, hRedRight] at h0
    exact h0
  rw [hR_eq] at hRedK0
  -- Step 4: Collapse `[N, γ • (S - UA S UA) + dsq • (ρ + UA ρ UA)] = 4 * dsq • (N * A₀)`!
  let A₀ : QMat := ρ - ((1 / 2 : ℝ) : ℂ) • (1 : QMat)
  have hA₀_ne : A₀ ≠ 0 := fun hz => hNe (sub_eq_zero.mp hz)
  have hA₀_tr : A₀.trace = 0 := by
    have hTr1 : (1 : QMat).trace = 2 := by
      simp [Matrix.trace, Matrix.diag_apply]
    simp [A₀, ρ, Matrix.trace_sub, Matrix.trace_smul, hTrρ, hTr1]
  have hA₀_orth : (N * A₀).trace = 0 := by
    have h1 : (N * ρ).trace = 0 := by rw [Matrix.trace_mul_comm]; exact hOrth
    simp [A₀, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, h1, hNtr]
  have hA₀_anti : N * A₀ = -(A₀ * N) := qmat_anticomm_of_traceless_orth N A₀ hNtr hA₀_tr hA₀_orth
  have hUA_A₀_UA : UA * A₀ * UA = A₀ := by
    rw [hUA_anticomm A₀ hA₀_anti, Matrix.mul_assoc, hUAl, Matrix.mul_one]
  have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) + A₀ := by simp [A₀]
  have hρ_sum : ρ + UA * ρ * UA = ((1 / 2 : ℝ) : ℂ) • (1 + UA * UA) + (2 : ℂ) • A₀ := by
    rw [hρ_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUA_A₀_UA]
    ext a b; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  have hComm_UA2 : N * (1 + UA * UA) = (1 + UA * UA) * N := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    calc N * (UA * UA) = (N * UA) * UA := by rw [Matrix.mul_assoc]
      _ = (UA * N) * UA := by rw [hUA_comm]
      _ = UA * (N * UA) := by rw [Matrix.mul_assoc]
      _ = UA * (UA * N) := by rw [hUA_comm]
      _ = (UA * UA) * N := by rw [Matrix.mul_assoc]
  have hFinal : (4 * dsq) • (N * A₀) = 0 := by
    have h1 : N * (γ • (S - UA * S * UA) + dsq • (ρ + UA * ρ * UA)) -
        (γ • (S - UA * S * UA) + dsq • (ρ + UA * ρ * UA)) * N =
        (4 * dsq) • (N * A₀) := by
      rw [hρ_sum]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        hComm_S S, hComm_UA2, hA₀_anti]
      ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply]; ring
    rw [← h1]; exact hRedK0
  have hNA₀_zero : N * A₀ = 0 := by
    have h4 : (4 : ℂ) * dsq ≠ 0 := mul_ne_zero (by norm_num) hdsq_ne
    have h2 := congrArg ((4 * dsq)⁻¹ • ·) hFinal
    simpa only [smul_smul, inv_mul_cancel₀ h4, one_smul, smul_zero] using h2
  apply hA₀_ne
  calc A₀ = (N * N) * A₀ := by rw [hNsq, Matrix.one_mul]
    _ = N * (N * A₀) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hNA₀_zero, Matrix.mul_zero]

/-- **UNIVERSAL `O3` CROSS-ORDER `H`-EDGE EXCLUSION ON `EQEQ_C1_NONMAXMIX_MARGINAL_V2` (ALICE):**
Across EVERY finite nonempty `B`, EVERY singular/faithful equatorial `ω` with `ρ_A ≠ (1/2) • 1`,
EVERY non-proportional clock `(LA, LB)` (Cell 1, Cell 2, and Cell 3!), and EVERY cross-order
real-symmetric `H`-edge `(i, j)` (`i.1 ≠ j.1, H i j ≠ 0, H i j = H j i`), NO `O3`-type Alice gate
`o3EdgeGate i j c s N` (`c * s ≠ 0`, `N` trace-0 Hermitian involution) can lie in `ctx.G`! -/
theorem eqeq_nonmaxmix_o3_cross_order_gate_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNe : reducedA_r3 ctx.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0) (hSym : h.H i j = h.H j i)
    (c s : ℝ) (hcs : c * s ≠ 0)
    (N : QMat) (hNherm : N.IsHermitian) (hNtr : N.trace = 0) (hNsq : N * N = 1)
    (hg : localLiftA (o3EdgeGate i j c s N) ∈ ctx.G) : False := by
  have hij : i ≠ j := fun e => hCross (congrArg Prod.fst e)
  have hcsC : (c : ℂ) * (s : ℂ) ≠ 0 := by exact_mod_cast hcs
  let g : SiteGate B := o3EdgeGate i j c s N
  obtain ⟨hFii, hFjj, hFij, hFji, hFout⟩ := o3EdgeGate_siteFiber i j hij c s N
  -- X = |i><j| - |j><i| is in `InQuantumShadowKernel ctx.ω.matrix ctx.T`!
  let Xm : CMatrix (Bus B) (Bus B) := Matrix.single i j 1 - Matrix.single j i 1
  have hXm_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T Xm := by
    apply (h.kernel Xm).mpr
    constructor
    · intro k
      simp [Xm, show ¬(i = k ∧ j = k) from fun e => hij (e.1.trans e.2.symm),
        show ¬(j = k ∧ i = k) from fun e => hij (e.2.trans e.1.symm)]
    · rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_single, Matrix.trace_mul_single]
      simp [hSym]
  -- Step 1: Population readout of `localLiftA g` at `k = i` forces `Tr(ρ_A * N) = 0`!
  have hOrth : (reducedA_r3 ctx.ω.matrix * N).trace = 0 := by
    have hPop := (ctx.hAnn (localLiftA g) hg Xm hXm_ker).2 i
    have hEntry (u v : Bus B) :
        compressedEffect ctx.ω.matrix (localLiftA g) i u v =
          (reducedA_r3 ctx.ω.matrix * ((siteFiber g i u)ᴴ * siteFiber g i v)).trace := by
      rw [compressedEffect_localLiftA_eq]
      simp [HeadlineShadowGQuantumB2R12ClockedGraphs.ketBra, Matrix.vecMulVec_apply, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteFiber, gBlk,
        reducedA_r3, matterMarginalA, Fin.sum_univ_two]
      ring
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_single, Matrix.trace_mul_single] at hPop
    simp only [one_smul, MulOpposite.op_one, hEntry] at hPop
    rw [hFii, hFij] at hPop
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hNherm.eq,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Matrix.trace_smul, smul_eq_mul] at hPop
    have hCoeff : (star (c : ℂ) * (Complex.I * (s : ℂ)) - star (Complex.I * (s : ℂ)) * (c : ℂ)) =
        (2 * Complex.I) * ((c : ℂ) * (s : ℂ)) := by
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
    have hPop2 : ((2 * Complex.I) * ((c : ℂ) * (s : ℂ))) * (reducedA_r3 ctx.ω.matrix * N).trace = 0 := by
      rw [← hCoeff]; linear_combination -hPop
    exact (mul_eq_zero.mp hPop2).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hcsC)
  -- Helper: entrywise formula for `(localLiftA g * (M ⊗ₖ Xm) * (localLiftA g)ᴴ) (p, k) (q, k)`
  -- for ANY `M : PMat` and `k ∈ {i, j}` (and `0` for `k ∉ {i, j}`):
  have hLiftA_apply (a1 b1 a2 b2 : Qubit) (k m : Bus B) :
      localLiftA g ((a1, b1), k) ((a2, b2), m) =
        if b1 = b2 then siteFiber g k m a1 a2 else 0 := by
    simp [siteFiber]
  have hBlockMul (M : PMat) (k : Bus B) (p q : Path) :
      (localLiftA g * (M ⊗ₖ Xm) * (localLiftA g)ᴴ) (p, k) (q, k) =
        (((siteFiber g k i ⊗ₖ (1 : QMat)) * M * ((siteFiber g k j)ᴴ ⊗ₖ (1 : QMat))) -
         ((siteFiber g k j ⊗ₖ (1 : QMat)) * M * ((siteFiber g k i)ᴴ ⊗ₖ (1 : QMat)))) p q := by
    rcases p with ⟨a1, b1⟩
    rcases q with ⟨a2, b2⟩
    have hLeft (r : Path) (m : Bus B) :
        (localLiftA g * (M ⊗ₖ Xm)) ((a1, b1), k) (r, m) =
          if m = j then ((siteFiber g k i ⊗ₖ (1 : QMat)) * M) (a1, b1) r
          else if m = i then -(((siteFiber g k j ⊗ₖ (1 : QMat)) * M) (a1, b1) r)
          else 0 := by
      conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hTerm (s' : Path) (n : Bus B) :
          localLiftA g ((a1, b1), k) (s', n) * (M ⊗ₖ Xm) (s', n) (r, m) =
            localLiftA g ((a1, b1), k) (s', n) * M s' r *
              ((if i = n ∧ j = m then (1 : ℂ) else 0) - (if j = n ∧ i = m then (1 : ℂ) else 0)) := by
        simp [Xm, Matrix.kroneckerMap_apply, Matrix.single_apply, mul_assoc]
      simp_rw [hTerm]
      by_cases hmj : m = j
      · rw [hmj, if_pos rfl]
        trans (∑ s' : Path, localLiftA g ((a1, b1), k) (s', i) * M s' r)
        · refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [hij]
          · intro n _ hni; simp [Ne.symm hni, hij]
          · simp
        · rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
          simp only [hLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          by_cases hb : b1 = b' <;> simp [hb]
      · rw [if_neg hmj]
        by_cases hmi : m = i
        · rw [hmi, if_pos rfl]
          trans (∑ s' : Path, -(localLiftA g ((a1, b1), k) (s', j) * M s' r))
          · refine Finset.sum_congr rfl fun s' _ => ?_
            rw [Finset.sum_eq_single j]
            · simp [hij.symm]
            · intro n _ hnj; simp [Ne.symm hnj, hij.symm]
            · simp
          · rw [Finset.sum_neg_distrib]
            congr 1
            rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
            simp only [hLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hb : b1 = b' <;> simp [hb]
        · rw [if_neg hmi]
          apply Finset.sum_eq_zero; intro s' _
          apply Finset.sum_eq_zero; intro n _
          simp [Ne.symm hmj, Ne.symm hmi]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hLeft, Matrix.conjTranspose_apply, hLiftA_apply]
    rw [Finset.sum_comm]
    have hTwo : ∑ m : Bus B, ∑ r : Path,
        (if m = j then ((siteFiber g k i ⊗ₖ (1 : QMat)) * M) (a1, b1) r
         else if m = i then -(((siteFiber g k j ⊗ₖ (1 : QMat)) * M) (a1, b1) r)
         else 0) * star (if b2 = r.2 then siteFiber g k m a2 r.1 else 0) =
        (∑ r : Path, ((siteFiber g k i ⊗ₖ (1 : QMat)) * M) (a1, b1) r *
          star (if b2 = r.2 then siteFiber g k j a2 r.1 else 0)) +
        (∑ r : Path, -(((siteFiber g k j ⊗ₖ (1 : QMat)) * M) (a1, b1) r) *
          star (if b2 = r.2 then siteFiber g k i a2 r.1 else 0)) := by
      calc _ = ∑ m ∈ ({j, i} : Finset (Bus B)), ∑ r : Path,
            (if m = j then ((siteFiber g k i ⊗ₖ (1 : QMat)) * M) (a1, b1) r
             else if m = i then -(((siteFiber g k j ⊗ₖ (1 : QMat)) * M) (a1, b1) r)
             else 0) * star (if b2 = r.2 then siteFiber g k m a2 r.1 else 0) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro m _ hm
            have hmj : m ≠ j := fun e => hm (by simp [e])
            have hmi : m ≠ i := fun e => hm (by simp [e])
            simp [hmj, hmi]
        _ = _ := by rw [Finset.sum_pair hij.symm]; simp [hij]
    rw [hTwo, Matrix.sub_apply, sub_eq_add_neg]
    congr 1
    · rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      by_cases hb : b2 = b' <;> simp [hb, eq_comm, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply]
    · simp only [neg_mul, Finset.sum_neg_distrib]
      congr 1
      rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      by_cases hb : b2 = b' <;> simp [hb, eq_comm, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply]
  -- Step 2: Compute `orderSliceRight ctx (localLiftA g) Xm 1` and deduce `UA * N = N * UA`
  -- AND `(LA 0)ᴴ * N * LA 0 = ± N`!
  let antiN : PMat := (N ⊗ₖ (1 : QMat)) * ctx.ω.matrix + ctx.ω.matrix * (N ⊗ₖ (1 : QMat))
  have hSlice_i : ∀ p q : Path,
      (localLiftA g * (ctx.ω.matrix ⊗ₖ Xm) * (localLiftA g)ᴴ) (p, i) (q, i) =
        ((-Complex.I * ((c : ℂ) * (s : ℂ))) • antiN) p q := by
    intro p q
    rw [hBlockMul ctx.ω.matrix i p q, hFii, hFij]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hNherm.eq]
    have h1 : (((c : ℂ) • (1 : QMat)) ⊗ₖ (1 : QMat)) = (c : ℂ) • (1 : PMat) := by
      rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
    have h2 : (((star (Complex.I * (s : ℂ))) • N) ⊗ₖ (1 : QMat)) =
        (-Complex.I * (s : ℂ)) • (N ⊗ₖ (1 : QMat)) := by
      rw [Matrix.smul_kronecker]
      congr 1; simp [star_mul']
    have h3 : (((Complex.I * (s : ℂ)) • N) ⊗ₖ (1 : QMat)) =
        (Complex.I * (s : ℂ)) • (N ⊗ₖ (1 : QMat)) := by rw [Matrix.smul_kronecker]
    have h4 : (((star (c : ℂ)) • (1 : QMat)) ⊗ₖ (1 : QMat)) = (c : ℂ) • (1 : PMat) := by
      rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]; simp
    rw [h1, h2, h3, h4]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, antiN, smul_eq_mul]
    ring
  have hSlice_j : ∀ p q : Path,
      (localLiftA g * (ctx.ω.matrix ⊗ₖ Xm) * (localLiftA g)ᴴ) (p, j) (q, j) =
        ((Complex.I * ((c : ℂ) * (s : ℂ))) • antiN) p q := by
    intro p q
    rw [hBlockMul ctx.ω.matrix j p q, hFjj, hFji]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hNherm.eq]
    have h1 : (((c : ℂ) • (1 : QMat)) ⊗ₖ (1 : QMat)) = (c : ℂ) • (1 : PMat) := by
      rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
    have h2 : (((star (Complex.I * (s : ℂ))) • N) ⊗ₖ (1 : QMat)) =
        (-Complex.I * (s : ℂ)) • (N ⊗ₖ (1 : QMat)) := by
      rw [Matrix.smul_kronecker]
      congr 1; simp [star_mul']
    have h3 : (((Complex.I * (s : ℂ)) • N) ⊗ₖ (1 : QMat)) =
        (Complex.I * (s : ℂ)) • (N ⊗ₖ (1 : QMat)) := by rw [Matrix.smul_kronecker]
    have h4 : (((star (c : ℂ)) • (1 : QMat)) ⊗ₖ (1 : QMat)) = (c : ℂ) • (1 : PMat) := by
      rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]; simp
    rw [h1, h2, h3, h4]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, antiN, smul_eq_mul]
    ring
  have hSlice_other (k : Bus B) (hki : k ≠ i) (hkj : k ≠ j) (p q : Path) :
      (localLiftA g * (ctx.ω.matrix ⊗ₖ Xm) * (localLiftA g)ᴴ) (p, k) (q, k) = 0 := by
    rw [hBlockMul ctx.ω.matrix k p q, (hFout k hki hkj).1, (hFout k hki hkj).2]
    simp
  have fin2_cases (a : Qubit) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hOrderSlice1 :
      orderSliceRight ctx (localLiftA g) Xm 1 =
        (if i.1 = 1 then (-Complex.I * ((c : ℂ) * (s : ℂ))) else (Complex.I * ((c : ℂ) * (s : ℂ)))) • antiN := by
    ext p q
    rw [orderSliceRight_apply]
    by_cases hi1 : i.1 = 1
    · have hj1 : j.1 ≠ 1 := fun e => hCross (hi1.trans e.symm)
      rw [if_pos hi1]
      rw [Finset.sum_eq_single i.2]
      · have he : ((1 : Qubit), i.2) = i := Prod.ext hi1.symm rfl
        rw [he]; exact hSlice_i p q
      · intro b _ hb
        have hne1 : ((1 : Qubit), b) ≠ i := fun e => hb (congrArg Prod.snd e)
        have hne2 : ((1 : Qubit), b) ≠ j := fun e => hj1 (congrArg Prod.fst e).symm
        exact hSlice_other (1, b) hne1 hne2 p q
      · simp
    · have hi0 : i.1 = 0 := (fin2_cases i.1).resolve_right hi1
      have hj1 : j.1 = 1 := (fin2_cases j.1).resolve_left (fun hj0 => hCross (hi0.trans hj0.symm))
      rw [if_neg hi1]
      rw [Finset.sum_eq_single j.2]
      · have he : ((1 : Qubit), j.2) = j := Prod.ext hj1.symm rfl
        rw [he]; exact hSlice_j p q
      · intro b _ hb
        have hne1 : ((1 : Qubit), b) ≠ i := fun e => hi1 (congrArg Prod.fst e).symm
        have hne2 : ((1 : Qubit), b) ≠ j := fun e => hb (congrArg Prod.snd e)
        exact hSlice_other (1, b) hne1 hne2 p q
      · simp
  -- Extract `UA * N = N * UA` and `VA * N = N * VA` (where `VA = LA 0 * (LA 1)ᴴ`) from `antiN`!
  let UA : QMat := (ctx.LA 0)ᴴ * ctx.LA 1
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hRedAntiN : reducedA_r3 antiN = N := by
    have hRedL : reducedA_r3 ((N ⊗ₖ (1 : QMat)) * ctx.ω.matrix) = N * reducedA_r3 ctx.ω.matrix := by
      ext a1 a2
      simp [reducedA_r3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply]
      ring
    have hRedR : reducedA_r3 (ctx.ω.matrix * (N ⊗ₖ (1 : QMat))) = reducedA_r3 ctx.ω.matrix * N := by
      ext a1 a2
      simp [reducedA_r3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply]
      ring
    have hAdd : reducedA_r3 antiN = N * reducedA_r3 ctx.ω.matrix + reducedA_r3 ctx.ω.matrix * N := by
      dsimp only [antiN]
      have hA : reducedA_r3 ((N ⊗ₖ (1 : QMat)) * ctx.ω.matrix + ctx.ω.matrix * (N ⊗ₖ (1 : QMat))) =
          reducedA_r3 ((N ⊗ₖ (1 : QMat)) * ctx.ω.matrix) + reducedA_r3 (ctx.ω.matrix * (N ⊗ₖ (1 : QMat))) := by
        ext a1 a2; simp [reducedA_r3, Finset.sum_add_distrib]
      rw [hA, hRedL, hRedR]
    rw [hAdd]
    let A₀ : QMat := reducedA_r3 ctx.ω.matrix - ((1 / 2 : ℝ) : ℂ) • (1 : QMat)
    have hA₀_tr : A₀.trace = 0 := by
      have hTr1 : (1 : QMat).trace = 2 := by
        simp [Matrix.trace, Matrix.diag_apply]
      simp [A₀, Matrix.trace_sub, Matrix.trace_smul, reducedA_r3_trace_one ctx.ω, hTr1]
    have hA₀_orth : (N * A₀).trace = 0 := by
      have h1 : (N * reducedA_r3 ctx.ω.matrix).trace = 0 := by rw [Matrix.trace_mul_comm]; exact hOrth
      simp [A₀, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, h1, hNtr]
    have hAnti := qmat_anticomm_of_traceless_orth N A₀ hNtr hA₀_tr hA₀_orth
    have hρ : reducedA_r3 ctx.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) + A₀ := by simp [A₀]
    rw [hρ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hAnti]
    ext a b; simp [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply]; ring
  have hRedConjAB (U V : QMat) (hVr : V * Vᴴ = 1) (M : PMat) :
      reducedA_r3 ((U ⊗ₖ V) * M * (U ⊗ₖ V)ᴴ) = U * reducedA_r3 M * Uᴴ := by
    ext a1 a2
    simp only [reducedA_r3, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_kronecker,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hInner (a3 a4 : Qubit) :
        ∑ b : Qubit, ∑ b3 : Qubit, ∑ b4 : Qubit,
          (U a1 a3 * V b b3 * M (a3, b3) (a4, b4)) * (star (U a2 a4) * star (V b b4)) =
        U a1 a3 * (∑ b3 : Qubit, M (a3, b3) (a4, b3)) * star (U a2 a4) := by
      have hMove :
          ∑ b : Qubit, ∑ b3 : Qubit, ∑ b4 : Qubit,
            (U a1 a3 * V b b3 * M (a3, b3) (a4, b4)) * (star (U a2 a4) * star (V b b4)) =
          U a1 a3 * (∑ b3 : Qubit, ∑ b4 : Qubit,
            M (a3, b3) (a4, b4) * (∑ b : Qubit, V b b3 * star (V b b4))) * star (U a2 a4) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b3 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b4 _ => ?_
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hMove]
      have hVl : Vᴴ * V = 1 := mul_eq_one_comm.mp hVr
      have hOrthB (b3 b4 : Qubit) : (∑ b : Qubit, V b b3 * star (V b b4)) = if b4 = b3 then 1 else 0 := by
        have he := congrFun (congrFun hVl b4) b3
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at he
        simpa [mul_comm] using he
      simp_rw [hOrthB]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun b3 _ => ?_
      rw [Finset.sum_eq_single b3]
      · simp
      · intro b4 _ hne; simp [hne]
      · simp
    calc ∑ b : Qubit, ∑ a4 : Qubit, ∑ b4 : Qubit, ∑ a3 : Qubit, ∑ b3 : Qubit,
            (U a1 a3 * V b b3 * M (a3, b3) (a4, b4)) * (star (U a2 a4) * star (V b b4))
        = ∑ a4 : Qubit, ∑ a3 : Qubit, ∑ b : Qubit, ∑ b3 : Qubit, ∑ b4 : Qubit,
            (U a1 a3 * V b b3 * M (a3, b3) (a4, b4)) * (star (U a2 a4) * star (V b b4)) := by
          simp only [Fin.sum_univ_two]; ring
      _ = ∑ a4 : Qubit, ∑ a3 : Qubit,
            U a1 a3 * (∑ b3 : Qubit, M (a3, b3) (a4, b3)) * star (U a2 a4) := by
          refine Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a3 _ => hInner a3 a4
      _ = _ := by
          simp only [Fin.sum_univ_two]; ring
  have hScale_ne :
      (if i.1 = 1 then (-Complex.I * ((c : ℂ) * (s : ℂ))) else (Complex.I * ((c : ℂ) * (s : ℂ)))) ≠ 0 := by
    split_ifs <;> exact mul_ne_zero (by simp [Complex.I_ne_zero]) hcsC
  -- From `orderSliceRight_commutes_relClock`: `(UA ⊗ UB) * antiN * (UA ⊗ UB)ᴴ = antiN`!
  have hAntiComm_UAB : (UA ⊗ₖ UB) * antiN * (UA ⊗ₖ UB)ᴴ = antiN := by
    have hComm := orderSliceRight_commutes_relClock ctx (localLiftA g) hg Xm hXm_ker
    dsimp only at hComm
    rw [hOrderSlice1, Matrix.mul_smul, Matrix.smul_mul] at hComm
    have h1 := congrArg ((if i.1 = 1 then (-Complex.I * ((c : ℂ) * (s : ℂ))) else (Complex.I * ((c : ℂ) * (s : ℂ))))⁻¹ • ·) hComm
    dsimp only at h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hScale_ne, one_smul, one_smul] at h1
    exact h1
  have hUAl : UAᴴ * UA = 1 := by
    simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul, (ctx.hLA_unit 1).1]
  have hUBl : UBᴴ * UB = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 0) (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).2, Matrix.one_mul, (ctx.hLB_unit 1).1]
  have hUBr : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUBl
  have hUA_comm : UA * N = N * UA := by
    have h1 := congrArg reducedA_r3 hAntiComm_UAB
    rw [hRedConjAB UA UB hUBr antiN, hRedAntiN] at h1
    calc UA * N = UA * N * (UAᴴ * UA) := by rw [hUAl, Matrix.mul_one]
      _ = (UA * N * UAᴴ) * UA := by simp only [Matrix.mul_assoc]
      _ = N * UA := by rw [h1]
  -- Also apply `Dᴴ * localLiftA g ∈ ctx.G` to get `VA * N = N * VA` (`VA = LA 0 * (LA 1)ᴴ`)!
  let VA : QMat := ctx.LA 0 * (ctx.LA 1)ᴴ
  let VB : QMat := ctx.LB 0 * (ctx.LB 1)ᴴ
  have hVA_comm : VA * N = N * VA := by
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    have hDhG : Dᴴ * localLiftA g ∈ ctx.G := ctx.hG_mul Dᴴ (ctx.hG_adj D ctx.hD_mem) _ hg
    have hAnnDhG := (ctx.hAnn (Dᴴ * localLiftA g) hDhG Xm hXm_ker).1
    have hPtrDh : partialTraceRight ((Dᴴ * localLiftA g) * (ctx.ω.matrix ⊗ₖ Xm) * (Dᴴ * localLiftA g)ᴴ) =
        ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ) * orderSliceRight ctx (localLiftA g) Xm 0 *
          ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ)ᴴ +
        ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) * orderSliceRight ctx (localLiftA g) Xm 1 *
          ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ)ᴴ := by
      ext p q
      simp only [partialTraceRight, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hSec (ord : Qubit) :
          ∑ b : B, ((Dᴴ * localLiftA g) * (ctx.ω.matrix ⊗ₖ Xm) * (Dᴴ * localLiftA g)ᴴ)
            (p, (ord, b)) (q, (ord, b)) =
          (((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ) * orderSliceRight ctx (localLiftA g) Xm ord *
            ((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ)ᴴ) p q := by
        let M := localLiftA g * (ctx.ω.matrix ⊗ₖ Xm) * (localLiftA g)ᴴ
        have hEqM : (Dᴴ * localLiftA g) * (ctx.ω.matrix ⊗ₖ Xm) * (Dᴴ * localLiftA g)ᴴ = Dᴴ * M * D := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hEqM]
        have hEntry (b : B) :
            (Dᴴ * M * D) (p, (ord, b)) (q, (ord, b)) =
              ∑ s' : Path, ∑ r' : Path,
                ((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ) p r' * M (r', (ord, b)) (s', (ord, b)) *
                  (((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ)ᴴ) s' q := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_eq_single (ord, b)]
          · refine Finset.sum_congr rfl fun s' _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
            rw [Finset.sum_eq_single (ord, b)]
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r' _ => ?_
              have hDh : Dᴴ (p, (ord, b)) (r', (ord, b)) = ((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ) p r' := by
                dsimp only [D]
                rw [Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, if_pos rfl,
                  ← Matrix.conjTranspose_apply, Matrix.conjTranspose_kronecker]
              have hD : D (s', (ord, b)) (q, (ord, b)) = (((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ)ᴴ) s' q := by
                dsimp only [D]
                rw [sharedTemporalOp_entry ctx, if_pos rfl, Matrix.conjTranspose_kronecker,
                  Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
              rw [hDh, hD]
            · intro m _ hm; apply Finset.sum_eq_zero; intro r' _
              simp [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, hm]
            · simp
          · intro m _ hm; apply Finset.sum_eq_zero; intro s' _
            simp [D, sharedTemporalOp_entry ctx, hm]
          · simp
        simp_rw [hEntry]
        rw [Finset.sum_comm]
        calc ∑ s' : Path, ∑ b : B, ∑ r' : Path,
                ((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ) p r' * M (r', (ord, b)) (s', (ord, b)) *
                  (((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ)ᴴ) s' q
            = ∑ s' : Path, ∑ r' : Path, ∑ b : B,
                ((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ) p r' * M (r', (ord, b)) (s', (ord, b)) *
                  (((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ)ᴴ) s' q :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s' : Path, ∑ r' : Path,
                ((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ) p r' * (∑ b : B, M (r', (ord, b)) (s', (ord, b))) *
                  (((ctx.LA ord)ᴴ ⊗ₖ (ctx.LB ord)ᴴ)ᴴ) s' q := by
              refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun r' _ => ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = _ := by simp only [Matrix.mul_apply, orderSliceRight_apply, M, Finset.sum_mul]
      rw [hSec 0, hSec 1]
    rw [hPtrDh] at hAnnDhG
    have hNeg0 : orderSliceRight ctx (localLiftA g) Xm 0 = -orderSliceRight ctx (localLiftA g) Xm 1 :=
      eq_neg_of_add_eq_zero_left (orderSliceRight_sum_zero ctx (localLiftA g) hg Xm hXm_ker)
    rw [hNeg0, Matrix.mul_neg, Matrix.neg_mul] at hAnnDhG
    have hEqV : ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) * orderSliceRight ctx (localLiftA g) Xm 1 *
        ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ)ᴴ =
        ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ) * orderSliceRight ctx (localLiftA g) Xm 1 *
          ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ)ᴴ := by
      have := eq_neg_of_add_eq_zero_right hAnnDhG; simpa only [neg_neg] using this
    have hAntiV : (VA ⊗ₖ VB) * antiN * (VA ⊗ₖ VB)ᴴ = antiN := by
      have hConj0 := congrArg (fun M : PMat => (ctx.LA 0 ⊗ₖ ctx.LB 0) * M * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) hEqV
      dsimp only at hConj0
      have hL0r : (ctx.LA 0 ⊗ₖ ctx.LB 0) * ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ) = 1 := by
        rw [← Matrix.mul_kronecker_mul, (ctx.hLA_unit 0).2, (ctx.hLB_unit 0).2, Matrix.one_kronecker_one]
      have hL01 : (ctx.LA 0 ⊗ₖ ctx.LB 0) * ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) = VA ⊗ₖ VB := by
        rw [← Matrix.mul_kronecker_mul]
      have hLHS : (ctx.LA 0 ⊗ₖ ctx.LB 0) *
          (((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) * orderSliceRight ctx (localLiftA g) Xm 1 *
            ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ)ᴴ) * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ =
          (VA ⊗ₖ VB) * orderSliceRight ctx (localLiftA g) Xm 1 * (VA ⊗ₖ VB)ᴴ := by
        calc _ = ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ)) *
              orderSliceRight ctx (localLiftA g) Xm 1 *
              ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ))ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by rw [hL01]
      have hRHS : (ctx.LA 0 ⊗ₖ ctx.LB 0) *
          (((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ) * orderSliceRight ctx (localLiftA g) Xm 1 *
            ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ)ᴴ) * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ =
          orderSliceRight ctx (localLiftA g) Xm 1 := by
        calc _ = ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ)) *
              orderSliceRight ctx (localLiftA g) Xm 1 *
              ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ((ctx.LA 0)ᴴ ⊗ₖ (ctx.LB 0)ᴴ))ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by rw [hL0r, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rw [hLHS, hRHS, hOrderSlice1, Matrix.mul_smul, Matrix.smul_mul] at hConj0
      have h1 := congrArg ((if i.1 = 1 then (-Complex.I * ((c : ℂ) * (s : ℂ))) else (Complex.I * ((c : ℂ) * (s : ℂ))))⁻¹ • ·) hConj0
      dsimp only at h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hScale_ne, one_smul, one_smul] at h1
      exact h1
    have hVBr : VB * VBᴴ = 1 := by
      simp only [VB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LB 1)ᴴ (ctx.LB 1), (ctx.hLB_unit 1).1, Matrix.one_mul, (ctx.hLB_unit 0).2]
    have hVAl : VAᴴ * VA = 1 := by
      simp only [VA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LA 0)ᴴ (ctx.LA 0), (ctx.hLA_unit 0).1, Matrix.one_mul, (ctx.hLA_unit 1).2]
    have h1 := congrArg reducedA_r3 hAntiV
    rw [hRedConjAB VA VB hVBr antiN, hRedAntiN] at h1
    calc VA * N = VA * N * (VAᴴ * VA) := by rw [hVAl, Matrix.mul_one]
      _ = (VA * N * VAᴴ) * VA := by simp only [Matrix.mul_assoc]
      _ = N * VA := by rw [h1]
  -- Deduce `(LA 0)ᴴ * N * LA 0 = ± N`!
  let N₀ : QMat := (ctx.LA 0)ᴴ * N * ctx.LA 0
  have hN₀_tr : N₀.trace = 0 := by
    calc N₀.trace = (ctx.LA 0 * ((ctx.LA 0)ᴴ * N)).trace := Matrix.trace_mul_comm _ _
      _ = ((ctx.LA 0 * (ctx.LA 0)ᴴ) * N).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [(ctx.hLA_unit 0).2, Matrix.one_mul, hNtr]
  have hN₀_sq : N₀ * N₀ = 1 := by
    calc N₀ * N₀ = (ctx.LA 0)ᴴ * N * (ctx.LA 0 * (ctx.LA 0)ᴴ) * N * ctx.LA 0 := by
          simp only [N₀, Matrix.mul_assoc]
      _ = (ctx.LA 0)ᴴ * (N * N) * ctx.LA 0 := by
          rw [(ctx.hLA_unit 0).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hNsq, Matrix.mul_one, (ctx.hLA_unit 0).1]
  have hUA_comm_N₀ : UA * N₀ = N₀ * UA := by
    have hVA_eq : VA = ctx.LA 0 * UAᴴ * (ctx.LA 0)ᴴ := by
      simp only [VA, UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc ctx.LA 0 * (ctx.LA 1)ᴴ = ctx.LA 0 * (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) := by
            rw [(ctx.hLA_unit 0).2, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hUAh_comm_N₀ : UAᴴ * N₀ = N₀ * UAᴴ := by
      have h0 := congrArg (fun M : QMat => (ctx.LA 0)ᴴ * M * ctx.LA 0) hVA_comm
      dsimp only at h0
      rw [hVA_eq] at h0
      have hL : (ctx.LA 0)ᴴ * (ctx.LA 0 * UAᴴ * (ctx.LA 0)ᴴ * N) * ctx.LA 0 = UAᴴ * N₀ := by
        calc _ = ((ctx.LA 0)ᴴ * ctx.LA 0) * UAᴴ * ((ctx.LA 0)ᴴ * N * ctx.LA 0) := by
              simp only [Matrix.mul_assoc]
          _ = UAᴴ * N₀ := by rw [(ctx.hLA_unit 0).1, Matrix.one_mul]
      have hR : (ctx.LA 0)ᴴ * (N * (ctx.LA 0 * UAᴴ * (ctx.LA 0)ᴴ)) * ctx.LA 0 = N₀ * UAᴴ := by
        calc _ = ((ctx.LA 0)ᴴ * N * ctx.LA 0) * UAᴴ * ((ctx.LA 0)ᴴ * ctx.LA 0) := by
              simp only [Matrix.mul_assoc]
          _ = N₀ * UAᴴ := by rw [(ctx.hLA_unit 0).1, Matrix.mul_one]
      rw [hL, hR] at h0; exact h0
    calc UA * N₀ = UA * (N₀ * (UAᴴ * UA)) := by rw [hUAl, Matrix.mul_one]
      _ = UA * ((UAᴴ * N₀) * UA) := by rw [← Matrix.mul_assoc N₀, ← hUAh_comm_N₀]
      _ = (UA * UAᴴ) * N₀ * UA := by simp only [Matrix.mul_assoc]
      _ = N₀ * UA := by rw [mul_eq_one_comm.mp hUAl, Matrix.one_mul]
  have hUA_nonScalar : ∀ μ : ℂ, UA ≠ μ • (1 : QMat) := by
    intro μ hμ
    apply ctx.hTO_not_prop.1 (μ⁻¹)
    have hμ0 : μ ≠ 0 := by
      intro hz; rw [hz, zero_smul] at hμ
      have h1 := hUAl; rw [hμ, Matrix.mul_zero] at h1
      exact zero_ne_one (congrFun (congrFun h1 0) 0)
    have h1 := congrArg (ctx.LA 0 * ·) hμ
    dsimp only [UA] at h1
    rw [← Matrix.mul_assoc, (ctx.hLA_unit 0).2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
    have h2 := congrArg (μ⁻¹ • ·) h1.symm
    simpa [smul_smul, inv_mul_cancel₀ hμ0] using h2
  have hUB_nonScalar : ∀ μ : ℂ, UB ≠ μ • (1 : QMat) := by
    intro μ hμ
    apply ctx.hTO_not_prop.2 (μ⁻¹)
    have hμ0 : μ ≠ 0 := by
      intro hz; rw [hz, zero_smul] at hμ
      have h1 := hUBl; rw [hμ, Matrix.mul_zero] at h1
      exact zero_ne_one (congrFun (congrFun h1 0) 0)
    have h1 := congrArg (ctx.LB 0 * ·) hμ
    dsimp only [UB] at h1
    rw [← Matrix.mul_assoc, (ctx.hLB_unit 0).2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
    have h2 := congrArg (μ⁻¹ • ·) h1.symm
    simpa [smul_smul, inv_mul_cancel₀ hμ0] using h2
  have hN₀_pm : N₀ = N ∨ N₀ = -N :=
    qmat_comm_involution_eq_pm N UA N₀ hNtr hNsq hUA_nonScalar hUA_comm hN₀_tr hN₀_sq hUA_comm_N₀
  -- Step 3: Evaluate `MAT` on `localLiftA g * D ∈ ctx.G` with `Xm = |i><j| - |j><i|`!
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hGD_mem : localLiftA g * D ∈ ctx.G := ctx.hG_mul _ hg _ ctx.hD_mem
  have hAnnGD := (ctx.hAnn (localLiftA g * D) hGD_mem Xm hXm_ker).1
  let Li : PMat := ctx.LA i.1 ⊗ₖ ctx.LB i.1
  let Lj : PMat := ctx.LA j.1 ⊗ₖ ctx.LB j.1
  let Mij : PMat := Li * ctx.ω.matrix * Ljᴴ
  have hDXmD : D * (ctx.ω.matrix ⊗ₖ Xm) * Dᴴ =
      Mij ⊗ₖ Matrix.single i j 1 - Mijᴴ ⊗ₖ Matrix.single j i 1 := by
    have hMij_adj : Mijᴴ = Lj * ctx.ω.matrix * Liᴴ := by
      simp only [Mij, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ctx.ω.positive.isHermitian.eq, Matrix.mul_assoc]
    ext ⟨p, u⟩ ⟨q, v⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single v]
    · have hInner (s' : Path) :
          (D * (ctx.ω.matrix ⊗ₖ Xm)) (p, u) (s', v) =
            ∑ r' : Path, (ctx.LA u.1 ⊗ₖ ctx.LB u.1) p r' * (ctx.ω.matrix r' s' * Xm u v) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single u]
        · refine Finset.sum_congr rfl fun r' _ => ?_
          simp [D, sharedTemporalOp_entry ctx, Matrix.kroneckerMap_apply]
        · intro m _ hm; apply Finset.sum_eq_zero; intro r' _
          simp [D, sharedTemporalOp_entry ctx, Ne.symm hm]
        · simp
      simp_rw [hInner]
      have hDh (s' : Path) : Dᴴ (s', v) (q, v) = ((ctx.LA v.1 ⊗ₖ ctx.LB v.1)ᴴ) s' q := by
        dsimp only [D]
        rw [Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, if_pos rfl,
          ← Matrix.conjTranspose_apply]
      simp_rw [hDh]
      have hSum : ∑ s' : Path, (∑ r' : Path, (ctx.LA u.1 ⊗ₖ ctx.LB u.1) p r' *
          (ctx.ω.matrix r' s' * Xm u v)) * ((ctx.LA v.1 ⊗ₖ ctx.LB v.1)ᴴ) s' q =
          ((ctx.LA u.1 ⊗ₖ ctx.LB u.1) * ctx.ω.matrix * (ctx.LA v.1 ⊗ₖ ctx.LB v.1)ᴴ) p q * Xm u v := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun r' _ => by ring
      rw [hSum, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, hMij_adj]
      by_cases huv : u = i ∧ v = j
      · rcases huv with ⟨rfl, rfl⟩
        simp [Xm, Li, Lj, Mij, hij]
      · by_cases hvu : u = j ∧ v = i
        · rcases hvu with ⟨rfl, rfl⟩
          simp [Xm, Li, Lj, Mij, hij.symm]
        · have hX0 : Xm u v = 0 := by
            simp only [Xm, Matrix.sub_apply, Matrix.single_apply]
            have h1 : ¬(i = u ∧ j = v) := fun e => huv ⟨e.1.symm, e.2.symm⟩
            have h2 : ¬(j = u ∧ i = v) := fun e => hvu ⟨e.1.symm, e.2.symm⟩
            simp [h1, h2]
          have h1 : ¬(i = u ∧ j = v) := fun e => huv ⟨e.1.symm, e.2.symm⟩
          have h2 : ¬(j = u ∧ i = v) := fun e => hvu ⟨e.1.symm, e.2.symm⟩
          simp [hX0, h1, h2]
    · intro m _ hm; apply Finset.sum_eq_zero; intro s' _
      simp [D, Matrix.conjTranspose_apply, sharedTemporalOp_entry ctx, Ne.symm hm]
    · simp
  -- Compute `partialTraceRight (localLiftA g * (D * (ω ⊗ Xm) * Dᴴ) * (localLiftA g)ᴴ) = 0`!
  have hCommMij : (N ⊗ₖ (1 : QMat)) * (Mij - Mijᴴ) - (Mij - Mijᴴ) * (N ⊗ₖ (1 : QMat)) = 0 := by
    have hEqAssoc : (localLiftA g * D) * (ctx.ω.matrix ⊗ₖ Xm) * (localLiftA g * D)ᴴ =
        localLiftA g * (D * (ctx.ω.matrix ⊗ₖ Xm) * Dᴴ) * (localLiftA g)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEqAssoc, hDXmD] at hAnnGD
    -- Evaluate `partialTraceRight` directly using `siteFiber` at `k = i` and `k = j`!
    have hBlkGen (A : PMat) (u v k : Bus B) (p q : Path) :
        (localLiftA g * (A ⊗ₖ Matrix.single u v (1 : ℂ)) * (localLiftA g)ᴴ) (p, k) (q, k) =
          ((siteFiber g k u ⊗ₖ (1 : QMat)) * A * ((siteFiber g k v)ᴴ ⊗ₖ (1 : QMat))) p q := by
      rcases p with ⟨a1, b1⟩
      rcases q with ⟨a2, b2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single v]
      · have hL (s' : Path) :
            (localLiftA g * (A ⊗ₖ Matrix.single u v (1 : ℂ))) ((a1, b1), k) (s', v) =
              ((siteFiber g k u ⊗ₖ (1 : QMat)) * A) (a1, b1) s' := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type]
            conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
            simp only [hLiftA_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
              and_self, ite_true, mul_one, Matrix.one_apply]
            by_cases hb : b1 = b' <;> simp [hb]
          · intro m _ hm; apply Finset.sum_eq_zero; intro r' _
            simp [Matrix.kroneckerMap_apply, Ne.symm hm]
          · simp
        simp_rw [hL, Matrix.conjTranspose_apply, hLiftA_apply]
        rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        by_cases hb : b2 = b' <;> simp [hb, eq_comm, Matrix.kroneckerMap_apply,
          Matrix.conjTranspose_apply]
      · intro m _ hm; apply Finset.sum_eq_zero; intro s' _
        have hL0 : (localLiftA g * (A ⊗ₖ Matrix.single u v (1 : ℂ))) ((a1, b1), k) (s', m) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r' _
          apply Finset.sum_eq_zero; intro n _
          simp [Matrix.kroneckerMap_apply, Ne.symm hm]
        rw [hL0, zero_mul]
      · simp
    have hPtrEq : partialTraceRight
        (localLiftA g * (Mij ⊗ₖ Matrix.single i j (1 : ℂ) - Mijᴴ ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ) =
        (Complex.I * ((c : ℂ) * (s : ℂ))) •
          ((N ⊗ₖ (1 : QMat)) * (Mij - Mijᴴ) - (Mij - Mijᴴ) * (N ⊗ₖ (1 : QMat))) := by
      ext p q
      simp only [partialTraceRight, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      simp_rw [hBlkGen Mij i j, hBlkGen Mijᴴ j i]
      have hTwo : ∑ k : Bus B,
          (((siteFiber g k i ⊗ₖ (1 : QMat)) * Mij * ((siteFiber g k j)ᴴ ⊗ₖ (1 : QMat))) p q -
           ((siteFiber g k j ⊗ₖ (1 : QMat)) * Mijᴴ * ((siteFiber g k i)ᴴ ⊗ₖ (1 : QMat))) p q) =
          (((siteFiber g i i ⊗ₖ (1 : QMat)) * Mij * ((siteFiber g i j)ᴴ ⊗ₖ (1 : QMat))) p q -
           ((siteFiber g i j ⊗ₖ (1 : QMat)) * Mijᴴ * ((siteFiber g i i)ᴴ ⊗ₖ (1 : QMat))) p q) +
          (((siteFiber g j i ⊗ₖ (1 : QMat)) * Mij * ((siteFiber g j j)ᴴ ⊗ₖ (1 : QMat))) p q -
           ((siteFiber g j j ⊗ₖ (1 : QMat)) * Mijᴴ * ((siteFiber g j i)ᴴ ⊗ₖ (1 : QMat))) p q) := by
        calc _ = ∑ k ∈ ({i, j} : Finset (Bus B)),
              (((siteFiber g k i ⊗ₖ (1 : QMat)) * Mij * ((siteFiber g k j)ᴴ ⊗ₖ (1 : QMat))) p q -
               ((siteFiber g k j ⊗ₖ (1 : QMat)) * Mijᴴ * ((siteFiber g k i)ᴴ ⊗ₖ (1 : QMat))) p q) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro k _ hk
              have hki : k ≠ i := fun e => hk (by simp [e])
              have hkj : k ≠ j := fun e => hk (by simp [e])
              rw [(hFout k hki hkj).1, (hFout k hki hkj).2]; simp
          _ = _ := Finset.sum_pair hij
      rw [hTwo, hFii, hFjj, hFij, hFji]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hNherm.eq]
      have h1 : (((c : ℂ) • (1 : QMat)) ⊗ₖ (1 : QMat)) = (c : ℂ) • (1 : PMat) := by
        rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
      have h2 : (((star (Complex.I * (s : ℂ))) • N) ⊗ₖ (1 : QMat)) =
          (-Complex.I * (s : ℂ)) • (N ⊗ₖ (1 : QMat)) := by
        rw [Matrix.smul_kronecker]; congr 1; simp [star_mul']
      have h3 : (((Complex.I * (s : ℂ)) • N) ⊗ₖ (1 : QMat)) =
          (Complex.I * (s : ℂ)) • (N ⊗ₖ (1 : QMat)) := by rw [Matrix.smul_kronecker]
      have h4 : (((star (c : ℂ)) • (1 : QMat)) ⊗ₖ (1 : QMat)) = (c : ℂ) • (1 : PMat) := by
        rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]; simp
      rw [h1, h2, h3, h4]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hPtrEq] at hAnnGD
    have hIcs : Complex.I * ((c : ℂ) * (s : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hcsC
    have h1 := congrArg ((Complex.I * ((c : ℂ) * (s : ℂ)))⁻¹ • ·) hAnnGD
    dsimp only at h1
    rw [smul_smul, inv_mul_cancel₀ hIcs, one_smul, smul_zero] at h1
    exact h1
  -- Step 4: Conjugate `hCommMij` by `L₀ᴴ = (LA 0)ᴴ ⊗ₖ (LB 0)ᴴ` and apply `o3_coordinate_free_commutator_ne_zero`!
  let L0 : PMat := ctx.LA 0 ⊗ₖ ctx.LB 0
  let L1 : PMat := ctx.LA 1 ⊗ₖ ctx.LB 1
  have hL0l : L0ᴴ * L0 = 1 := by
    simp only [L0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1, Matrix.one_kronecker_one]
  have hL0r : L0 * L0ᴴ = 1 := mul_eq_one_comm.mp hL0l
  have hL0hL1 : L0ᴴ * L1 = UA ⊗ₖ UB := by
    simp only [L0, L1, UA, UB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hL1hL0 : L1ᴴ * L0 = UAᴴ ⊗ₖ UBᴴ := by
    have := congrArg Matrix.conjTranspose hL0hL1
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker] using this
  have hConjMdiff :
      L0ᴴ * (Mij - Mijᴴ) * L0 =
        (if i.1 = 0 then (1 : ℂ) else -1) • (ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) - (UA ⊗ₖ UB) * ctx.ω.matrix) := by
    have hMij_adj : Mijᴴ = Lj * ctx.ω.matrix * Liᴴ := by
      simp only [Mij, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ctx.ω.positive.isHermitian.eq, Matrix.mul_assoc]
    by_cases hi0 : i.1 = 0
    · have hj1 : j.1 = 1 :=
        (fin2_cases j.1).resolve_left (fun hj0 => hCross (hi0.trans hj0.symm))
      rw [if_pos hi0, one_smul]
      have hLi : Li = L0 := by simp [Li, L0, hi0]
      have hLj : Lj = L1 := by simp [Lj, L1, hj1]
      rw [Matrix.mul_sub, Matrix.sub_mul, hMij_adj]
      dsimp only [Mij]
      rw [hLi, hLj]
      have h1 : L0ᴴ * (L0 * ctx.ω.matrix * L1ᴴ) * L0 = ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) := by
        calc _ = (L0ᴴ * L0) * ctx.ω.matrix * (L1ᴴ * L0) := by simp only [Matrix.mul_assoc]
          _ = ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) := by rw [hL0l, Matrix.one_mul, hL1hL0]
      have h2 : L0ᴴ * (L1 * ctx.ω.matrix * L0ᴴ) * L0 = (UA ⊗ₖ UB) * ctx.ω.matrix := by
        calc _ = (L0ᴴ * L1) * ctx.ω.matrix * (L0ᴴ * L0) := by simp only [Matrix.mul_assoc]
          _ = (UA ⊗ₖ UB) * ctx.ω.matrix := by rw [hL0l, Matrix.mul_one, hL0hL1]
      rw [h1, h2]
    · have hi1 : i.1 = 1 := (fin2_cases i.1).resolve_left hi0
      have hj0 : j.1 = 0 :=
        (fin2_cases j.1).resolve_right (fun hj1 => hCross (hi1.trans hj1.symm))
      rw [if_neg hi0]
      have hLi : Li = L1 := by simp [Li, L1, hi1]
      have hLj : Lj = L0 := by simp [Lj, L0, hj0]
      rw [Matrix.mul_sub, Matrix.sub_mul, hMij_adj]
      dsimp only [Mij]
      rw [hLi, hLj]
      have h1 : L0ᴴ * (L1 * ctx.ω.matrix * L0ᴴ) * L0 = (UA ⊗ₖ UB) * ctx.ω.matrix := by
        calc _ = (L0ᴴ * L1) * ctx.ω.matrix * (L0ᴴ * L0) := by simp only [Matrix.mul_assoc]
          _ = (UA ⊗ₖ UB) * ctx.ω.matrix := by rw [hL0l, Matrix.mul_one, hL0hL1]
      have h2 : L0ᴴ * (L0 * ctx.ω.matrix * L1ᴴ) * L0 = ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) := by
        calc _ = (L0ᴴ * L0) * ctx.ω.matrix * (L1ᴴ * L0) := by simp only [Matrix.mul_assoc]
          _ = ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) := by rw [hL0l, Matrix.one_mul, hL1hL0]
      rw [h1, h2, neg_one_smul, neg_sub]
  have hL0hNL0 : L0ᴴ * (N ⊗ₖ (1 : QMat)) * L0 = N₀ ⊗ₖ (1 : QMat) := by
    simp only [L0, N₀, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, (ctx.hLB_unit 0).1]
  have hConjK0 : (N₀ ⊗ₖ (1 : QMat)) * (L0ᴴ * (Mij - Mijᴴ) * L0) -
      (L0ᴴ * (Mij - Mijᴴ) * L0) * (N₀ ⊗ₖ (1 : QMat)) = 0 := by
    have h0 := congrArg (fun M : PMat => L0ᴴ * M * L0) hCommMij
    dsimp only at h0
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sub, Matrix.sub_mul] at h0
    have hA : L0ᴴ * ((N ⊗ₖ (1 : QMat)) * (Mij - Mijᴴ)) * L0 =
        (N₀ ⊗ₖ (1 : QMat)) * (L0ᴴ * (Mij - Mijᴴ) * L0) := by
      calc _ = (L0ᴴ * (N ⊗ₖ (1 : QMat)) * (L0 * L0ᴴ)) * (Mij - Mijᴴ) * L0 := by
            rw [hL0r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (L0ᴴ * (N ⊗ₖ (1 : QMat)) * L0) * (L0ᴴ * (Mij - Mijᴴ) * L0) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL0hNL0]
    have hB : L0ᴴ * ((Mij - Mijᴴ) * (N ⊗ₖ (1 : QMat))) * L0 =
        (L0ᴴ * (Mij - Mijᴴ) * L0) * (N₀ ⊗ₖ (1 : QMat)) := by
      calc _ = L0ᴴ * (Mij - Mijᴴ) * ((L0 * L0ᴴ) * (N ⊗ₖ (1 : QMat)) * L0) := by
            rw [hL0r, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (L0ᴴ * (Mij - Mijᴴ) * L0) * (L0ᴴ * (N ⊗ₖ (1 : QMat)) * L0) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL0hNL0]
    rw [hA, hB] at h0; exact h0
  rw [hConjMdiff, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub] at hConjK0
  have hSgn_ne : (if i.1 = 0 then (1 : ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hK_N0 : (N₀ ⊗ₖ (1 : QMat)) * (ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) - (UA ⊗ₖ UB) * ctx.ω.matrix) -
      (ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) - (UA ⊗ₖ UB) * ctx.ω.matrix) * (N₀ ⊗ₖ (1 : QMat)) = 0 := by
    have h1 := congrArg ((if i.1 = 0 then (1 : ℂ) else -1)⁻¹ • ·) hConjK0
    dsimp only at h1
    rw [smul_smul, inv_mul_cancel₀ hSgn_ne, one_smul, smul_zero] at h1
    exact h1
  have hK_N : (N ⊗ₖ (1 : QMat)) * (ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) - (UA ⊗ₖ UB) * ctx.ω.matrix) -
      (ctx.ω.matrix * (UAᴴ ⊗ₖ UBᴴ) - (UA ⊗ₖ UB) * ctx.ω.matrix) * (N ⊗ₖ (1 : QMat)) = 0 := by
    rcases hN₀_pm with hEq | hEq
    · simpa only [hEq] using hK_N0
    · rw [hEq] at hK_N0
      have hNeg : (-N) ⊗ₖ (1 : QMat) = -(N ⊗ₖ (1 : QMat)) := by
        ext p q; simp [Matrix.kroneckerMap_apply]
      rw [hNeg, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add] at hK_N0
      have h2 := congrArg Neg.neg hK_N0
      rw [neg_add_rev, neg_neg, neg_zero, add_comm, ← sub_eq_add_neg] at h2
      exact h2
  have hUA_det : UA.det = 1 := relClock_det_one ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim
  have hUB_det : UB.det = 1 := relClock_det_one ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim
  exact o3_coordinate_free_commutator_ne_zero ctx.ω.matrix (reducedA_r3_trace_one ctx.ω) hNe
    N hNtr hNsq hOrth UA hUAl hUA_det hUA_comm UB hUBl hUB_det hUB_nonScalar hK_N

/-- Exact Bob mirror of `eqeq_nonmaxmix_o3_cross_order_gate_false`: when `ρ_B ≠ (1/2) • 1`,
no `O3`-type Bob cross-order `H`-edge gate can belong to `ctx.G` for ANY clock `(LA, LB)`! -/
theorem eqeq_nonmaxmix_o3_cross_order_gate_B_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNe : reducedA_r3 ctx.swap.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0) (hSym : h.H i j = h.H j i)
    (c s : ℝ) (hcs : c * s ≠ 0)
    (N : QMat) (hNherm : N.IsHermitian) (hNtr : N.trace = 0) (hNsq : N * N = 1)
    (hg : localLiftB (o3EdgeGate i j c s N) ∈ ctx.G) : False := by
  have hm : localLiftA (o3EdgeGate i j c s N) ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA (o3EdgeGate i j c s N)) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eqeq_nonmaxmix_o3_cross_order_gate_false ctx.swap (swapMatching ctx h) hNe
    i j hCross hEdge hSym c s hcs N hNherm hNtr hNsq hm

/-! ## Section 4: Honest Cell-1 Marginal-Spectral Dispatcher (`eq_eq_cell1_nonmaxmix_dispatch`) -/

/-- Discharged Cell-1 (`EQEQ_C1_NONMAXMIX_MARGINAL_V2`) structural invariant bundle:
carries the non-maximally-mixed marginal spectral decomposition (on Alice or Bob via `ctx'.swap`),
universal order-splitting letter existence, universal `orderSliceRight` `(U_A ⊗ U_B)`-commutant
invariance, active-site witness, `2 ≤ rest`, and transported `hCompare'`. -/
structure NonMaxMixDischargedInvariants {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' : List (LocalLetter B)) : Prop where
  spectral :
    Nonempty (NonMaxMixSpectral (reducedA_r3 ctx'.ω.matrix)) ∨
    Nonempty (NonMaxMixSpectral (reducedA_r3 ctx'.swap.ω.matrix))
  hasOrderSplittingLetter : ∃ l ∈ wordLetters', IsOrderSplittingLetter l
  orderSliceComm : ∀ (W : Gate B), W ∈ ctx'.G →
    ∀ (X : CMatrix (Bus B) (Bus B)), InQuantumShadowKernel ctx'.ω.matrix ctx'.T X →
      let U_AB : PMat := ((ctx'.LA 0)ᴴ * ctx'.LA 1) ⊗ₖ ((ctx'.LB 0)ᴴ * ctx'.LB 1)
      U_AB * orderSliceRight ctx' W X 1 * U_ABᴴ = orderSliceRight ctx' W X 1
  hasActiveSite :
    (∃ gA : SiteGate B, localLiftA gA ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
    (∃ gB : SiteGate B, localLiftB gB ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gB)
  hasCompare :
    ∃ (K' : PMat) (f : Bus B → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧
      (∀ b, f (0, b) = -f (1, b)) ∧
      (∀ i j, h.H i j ≠ 0 → f i = f j) ∧
      (∃ b d : B, f (0, b) ≠ f (0, d)) ∧
      reachedOrderReflection ctx' * (ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
        K' ⊗ₖ Matrix.diagonal f

/-- Checked Cell-1 (`EQEQ_C1_NONMAXMIX_MARGINAL_V2`) exit disjunction:
discharges any uniform word rigidity exit, `orderSliceRight` commutant violation, max-2 rank-1
shared-fiber collision (Alice or Bob), two-isolated-rank-1 two-offphase-fiber collision (Alice or Bob),
`O3` cross-order `H`-edge gate (Alice or Bob), or `terminal_matching_two_label_exclusion` violation. -/
inductive NonMaxMixExitWitness {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx' : QuantumContext B) (h : EquatorialMatchingContext ctx')
    (wordLetters' temporalLetters' : List (LocalLetter B)) : Prop
  | ofUniformWord (hExit : UniformWordRigidityExit ctx' h wordLetters' temporalLetters')
  | ofOrderSliceCommViol
      (W : Gate B) (hW : W ∈ ctx'.G)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X)
      (hNe :
        let U_AB : PMat := ((ctx'.LA 0)ᴴ * ctx'.LA 1) ⊗ₖ ((ctx'.LB 0)ᴴ * ctx'.LB 1)
        U_AB * orderSliceRight ctx' W X 1 * U_ABᴴ ≠ orderSliceRight ctx' W X 1)
  | ofMax2Rank1CollisionA
      (hNeA : reducedA_r3 ctx'.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
      (g : SiteGate B) (hg : localLiftA g ∈ ctx'.G) (k i₀ i₁ i₂ : Bus B)
      (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
      (hOff01 : h.H i₀ i₁ = 0) (hOff02 : h.H i₀ i₂ = 0) (hOff12 : h.H i₁ i₂ = 0)
      (U₀ U₁ U₂ : QMat) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
      (c₀ c₁ c₂ : ℂ) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
      (hF₀ : siteFiber g k i₀ = c₀ • U₀)
      (hF₁ : siteFiber g k i₁ = c₁ • U₁)
      (hF₂ : siteFiber g k i₂ = c₂ • U₂)
  | ofMax2Rank1CollisionB
      (hNeB : reducedA_r3 ctx'.swap.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
      (g : SiteGate B) (hg : localLiftB g ∈ ctx'.G) (k i₀ i₁ i₂ : Bus B)
      (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
      (hOff01 : h.H i₀ i₁ = 0) (hOff02 : h.H i₀ i₂ = 0) (hOff12 : h.H i₁ i₂ = 0)
      (U₀ U₁ U₂ : QMat) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
      (c₀ c₁ c₂ : ℂ) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
      (hF₀ : siteFiber g k i₀ = c₀ • U₀)
      (hF₁ : siteFiber g k i₁ = c₁ • U₁)
      (hF₂ : siteFiber g k i₂ = c₂ • U₂)
  | ofTwoRank1OffPhaseMixA
      (hNeA : reducedA_r3 ctx'.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
      (g : SiteGate B) (hg : localLiftA g ∈ ctx'.G)
      (i₁ i₂ k l : Bus B) (hi : i₁ ≠ i₂) (hOffIn : h.H i₁ i₂ = 0)
      (hkl : k ≠ l) (hOffOut : h.H k l = 0)
      (U₁ U₂ : QMat) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
      (ck1 cl1 ck2 cl2 : ℂ) (hck1 : ck1 ≠ 0) (hcl1 : cl1 ≠ 0) (hck2 : ck2 ≠ 0)
      (hFk1 : siteFiber g k i₁ = ck1 • U₁) (hFl1 : siteFiber g l i₁ = cl1 • U₁)
      (hFk2 : siteFiber g k i₂ = ck2 • U₂) (hFl2 : siteFiber g l i₂ = cl2 • U₂)
      (hOnly : ∀ m : Bus B, m ≠ i₁ → m ≠ i₂ → siteFiber g k m = 0 ∨ siteFiber g l m = 0)
  | ofTwoRank1OffPhaseMixB
      (hNeB : reducedA_r3 ctx'.swap.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
      (g : SiteGate B) (hg : localLiftB g ∈ ctx'.G)
      (i₁ i₂ k l : Bus B) (hi : i₁ ≠ i₂) (hOffIn : h.H i₁ i₂ = 0)
      (hkl : k ≠ l) (hOffOut : h.H k l = 0)
      (U₁ U₂ : QMat) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
      (ck1 cl1 ck2 cl2 : ℂ) (hck1 : ck1 ≠ 0) (hcl1 : cl1 ≠ 0) (hck2 : ck2 ≠ 0)
      (hFk1 : siteFiber g k i₁ = ck1 • U₁) (hFl1 : siteFiber g l i₁ = cl1 • U₁)
      (hFk2 : siteFiber g k i₂ = ck2 • U₂) (hFl2 : siteFiber g l i₂ = cl2 • U₂)
      (hOnly : ∀ m : Bus B, m ≠ i₁ → m ≠ i₂ → siteFiber g k m = 0 ∨ siteFiber g l m = 0)
  | ofO3GateA
      (hNeA : reducedA_r3 ctx'.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
      (i j : Bus B) (hCross : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0) (hSym : h.H i j = h.H j i)
      (c s : ℝ) (hcs : c * s ≠ 0)
      (N : QMat) (hNherm : N.IsHermitian) (hNtr : N.trace = 0) (hNsq : N * N = 1)
      (hg : localLiftA (o3EdgeGate i j c s N) ∈ ctx'.G)
  | ofO3GateB
      (hNeB : reducedA_r3 ctx'.swap.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat))
      (i j : Bus B) (hCross : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0) (hSym : h.H i j = h.H j i)
      (c s : ℝ) (hcs : c * s ≠ 0)
      (N : QMat) (hNherm : N.IsHermitian) (hNtr : N.trace = 0) (hNsq : N * N = 1)
      (hg : localLiftB (o3EdgeGate i j c s N) ∈ ctx'.G)
  | ofTerminalTwoLabel
      (i j u v : Bus B) (hEdge : h.H j i ≠ 0) (huv : u ≠ v) (hOrd : i.1 = j.1 ∨ u.1 ≠ v.1)
      (hArr : ∀ k, k ≠ u → k ≠ v → ∀ p q : Path, ctx'.T (p, k) (q, i) = 0 ∧ ctx'.T (p, k) (q, j) = 0)

end SixBirdsQGGR.Verdict.EqEqCell1NonMaxMix

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqCell1Close
open EqEqCell1NonMaxMix

open private swapMatching from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal

/-- **HONEST CELL-1 (`EQEQ_C1_NONMAXMIX_MARGINAL_V2`) MARGINAL-SPECTRAL DISPATCHER:**
Matches the exact `hC1` callback signature of frozen `SixBirdsQGGR.Verdict.eq_eq_marginal_2cell_partition`
(ZERO frozen edits!), constructively supplies `NonMaxMixDischargedInvariants`, discharges every
`NonMaxMixExitWitness` (including max-2 rank-1 collisions, rank-2 adjoint exclusions, and universal
coordinate-free `O3` cross-order exclusions), and honestly exposes ONLY the remaining `hCompare'`-coupled
arbitrary-word obligation `hNonMaxMixExit` (FS6 honesty: `O1/O2/O4/O5` single-letter obstructions). -/
theorem eq_eq_cell1_nonmaxmix_dispatch
    (m : ConcreteSemantics.Model)
    (rest : ℕ) [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (ctx : QuantumContext (Fin rest))
    (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
    (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
    (hEqCtx' : EquatorialMatchingContext (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hT : localCircuit wordLetters = ctx.T)
    (hW' : ∀ l ∈ wordLetters.map (localLetterConjAB UA UB),
      l.toMatrix ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G)
    (hD' : ∀ l ∈ temporalLetters.map (localLetterConjAB UA UB),
      l.toMatrix ∈ (ctxConjLocalAB_r3 ctx UA UB hUA hUB).G)
    (hT' : localCircuit (wordLetters.map (localLetterConjAB UA UB)) =
      (ctxConjLocalAB_r3 ctx UA UB hUA hUB).T)
    (hDword' : localCircuit (temporalLetters.map (localLetterConjAB UA UB)) =
      sharedTemporalOp (ctxConjLocalAB_r3 ctx UA UB hUA hUB).LA
        (ctxConjLocalAB_r3 ctx UA UB hUA hUB).LB)
    (hOut :
      partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hPPTBack :
      ∀ ρ : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
        (Classification.partialTranspose (partialTraceRight
          (localCircuit (wordLetters.map (localLetterConjAB UA UB)) *
            ((ctxConjLocalAB_r3 ctx UA UB hUA hUB).ω.matrix ⊗ₖ ρ) *
            (localCircuit (wordLetters.map (localLetterConjAB UA UB)))ᴴ))).PosSemidef →
        (Classification.partialTranspose (partialTraceRight
          (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) *
            (localCircuit wordLetters)ᴴ))).PosSemidef)
    (hActiveSite :
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      (∃ gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
        localLiftA gA ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
      (∃ gB : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
        localLiftB gB ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gB))
    (hComparePack :
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      ∃ (K' : CMatrix Path Path) (f : (Qubit × Fin rest) → ℂ),
        (∀ i, f i = 1 ∨ f i = -1) ∧
        (∀ b, f (0, b) = -f (1, b)) ∧
        (∀ i j, hEqCtx'.H i j ≠ 0 → f i = f j) ∧
        (∃ b d : Fin rest, f (0, b) ≠ f (0, d)) ∧
        reachedOrderReflection ctx' *
          (ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          K' ⊗ₖ Matrix.diagonal f)
    (hC1 : EqEqCell_NonMaxMix_V2 (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
    (hNonMaxMixExit :
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
      let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
      NonMaxMixDischargedInvariants ctx' hEqCtx' wordLetters' →
      NonMaxMixExitWitness ctx' hEqCtx' wordLetters' temporalLetters') :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have _ := hT
  have _ := hOut
  have _ := hPPTBack
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
  let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
  have hSpec :
      Nonempty (NonMaxMixSpectral (reducedA_r3 ctx'.ω.matrix)) ∨
      Nonempty (NonMaxMixSpectral (reducedA_r3 ctx'.swap.ω.matrix)) := by
    rcases hC1 with hA | hB
    · exact Or.inl (eqeq_nonmaxmix_spectral_decomp ctx' hEqCtx' hA)
    · exact Or.inr (eqeq_nonmaxmix_spectral_decomp ctx'.swap (swapMatching ctx' hEqCtx') hB)
  have hInv : NonMaxMixDischargedInvariants ctx' hEqCtx' wordLetters' :=
    { spectral := hSpec
      hasOrderSplittingLetter := exists_order_splitting_letter_of_eqEq_word ctx' hEqCtx' wordLetters' hT'
      orderSliceComm := fun W hW X hX => orderSliceRight_commutes_relClock ctx' W hW X hX
      hasActiveSite := hActiveSite
      hasCompare := hComparePack }
  rcases hNonMaxMixExit hInv with
    hUnif |
    ⟨W, hW, X, hX, hNe⟩ |
    ⟨hNeA, g, hg, k, i₀, i₁, i₂, h01, h02, h12, hOff01, hOff02, hOff12, U₀, U₁, U₂, hU₀, hU₁, hU₂,
      c₀, c₁, c₂, hc₀, hc₁, hc₂, hF₀, hF₁, hF₂⟩ |
    ⟨hNeB, g, hg, k, i₀, i₁, i₂, h01, h02, h12, hOff01, hOff02, hOff12, U₀, U₁, U₂, hU₀, hU₁, hU₂,
      c₀, c₁, c₂, hc₀, hc₁, hc₂, hF₀, hF₁, hF₂⟩ |
    ⟨hNeA, g, hg, i₁, i₂, k, l, hi, hOffIn, hkl, hOffOut, U₁, U₂, hU₁, hU₂, ck1, cl1, ck2, cl2,
      hck1, hcl1, hck2, hFk1, hFl1, hFk2, hFl2, hOnly⟩ |
    ⟨hNeB, g, hg, i₁, i₂, k, l, hi, hOffIn, hkl, hOffOut, U₁, U₂, hU₁, hU₂, ck1, cl1, ck2, cl2,
      hck1, hcl1, hck2, hFk1, hFl1, hFk2, hFl2, hOnly⟩ |
    ⟨hNeA, i, j, hCross, hEdge, hSym, c, s, hcs, N, hNherm, hNtr, hNsq, hg⟩ |
    ⟨hNeB, i, j, hCross, hEdge, hSym, c, s, hcs, N, hNherm, hNtr, hNsq, hg⟩ |
    ⟨i, j, u, v, hEdge, huv, hOrd, hArr⟩
  · exact False.elim (eqeq_uniform_word_rigidity ctx' hEqCtx' wordLetters' temporalLetters'
      hW' hD' hT' hDword' hUnif)
  · exact False.elim (false_of_orderSliceRight_not_commute_relClock ctx' W hW X hX hNe)
  · exact False.elim (eqeq_nonmaxmix_max2_rank1_shared_fiber ctx' hEqCtx' hNeA
      g hg k i₀ i₁ i₂ h01 h02 h12 hOff01 hOff02 hOff12 U₀ U₁ U₂ hU₀ hU₁ hU₂
      c₀ c₁ c₂ hc₀ hc₁ hc₂ hF₀ hF₁ hF₂)
  · have hm : localLiftA g ∈ ctx'.swap.G := by
      change swapWholeMatrix (localLiftA g) ∈ ctx'.G
      rwa [swapWholeMatrix_localLiftA]
    exact False.elim (eqeq_nonmaxmix_max2_rank1_shared_fiber ctx'.swap (swapMatching ctx' hEqCtx') hNeB
      g hm k i₀ i₁ i₂ h01 h02 h12 hOff01 hOff02 hOff12 U₀ U₁ U₂ hU₀ hU₁ hU₂
      c₀ c₁ c₂ hc₀ hc₁ hc₂ hF₀ hF₁ hF₂)
  · exact False.elim (eqeq_nonmaxmix_no_two_rank1_two_offphase_fibers ctx' hEqCtx' hNeA
      g hg i₁ i₂ k l hi hOffIn hkl hOffOut U₁ U₂ hU₁ hU₂ ck1 cl1 ck2 cl2 hck1 hcl1 hck2
      hFk1 hFl1 hFk2 hFl2 hOnly)
  · have hm : localLiftA g ∈ ctx'.swap.G := by
      change swapWholeMatrix (localLiftA g) ∈ ctx'.G
      rwa [swapWholeMatrix_localLiftA]
    exact False.elim (eqeq_nonmaxmix_no_two_rank1_two_offphase_fibers ctx'.swap (swapMatching ctx' hEqCtx') hNeB
      g hm i₁ i₂ k l hi hOffIn hkl hOffOut U₁ U₂ hU₁ hU₂ ck1 cl1 ck2 cl2 hck1 hcl1 hck2
      hFk1 hFl1 hFk2 hFl2 hOnly)
  · exact False.elim (eqeq_nonmaxmix_o3_cross_order_gate_false ctx' hEqCtx' hNeA
      i j hCross hEdge hSym c s hcs N hNherm hNtr hNsq hg)
  · exact False.elim (eqeq_nonmaxmix_o3_cross_order_gate_B_false ctx' hEqCtx' hNeB
      i j hCross hEdge hSym c s hcs N hNherm hNtr hNsq hg)
  · obtain ⟨K', f, _, _, _, _, hCompare'⟩ := hComparePack
    exact False.elim (terminal_matching_two_label_exclusion ctx' hEqCtx' K' f hCompare'
      i j u v hEdge huv hOrd hArr)

end SixBirdsQGGR.Verdict

