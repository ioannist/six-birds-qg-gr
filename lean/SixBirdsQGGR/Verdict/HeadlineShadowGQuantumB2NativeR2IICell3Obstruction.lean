import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinitePartition

/-!
# Cell-3 (`II_C3_NONSCALAR_K_TWO_SIGN_H`) Structural Anatomy and Machine-Checked Exact `ℚ(i)`
Countermodel Refuting All `⟨T, D⟩`-Only Cell-3 Closures (Including `ROUTE-II-REACHED-ORDER-SCHUR`)

**Wave:** `WAVE-20261203B-II-CELL3-NONSCALAR-TWOSIGN-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.II` | **Route:** `ROUTE-II-REACHED-ORDER-SCHUR`
**Frozen Partition:** `II_SPECTRAL_SECTOR_3CELL_V1` (`HeadlineShadowGQuantumB2NativeR2IIFinitePartition.lean`)

Strictly additive thin child module importing ONLY frozen
`HeadlineShadowGQuantumB2NativeR2IIFinitePartition.lean` with ZERO edits to any frozen file
and ZERO extra axioms (`propext`, `Classical.choice`, `Quot.sound` only).

## Mathematical Summary (Arbitrary Finite Nonempty `B` + Exact `Fin 3` Countermodel)

1. **Section 1 — Arbitrary-`|B|` Cell-3 Spectral-Sector Anatomy (`cell3_forced_structure`):**
   For EVERY finite nonempty `B` and EVERY `(ctx : QuantumContext B, d : StrictIIContextData ctx)` in
   `IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d`:
   - Both `+1` and `-1` spectral projections of `d.Ktilde` on `ctx.ω.matrix` are strictly nonzero:
     `((1 + d.Ktilde) * ctx.ω.matrix ≠ 0) ∧ ((1 - d.Ktilde) * ctx.ω.matrix ≠ 0)`.
   - Both sign sectors of `d.H` are nonzero (`sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0`),
     forcing `∃ b₁ b₂ : B, b₁ ≠ b₂` (`|B| ≥ 2`).
   - The exact two-sign balanced kernel element
     `X₀ := (sectorH d.H d.f (-1) * sectorH d.H d.f (-1)).trace • fullSectorH d.H d.f 1 -
            (sectorH d.H d.f 1 * sectorH d.H d.f 1).trace • fullSectorH d.H d.f (-1)`
     is nonzero, lies in `InQuantumShadowKernel ctx.ω.matrix ctx.T`, and is annihilated (matter &
     population) by EVERY `W ∈ ctx.G`.
   - Every cross-sign matrix unit `Matrix.single a b 1` (`d.f a ≠ d.f b`) lies in
     `InQuantumShadowKernel ctx.ω.matrix ctx.T`, hence is annihilated across `ctx.G`.

2. **Section 2 — Machine-Checked Exact `ℚ(i)` Countermodel (`MIRACLE_CELL3_NONSCALAR_TWOSIGN_T`):**
   Constructs an explicit `cell3Ctx : QuantumContext (Fin 3)` and
   `cell3Data : StrictIIContextData cell3Ctx` with separable faithful
   `ω = (1/4)|+_y,+_y⟩⟨+_y,+_y| + (7/20)(|00⟩⟨00|+|11⟩⟨11|) + (1/40)(|01⟩⟨01|+|10⟩⟨10|)`,
   clocks `LA = LB = (Z, X)`, `Ktilde = -Y ⊗ Y` (non-scalar on `ω`), two-sign active
   `H = E_{(0,0),(0,1)} + E_{(0,1),(0,0)} + E_{(1,0),(1,1)} + E_{(1,1),(1,0)}`, and finite abelian
   clocked group `G = ⟨T, D⟩` of order `12` (`T^6 = 1`, `D^2 = 1`, `T * D = D * T`) — proved
   cleanly via exact `4×4` Bell-basis Kronecker blocks `bellBlock` — and proves:
   - `IICell_C3_NONSCALAR_K_TWO_SIGN_H cell3Ctx cell3Data` holds literally!
   - On admitted `f = +1` sector vector `z₀ = Pi.single (0, 0) 1`,
     `terminalMatter cell3Ctx (z₀ z₀ᴴ)` has exact rational partial transpose with integer witness
     `w = (-3, 1, 1, 3)` (`‖w‖² = 20`) giving `wᴴ ρ₀^{PT} w = -7/20` (`Rayleigh = -7/400 < -11/1000`):
     - **`¬ (reachedOrderSchurForm cell3Ctx cell3Data.Ktilde cell3Data.hKh 1 z₀).PosSemidef`**
       (literal `η = 11/1000` Schur form FAILS — exact kill criterion of `ROUTE-II-REACHED-ORDER-SCHUR`!),
     - **`¬ (Classification.partialTranspose (terminalMatter cell3Ctx (z₀ z₀ᴴ))).PosSemidef`** (`¬ IsPPT`),
     - **`(1 / 100 : ℝ) + 1 / 1000 < negativity (Classification.partialTranspose (terminalMatter cell3Ctx (z₀ z₀ᴴ)))`**
       (proved via `7 / 400 ≤ negativity`).
   - **`ii_cell3_no_td_only_close`:** formally refutes EVERY `⟨T, D⟩`-only closure statement on
     `II_C3_NONSCALAR_K_TWO_SIGN_H` (whether `→ False`, `→ IsPPT`, `→ reachedOrderSchurForm.PosSemidef`,
     or `→ negativity ≤ 1/100 + 1/1000`), proving a Row-1 Information Obstruction (`FS13`) on the
     `QuantumContext`-only interface!
   - **`ii_cell3_miracle_killed_by_DA`:** proves that extending `cell3Ctx.G` by the sitewise clock arm
     `DA = sharedTemporalOp cell3Ctx.LA (fun _ => 1)` immediately yields `False` (via
     `(partialTraceRight ((T * DA) * (ω ⊗ E_{(0,0),(1,2)}) * (T * DA)ᴴ)) (0, 1) (0, 0) = 3 / 40 ≠ 0`
     on `E_{(0,0),(1,2)} ∈ Ker_T`), certifying that `LocalLetter` / sitewise clock-arm structure
     resolves the `⟨T, D⟩` obstruction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICell3Obstruction

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIOrbitSep
open HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
open HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose
open HeadlineShadowGQuantumB2NativeR2IITwoSiteNonProductClose
open HeadlineShadowGQuantumB2NativeR2IIFinitePartition
open HeadlineShadowGQuantumB2R3EqEqFibreElim hiding matterBlock

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private physicalSign from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Bus3 := Label (Fin 3)
private abbrev W3 := Whole Bus3

/-! ## Section 1: Arbitrary-`|B|` Cell-3 Spectral-Sector Anatomy -/

section Cell3Anatomy

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Full `BusMat B` embedding of a single `f`-sign sector of `H`:
entries `(i, j)` with `f i = s ∧ f j = s` keep `H i j`, all other entries are `0`. -/
def fullSectorH (H : BusMat B) (f : Label B → ℂ) (s : ℂ) : BusMat B :=
  Matrix.of fun i j => if f i = s ∧ f j = s then H i j else 0

private lemma trace_mul_self_pos_of_herm_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hH : M.IsHermitian) (hNe : M ≠ 0) :
    (M * M).trace ≠ 0 := by
  intro hTr
  apply hNe
  ext i j
  have hSum : (M * M).trace = ∑ a : ι, ∑ b : ι, (Complex.normSq (M a b) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hba : M b a = star (M a b) := by
      have h1 := congrFun (congrFun hH.eq b) a
      simpa [Matrix.conjTranspose_apply] using h1.symm
    rw [hba, Complex.star_def, Complex.mul_conj]
  rw [hSum] at hTr
  have hRe : ∑ a : ι, ∑ b : ι, Complex.normSq (M a b) = 0 := by
    have h0 := congrArg Complex.re hTr
    simpa [Complex.re_sum] using h0
  have hRow : ∑ b : ι, Complex.normSq (M i b) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i)
  have hEnt : Complex.normSq (M i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hRow j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hEnt

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma sectorH_isHermitian (H : BusMat B) (hH : H.IsHermitian) (f : Label B → ℂ) (s : ℂ) :
    (sectorH H f s).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simpa [sectorH, Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j

omit [DecidableEq B] [Nonempty B] in
private lemma trace_H_mul_fullSectorH (H : BusMat B) (f : Label B → ℂ) (s : ℂ) :
    (H * fullSectorH H f s).trace = (sectorH H f s * sectorH H f s).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, fullSectorH, Matrix.of_apply,
    sectorH]
  calc
    ∑ i : Label B, ∑ j : Label B, H i j * (if f j = s ∧ f i = s then H j i else 0)
        = ∑ i : Label B, if f i = s then ∑ j : Label B, if f j = s then H i j * H j i else 0 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : f i = s
          · simp only [hi, and_true, ↓reduceIte]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : f j = s <;> simp [hj]
          · simp only [hi, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    _ = ∑ i : {x : Label B // f x = s}, ∑ j : {x : Label B // f x = s}, H i.1 j.1 * H j.1 i.1 := by
          rw [← Finset.sum_filter]
          symm
          calc
            ∑ i : {x : Label B // f x = s}, ∑ j : {x : Label B // f x = s}, H i.1 j.1 * H j.1 i.1
                = ∑ i : {x : Label B // f x = s}, ∑ j ∈ Finset.univ.filter (fun x : Label B => f x = s),
                    H i.1 j * H j i.1 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  exact (Finset.sum_subtype (Finset.univ.filter fun x : Label B => f x = s)
                    (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
                    (fun j => H i.1 j * H j i.1)).symm
            _ = ∑ i ∈ Finset.univ.filter (fun x : Label B => f x = s),
                  ∑ j ∈ Finset.univ.filter (fun x : Label B => f x = s), H i j * H j i :=
                  (Finset.sum_subtype (Finset.univ.filter fun x : Label B => f x = s)
                    (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
                    (fun i => ∑ j ∈ Finset.univ.filter (fun x : Label B => f x = s), H i j * H j i)).symm
            _ = ∑ i ∈ Finset.univ.filter (fun x : Label B => f x = s),
                  ∑ j : Label B, if f j = s then H i j * H j i else 0 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_filter]

/-- **ARBITRARY-`|B|` CELL-3 STRUCTURAL ANATOMY (`cell3_forced_structure`):**
For EVERY finite nonempty `B` and EVERY `(ctx, d)` in `IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d`:
1. Both `Ktilde` projections on `ω` are strictly nonzero: `(1 + Ktilde) ω ≠ 0 ∧ (1 - Ktilde) ω ≠ 0`.
2. Both `f`-sign sectors of `H` are nonzero, forcing `|B| ≥ 2` (`∃ b₁ b₂ : B, b₁ ≠ b₂`).
3. The balanced two-sign kernel matrix `X₀` is nonzero, lies in `InQuantumShadowKernel`, and is
   annihilated (matter & population) by EVERY `W ∈ ctx.G`.
4. Every cross-sign matrix unit `Matrix.single a b 1` (`d.f a ≠ d.f b`) lies in
   `InQuantumShadowKernel`, hence is annihilated (matter & population) by EVERY `W ∈ ctx.G`. -/
theorem cell3_forced_structure
    (ctx : QuantumContext B) (d : StrictIIContextData ctx)
    (hC3 : IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d) :
    ((1 : Matter) + d.Ktilde) * ctx.ω.matrix ≠ 0 ∧
    ((1 : Matter) - d.Ktilde) * ctx.ω.matrix ≠ 0 ∧
    (∃ b₁ b₂ : B, b₁ ≠ b₂) ∧
    (∃ X₀ : BusMat B,
      X₀ ≠ 0 ∧
      InQuantumShadowKernel ctx.ω.matrix ctx.T X₀ ∧
      (∀ W ∈ ctx.G,
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X₀) * Wᴴ) = 0 ∧
        ∀ r : Label B, (compressedEffect ctx.ω.matrix W r * X₀).trace = 0)) ∧
    (∀ a b : Label B, d.f a ≠ d.f b →
      InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)) ∧
      ∀ W ∈ ctx.G,
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single a b (1 : ℂ)) * Wᴴ) = 0 ∧
        ∀ r : Label B, (compressedEffect ctx.ω.matrix W r * Matrix.single a b (1 : ℂ)).trace = 0) := by
  rcases hC3 with ⟨hNotSc, hPosNe, hNegNe⟩
  have hPplusNe : ((1 : Matter) + d.Ktilde) * ctx.ω.matrix ≠ 0 := by
    intro h0
    apply hNotSc
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [Matrix.add_mul, Matrix.one_mul] at h0
    have hEq : d.Ktilde * ctx.ω.matrix = -ctx.ω.matrix := eq_neg_of_add_eq_zero_right h0
    simpa [neg_one_smul] using hEq
  have hPminusNe : ((1 : Matter) - d.Ktilde) * ctx.ω.matrix ≠ 0 := by
    intro h0
    apply hNotSc
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [Matrix.sub_mul, Matrix.one_mul] at h0
    have hEq : d.Ktilde * ctx.ω.matrix = ctx.ω.matrix := (sub_eq_zero.mp h0).symm
    simpa using hEq
  have hTwoB : ∃ b₁ b₂ : B, b₁ ≠ b₂ := by
    have hEx : ∃ i j : {x : Label B // d.f x = 1}, sectorH d.H d.f 1 i j ≠ 0 := by
      by_contra hAll; push_neg at hAll
      apply hPosNe; ext i j; exact hAll i j
    obtain ⟨⟨⟨qi, bi⟩, hi⟩, ⟨⟨qj, bj⟩, hj⟩, hij⟩ := hEx
    have hNe : (qi, bi) ≠ (qj, bj) := by
      intro hEq
      have h1 : d.H (qi, bi) (qj, bj) = 0 := by rw [hEq]; exact d.hd (qj, bj)
      exact hij h1
    refine ⟨bi, bj, ?_⟩
    intro hB
    subst hB
    have hQ : qi ≠ qj := fun hq => hNe (Prod.ext hq rfl)
    have hOpp : d.f (0, bi) = -d.f (1, bi) := d.hOppBus bi
    fin_cases qi <;> fin_cases qj
    · exact hQ rfl
    · have hi' : d.f (0, bi) = 1 := hi
      have hj' : d.f (1, bi) = 1 := hj
      rw [hi', hj'] at hOpp; norm_num at hOpp
    · have hi' : d.f (1, bi) = 1 := hi
      have hj' : d.f (0, bi) = 1 := hj
      rw [hi', hj'] at hOpp; norm_num at hOpp
    · exact hQ rfl
  -- Balanced two-sign kernel element `X₀`
  let cPos : ℂ := (sectorH d.H d.f 1 * sectorH d.H d.f 1).trace
  let cNeg : ℂ := (sectorH d.H d.f (-1) * sectorH d.H d.f (-1)).trace
  have hcPos : cPos ≠ 0 := trace_mul_self_pos_of_herm_ne_zero (sectorH_isHermitian d.H d.hH d.f 1) hPosNe
  have hcNeg : cNeg ≠ 0 := trace_mul_self_pos_of_herm_ne_zero (sectorH_isHermitian d.H d.hH d.f (-1)) hNegNe
  let X₀ : BusMat B := cNeg • fullSectorH d.H d.f 1 - cPos • fullSectorH d.H d.f (-1)
  have hX0_ne : X₀ ≠ 0 := by
    have hEx : ∃ i j : {x : Label B // d.f x = 1}, sectorH d.H d.f 1 i j ≠ 0 := by
      by_contra hAll; push_neg at hAll; exact hPosNe (by ext i j; exact hAll i j)
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij⟩ := hEx
    intro h0
    have hEnt := congrFun (congrFun h0 i) j
    have h1ne : (1 : ℂ) ≠ -1 := by norm_num
    simp only [X₀, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, fullSectorH,
      Matrix.of_apply, hi, hj, and_self, ↓reduceIte, h1ne, smul_eq_mul, mul_zero, sub_zero] at hEnt
    exact mul_ne_zero hcNeg (by simpa [sectorH] using hij) hEnt
  have hX0_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀ := by
    rw [d.hk X₀]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X₀, Matrix.sub_apply, Matrix.smul_apply, fullSectorH, Matrix.of_apply, d.hd i,
        ite_self, smul_zero, sub_zero]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, trace_H_mul_fullSectorH, trace_H_mul_fullSectorH]
      change cNeg * cPos - cPos * cNeg = 0
      ring
  -- Cross-sign matrix units `Matrix.single a b 1` (`d.f a ≠ d.f b`)
  have hDecouple : ∀ i j : Label B, d.f i ≠ d.f j → d.H i j = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx d.H d.hH d.hk d.f d.hf d.Ktilde d.hKh d.hKsq
      d.hComm d.hCompare
  have hCross : ∀ a b : Label B, d.f a ≠ d.f b →
      InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)) ∧
      ∀ W ∈ ctx.G,
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single a b (1 : ℂ)) * Wᴴ) = 0 ∧
        ∀ r : Label B, (compressedEffect ctx.ω.matrix W r * Matrix.single a b (1 : ℂ)).trace = 0 := by
    intro a b hab
    have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)) := by
      rw [d.hk]
      refine ⟨fun i => ?_, ?_⟩
      · have hne : a ≠ b := fun h => hab (by rw [h])
        by_cases hia : a = i
        · subst hia; simp [Ne.symm hne]
        · simp [hia]
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [and_self, ↓reduceIte, mul_one]
            exact hDecouple b a (Ne.symm hab)
          · intro j _ hja; simp [Ne.symm hja]
          · intro h; exact (h (Finset.mem_univ a)).elim
        · intro i _ hib
          exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hib]
        · intro h; exact (h (Finset.mem_univ b)).elim
    exact ⟨hIn, fun W hW => ctx.hAnn W hW _ hIn⟩
  exact ⟨hPplusNe, hPminusNe, hTwoB, ⟨X₀, hX0_ne, hX0_ker, fun W hW => ctx.hAnn W hW _ hX0_ker⟩, hCross⟩

end Cell3Anatomy

/-! ## Section 2: Machine-Checked Exact `ℚ(i)` Countermodel (`MIRACLE_CELL3_NONSCALAR_TWOSIGN_T`) -/

section Cell3Countermodel

/-! ### 2.1 Pauli matrices, Bell basis units (pure `ℚ(i)`, zero `√2`), and Kronecker block algebra -/

private def c3Z : QMat := Matrix.of ![![1, 0], ![0, -1]]
private def c3X : QMat := Matrix.of ![![0, 1], ![1, 0]]
private def c3Y : QMat := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

private def c3L : Qubit → QMat
  | 0 => c3Z
  | 1 => c3X

private lemma c3L_unit (c : Qubit) : (c3L c)ᴴ * c3L c = 1 ∧ c3L c * (c3L c)ᴴ = 1 := by
  fin_cases c <;> constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [c3L, c3Z, c3X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])

private lemma c3L_sim :
    ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ c3L 1 = U * c3L 0 * Uᴴ := by
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs2 : s2 * s2 = 2 := by
    dsimp only [s2]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs2_ne : s2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs2; norm_num at hs2
  have hs2_star : star s2 = s2 := by simp [s2]
  let U : QMat := s2⁻¹ • Matrix.of ![![1, 1], ![1, -1]]
  have hU_herm : Uᴴ = U := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.conjTranspose_apply, hs2_star]
  have hs2_inv : s2⁻¹ * s2⁻¹ + s2⁻¹ * s2⁻¹ = 1 := by
    field_simp [hs2_ne]
    linear_combination -hs2
  have hUU : U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hs2_inv
    · exact hs2_inv
  refine ⟨U, by rw [hU_herm, hUU], by rw [hU_herm, hUU], ?_⟩
  rw [hU_herm]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [c3L, c3Z, c3X, U, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hs2_inv.symm
  · exact hs2_inv.symm

private lemma c3L_not_prop : ∀ μ : ℂ, c3L 0 ≠ μ • c3L 1 := by
  intro μ hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp [c3L, c3Z, c3X] at h00

-- Unnormalized orthogonal Bell vectors in `Path → ℂ` (norm² = 2, pure `{0, 1, -1}`!)
private def vPhiP : Path → ℂ | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => 1
private def vPhiM : Path → ℂ | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => -1
private def vPsiP : Path → ℂ | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 1 | (1, 1) => 0
private def vPsiM : Path → ℂ | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => -1 | (1, 1) => 0

-- Exact Bell matrix units (pure `ℚ`, entries in `{0, 1/2, -1/2}`!)
private def bPP : Matter := (1 / 2 : ℂ) • Matrix.vecMulVec vPhiP vPhiP
private def bMM : Matter := (1 / 2 : ℂ) • Matrix.vecMulVec vPhiM vPhiM
private def bpp : Matter := (1 / 2 : ℂ) • Matrix.vecMulVec vPsiP vPsiP
private def bmm : Matter := (1 / 2 : ℂ) • Matrix.vecMulVec vPsiM vPsiM
private def bpM : Matter := (1 / 2 : ℂ) • Matrix.vecMulVec vPsiP vPhiM
private def bMp : Matter := (1 / 2 : ℂ) • Matrix.vecMulVec vPhiM vPsiP

private lemma bell_herm :
    bPPᴴ = bPP ∧ bMMᴴ = bMM ∧ bppᴴ = bpp ∧ bmmᴴ = bmm ∧ bpMᴴ = bMp ∧ bMpᴴ = bpM := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext ⟨a1, b1⟩ ⟨a2, b2⟩; fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM,
        Matrix.conjTranspose_apply, Matrix.vecMulVec_apply])

private lemma bell_sum_one : bPP + bMM + bpp + bmm = (1 : Matter) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (simp [bPP, bMM, bpp, bmm, vPhiP, vPhiM, vPsiP, vPsiM, Matrix.vecMulVec_apply]; try norm_num)

private lemma vecMulVec_mul_vecMulVec_c3 (u v w z : Path → ℂ) :
    ((1 / 2 : ℂ) • Matrix.vecMulVec u v) * ((1 / 2 : ℂ) • Matrix.vecMulVec w z) =
      ((1 / 4 : ℂ) * (v ⬝ᵥ w)) • Matrix.vecMulVec u z := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma bell_dots :
    (vPhiP ⬝ᵥ vPhiP = 2 ∧ vPhiP ⬝ᵥ vPhiM = 0 ∧ vPhiP ⬝ᵥ vPsiP = 0 ∧ vPhiP ⬝ᵥ vPsiM = 0) ∧
    (vPhiM ⬝ᵥ vPhiP = 0 ∧ vPhiM ⬝ᵥ vPhiM = 2 ∧ vPhiM ⬝ᵥ vPsiP = 0 ∧ vPhiM ⬝ᵥ vPsiM = 0) ∧
    (vPsiP ⬝ᵥ vPhiP = 0 ∧ vPsiP ⬝ᵥ vPhiM = 0 ∧ vPsiP ⬝ᵥ vPsiP = 2 ∧ vPsiP ⬝ᵥ vPsiM = 0) ∧
    (vPsiM ⬝ᵥ vPhiP = 0 ∧ vPsiM ⬝ᵥ vPhiM = 0 ∧ vPsiM ⬝ᵥ vPsiP = 0 ∧ vPsiM ⬝ᵥ vPsiM = 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, vPhiP, vPhiM, vPsiP, vPsiM]; try norm_num)

private lemma bell_mul_table :
    (bPP * bPP = bPP ∧ bPP * bmm = 0 ∧ bPP * bMM = 0 ∧ bPP * bpp = 0 ∧ bPP * bpM = 0 ∧ bPP * bMp = 0) ∧
    (bmm * bPP = 0 ∧ bmm * bmm = bmm ∧ bmm * bMM = 0 ∧ bmm * bpp = 0 ∧ bmm * bpM = 0 ∧ bmm * bMp = 0) ∧
    (bMM * bPP = 0 ∧ bMM * bmm = 0 ∧ bMM * bMM = bMM ∧ bMM * bpp = 0 ∧ bMM * bpM = 0 ∧ bMM * bMp = bMp) ∧
    (bpp * bPP = 0 ∧ bpp * bmm = 0 ∧ bpp * bMM = 0 ∧ bpp * bpp = bpp ∧ bpp * bpM = bpM ∧ bpp * bMp = 0) ∧
    (bpM * bPP = 0 ∧ bpM * bmm = 0 ∧ bpM * bMM = bpM ∧ bpM * bpp = 0 ∧ bpM * bpM = 0 ∧ bpM * bMp = bpp) ∧
    (bMp * bPP = 0 ∧ bMp * bmm = 0 ∧ bMp * bMM = 0 ∧ bMp * bpp = bMp ∧ bMp * bpM = bMM ∧ bMp * bMp = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (simp only [bPP, bMM, bpp, bmm, bpM, bMp, vecMulVec_mul_vecMulVec_c3,
      bell_dots.1.1, bell_dots.1.2.1, bell_dots.1.2.2.1, bell_dots.1.2.2.2,
      bell_dots.2.1.1, bell_dots.2.1.2.1, bell_dots.2.1.2.2.1, bell_dots.2.1.2.2.2,
      bell_dots.2.2.1.1, bell_dots.2.2.1.2.1, bell_dots.2.2.1.2.2.1, bell_dots.2.2.1.2.2.2,
      bell_dots.2.2.2.1, bell_dots.2.2.2.2.1, bell_dots.2.2.2.2.2.1, bell_dots.2.2.2.2.2.2,
      mul_zero, zero_smul]; try norm_num)

private lemma bell_traces :
    bPP.trace = 1 ∧ bMM.trace = 1 ∧ bpp.trace = 1 ∧ bmm.trace = 1 ∧
    bpM.trace = 0 ∧ bMp.trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM, Matrix.vecMulVec_apply]; try norm_num)

/-- 6-term Bell-basis Kronecker block gate `bPP⊗A + bmm⊗B + bMM⊗C + bpp⊗D + bpM⊗E + bMp⊗F`. -/
private def bellBlock (A B C D E F : BusMat (Fin 3)) : Gate (Fin 3) :=
  bPP ⊗ₖ A + bmm ⊗ₖ B + bMM ⊗ₖ C + bpp ⊗ₖ D + bpM ⊗ₖ E + bMp ⊗ₖ F

private lemma kronecker_mul_kronecker {M₁ M₂ : Matter} {N₁ N₂ : BusMat (Fin 3)} :
    (M₁ ⊗ₖ N₁) * (M₂ ⊗ₖ N₂) = (M₁ * M₂) ⊗ₖ (N₁ * N₂) := by
  simpa using (Matrix.mul_kronecker_mul M₁ M₂ N₁ N₂).symm

private lemma kronecker_conjTranspose_c3 (M : Matter) (N : BusMat (Fin 3)) :
    (M ⊗ₖ N)ᴴ = Mᴴ ⊗ₖ Nᴴ := by
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

private lemma bellBlock_one : bellBlock 1 1 1 1 0 0 = (1 : Gate (Fin 3)) := by
  unfold bellBlock
  simp only [Matrix.kronecker_zero, add_zero]
  rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker]
  have hS : bPP + bmm + bMM + bpp = (1 : Matter) := by
    rw [← bell_sum_one]; abel
  rw [hS]
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  by_cases hp : p1 = p2 <;> by_cases hr : r1 = r2 <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hp, hr, Prod.ext_iff]

private lemma bellBlock_conjTranspose (A B C D E F : BusMat (Fin 3)) :
    (bellBlock A B C D E F)ᴴ = bellBlock Aᴴ Bᴴ Cᴴ Dᴴ Fᴴ Eᴴ := by
  unfold bellBlock
  simp only [Matrix.conjTranspose_add, kronecker_conjTranspose_c3,
    bell_herm.1, bell_herm.2.1, bell_herm.2.2.1, bell_herm.2.2.2.1,
    bell_herm.2.2.2.2.1, bell_herm.2.2.2.2.2]
  abel

private lemma bellBlock_mul (A₁ B₁ C₁ D₁ E₁ F₁ A₂ B₂ C₂ D₂ E₂ F₂ : BusMat (Fin 3)) :
    bellBlock A₁ B₁ C₁ D₁ E₁ F₁ * bellBlock A₂ B₂ C₂ D₂ E₂ F₂ =
      bellBlock (A₁ * A₂) (B₁ * B₂)
        (C₁ * C₂ + F₁ * E₂) (D₁ * D₂ + E₁ * F₂)
        (D₁ * E₂ + E₁ * C₂) (C₁ * F₂ + F₁ * D₂) := by
  unfold bellBlock
  simp only [Matrix.add_mul, Matrix.mul_add, kronecker_mul_kronecker,
    bell_mul_table.1.1, bell_mul_table.1.2.1, bell_mul_table.1.2.2.1,
    bell_mul_table.1.2.2.2.1, bell_mul_table.1.2.2.2.2.1, bell_mul_table.1.2.2.2.2.2,
    bell_mul_table.2.1.1, bell_mul_table.2.1.2.1, bell_mul_table.2.1.2.2.1,
    bell_mul_table.2.1.2.2.2.1, bell_mul_table.2.1.2.2.2.2.1, bell_mul_table.2.1.2.2.2.2.2,
    bell_mul_table.2.2.1.1, bell_mul_table.2.2.1.2.1, bell_mul_table.2.2.1.2.2.1,
    bell_mul_table.2.2.1.2.2.2.1, bell_mul_table.2.2.1.2.2.2.2.1, bell_mul_table.2.2.1.2.2.2.2.2,
    bell_mul_table.2.2.2.1.1, bell_mul_table.2.2.2.1.2.1, bell_mul_table.2.2.2.1.2.2.1,
    bell_mul_table.2.2.2.1.2.2.2.1, bell_mul_table.2.2.2.1.2.2.2.2.1, bell_mul_table.2.2.2.1.2.2.2.2.2,
    bell_mul_table.2.2.2.2.1.1, bell_mul_table.2.2.2.2.1.2.1, bell_mul_table.2.2.2.2.1.2.2.1,
    bell_mul_table.2.2.2.2.1.2.2.2.1, bell_mul_table.2.2.2.2.1.2.2.2.2.1, bell_mul_table.2.2.2.2.1.2.2.2.2.2,
    bell_mul_table.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.2.1,
    bell_mul_table.2.2.2.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.2.2.2.2,
    Matrix.zero_kronecker, Matrix.kronecker_add, add_zero, zero_add]
  abel

private lemma partialTraceRight_add_c3 (M N : Gate (Fin 3)) :
    partialTraceRight (M + N) = partialTraceRight M + partialTraceRight N := by
  ext p q; simp [partialTraceRight, Finset.sum_add_distrib]

private lemma partialTraceRight_kronecker_c3 (M : Matter) (N : BusMat (Fin 3)) :
    partialTraceRight (M ⊗ₖ N) = N.trace • M := by
  ext p q
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma partialTraceRight_bellBlock (A B C D E F : BusMat (Fin 3)) :
    partialTraceRight (bellBlock A B C D E F) =
      A.trace • bPP + B.trace • bmm + C.trace • bMM + D.trace • bpp + E.trace • bpM + F.trace • bMp := by
  unfold bellBlock
  simp only [partialTraceRight_add_c3, partialTraceRight_kronecker_c3]

/-! ### 2.2 Separable Faithful Matter State `c3Omega` & Clock Guards -/

private def vYp : Qubit → ℂ | 0 => 1 | 1 => Complex.I
private def vQ0 : Qubit → ℂ | 0 => 1 | 1 => 0
private def vQ1 : Qubit → ℂ | 0 => 0 | 1 => 1

private def c3OmegaMat : Matter :=
  (7 / 20 : ℂ) • bPP + (1 / 40 : ℂ) • bmm +
  (19 / 40 : ℂ) • bMM + (3 / 20 : ℂ) • bpp +
  (Complex.I / 8) • bpM + (-(Complex.I / 8)) • bMp

private lemma c3OmegaMat_eq_sep_sum :
    c3OmegaMat =
      (1 / 4 : ℂ) • (((1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp)) ⊗ₖ
                      ((1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp))) +
      (7 / 20 : ℂ) • (Matrix.vecMulVec vQ0 (star vQ0) ⊗ₖ Matrix.vecMulVec vQ0 (star vQ0)) +
      (7 / 20 : ℂ) • (Matrix.vecMulVec vQ1 (star vQ1) ⊗ₖ Matrix.vecMulVec vQ1 (star vQ1)) +
      (1 / 40 : ℂ) • (Matrix.vecMulVec vQ0 (star vQ0) ⊗ₖ Matrix.vecMulVec vQ1 (star vQ1)) +
      (1 / 40 : ℂ) • (Matrix.vecMulVec vQ1 (star vQ1) ⊗ₖ Matrix.vecMulVec vQ0 (star vQ0)) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (simp [c3OmegaMat, bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM,
      vYp, vQ0, vQ1, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply];
      ring_nf; try rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; norm_num)

private lemma c3OmegaMat_posSemidef : c3OmegaMat.PosSemidef := by
  have hRank1 (v : Path → ℂ) : (Matrix.vecMulVec v (star v)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext p q; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
    have hEq : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) =
        star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hEq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.le_def.mpr ⟨sq_nonneg _, rfl⟩
  have hKronVec (u v : Qubit → ℂ) :
      Matrix.vecMulVec u (star u) ⊗ₖ Matrix.vecMulVec v (star v) =
      Matrix.vecMulVec (fun p : Path => u p.1 * v p.2) (star (fun p : Path => u p.1 * v p.2)) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, star_mul']
    ring
  have hSmulNN {c : ℂ} (hc : (0 : ℂ) ≤ c) {M : Matter} (hM : M.PosSemidef) : (c • M).PosSemidef :=
    hM.smul hc
  rw [c3OmegaMat_eq_sep_sum]
  have h1 : ((1 / 4 : ℂ) • (((1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp)) ⊗ₖ
      ((1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp)))).PosSemidef := by
    have hEq : (1 / 4 : ℂ) • (((1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp)) ⊗ₖ
        ((1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp))) =
        (1 / 16 : ℂ) • Matrix.vecMulVec (fun p : Path => vYp p.1 * vYp p.2)
          (star (fun p : Path => vYp p.1 * vYp p.2)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, star_mul']; ring
    rw [hEq]
    exact hSmulNN (Complex.le_def.mpr ⟨by norm_num, by simp⟩) (hRank1 _)
  have h2 : ((7 / 20 : ℂ) • (Matrix.vecMulVec vQ0 (star vQ0) ⊗ₖ Matrix.vecMulVec vQ0 (star vQ0))).PosSemidef := by
    rw [hKronVec]; exact hSmulNN (Complex.le_def.mpr ⟨by norm_num, by simp⟩) (hRank1 _)
  have h3 : ((7 / 20 : ℂ) • (Matrix.vecMulVec vQ1 (star vQ1) ⊗ₖ Matrix.vecMulVec vQ1 (star vQ1))).PosSemidef := by
    rw [hKronVec]; exact hSmulNN (Complex.le_def.mpr ⟨by norm_num, by simp⟩) (hRank1 _)
  have h4 : ((1 / 40 : ℂ) • (Matrix.vecMulVec vQ0 (star vQ0) ⊗ₖ Matrix.vecMulVec vQ1 (star vQ1))).PosSemidef := by
    rw [hKronVec]; exact hSmulNN (Complex.le_def.mpr ⟨by norm_num, by simp⟩) (hRank1 _)
  have h5 : ((1 / 40 : ℂ) • (Matrix.vecMulVec vQ1 (star vQ1) ⊗ₖ Matrix.vecMulVec vQ0 (star vQ0))).PosSemidef := by
    rw [hKronVec]; exact hSmulNN (Complex.le_def.mpr ⟨by norm_num, by simp⟩) (hRank1 _)
  exact (((h1.add h2).add h3).add h4).add h5

private lemma c3OmegaMat_trace : c3OmegaMat.trace = 1 := by
  simp only [c3OmegaMat, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    bell_traces.1, bell_traces.2.1, bell_traces.2.2.1, bell_traces.2.2.2.1,
    bell_traces.2.2.2.2.1, bell_traces.2.2.2.2.2]
  norm_num

private def c3Omega : Density Path :=
  ⟨c3OmegaMat, c3OmegaMat_posSemidef, c3OmegaMat_trace⟩

private lemma c3Omega_sep : Classification.SeparableMatrix c3Omega.matrix := by
  let p : Fin 5 → ℝ
    | ⟨0, _⟩ => 1 / 4
    | ⟨1, _⟩ => 7 / 20
    | ⟨2, _⟩ => 7 / 20
    | ⟨3, _⟩ => 1 / 40
    | ⟨4, _⟩ => 1 / 40
  have hQ_psd (v : Qubit → ℂ) : (Matrix.vecMulVec v (star v)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
    have hEq : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) =
        star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.le_def.mpr ⟨sq_nonneg _, rfl⟩
  have hYp_psd : ((1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp)).PosSemidef :=
    (hQ_psd vYp).smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
  let dYp : Density Qubit :=
    ⟨(1 / 2 : ℂ) • Matrix.vecMulVec vYp (star vYp), hYp_psd, by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, vYp, Matrix.vecMulVec_apply]
      norm_num⟩
  let d0 : Density Qubit :=
    ⟨Matrix.vecMulVec vQ0 (star vQ0), hQ_psd vQ0, by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, vQ0, Matrix.vecMulVec_apply]⟩
  let d1 : Density Qubit :=
    ⟨Matrix.vecMulVec vQ1 (star vQ1), hQ_psd vQ1, by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, vQ1, Matrix.vecMulVec_apply]⟩
  let α : Fin 5 → Density Qubit
    | ⟨0, _⟩ => dYp | ⟨1, _⟩ => d0 | ⟨2, _⟩ => d1 | ⟨3, _⟩ => d0 | ⟨4, _⟩ => d1
  let β : Fin 5 → Density Qubit
    | ⟨0, _⟩ => dYp | ⟨1, _⟩ => d0 | ⟨2, _⟩ => d1 | ⟨3, _⟩ => d1 | ⟨4, _⟩ => d0
  refine ⟨5, p, α, β, fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [p] <;> norm_num
  · simp [Fin.sum_univ_five, p]; norm_num
  · change c3OmegaMat = _
    rw [c3OmegaMat_eq_sep_sum, Fin.sum_univ_five]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [p, α, β, dYp, d0, d1, Complex.real_smul]

/-- Same-ray vector for `(c3Z, c3X)` MUST be an eigenvector of `c3Y`, hence its projector commutes
with `c3Y`! -/
private lemma same_ray_ZX_commutes_Y (u : Qubit → ℂ) (μ : ℂ) (h : c3Z *ᵥ u = μ • (c3X *ᵥ u)) :
    c3Y * Matrix.vecMulVec u (star u) = Matrix.vecMulVec u (star u) * c3Y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [c3Z, c3X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hu0 : u 0 = μ * u 1 := by linear_combination h0
  have hu1 : -u 1 = μ * u 0 := by linear_combination h1
  have hμsq : (μ ^ 2 + 1) * u 1 = 0 := by
    have hEq : μ * (μ * u 1) = -u 1 := by rw [← hu0]; exact hu1.symm
    linear_combination hEq
  rcases mul_eq_zero.mp hμsq with hμ | hu1z
  · have hμ_cases : μ = Complex.I ∨ μ = -Complex.I := by
      have hFac : (μ - Complex.I) * (μ + Complex.I) = 0 := by
        linear_combination hμ - Complex.I_sq
      rcases mul_eq_zero.mp hFac with hA | hB
      · exact Or.inl (sub_eq_zero.mp hA)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hB)
    rcases hμ_cases with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        (simp [c3Y, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, hu0];
         first
           | ring1
           | linear_combination -(u 1 * (starRingEnd ℂ) (u 1) * Complex.I) * Complex.I_sq))
  · have hu0z : u 0 = 0 := by rw [hu0, hu1z, mul_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [c3Y, Matrix.mul_apply, Matrix.vecMulVec_apply, hu0z, hu1z]

private lemma c3_not_same_ray_A :
    ∀ (u : Qubit → Qubit → ℂ) (τ : Qubit → QMat),
      (∀ i, (τ i).PosSemidef) →
      c3Omega.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i →
      (∀ i, ∃ μ : ℂ, (c3L 0).mulVec (u i) = μ • (c3L 1).mulVec (u i)) → False := by
  intro u τ _ hω hSame
  have hComm : (c3Y ⊗ₖ (1 : QMat)) * c3Omega.matrix = c3Omega.matrix * (c3Y ⊗ₖ (1 : QMat)) := by
    rw [hω, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [Matrix.one_mul, Matrix.mul_one, same_ray_ZX_commutes_Y (u i) μ hμ]
  have hEnt := congrFun (congrFun hComm (0, 0)) (1, 0)
  simp [c3Omega, c3OmegaMat, c3Y, bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hEnt
  ring_nf at hEnt
  have hIm := congrArg Complex.im hEnt
  norm_num at hIm

private lemma c3_not_same_ray_B :
    ∀ (σ : Qubit → QMat) (v : Qubit → Qubit → ℂ),
      (∀ i, (σ i).PosSemidef) →
      c3Omega.matrix = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) →
      (∀ i, ∃ μ : ℂ, (c3L 0).mulVec (v i) = μ • (c3L 1).mulVec (v i)) → False := by
  intro σ v _ hω hSame
  have hComm : ((1 : QMat) ⊗ₖ c3Y) * c3Omega.matrix = c3Omega.matrix * ((1 : QMat) ⊗ₖ c3Y) := by
    rw [hω, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [Matrix.one_mul, Matrix.mul_one, same_ray_ZX_commutes_Y (v i) μ hμ]
  have hEnt := congrFun (congrFun hComm (0, 0)) (0, 1)
  simp [c3Omega, c3OmegaMat, c3Y, bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hEnt
  ring_nf at hEnt
  have hIm := congrArg Complex.im hEnt
  norm_num at hIm

/-! ### 2.3 Bus `6×6` Operators, Finite Group `G = ⟨T, D⟩` (Order 12), and Exact `hAnn` -/

-- Bus indexing: `(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)`
private abbrev ZBus3 := Matrix Bus3 Bus3 ℤ

private def zLift : ZBus3 →+* BusMat (Fin 3) := RingHom.mapMatrix (Int.castRingHom ℂ)

private lemma zLift_apply (M : ZBus3) (i j : Bus3) : zLift M i j = (M i j : ℂ) := rfl

private lemma zLift_conjTranspose (M : ZBus3) : (zLift M)ᴴ = zLift Mᵀ := by
  ext i j; simp [zLift_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma zLift_eq_of_eq {M N : ZBus3} (h : ∀ i j : Bus3, M i j = N i j) :
    zLift M = zLift N := by
  ext i j; simp [zLift_apply, h i j]

private lemma zLift_smul_int (k : ℤ) (M : ZBus3) : zLift (k • M) = (k : ℂ) • zLift M := by
  ext i j; simp only [zLift_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

private lemma neg_kronecker' {α β γ δ : Type*} (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply]

private lemma kronecker_neg' {α β γ δ : Type*} (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply]

private def zF : Bus3 → ℤ
  | (0, ⟨0, _⟩) => 1
  | (0, ⟨1, _⟩) => 1
  | (0, ⟨2, _⟩) => -1
  | (1, ⟨0, _⟩) => -1
  | (1, ⟨1, _⟩) => -1
  | (1, ⟨2, _⟩) => 1

private def c3F : Bus3 → ℂ := fun i => (zF i : ℂ)

private lemma c3F_pm (i : Bus3) : c3F i = 1 ∨ c3F i = -1 := by
  rcases i with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c3F, zF]

private lemma c3F_opp (b : Fin 3) : c3F (0, b) = -c3F (1, b) := by
  fin_cases b <;> simp [c3F, zF]

private def zZOrd : ZBus3 := Matrix.diagonal fun i : Bus3 => if i.1 = 0 then (1 : ℤ) else -1
private def zP25 : ZBus3 := Matrix.diagonal fun i : Bus3 => if i.2 = 2 then (1 : ℤ) else 0
private def zP2m5 : ZBus3 := Matrix.diagonal fun i : Bus3 => if i = (0, 2) then (1 : ℤ) else if i = (1, 2) then -1 else 0
private def zP01 : ZBus3 := Matrix.diagonal fun i : Bus3 => if i.1 = 0 ∧ i.2 ≠ 2 then (1 : ℤ) else 0
private def zP34 : ZBus3 := Matrix.diagonal fun i : Bus3 => if i.1 = 1 ∧ i.2 ≠ 2 then (1 : ℤ) else 0

-- Scaled by 5 (`5 * UPP` has exact integer entries `{3, 4, -3, 5, 0}`!)
private def zUPP5 : ZBus3 := Matrix.of fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then 3
  else if i = (0, 0) ∧ j = (0, 1) then 4
  else if i = (0, 1) ∧ j = (0, 0) then 4
  else if i = (0, 1) ∧ j = (0, 1) then -3
  else if i = (0, 2) ∧ j = (1, 2) then 5
  else if i = (1, 2) ∧ j = (0, 2) then 5
  else if i = (1, 0) ∧ j = (1, 0) then 3
  else if i = (1, 0) ∧ j = (1, 1) then 4
  else if i = (1, 1) ∧ j = (1, 0) then 4
  else if i = (1, 1) ∧ j = (1, 1) then -3
  else 0

private def zUMM3 : ZBus3 := Matrix.of fun i j =>
  if (i = (0, 2) ∧ j = (0, 0)) ∨ (i = (1, 2) ∧ j = (0, 2)) ∨ (i = (0, 0) ∧ j = (1, 2)) ∨
     (i = (0, 1) ∧ j = (0, 1)) ∨ (i = (1, 0) ∧ j = (1, 0)) ∨ (i = (1, 1) ∧ j = (1, 1))
  then 1 else 0

private def zUMM3Sq : ZBus3 := Matrix.of fun i j =>
  if (i = (0, 0) ∧ j = (0, 2)) ∨ (i = (0, 2) ∧ j = (1, 2)) ∨ (i = (1, 2) ∧ j = (0, 0)) ∨
     (i = (0, 1) ∧ j = (0, 1)) ∨ (i = (1, 0) ∧ j = (1, 0)) ∨ (i = (1, 1) ∧ j = (1, 1))
  then 1 else 0

-- Scaled by 25 (`25 * UH10`, `25 * UH01` have exact integer entries `{7, 24, -7, 0}`!)
private def zUH10_25 : ZBus3 := Matrix.of fun i j =>
  if i = (1, 0) ∧ j = (0, 0) then 7
  else if i = (1, 0) ∧ j = (0, 1) then 24
  else if i = (1, 1) ∧ j = (0, 0) then 24
  else if i = (1, 1) ∧ j = (0, 1) then -7
  else 0

private def zUH01_25 : ZBus3 := Matrix.of fun i j =>
  if i = (0, 0) ∧ j = (1, 0) then 7
  else if i = (0, 0) ∧ j = (1, 1) then 24
  else if i = (0, 1) ∧ j = (1, 0) then 24
  else if i = (0, 1) ∧ j = (1, 1) then -7
  else 0

private def c3ZOrd : BusMat (Fin 3) := zLift zZOrd
private def c3P25 : BusMat (Fin 3) := zLift zP25
private def c3P2m5 : BusMat (Fin 3) := zLift zP2m5
private def c3P01 : BusMat (Fin 3) := zLift zP01
private def c3P34 : BusMat (Fin 3) := zLift zP34
private def c3UPP : BusMat (Fin 3) := (1 / 5 : ℂ) • zLift zUPP5
private def c3UMM3 : BusMat (Fin 3) := zLift zUMM3
private def c3UMM3Sq : BusMat (Fin 3) := zLift zUMM3Sq
private def c3UH10 : BusMat (Fin 3) := (1 / 25 : ℂ) • zLift zUH10_25
private def c3UH01 : BusMat (Fin 3) := (1 / 25 : ℂ) • zLift zUH01_25

private lemma c3ZOrd_eq_diag : c3ZOrd = Matrix.diagonal (fun i : Bus3 => physicalSign i.1) := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [c3ZOrd, zZOrd, zLift_apply, physicalSign]

private lemma c3P25_eq_diag : c3P25 = Matrix.diagonal (fun i : Bus3 => if i.2 = 2 then (1 : ℂ) else 0) := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  by_cases h : (q1, b1) = (q2, b2)
  · cases h; by_cases hb : b1 = 2 <;> simp [c3P25, zP25, zLift_apply, hb]
  · simp [c3P25, zP25, zLift_apply, h]

private lemma c3P2m5_eq_diag :
    c3P2m5 = Matrix.diagonal (fun i : Bus3 => if i = (0, 2) then (1 : ℂ) else if i = (1, 2) then -1 else 0) := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases h0 : i = (0, 2)
    · simp [c3P2m5, zP2m5, zLift_apply, h0]
    · by_cases h1 : i = (1, 2) <;> simp [c3P2m5, zP2m5, zLift_apply, h0, h1]
  · simp [c3P2m5, zP2m5, zLift_apply, h]

private lemma c3P01_eq_diag : c3P01 = Matrix.diagonal (fun i : Bus3 => if i.1 = 0 ∧ i.2 ≠ 2 then (1 : ℂ) else 0) := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases hc : i.1 = 0 ∧ i.2 ≠ 2 <;> simp [c3P01, zP01, zLift_apply, hc]
  · simp [c3P01, zP01, zLift_apply, h]

private lemma c3P34_eq_diag : c3P34 = Matrix.diagonal (fun i : Bus3 => if i.1 = 1 ∧ i.2 ≠ 2 then (1 : ℂ) else 0) := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases hc : i.1 = 1 ∧ i.2 ≠ 2 <;> simp [c3P34, zP34, zLift_apply, hc]
  · simp [c3P34, zP34, zLift_apply, h]

-- Bus `6×6` algebraic identities proved in milliseconds via pure kernel `decide` over `ℤ` (ZERO extra axioms!)
private lemma bus3_adj :
    c3UPPᴴ = c3UPP ∧ c3UMM3ᴴ = c3UMM3Sq ∧ c3UMM3Sqᴴ = c3UMM3 ∧
    c3P25ᴴ = c3P25 ∧ c3P2m5ᴴ = c3P2m5 ∧ c3ZOrdᴴ = c3ZOrd ∧
    c3UH10ᴴ = c3UH01 ∧ c3UH01ᴴ = c3UH10 := by
  have hS5 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
  have hS25 : star (1 / 25 : ℂ) = (1 / 25 : ℂ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c3UPP, Matrix.conjTranspose_smul, hS5, zLift_conjTranspose]; exact congrArg _ (zLift_eq_of_eq (by decide))
  · rw [c3UMM3, c3UMM3Sq, zLift_conjTranspose]; exact zLift_eq_of_eq (by decide)
  · rw [c3UMM3Sq, c3UMM3, zLift_conjTranspose]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, zLift_conjTranspose]; exact zLift_eq_of_eq (by decide)
  · rw [c3P2m5, zLift_conjTranspose]; exact zLift_eq_of_eq (by decide)
  · rw [c3ZOrd, zLift_conjTranspose]; exact zLift_eq_of_eq (by decide)
  · rw [c3UH10, c3UH01, Matrix.conjTranspose_smul, hS25, zLift_conjTranspose]; exact congrArg _ (zLift_eq_of_eq (by decide))
  · rw [c3UH01, c3UH10, Matrix.conjTranspose_smul, hS25, zLift_conjTranspose]; exact congrArg _ (zLift_eq_of_eq (by decide))

private lemma bus3_mul_PP : c3UPP * c3UPP = 1 := by
  rw [c3UPP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
  have hZ : zLift (zUPP5 * zUPP5) = zLift ((25 : ℤ) • (1 : ZBus3)) := zLift_eq_of_eq (by decide)
  rw [hZ, zLift_smul_int, map_one, smul_smul]; norm_num

private lemma bus3_mul_MM3 :
    c3UMM3 * c3UMM3 = c3UMM3Sq ∧ c3UMM3 * c3UMM3Sq = 1 ∧ c3UMM3Sq * c3UMM3 = 1 ∧
    c3UMM3Sq * c3UMM3Sq = c3UMM3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [c3UMM3, c3UMM3Sq, ← map_mul, ← map_one zLift]; exact zLift_eq_of_eq (by decide))

private lemma bus3_mul_H :
    c3P25 * c3P25 = c3P25 ∧ c3P25 * c3P2m5 = c3P2m5 ∧ c3P2m5 * c3P25 = c3P2m5 ∧
    c3P2m5 * c3P2m5 = c3P25 ∧ c3ZOrd * c3ZOrd = 1 ∧
    c3P25 * c3ZOrd = c3P2m5 ∧ c3ZOrd * c3P25 = c3P2m5 ∧
    c3P2m5 * c3ZOrd = c3P25 ∧ c3ZOrd * c3P2m5 = c3P25 ∧
    c3P25 * c3UH10 = 0 ∧ c3UH10 * c3P25 = 0 ∧ c3P25 * c3UH01 = 0 ∧ c3UH01 * c3P25 = 0 ∧
    c3P2m5 * c3UH10 = 0 ∧ c3UH10 * c3P2m5 = 0 ∧ c3P2m5 * c3UH01 = 0 ∧ c3UH01 * c3P2m5 = 0 ∧
    c3ZOrd * c3UH10 = -c3UH10 ∧ c3UH10 * c3ZOrd = c3UH10 ∧
    c3ZOrd * c3UH01 = c3UH01 ∧ c3UH01 * c3ZOrd = -c3UH01 ∧
    c3UH10 * c3UH10 = 0 ∧ c3UH01 * c3UH01 = 0 ∧
    c3UH10 * c3UH01 = c3P34 ∧ c3UH01 * c3UH10 = c3P01 ∧
    c3P25 + c3P01 + c3P34 = 1 ∧ c3P2m5 + c3P01 - c3P34 = c3ZOrd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c3P25, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3P2m5, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3P2m5, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3P2m5, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3ZOrd, ← map_mul, ← map_one zLift]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3ZOrd, c3P2m5, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3ZOrd, c3P2m5, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3ZOrd, c3P2m5, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3ZOrd, c3P2m5, ← map_mul]; exact zLift_eq_of_eq (by decide)
  · rw [c3P25, c3UH10, Matrix.mul_smul, ← map_mul]; have h := zLift_eq_of_eq (M := zP25 * zUH10_25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3P25, c3UH10, Matrix.smul_mul, ← map_mul]; have h := zLift_eq_of_eq (M := zUH10_25 * zP25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3P25, c3UH01, Matrix.mul_smul, ← map_mul]; have h := zLift_eq_of_eq (M := zP25 * zUH01_25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3P25, c3UH01, Matrix.smul_mul, ← map_mul]; have h := zLift_eq_of_eq (M := zUH01_25 * zP25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3P2m5, c3UH10, Matrix.mul_smul, ← map_mul]; have h := zLift_eq_of_eq (M := zP2m5 * zUH10_25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3P2m5, c3UH10, Matrix.smul_mul, ← map_mul]; have h := zLift_eq_of_eq (M := zUH10_25 * zP2m5) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3P2m5, c3UH01, Matrix.mul_smul, ← map_mul]; have h := zLift_eq_of_eq (M := zP2m5 * zUH01_25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3P2m5, c3UH01, Matrix.smul_mul, ← map_mul]; have h := zLift_eq_of_eq (M := zUH01_25 * zP2m5) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3ZOrd, c3UH10, Matrix.mul_smul, ← map_mul, ← smul_neg, ← map_neg]; exact congrArg _ (zLift_eq_of_eq (by decide))
  · rw [c3ZOrd, c3UH10, Matrix.smul_mul, ← map_mul]; exact congrArg _ (zLift_eq_of_eq (by decide))
  · rw [c3ZOrd, c3UH01, Matrix.mul_smul, ← map_mul]; exact congrArg _ (zLift_eq_of_eq (by decide))
  · rw [c3ZOrd, c3UH01, Matrix.smul_mul, ← map_mul, ← smul_neg, ← map_neg]; exact congrArg _ (zLift_eq_of_eq (by decide))
  · rw [c3UH10, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]; have h := zLift_eq_of_eq (M := zUH10_25 * zUH10_25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3UH01, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]; have h := zLift_eq_of_eq (M := zUH01_25 * zUH01_25) (N := 0) (by decide); rw [h, map_zero, smul_zero]
  · rw [c3UH10, c3UH01, c3P34, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have h := zLift_eq_of_eq (M := zUH10_25 * zUH01_25) (N := (625 : ℤ) • zP34) (by decide)
    rw [h, zLift_smul_int, smul_smul]; norm_num
  · rw [c3UH10, c3UH01, c3P01, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have h := zLift_eq_of_eq (M := zUH01_25 * zUH10_25) (N := (625 : ℤ) • zP01) (by decide)
    rw [h, zLift_smul_int, smul_smul]; norm_num
  · rw [c3P25, c3P01, c3P34, ← map_add, ← map_add, ← map_one zLift]; exact zLift_eq_of_eq (by decide)
  · rw [c3P2m5, c3P01, c3P34, c3ZOrd, ← map_add, ← map_sub]; exact zLift_eq_of_eq (by decide)

private def c3T : Gate (Fin 3) :=
  bellBlock c3UPP c3UMM3 c3P25 c3P25 (c3UH10 + Complex.I • c3UH01) ((-Complex.I) • c3UH10 + c3UH01)

private def c3D : Gate (Fin 3) :=
  sharedTemporalOp (B := Fin 3) c3L c3L

private lemma c3D_eq_bellBlock : c3D = bellBlock 1 (-1) c3ZOrd (-c3ZOrd) 0 0 := by
  have hZZ : c3Z ⊗ₖ c3Z = bPP + bMM - bpp - bmm := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [c3Z, bPP, bMM, bpp, bmm, vPhiP, vPhiM, vPsiP, vPsiM,
        Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]; try norm_num)
  have hXX : c3X ⊗ₖ c3X = bPP + bpp - bMM - bmm := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [c3X, bPP, bMM, bpp, bmm, vPhiP, vPhiM, vPsiP, vPsiM,
        Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]; try norm_num)
  have hOadd : orderProj (B := Fin 3) 0 + orderProj (B := Fin 3) 1 = 1 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj]
  have hOsub : orderProj (B := Fin 3) 0 - orderProj (B := Fin 3) 1 = c3ZOrd := by
    rw [c3ZOrd_eq_diag]
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, physicalSign]
  unfold c3D sharedTemporalOp bellBlock
  rw [Fin.sum_univ_two]
  change (c3Z ⊗ₖ c3Z) ⊗ₖ orderProj (B := Fin 3) 0 + (c3X ⊗ₖ c3X) ⊗ₖ orderProj (B := Fin 3) 1 = _
  rw [hZZ, hXX, ← hOadd, ← hOsub]
  simp only [sub_eq_add_neg, Matrix.add_kronecker, neg_kronecker',
    Matrix.kronecker_add, kronecker_neg', Matrix.kronecker_zero, add_zero]
  abel

private def c3UMM3Pow : Fin 3 → BusMat (Fin 3)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => c3UMM3
  | ⟨2, _⟩ => c3UMM3Sq

private lemma c3UMM3Pow_mul (a b : Fin 3) :
    c3UMM3Pow a * c3UMM3Pow b = c3UMM3Pow (a + b) := by
  fin_cases a <;> fin_cases b <;>
    simp [c3UMM3Pow, bus3_mul_MM3.1, bus3_mul_MM3.2.1, bus3_mul_MM3.2.2.1, bus3_mul_MM3.2.2.2]

private lemma c3UMM3Pow_adj (a : Fin 3) : (c3UMM3Pow a)ᴴ = c3UMM3Pow (-a) := by
  fin_cases a <;> simp [c3UMM3Pow, bus3_adj.2.1, bus3_adj.2.2.1]

/-- Closed-form 12-element finite abelian group `G = ⟨c3T, c3D⟩` indexed by `(k : Fin 2, r : Fin 3, j : Fin 2)`
corresponding to `c3T^(k + 2*?) * c3D^j` (since `ℤ/6ℤ ≃ ℤ/2ℤ × ℤ/3ℤ`!). -/
private def c3Elem (p : Fin 2) (r : Fin 3) (j : Fin 2) : Gate (Fin 3) :=
  let Bmm : BusMat (Fin 3) := if j = 0 then c3UMM3Pow r else -c3UMM3Pow r
  match p, j with
  | 0, 0 => bellBlock 1 Bmm 1 1 0 0
  | 0, 1 => bellBlock 1 Bmm c3ZOrd (-c3ZOrd) 0 0
  | 1, 0 => bellBlock c3UPP Bmm c3P25 c3P25 (c3UH10 + Complex.I • c3UH01) ((-Complex.I) • c3UH10 + c3UH01)
  | 1, 1 => bellBlock c3UPP Bmm c3P2m5 (-c3P2m5) (c3UH10 - Complex.I • c3UH01) (Complex.I • c3UH10 + c3UH01)

private lemma c3Elem_zero : c3Elem 0 0 0 = (1 : Gate (Fin 3)) := by
  simp [c3Elem, c3UMM3Pow, bellBlock_one]

private lemma c3Elem_T : c3Elem 1 1 0 = c3T := by
  simp [c3Elem, c3UMM3Pow, c3T]

private lemma c3Elem_D : c3Elem 0 0 1 = c3D := by
  simp [c3Elem, c3UMM3Pow, c3D_eq_bellBlock]

private lemma c3Elem_conjTranspose (p : Fin 2) (r : Fin 3) (j : Fin 2) :
    (c3Elem p r j)ᴴ = c3Elem p (-r) j := by
  fin_cases p <;> fin_cases j
  · simp [c3Elem, bellBlock_conjTranspose, c3UMM3Pow_adj]
  · simp [c3Elem, bellBlock_conjTranspose, c3UMM3Pow_adj, bus3_adj.2.2.2.2.2.1]
  · simp only [c3Elem, bellBlock_conjTranspose, c3UMM3Pow_adj, Fin.zero_eta, ↓reduceIte,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.1, bus3_adj.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.1, bus3_adj.2.2.2.2.2.2.2, Complex.star_def, map_neg, Complex.conj_I,
      neg_neg]
    congr 1 <;> abel
  · simp only [c3Elem, bellBlock_conjTranspose, Fin.mk_one,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, bus3_adj.1, bus3_adj.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.1, bus3_adj.2.2.2.2.2.2.2, Complex.star_def, Complex.conj_I]
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, Matrix.conjTranspose_neg, c3UMM3Pow_adj]
    congr 1
    · rw [neg_smul, sub_eq_add_neg]; abel
    · rw [neg_smul, sub_neg_eq_add]; abel

private lemma c3Elem_mul (p₁ : Fin 2) (r₁ : Fin 3) (j₁ : Fin 2)
    (p₂ : Fin 2) (r₂ : Fin 3) (j₂ : Fin 2) :
    c3Elem p₁ r₁ j₁ * c3Elem p₂ r₂ j₂ = c3Elem (p₁ + p₂) (r₁ + r₂) (j₁ + j₂) := by
  have hS1 : (c3UH10 + Complex.I • c3UH01) * ((-Complex.I) • c3UH10 + c3UH01) = c3P34 + c3P01 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI2, one_smul, add_comm]
  have hS2 : ((-Complex.I) • c3UH10 + c3UH01) * (c3UH10 + Complex.I • c3UH01) = c3P01 + c3P34 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI2, one_smul]
  have hS3 : (c3UH10 - Complex.I • c3UH01) * (Complex.I • c3UH10 + c3UH01) = c3P34 + c3P01 := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, sub_zero, zero_sub, smul_neg]
    rw [Complex.I_mul_I, neg_one_smul, neg_neg, add_comm]
  have hS4 : (Complex.I • c3UH10 + c3UH01) * (c3UH10 - Complex.I • c3UH01) = c3P01 + c3P34 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  have hS5 : (c3UH10 + Complex.I • c3UH01) * (Complex.I • c3UH10 + c3UH01) = c3P34 - c3P01 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    rw [Complex.I_mul_I, neg_one_smul, sub_eq_add_neg, add_comm]
  have hS6 : ((-Complex.I) • c3UH10 + c3UH01) * (c3UH10 - Complex.I • c3UH01) = c3P01 - c3P34 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI2, one_smul]
  have hS7 : (c3UH10 - Complex.I • c3UH01) * ((-Complex.I) • c3UH10 + c3UH01) = c3P34 - c3P01 := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, sub_zero, zero_sub, smul_neg]
    have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI2, one_smul, sub_eq_add_neg, add_comm]
  have hS8 : (Complex.I • c3UH10 + c3UH01) * (c3UH10 + Complex.I • c3UH01) = c3P01 - c3P34 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    rw [Complex.I_mul_I, neg_one_smul]; abel
  have hSum1 : c3P25 + (c3P01 + c3P34) = 1 := by
    rw [← bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; abel
  have hSum1' : c3P25 + (c3P34 + c3P01) = 1 := by rw [add_comm c3P34 c3P01, hSum1]
  have hSumZ : c3P2m5 + (c3P01 - c3P34) = c3ZOrd := by
    rw [← bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; abel
  have hSumNegZ : -c3P2m5 + (c3P34 - c3P01) = -c3ZOrd := by
    rw [← hSumZ]; abel
  have hZ1 : c3ZOrd * (c3UH10 + Complex.I • c3UH01) = -(c3UH10 - Complex.I • c3UH01) := by
    rw [Matrix.mul_add, Matrix.mul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; abel
  have hZ2 : (-c3ZOrd) * ((-Complex.I) • c3UH10 + c3UH01) = -(Complex.I • c3UH10 + c3UH01) := by
    rw [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_neg, neg_smul, neg_neg]
  have hZ3 : c3ZOrd * (c3UH10 - Complex.I • c3UH01) = -(c3UH10 + Complex.I • c3UH01) := by
    rw [Matrix.mul_sub, Matrix.mul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; abel
  have hZ4 : (-c3ZOrd) * (Complex.I • c3UH10 + c3UH01) = -((-Complex.I) • c3UH10 + c3UH01) := by
    rw [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_neg, neg_smul]
  have hZ5 : (c3UH10 + Complex.I • c3UH01) * (-c3ZOrd) = -(c3UH10 - Complex.I • c3UH01) := by
    rw [Matrix.mul_neg, Matrix.add_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_neg]; abel
  have hZ6 : ((-Complex.I) • c3UH10 + c3UH01) * c3ZOrd = -(Complex.I • c3UH10 + c3UH01) := by
    rw [Matrix.add_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, neg_smul]; abel
  have hZ7 : (c3UH10 - Complex.I • c3UH01) * (-c3ZOrd) = -(c3UH10 + Complex.I • c3UH01) := by
    rw [Matrix.mul_neg, Matrix.sub_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_neg]; abel
  have hZ8 : (Complex.I • c3UH10 + c3UH01) * c3ZOrd = -((-Complex.I) • c3UH10 + c3UH01) := by
    rw [Matrix.add_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, neg_smul]; abel
  have hP0a : c3P25 * (c3UH10 + Complex.I • c3UH01) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hP0b : c3P25 * ((-Complex.I) • c3UH10 + c3UH01) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hP0c : c3P25 * (c3UH10 - Complex.I • c3UH01) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, sub_zero]
  have hP0d : c3P25 * (Complex.I • c3UH10 + c3UH01) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hP0e : (c3UH10 + Complex.I • c3UH01) * c3P25 = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hP0f : ((-Complex.I) • c3UH10 + c3UH01) * c3P25 = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hP0g : (c3UH10 - Complex.I • c3UH01) * c3P25 = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, sub_zero]
  have hP0h : (Complex.I • c3UH10 + c3UH01) * c3P25 = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hPm0a : c3P2m5 * (c3UH10 + Complex.I • c3UH01) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hPm0b : c3P2m5 * ((-Complex.I) • c3UH10 + c3UH01) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hPm0c : c3P2m5 * (c3UH10 - Complex.I • c3UH01) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, sub_zero]
  have hPm0d : c3P2m5 * (Complex.I • c3UH10 + c3UH01) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hPm0e : (c3UH10 + Complex.I • c3UH01) * c3P2m5 = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hPm0f : ((-Complex.I) • c3UH10 + c3UH01) * c3P2m5 = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hPm0g : (c3UH10 - Complex.I • c3UH01) * c3P2m5 = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, sub_zero]
  have hPm0h : (Complex.I • c3UH10 + c3UH01) * c3P2m5 = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, smul_zero, add_zero]
  have hZ1' : (-c3ZOrd) * (c3UH10 + Complex.I • c3UH01) = c3UH10 - Complex.I • c3UH01 := by
    rw [Matrix.neg_mul, hZ1, neg_neg]
  have hZ2' : c3ZOrd * ((-Complex.I) • c3UH10 + c3UH01) = Complex.I • c3UH10 + c3UH01 := by
    have := congrArg Neg.neg hZ2; simpa only [Matrix.neg_mul, neg_neg] using this
  have hZ3' : (-c3ZOrd) * (c3UH10 - Complex.I • c3UH01) = c3UH10 + Complex.I • c3UH01 := by
    rw [Matrix.neg_mul, hZ3, neg_neg]
  have hZ4' : c3ZOrd * (Complex.I • c3UH10 + c3UH01) = (-Complex.I) • c3UH10 + c3UH01 := by
    have := congrArg Neg.neg hZ4; simpa only [Matrix.neg_mul, neg_neg] using this
  have hZ5' : (c3UH10 + Complex.I • c3UH01) * c3ZOrd = c3UH10 - Complex.I • c3UH01 := by
    have := congrArg Neg.neg hZ5; simpa only [Matrix.mul_neg, neg_neg] using this
  have hZ6' : ((-Complex.I) • c3UH10 + c3UH01) * (-c3ZOrd) = Complex.I • c3UH10 + c3UH01 := by
    rw [Matrix.mul_neg, hZ6, neg_neg]
  have hZ7' : (c3UH10 - Complex.I • c3UH01) * c3ZOrd = c3UH10 + Complex.I • c3UH01 := by
    have := congrArg Neg.neg hZ7; simpa only [Matrix.mul_neg, neg_neg] using this
  have hZ8' : (Complex.I • c3UH10 + c3UH01) * (-c3ZOrd) = (-Complex.I) • c3UH10 + c3UH01 := by
    rw [Matrix.mul_neg, hZ8, neg_neg]
  have hZ2'' : c3ZOrd * (-(Complex.I • c3UH10) + c3UH01) = Complex.I • c3UH10 + c3UH01 := by
    simpa only [neg_smul] using hZ2'
  have hZ6'' : (-(Complex.I • c3UH10) + c3UH01) * (-c3ZOrd) = Complex.I • c3UH10 + c3UH01 := by
    simpa only [neg_smul] using hZ6'
  have hS1' : (c3UH10 + Complex.I • c3UH01) * (-(Complex.I • c3UH10) + c3UH01) = c3P34 + c3P01 := by
    simpa only [neg_smul] using hS1
  have hS2' : (-(Complex.I • c3UH10) + c3UH01) * (c3UH10 + Complex.I • c3UH01) = c3P01 + c3P34 := by
    simpa only [neg_smul] using hS2
  have hS6' : (-(Complex.I • c3UH10) + c3UH01) * (c3UH10 - Complex.I • c3UH01) = c3P01 - c3P34 := by
    simpa only [neg_smul] using hS6
  have hS7' : (c3UH10 - Complex.I • c3UH01) * (-(Complex.I • c3UH10) + c3UH01) = c3P34 - c3P01 := by
    simpa only [neg_smul] using hS7
  have hP0b' : c3P25 * (-(Complex.I • c3UH10) + c3UH01) = 0 := by simpa only [neg_smul] using hP0b
  have hP0f' : (-(Complex.I • c3UH10) + c3UH01) * c3P25 = 0 := by simpa only [neg_smul] using hP0f
  have hPm0b' : c3P2m5 * (-(Complex.I • c3UH10) + c3UH01) = 0 := by simpa only [neg_smul] using hPm0b
  have hPm0f' : (-(Complex.I • c3UH10) + c3UH01) * c3P2m5 = 0 := by simpa only [neg_smul] using hPm0f
  have hZ4'' : c3ZOrd * (Complex.I • c3UH10 + c3UH01) = -(Complex.I • c3UH10) + c3UH01 := by
    simpa only [neg_smul] using hZ4'
  have hZ8'' : (Complex.I • c3UH10 + c3UH01) * (-c3ZOrd) = -(Complex.I • c3UH10) + c3UH01 := by
    simpa only [neg_smul] using hZ8'
  fin_cases p₁ <;> fin_cases j₁ <;> fin_cases p₂ <;> fin_cases j₂ <;>
    simp [c3Elem, bellBlock_mul, c3UMM3Pow_mul, bus3_mul_PP,
      bus3_mul_H.1, bus3_mul_H.2.1, bus3_mul_H.2.2.1, bus3_mul_H.2.2.2.1,
      bus3_mul_H.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.1,
      hS1', hS2', hS3, hS4, hS5, hS6', hS7', hS8, hSum1, hSum1', hSumZ, hSumNegZ,
      hZ1', hZ2'', hZ3', hZ4'', hZ5', hZ6'', hZ7', hZ8'',
      hP0a, hP0b', hP0c, hP0d, hP0e, hP0f', hP0g, hP0h,
      hPm0a, hPm0b', hPm0c, hPm0d, hPm0e, hPm0f', hPm0g, hPm0h]

private lemma c3Elem_unitary (p : Fin 2) (r : Fin 3) (j : Fin 2) :
    (c3Elem p r j)ᴴ * c3Elem p r j = 1 ∧ c3Elem p r j * (c3Elem p r j)ᴴ = 1 := by
  have hp : p + p = 0 := by fin_cases p <;> rfl
  have hj : j + j = 0 := by fin_cases j <;> rfl
  refine ⟨?_, ?_⟩
  · rw [c3Elem_conjTranspose, c3Elem_mul, hp, neg_add_cancel, hj, c3Elem_zero]
  · rw [c3Elem_conjTranspose, c3Elem_mul, hp, add_neg_cancel, hj, c3Elem_zero]

private def c3G : Set (Gate (Fin 3)) :=
  { W | ∃ (p : Fin 2) (r : Fin 3) (j : Fin 2), W = c3Elem p r j }

/-! ### 2.4 Reached Comparison `Tᴴ (1 ⊗ Z_ord) T (ω ⊗ 1) = (Ktilde ω) ⊗ diag(f)` & Kernel `H` -/

private def c3Ktilde : Matter := -(c3Y ⊗ₖ c3Y)

private lemma c3Ktilde_eq_bell : c3Ktilde = bPP + bmm - bMM - bpp := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (simp [c3Ktilde, c3Y, bPP, bMM, bpp, bmm, vPhiP, vPhiM, vPsiP, vPsiM,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]; try norm_num)

private lemma c3Ktilde_props :
    c3Ktilde.IsHermitian ∧ c3Ktilde * c3Ktilde = 1 ∧ Commute c3Ktilde c3Omega.matrix := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, c3Ktilde_eq_bell]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      bell_herm.1, bell_herm.2.1, bell_herm.2.2.1, bell_herm.2.2.2.1]
  · rw [c3Ktilde_eq_bell]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      bell_mul_table.1.1, bell_mul_table.1.2.1, bell_mul_table.1.2.2.1, bell_mul_table.1.2.2.2.1,
      bell_mul_table.2.1.1, bell_mul_table.2.1.2.1, bell_mul_table.2.1.2.2.1, bell_mul_table.2.1.2.2.2.1,
      bell_mul_table.2.2.1.1, bell_mul_table.2.2.1.2.1, bell_mul_table.2.2.1.2.2.1, bell_mul_table.2.2.1.2.2.2.1,
      bell_mul_table.2.2.2.1.1, bell_mul_table.2.2.2.1.2.1, bell_mul_table.2.2.2.1.2.2.1, bell_mul_table.2.2.2.1.2.2.2.1,
      add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
    rw [← bell_sum_one]; abel
  · change c3Ktilde * c3OmegaMat = c3OmegaMat * c3Ktilde
    rw [c3Ktilde_eq_bell, c3OmegaMat]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul,
      bell_mul_table.1.1, bell_mul_table.1.2.1, bell_mul_table.1.2.2.1,
      bell_mul_table.1.2.2.2.1, bell_mul_table.1.2.2.2.2.1, bell_mul_table.1.2.2.2.2.2,
      bell_mul_table.2.1.1, bell_mul_table.2.1.2.1, bell_mul_table.2.1.2.2.1,
      bell_mul_table.2.1.2.2.2.1, bell_mul_table.2.1.2.2.2.2.1, bell_mul_table.2.1.2.2.2.2.2,
      bell_mul_table.2.2.1.1, bell_mul_table.2.2.1.2.1, bell_mul_table.2.2.1.2.2.1,
      bell_mul_table.2.2.1.2.2.2.1, bell_mul_table.2.2.1.2.2.2.2.1, bell_mul_table.2.2.1.2.2.2.2.2,
      bell_mul_table.2.2.2.1.1, bell_mul_table.2.2.2.1.2.1, bell_mul_table.2.2.2.1.2.2.1,
      bell_mul_table.2.2.2.1.2.2.2.1, bell_mul_table.2.2.2.1.2.2.2.2.1, bell_mul_table.2.2.2.1.2.2.2.2.2,
      bell_mul_table.2.2.2.2.1.1, bell_mul_table.2.2.2.2.1.2.1, bell_mul_table.2.2.2.2.1.2.2.1,
      bell_mul_table.2.2.2.2.1.2.2.2.1,
      bell_mul_table.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.2.1,
      bell_mul_table.2.2.2.2.2.2.2.2.1,
      smul_zero, smul_neg, add_zero, zero_add, sub_zero, zero_sub]
    abel

private lemma c3T_reached_comparison :
    c3Tᴴ * ((1 : Matter) ⊗ₖ c3ZOrd) * c3T = c3Ktilde ⊗ₖ Matrix.diagonal c3F := by
  have h1Z : ((1 : Matter) ⊗ₖ c3ZOrd) = bellBlock c3ZOrd c3ZOrd c3ZOrd c3ZOrd 0 0 := by
    unfold bellBlock
    simp only [Matrix.kronecker_zero, add_zero]
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker]
    have hS : bPP + bmm + bMM + bpp = (1 : Matter) := by rw [← bell_sum_one]; abel
    rw [hS]
  have hDiagF : Matrix.diagonal c3F = zLift (Matrix.diagonal zF) := by
    ext i j; by_cases h : i = j <;> simp [c3F, zLift_apply, h]
  have hBusZ :
      c3UPP * c3ZOrd * c3UPP = Matrix.diagonal c3F ∧
      c3UMM3Sq * c3ZOrd * c3UMM3 = Matrix.diagonal c3F ∧
      c3P25 * c3ZOrd * c3P25 + (c3P34 - c3P01) = -Matrix.diagonal c3F := by
    rw [hDiagF]
    refine ⟨?_, ?_, ?_⟩
    · rw [c3UPP, c3ZOrd, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← map_mul, ← map_mul]
      have h := zLift_eq_of_eq (M := zUPP5 * zZOrd * zUPP5) (N := (25 : ℤ) • Matrix.diagonal zF) (by decide)
      rw [h, zLift_smul_int, smul_smul]; norm_num
    · rw [c3UMM3Sq, c3ZOrd, c3UMM3, ← map_mul, ← map_mul]
      exact zLift_eq_of_eq (by decide)
    · rw [c3P25, c3ZOrd, c3P34, c3P01, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← map_neg]
      exact zLift_eq_of_eq (by decide)
  have hKF : c3Ktilde ⊗ₖ Matrix.diagonal c3F =
      bellBlock (Matrix.diagonal c3F) (Matrix.diagonal c3F)
        (-Matrix.diagonal c3F) (-Matrix.diagonal c3F) 0 0 := by
    rw [c3Ktilde_eq_bell]; unfold bellBlock
    simp only [sub_eq_add_neg, Matrix.add_kronecker, neg_kronecker',
      kronecker_neg', Matrix.kronecker_zero, add_zero]
  have hA1 : (c3UH10 + Complex.I • c3UH01)ᴴ * c3ZOrd * (c3UH10 + Complex.I • c3UH01) = c3P34 - c3P01 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Complex.star_def, Complex.conj_I]
    simp only [Matrix.add_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Matrix.mul_add, Matrix.mul_smul, smul_smul, Matrix.neg_mul, neg_smul, smul_neg,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add, neg_zero]
    rw [Complex.I_mul_I, neg_one_smul, neg_neg]; abel
  have hA2 : ((-Complex.I) • c3UH10 + c3UH01)ᴴ * c3ZOrd * ((-Complex.I) • c3UH10 + c3UH01) = c3P34 - c3P01 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    simp only [Matrix.add_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Matrix.mul_add, Matrix.mul_smul, smul_smul, Matrix.neg_mul, Matrix.mul_neg, neg_smul, smul_neg,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add, neg_zero]
    rw [Complex.I_mul_I, neg_one_smul, neg_neg]; abel
  have hP0z1 : c3P25 * c3ZOrd * (c3UH10 + Complex.I • c3UH01) = 0 := by
    rw [bus3_mul_H.2.2.2.2.2.1, Matrix.mul_add, Matrix.mul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero]
  have hP0z2 : c3P25 * c3ZOrd * ((-Complex.I) • c3UH10 + c3UH01) = 0 := by
    rw [bus3_mul_H.2.2.2.2.2.1, Matrix.mul_add, Matrix.mul_smul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero]
  have hP0z3 : (c3UH10 + Complex.I • c3UH01)ᴴ * c3ZOrd * c3P25 = 0 := by
    rw [Matrix.mul_assoc, bus3_mul_H.2.2.2.2.2.2.1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      bus3_adj.2.2.2.2.2.2.1, bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero]
  have hP0z4 : ((-Complex.I) • c3UH10 + c3UH01)ᴴ * c3ZOrd * c3P25 = 0 := by
    rw [Matrix.mul_assoc, bus3_mul_H.2.2.2.2.2.2.1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      bus3_adj.2.2.2.2.2.2.1, bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul, Matrix.smul_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero]
  rw [hKF, h1Z, c3T, bellBlock_conjTranspose, bellBlock_mul, bellBlock_mul]
  simp only [bus3_adj.1, bus3_adj.2.1, bus3_adj.2.2.2.1,
    Matrix.mul_zero, add_zero, zero_add,
    hBusZ.1, hBusZ.2.1, hA1, hA2, hP0z1, hP0z2, hP0z3, hP0z4, hBusZ.2.2]

private def c3H : BusMat (Fin 3) :=
  Matrix.single (0, 0) (0, 1) (1 : ℂ) + Matrix.single (0, 1) (0, 0) (1 : ℂ) +
  Matrix.single (1, 0) (1, 1) (1 : ℂ) + Matrix.single (1, 1) (1, 0) (1 : ℂ)

private lemma c3H_props : c3H.IsHermitian ∧ (∀ i : Bus3, c3H i i = 0) ∧ c3H ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c3H]
  · intro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c3H]
  · intro h0
    have hE := congrFun (congrFun h0 (0, 0)) (0, 1)
    simp [c3H] at hE

/-- Exact Kronecker formula for `compressedEffect c3OmegaMat (bellBlock A B C D E F) r`! -/
private lemma compressedEffect_bellBlock_c3Omega (A B C D E F : BusMat (Fin 3)) (r : Bus3) :
    let Pr : BusMat (Fin 3) := Matrix.single r r (1 : ℂ)
    compressedEffect c3OmegaMat (bellBlock A B C D E F) r =
      (7 / 20 : ℂ) • (Aᴴ * Pr * A) +
      (1 / 40 : ℂ) • (Bᴴ * Pr * B) +
      (19 / 40 : ℂ) • (Cᴴ * Pr * C + Eᴴ * Pr * E) +
      (3 / 20 : ℂ) • (Dᴴ * Pr * D + Fᴴ * Pr * F) +
      (Complex.I / 8) • (Cᴴ * Pr * F + Eᴴ * Pr * D) +
      (-(Complex.I / 8)) • (Fᴴ * Pr * C + Dᴴ * Pr * E) := by
  intro Pr
  -- Note `(compressedEffect ω W r) a b = ∑ p q, ω p q * (Wᴴ * (1 ⊗ Pr) * W) (q, a) (p, b)`
  -- = `Tr_Matter( (ω ⊗ 1) * (Wᴴ * (1 ⊗ Pr) * W) )_{b, a}`? Check exact entrywise duality:
  -- For ANY `M ⊗ N`: `∑ p q, ω p q * (M ⊗ N) (q, a) (p, b) = (ω * M).trace * N a b`!!
  have h1Pr : ((1 : Matter) ⊗ₖ Pr) = bellBlock Pr Pr Pr Pr 0 0 := by
    unfold bellBlock
    simp only [Matrix.kronecker_zero, add_zero]
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker]
    have hS : bPP + bmm + bMM + bpp = (1 : Matter) := by rw [← bell_sum_one]; abel
    rw [hS]
  have hProd :
      (bellBlock A B C D E F)ᴴ * ((1 : Matter) ⊗ₖ Pr) * bellBlock A B C D E F =
      bellBlock (Aᴴ * Pr * A) (Bᴴ * Pr * B)
        (Cᴴ * Pr * C + Eᴴ * Pr * E) (Dᴴ * Pr * D + Fᴴ * Pr * F)
        (Dᴴ * Pr * E + Fᴴ * Pr * C) (Cᴴ * Pr * F + Eᴴ * Pr * D) := by
    rw [h1Pr, bellBlock_conjTranspose, bellBlock_mul, bellBlock_mul]
    simp only [Matrix.mul_zero, add_zero, zero_add]
  have hTrOmega :
      (c3OmegaMat * bPP).trace = 7 / 20 ∧
      (c3OmegaMat * bmm).trace = 1 / 40 ∧
      (c3OmegaMat * bMM).trace = 19 / 40 ∧
      (c3OmegaMat * bpp).trace = 3 / 20 ∧
      (c3OmegaMat * bpM).trace = -(Complex.I / 8) ∧
      (c3OmegaMat * bMp).trace = Complex.I / 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [c3OmegaMat, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul,
        bell_mul_table.1.1, bell_mul_table.1.2.1, bell_mul_table.1.2.2.1,
        bell_mul_table.1.2.2.2.1, bell_mul_table.1.2.2.2.2.1, bell_mul_table.1.2.2.2.2.2,
        bell_mul_table.2.1.1, bell_mul_table.2.1.2.1, bell_mul_table.2.1.2.2.1,
        bell_mul_table.2.1.2.2.2.1, bell_mul_table.2.1.2.2.2.2.1, bell_mul_table.2.1.2.2.2.2.2,
        bell_mul_table.2.2.1.1, bell_mul_table.2.2.1.2.1, bell_mul_table.2.2.1.2.2.1,
        bell_mul_table.2.2.1.2.2.2.1, bell_mul_table.2.2.1.2.2.2.2.1, bell_mul_table.2.2.1.2.2.2.2.2,
        bell_mul_table.2.2.2.1.1, bell_mul_table.2.2.2.1.2.1, bell_mul_table.2.2.2.1.2.2.1,
        bell_mul_table.2.2.2.1.2.2.2.1, bell_mul_table.2.2.2.1.2.2.2.2.1, bell_mul_table.2.2.2.1.2.2.2.2.2,
        bell_mul_table.2.2.2.2.1.1, bell_mul_table.2.2.2.2.1.2.1, bell_mul_table.2.2.2.2.1.2.2.1,
        bell_mul_table.2.2.2.2.1.2.2.2.1, bell_mul_table.2.2.2.2.1.2.2.2.2.1, bell_mul_table.2.2.2.2.1.2.2.2.2.2,
        bell_mul_table.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.2.1,
        bell_mul_table.2.2.2.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.2.2.2.1, bell_mul_table.2.2.2.2.2.2.2.2.2.2,
        Matrix.trace_zero, bell_traces.1, bell_traces.2.1, bell_traces.2.2.1, bell_traces.2.2.2.1,
        bell_traces.2.2.2.2.1, bell_traces.2.2.2.2.2]; ring)
  have hKronSum (M : Matter) (N : BusMat (Fin 3)) (a b : Bus3) :
      (∑ p : Path, ∑ q : Path, c3OmegaMat p q * (M ⊗ₖ N) (q, a) (p, b)) =
        (c3OmegaMat * M).trace * N a b := by
    simp only [Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  ext a b
  change (∑ p : Path, ∑ q : Path, c3OmegaMat p q *
    ((bellBlock A B C D E F)ᴴ * ((1 : Matter) ⊗ₖ Pr) * bellBlock A B C D E F) (q, a) (p, b)) = _
  rw [hProd]
  unfold bellBlock
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, hKronSum,
    hTrOmega.1, hTrOmega.2.1, hTrOmega.2.2.1, hTrOmega.2.2.2.1, hTrOmega.2.2.2.2.1,
    hTrOmega.2.2.2.2.2, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact Kronecker formula for `partialTraceRight (bellBlock * (c3OmegaMat ⊗ X) * bellBlockᴴ)`! -/
private lemma partialTraceRight_bellBlock_c3Omega (A B C D E F X : BusMat (Fin 3)) :
    partialTraceRight
      (bellBlock A B C D E F * (c3OmegaMat ⊗ₖ X) * (bellBlock A B C D E F)ᴴ) =
      ((7 / 20 : ℂ) * (A * X * Aᴴ).trace) • bPP +
      ((1 / 40 : ℂ) * (B * X * Bᴴ).trace) • bmm +
      ((19 / 40 : ℂ) * (C * X * Cᴴ).trace + (3 / 20 : ℂ) * (F * X * Fᴴ).trace +
       (Complex.I / 8) * (F * X * Cᴴ).trace - (Complex.I / 8) * (C * X * Fᴴ).trace) • bMM +
      ((19 / 40 : ℂ) * (E * X * Eᴴ).trace + (3 / 20 : ℂ) * (D * X * Dᴴ).trace +
       (Complex.I / 8) * (D * X * Eᴴ).trace - (Complex.I / 8) * (E * X * Dᴴ).trace) • bpp +
      ((19 / 40 : ℂ) * (E * X * Cᴴ).trace + (3 / 20 : ℂ) * (D * X * Fᴴ).trace +
       (Complex.I / 8) * (D * X * Cᴴ).trace - (Complex.I / 8) * (E * X * Fᴴ).trace) • bpM +
      ((19 / 40 : ℂ) * (C * X * Eᴴ).trace + (3 / 20 : ℂ) * (F * X * Dᴴ).trace +
       (Complex.I / 8) * (F * X * Eᴴ).trace - (Complex.I / 8) * (C * X * Dᴴ).trace) • bMp := by
  have hOmX : c3OmegaMat ⊗ₖ X =
      bellBlock ((7 / 20 : ℂ) • X) ((1 / 40 : ℂ) • X) ((19 / 40 : ℂ) • X)
        ((3 / 20 : ℂ) • X) ((Complex.I / 8) • X) ((-(Complex.I / 8)) • X) := by
    unfold bellBlock c3OmegaMat
    simp only [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul]
  rw [hOmX, bellBlock_conjTranspose, bellBlock_mul, bellBlock_mul, partialTraceRight_bellBlock]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul, add_smul,
    neg_smul, sub_eq_add_neg]
  abel

/-- Fast 2-sum formula for `((M₁ᴴ * E_{rr} * M₂) * X).trace`! -/
private lemma trace_conj_single_mul_X (M₁ M₂ X : BusMat (Fin 3)) (r : Bus3) :
    ((M₁ᴴ * Matrix.single r r (1 : ℂ) * M₂) * X).trace =
      ∑ a : Bus3, ∑ b : Bus3, (star (M₁ r a) * M₂ r b) * X b a := by
  have hEnt (a b : Bus3) : (M₁ᴴ * Matrix.single r r (1 : ℂ) * M₂) a b = star (M₁ r a) * M₂ r b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ r)).elim
    · intro x _ hx
      rw [Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx], zero_mul]
    · intro h; exact (h (Finset.mem_univ r)).elim
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hEnt]

/-- Explicit compressed effects of `c3T` on `c3OmegaMat`! -/
private lemma c3T_compressedEffects :
    (∀ X : BusMat (Fin 3),
      (compressedEffect c3OmegaMat c3T (0, 0) * X).trace =
        (63 / 500 : ℂ) * X (0, 0) (0, 0) + (28 / 125 : ℂ) * X (0, 1) (0, 1) +
        (49 / 1000 : ℂ) * X (1, 0) (1, 0) + (72 / 125 : ℂ) * X (1, 1) (1, 1) +
        (1 / 40 : ℂ) * X (1, 2) (1, 2) + (21 / 125 : ℂ) * (c3H * X).trace) ∧
    (∀ X : BusMat (Fin 3),
      (compressedEffect c3OmegaMat c3T (0, 1) * X).trace =
        (28 / 125 : ℂ) * X (0, 0) (0, 0) + (151 / 1000 : ℂ) * X (0, 1) (0, 1) +
        (72 / 125 : ℂ) * X (1, 0) (1, 0) + (49 / 1000 : ℂ) * X (1, 1) (1, 1) -
        (21 / 125 : ℂ) * (c3H * X).trace) ∧
    (∀ X : BusMat (Fin 3),
      (compressedEffect c3OmegaMat c3T (0, 2) * X).trace =
        (1 / 40 : ℂ) * X (0, 0) (0, 0) + (5 / 8 : ℂ) * X (0, 2) (0, 2) +
        (7 / 20 : ℂ) * X (1, 2) (1, 2)) ∧
    (∀ X : BusMat (Fin 3),
      (compressedEffect c3OmegaMat c3T (1, 0) * X).trace =
        (49 / 1000 : ℂ) * X (0, 0) (0, 0) + (72 / 125 : ℂ) * X (0, 1) (0, 1) +
        (151 / 1000 : ℂ) * X (1, 0) (1, 0) + (28 / 125 : ℂ) * X (1, 1) (1, 1) +
        (21 / 125 : ℂ) * (c3H * X).trace) ∧
    (∀ X : BusMat (Fin 3),
      (compressedEffect c3OmegaMat c3T (1, 1) * X).trace =
        (72 / 125 : ℂ) * X (0, 0) (0, 0) + (49 / 1000 : ℂ) * X (0, 1) (0, 1) +
        (28 / 125 : ℂ) * X (1, 0) (1, 0) + (151 / 1000 : ℂ) * X (1, 1) (1, 1) -
        (21 / 125 : ℂ) * (c3H * X).trace) ∧
    (∀ X : BusMat (Fin 3),
      (compressedEffect c3OmegaMat c3T (1, 2) * X).trace =
        (3 / 8 : ℂ) * X (0, 2) (0, 2) + (5 / 8 : ℂ) * X (1, 2) (1, 2)) := by
  have hTrH (X : BusMat (Fin 3)) :
      (c3H * X).trace = X (0, 1) (0, 0) + X (0, 0) (0, 1) + X (1, 1) (1, 0) + X (1, 0) (1, 1) := by
    simp [c3H, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hStep (r : Bus3) (X : BusMat (Fin 3)) :
      (compressedEffect c3OmegaMat c3T r * X).trace =
        (7 / 20 : ℂ) * (∑ a : Bus3, ∑ b : Bus3, star (c3UPP r a) * c3UPP r b * X b a) +
        (1 / 40 : ℂ) * (∑ a : Bus3, ∑ b : Bus3, star (c3UMM3 r a) * c3UMM3 r b * X b a) +
        (19 / 40 : ℂ) * ((∑ a : Bus3, ∑ b : Bus3, star (c3P25 r a) * c3P25 r b * X b a) +
          (∑ a : Bus3, ∑ b : Bus3, star ((c3UH10 + Complex.I • c3UH01) r a) * (c3UH10 + Complex.I • c3UH01) r b * X b a)) +
        (3 / 20 : ℂ) * ((∑ a : Bus3, ∑ b : Bus3, star (c3P25 r a) * c3P25 r b * X b a) +
          (∑ a : Bus3, ∑ b : Bus3, star (((-Complex.I) • c3UH10 + c3UH01) r a) * ((-Complex.I) • c3UH10 + c3UH01) r b * X b a)) +
        (Complex.I / 8) * ((∑ a : Bus3, ∑ b : Bus3, star (c3P25 r a) * ((-Complex.I) • c3UH10 + c3UH01) r b * X b a) +
          (∑ a : Bus3, ∑ b : Bus3, star ((c3UH10 + Complex.I • c3UH01) r a) * c3P25 r b * X b a)) +
        (-(Complex.I / 8)) * ((∑ a : Bus3, ∑ b : Bus3, star (((-Complex.I) • c3UH10 + c3UH01) r a) * c3P25 r b * X b a) +
          (∑ a : Bus3, ∑ b : Bus3, star (c3P25 r a) * (c3UH10 + Complex.I • c3UH01) r b * X b a)) := by
    rw [c3T, compressedEffect_bellBlock_c3Omega]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_conj_single_mul_X]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro X
  · rw [hStep, hTrH]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      c3UPP, c3UMM3, c3P25, c3UH10, c3UH01, zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply,
      map_ofNat]
    ring_nf; try rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  · rw [hStep, hTrH]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      c3UPP, c3UMM3, c3P25, c3UH10, c3UH01, zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply,
      map_ofNat]
    ring_nf; try rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  · rw [hStep]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      c3UPP, c3UMM3, c3P25, c3UH10, c3UH01, zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
    ring
  · rw [hStep, hTrH]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      c3UPP, c3UMM3, c3P25, c3UH10, c3UH01, zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply,
      map_ofNat]
    ring_nf; try rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  · rw [hStep, hTrH]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      c3UPP, c3UMM3, c3P25, c3UH10, c3UH01, zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply,
      map_ofNat]
    ring_nf; try rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  · rw [hStep]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      c3UPP, c3UMM3, c3P25, c3UH10, c3UH01, zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
    ring

/-- **EXACT KERNEL CHARACTERIZATION OF `c3T` (`rank = 7 = 2|B| + 1`, `diag_in_span = True`):**
`InQuantumShadowKernel c3OmegaMat c3T X ↔ (∀ i, X i i = 0) ∧ (c3H * X).trace = 0`! -/
private lemma c3T_kernel_iff (X : BusMat (Fin 3)) :
    InQuantumShadowKernel c3OmegaMat c3T X ↔
      (∀ i : Bus3, X i i = 0) ∧ (c3H * X).trace = 0 := by
  have hO0 : (orderProj (B := Fin 3) 0 * X).trace =
      X (0, 0) (0, 0) + X (0, 1) (0, 1) + X (0, 2) (0, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hO1 : (orderProj (B := Fin 3) 1 * X).trace =
      X (1, 0) (1, 0) + X (1, 1) (1, 1) + X (1, 2) (1, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  constructor
  · rintro ⟨hD, hO⟩
    have e0 := hD (0, 0); rw [c3T_compressedEffects.1] at e0
    have e1 := hD (0, 1); rw [c3T_compressedEffects.2.1] at e1
    have e2 := hD (0, 2); rw [c3T_compressedEffects.2.2.1] at e2
    have e3 := hD (1, 0); rw [c3T_compressedEffects.2.2.2.1] at e3
    have e4 := hD (1, 1); rw [c3T_compressedEffects.2.2.2.2.1] at e4
    have e5 := hD (1, 2); rw [c3T_compressedEffects.2.2.2.2.2] at e5
    have o0 := hO 0; rw [hO0] at o0
    have o1 := hO 1; rw [hO1] at o1
    -- `e3 + e4 = (5/8)(x0+x1) + (3/8)(x3+x4) = -(5/8)x2 - (3/8)x5`, combined with `e5`:
    have x2 : X (0, 2) (0, 2) = 0 := by
      linear_combination (-5 / 2 : ℂ) * (e3 + e4 - (5 / 8 : ℂ) * o0 - (3 / 8 : ℂ) * o1) - (3 / 2 : ℂ) * e5
    have x5 : X (1, 2) (1, 2) = 0 := by
      linear_combination (3 / 2 : ℂ) * (e3 + e4 - (5 / 8 : ℂ) * o0 - (3 / 8 : ℂ) * o1) + (5 / 2 : ℂ) * e5
    have x0 : X (0, 0) (0, 0) = 0 := by
      linear_combination (40 : ℂ) * e2 - (25 : ℂ) * x2 - (14 : ℂ) * x5
    have x1 : X (0, 1) (0, 1) = 0 := by
      linear_combination o0 - x0 - x2
    -- `e0 - e3` cancels `(21/125)*(H*X).trace`, giving `(-51/500)x3 + (176/500)x4 = 0` with `x3+x4=0`!
    have x3 : X (1, 0) (1, 0) = 0 := by
      linear_combination (-500 / 227 : ℂ) * (e0 - e3) + (176 / 227 : ℂ) * (o1 - x5) +
        (77 / 454 : ℂ) * x0 - (176 / 227 : ℂ) * x1 + (25 / 454 : ℂ) * x5
    have x4 : X (1, 1) (1, 1) = 0 := by
      linear_combination o1 - x3 - x5
    refine ⟨fun ⟨q, b⟩ => ?_, ?_⟩
    · fin_cases q <;> fin_cases b
      · exact x0
      · exact x1
      · exact x2
      · exact x3
      · exact x4
      · exact x5
    · linear_combination (125 / 21 : ℂ) * (e0 - (63 / 500 : ℂ) * x0 - (28 / 125 : ℂ) * x1 -
        (49 / 1000 : ℂ) * x3 - (72 / 125 : ℂ) * x4 - (1 / 40 : ℂ) * x5)
  · rintro ⟨hDiag, hHX⟩
    have x0 := hDiag (0, 0); have x1 := hDiag (0, 1); have x2 := hDiag (0, 2)
    have x3 := hDiag (1, 0); have x4 := hDiag (1, 1); have x5 := hDiag (1, 2)
    refine ⟨fun ⟨q, b⟩ => ?_, fun c => ?_⟩
    · fin_cases q <;> fin_cases b
      · change (compressedEffect c3OmegaMat c3T (0, 0) * X).trace = 0
        rw [c3T_compressedEffects.1, x0, x1, x3, x4, x5, hHX]; ring
      · change (compressedEffect c3OmegaMat c3T (0, 1) * X).trace = 0
        rw [c3T_compressedEffects.2.1, x0, x1, x3, x4, hHX]; ring
      · change (compressedEffect c3OmegaMat c3T (0, 2) * X).trace = 0
        rw [c3T_compressedEffects.2.2.1, x0, x2, x5]; ring
      · change (compressedEffect c3OmegaMat c3T (1, 0) * X).trace = 0
        rw [c3T_compressedEffects.2.2.2.1, x0, x1, x3, x4, hHX]; ring
      · change (compressedEffect c3OmegaMat c3T (1, 1) * X).trace = 0
        rw [c3T_compressedEffects.2.2.2.2.1, x0, x1, x3, x4, hHX]; ring
      · change (compressedEffect c3OmegaMat c3T (1, 2) * X).trace = 0
        rw [c3T_compressedEffects.2.2.2.2.2, x2, x5]; ring
    · fin_cases c
      · change (orderProj (B := Fin 3) 0 * X).trace = 0
        rw [hO0, x0, x1, x2]; ring
      · change (orderProj (B := Fin 3) 1 * X).trace = 0
        rw [hO1, x3, x4, x5]; ring

/-- Helper: trace of `D * X` vanishes for any diagonal `D` and zero-diagonal `X`. -/
private lemma trace_diag_mul_eq_zero (d : Bus3 → ℂ) (X : BusMat (Fin 3)) (hDiag : ∀ i, X i i = 0) :
    (Matrix.diagonal d * X).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [hDiag i]
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Helper: `Tr(A * X * Bᴴ) = Tr(Bᴴ * A * X)`, vanishing whenever `Bᴴ * A` is diagonal! -/
private lemma trace_mul_X_conjTranspose_eq_zero_of_diag
    (A B X : BusMat (Fin 3)) (hDiagX : ∀ i, X i i = 0)
    (d : Bus3 → ℂ) (hBA : Bᴴ * A = Matrix.diagonal d) :
    (A * X * Bᴴ).trace = 0 := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBA]
  exact trace_diag_mul_eq_zero d X hDiagX

/-- Explicit 3-cycle permutation on `Bus3` underlying `c3UMM3Pow`. -/
private def c3Cycle : Bus3 → Bus3
  | (0, ⟨0, _⟩) => (0, 2)
  | (0, ⟨2, _⟩) => (1, 2)
  | (1, ⟨2, _⟩) => (0, 0)
  | x => x

private def c3CyclePow : Fin 3 → Bus3 → Bus3
  | ⟨0, _⟩, x => x
  | ⟨1, _⟩, x => c3Cycle x
  | ⟨2, _⟩, x => c3Cycle (c3Cycle x)

private lemma c3UMM3Pow_apply (r : Fin 3) (i j : Bus3) :
    c3UMM3Pow r i j = if i = c3CyclePow r j then (1 : ℂ) else 0 := by
  have hZ : ∀ (r : Fin 3) (i j : Bus3),
      (match r with | ⟨0, _⟩ => (1 : ZBus3) | ⟨1, _⟩ => zUMM3 | ⟨2, _⟩ => zUMM3Sq) i j =
      if i = c3CyclePow r j then (1 : ℤ) else 0 := by decide
  have hL : c3UMM3Pow r = zLift (match r with | ⟨0, _⟩ => (1 : ZBus3) | ⟨1, _⟩ => zUMM3 | ⟨2, _⟩ => zUMM3Sq) := by
    fin_cases r <;> simp [c3UMM3Pow, c3UMM3, c3UMM3Sq]
  rw [hL, zLift_apply, hZ r i j]
  split_ifs <;> simp

private lemma c3CyclePow_inj (r : Fin 3) {a b : Bus3} (h : c3CyclePow r a = c3CyclePow r b) : a = b := by
  have hAll : ∀ (r : Fin 3) (a b : Bus3), c3CyclePow r a = c3CyclePow r b → a = b := by decide
  exact hAll r a b h

private lemma c3UMM3Pow_conj_single_diag (r : Fin 3) (k : Bus3) :
    (c3UMM3Pow r)ᴴ * Matrix.single k k (1 : ℂ) * c3UMM3Pow r =
      Matrix.diagonal (fun i : Bus3 => if c3CyclePow r i = k then (1 : ℂ) else 0) := by
  ext a b
  have hL : ((c3UMM3Pow r)ᴴ * Matrix.single k k (1 : ℂ) * c3UMM3Pow r) a b =
      star (c3UMM3Pow r k a) * c3UMM3Pow r k b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro x _ hx
      rw [Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx], zero_mul]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hL, c3UMM3Pow_apply, c3UMM3Pow_apply, Matrix.diagonal_apply]
  by_cases ha : k = c3CyclePow r a <;> by_cases hb : k = c3CyclePow r b
  · have hab : a = b := c3CyclePow_inj r (ha.symm.trans hb)
    subst hab; simp [ha]
  · have hne : a ≠ b := fun h => hb (by rw [← h]; exact ha)
    have hneq : c3CyclePow r a ≠ c3CyclePow r b := fun h => hne (c3CyclePow_inj r h)
    simp [ha, hne, hneq]
  · have hne : a ≠ b := fun h => ha (by rw [h]; exact hb)
    have hneq : c3CyclePow r b ≠ c3CyclePow r a := fun h => hne (c3CyclePow_inj r h).symm
    simp [hb, hne, hneq]
  · by_cases hab : a = b
    · subst hab; simp [ha, eq_comm]
    · simp [ha, hb, hab]

private lemma c3ZOrd_conj_single (k : Bus3) :
    c3ZOrdᴴ * Matrix.single k k (1 : ℂ) * c3ZOrd = Matrix.single k k (1 : ℂ) := by
  rw [c3ZOrd_eq_diag]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · by_cases ha : a = k <;> by_cases hb : b = k
      · subst ha; subst hb
        rcases b with ⟨q, bb⟩
        fin_cases q <;> simp [physicalSign]
      · simp [ha, Ne.symm hb]
      · simp [Ne.symm ha]
      · simp [Ne.symm ha, Ne.symm hb]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · intro x _ hx; rw [Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx], zero_mul]
  · intro h; exact (h (Finset.mem_univ k)).elim

private lemma c3_row_disjoint_conj_single (A B : BusMat (Fin 3)) (k : Bus3)
    (hDisj : A k = 0 ∨ B k = 0) :
    Aᴴ * Matrix.single k k (1 : ℂ) * B = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · rcases hDisj with hA | hB
      · simp [congrFun hA a]
      · simp [congrFun hB b]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · intro x _ hx; rw [Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx], zero_mul]
  · intro h; exact (h (Finset.mem_univ k)).elim

private lemma c3UH_row_support (k : Bus3) :
    (c3UH10 k = 0 ∨ c3UH01 k = 0) ∧
    (c3P25 k = 0 ∨ c3UH10 k = 0) ∧
    (c3P25 k = 0 ∨ c3UH01 k = 0) ∧
    (c3P2m5 k = 0 ∨ c3UH10 k = 0) ∧
    (c3P2m5 k = 0 ∨ c3UH01 k = 0) := by
  have hRow {M : ZBus3} (h : ∀ j : Bus3, M k j = 0) : zLift M k = 0 :=
    funext fun j => by simp [zLift_apply, h j]
  have hRowS {c : ℂ} {M : ZBus3} (h : ∀ j : Bus3, M k j = 0) : (c • zLift M) k = 0 :=
    funext fun j => by simp [zLift_apply, h j]
  have hZ : ∀ k : Bus3,
      ((∀ j, zUH10_25 k j = 0) ∨ (∀ j, zUH01_25 k j = 0)) ∧
      ((∀ j, zP25 k j = 0) ∨ (∀ j, zUH10_25 k j = 0)) ∧
      ((∀ j, zP25 k j = 0) ∨ (∀ j, zUH01_25 k j = 0)) ∧
      ((∀ j, zP2m5 k j = 0) ∨ (∀ j, zUH10_25 k j = 0)) ∧
      ((∀ j, zP2m5 k j = 0) ∨ (∀ j, zUH01_25 k j = 0)) := by decide
  rcases hZ k with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1.imp hRowS hRowS, h2.imp hRow hRowS, h3.imp hRow hRowS, h4.imp hRow hRowS, h5.imp hRow hRowS⟩

/-- **FULL GROUP `hAnn` ON ALL 12 ELEMENTS `c3Elem p r j` (`⟨T, D⟩`):** -/
private lemma c3Elem_hAnn (p : Fin 2) (r : Fin 3) (j : Fin 2)
    (X : BusMat (Fin 3)) (hX : InQuantumShadowKernel c3OmegaMat c3T X) :
    partialTraceRight (c3Elem p r j * (c3OmegaMat ⊗ₖ X) * (c3Elem p r j)ᴴ) = 0 ∧
    (∀ k : Bus3, (compressedEffect c3OmegaMat (c3Elem p r j) k * X).trace = 0) := by
  have ⟨hDiag, hHX⟩ := (c3T_kernel_iff X).mp hX
  have hTrX : X.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => hDiag i
  have h1D : (1 : BusMat (Fin 3)) = Matrix.diagonal (fun _ => (1 : ℂ)) := by
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hUnitTr (U : BusMat (Fin 3)) (hU : Uᴴ * U = 1) : (U * X * Uᴴ).trace = 0 :=
    trace_mul_X_conjTranspose_eq_zero_of_diag U U X hDiag (fun _ => 1) (hU.trans h1D)
  have hBmmU :
      (if j = 0 then c3UMM3Pow r else -c3UMM3Pow r)ᴴ *
      (if j = 0 then c3UMM3Pow r else -c3UMM3Pow r) = 1 := by
    have hR : (c3UMM3Pow r)ᴴ * c3UMM3Pow r = 1 := by
      rw [c3UMM3Pow_adj, c3UMM3Pow_mul, neg_add_cancel]; rfl
    fin_cases j <;> simp [hR]
  have hBmmPermDiag (k : Bus3) :
      ∃ d : Bus3 → ℂ,
        (if j = 0 then c3UMM3Pow r else -c3UMM3Pow r)ᴴ * Matrix.single k k (1 : ℂ) *
        (if j = 0 then c3UMM3Pow r else -c3UMM3Pow r) = Matrix.diagonal d := by
    refine ⟨fun i => if c3CyclePow r i = k then (1 : ℂ) else 0, ?_⟩
    fin_cases j <;> simp [c3UMM3Pow_conj_single_diag]
  -- Useful diagonal identities for `c3P25, c3P2m5, c3UH10, c3UH01`!
  have hP25_1 : c3P25ᴴ * c3P25 = Matrix.diagonal (fun i : Bus3 => if i.2 = 2 then (1 : ℂ) else 0) := by
    rw [bus3_adj.2.2.2.1, bus3_mul_H.1, c3P25_eq_diag]
  have hP2m5_1 : c3P2m5ᴴ * c3P2m5 = Matrix.diagonal (fun i : Bus3 => if i.2 = 2 then (1 : ℂ) else 0) := by
    rw [bus3_adj.2.2.2.2.1, bus3_mul_H.2.2.2.1, c3P25_eq_diag]
  have hP25_H10 : (c3UH10 + Complex.I • c3UH01)ᴴ * c3P25 = 0 := by
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hP25_H01 : ((-Complex.I) • c3UH10 + c3UH01)ᴴ * c3P25 = 0 := by
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hP2m5_H10 : (c3UH10 - Complex.I • c3UH01)ᴴ * c3P2m5 = 0 := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hP2m5_H01 : (Complex.I • c3UH10 + c3UH01)ᴴ * c3P2m5 = 0 := by
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hP0134_eq : c3P01 + c3P34 = Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then (1 : ℂ) else 0) := by
    rw [c3P01_eq_diag, c3P34_eq_diag]
    ext ⟨q1, b1⟩ ⟨q2, b2⟩; fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp
  have hH_diag1 : (c3UH10 + Complex.I • c3UH01)ᴴ * (c3UH10 + Complex.I • c3UH01) =
      Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then (1 : ℂ) else 0) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_I,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI2, one_smul, hP0134_eq]
  have hH_diag2 : ((-Complex.I) • c3UH10 + c3UH01)ᴴ * ((-Complex.I) • c3UH10 + c3UH01) =
      Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then (1 : ℂ) else 0) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI2, one_smul, hP0134_eq]
  have hH_cross1 : ((-Complex.I) • c3UH10 + c3UH01)ᴴ * (c3UH10 + Complex.I • c3UH01) =
      Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then Complex.I else 0) := by
    have hP0134 : Complex.I • c3P01 + Complex.I • c3P34 =
        Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then Complex.I else 0) := by
      rw [← smul_add, hP0134_eq]; ext a b; by_cases h : a = b <;> simp [h]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    exact hP0134
  have hH_diag3 : (c3UH10 - Complex.I • c3UH01)ᴴ * (c3UH10 - Complex.I • c3UH01) =
      Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then (1 : ℂ) else 0) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, neg_smul, smul_smul, Complex.star_def, Complex.conj_I,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, sub_zero, zero_sub, neg_zero, neg_neg]
    rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, hP0134_eq]
  have hH_diag4 : (Complex.I • c3UH10 + c3UH01)ᴴ * (Complex.I • c3UH10 + c3UH01) =
      Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then (1 : ℂ) else 0) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_I,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI2, one_smul, hP0134_eq]
  have hH_cross2 : (Complex.I • c3UH10 + c3UH01)ᴴ * (c3UH10 - Complex.I • c3UH01) =
      Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then -Complex.I else 0) := by
    have hP0134 : (-Complex.I) • c3P01 - Complex.I • c3P34 =
        Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then -Complex.I else 0) := by
      have h1 : (-Complex.I) • c3P01 - Complex.I • c3P34 = (-Complex.I) • (c3P01 + c3P34) := by
        rw [smul_add, neg_smul, neg_smul, sub_eq_add_neg]
      rw [h1, hP0134_eq]; ext a b; by_cases h : a = b <;> simp [h]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bus3_adj.2.2.2.2.2.2.1,
      bus3_adj.2.2.2.2.2.2.2, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Complex.star_def, Complex.conj_I,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bus3_mul_H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      smul_zero, add_zero, zero_add]
    rw [← hP0134]
  have hOddPopDiff (k : Bus3) :
      compressedEffect c3OmegaMat (c3Elem 1 r j) k - compressedEffect c3OmegaMat c3T k =
        (1 / 40 : ℂ) • ((if j = 0 then c3UMM3Pow r else -c3UMM3Pow r)ᴴ * Matrix.single k k (1 : ℂ) *
            (if j = 0 then c3UMM3Pow r else -c3UMM3Pow r) -
          c3UMM3ᴴ * Matrix.single k k (1 : ℂ) * c3UMM3) := by
    fin_cases j
    · simp only [c3Elem, c3T, compressedEffect_bellBlock_c3Omega, smul_sub]
      abel
    · simp only [c3Elem, c3T, compressedEffect_bellBlock_c3Omega, smul_sub]
      have hSupp := c3UH_row_support k
      have h10_01 := c3_row_disjoint_conj_single c3UH10 c3UH01 k hSupp.1
      have h01_10 := c3_row_disjoint_conj_single c3UH01 c3UH10 k hSupp.1.symm
      have h25_10 := c3_row_disjoint_conj_single c3P25 c3UH10 k hSupp.2.1
      have h10_25 := c3_row_disjoint_conj_single c3UH10 c3P25 k hSupp.2.1.symm
      have h25_01 := c3_row_disjoint_conj_single c3P25 c3UH01 k hSupp.2.2.1
      have h01_25 := c3_row_disjoint_conj_single c3UH01 c3P25 k hSupp.2.2.1.symm
      have h2m_10 := c3_row_disjoint_conj_single c3P2m5 c3UH10 k hSupp.2.2.2.1
      have h10_2m := c3_row_disjoint_conj_single c3UH10 c3P2m5 k hSupp.2.2.2.1.symm
      have h2m_01 := c3_row_disjoint_conj_single c3P2m5 c3UH01 k hSupp.2.2.2.2
      have h01_2m := c3_row_disjoint_conj_single c3UH01 c3P2m5 k hSupp.2.2.2.2.symm
      have hP2sq : c3P2m5ᴴ * Matrix.single k k (1 : ℂ) * c3P2m5 =
          c3P25ᴴ * Matrix.single k k (1 : ℂ) * c3P25 := by
        have hEq : c3P2m5 = c3ZOrd * c3P25 := bus3_mul_H.2.2.2.2.2.2.1.symm
        calc c3P2m5ᴴ * Matrix.single k k (1 : ℂ) * c3P2m5
            = (c3ZOrd * c3P25)ᴴ * Matrix.single k k (1 : ℂ) * (c3ZOrd * c3P25) := by rw [hEq]
          _ = c3P25ᴴ * (c3ZOrdᴴ * Matrix.single k k (1 : ℂ) * c3ZOrd) * c3P25 := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = c3P25ᴴ * Matrix.single k k (1 : ℂ) * c3P25 := by rw [c3ZOrd_conj_single]
      have hSameCDEF :
          (19 / 40 : ℂ) • (c3P2m5ᴴ * Matrix.single k k (1 : ℂ) * c3P2m5 +
            (c3UH10 - Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 - Complex.I • c3UH01)) +
          (3 / 20 : ℂ) • ((-c3P2m5)ᴴ * Matrix.single k k (1 : ℂ) * (-c3P2m5) +
            (Complex.I • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (Complex.I • c3UH10 + c3UH01)) +
          (Complex.I / 8) • (c3P2m5ᴴ * Matrix.single k k (1 : ℂ) * (Complex.I • c3UH10 + c3UH01) +
            (c3UH10 - Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (-c3P2m5)) +
          (-(Complex.I / 8)) • ((Complex.I • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * c3P2m5 +
            (-c3P2m5)ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 - Complex.I • c3UH01)) =
          (19 / 40 : ℂ) • (c3P25ᴴ * Matrix.single k k (1 : ℂ) * c3P25 +
            (c3UH10 + Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 + Complex.I • c3UH01)) +
          (3 / 20 : ℂ) • (c3P25ᴴ * Matrix.single k k (1 : ℂ) * c3P25 +
            ((-Complex.I) • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * ((-Complex.I) • c3UH10 + c3UH01)) +
          (Complex.I / 8) • (c3P25ᴴ * Matrix.single k k (1 : ℂ) * ((-Complex.I) • c3UH10 + c3UH01) +
            (c3UH10 + Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * c3P25) +
          (-(Complex.I / 8)) • (((-Complex.I) • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * c3P25 +
            c3P25ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 + Complex.I • c3UH01)) := by
        simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_smul,
          Complex.star_def, map_neg, Complex.conj_I, neg_neg,
          hP2sq, h10_01, h01_10, h25_10, h10_25, h25_01, h01_25, h2m_10, h10_2m, h2m_01, h01_2m,
          smul_zero, neg_zero, add_zero, zero_add, sub_zero, zero_sub]
        have hI1 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
        have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        simp only [hI1, hI2, neg_smul, neg_neg, smul_smul, Complex.I_mul_I, one_smul,
          sub_neg_eq_add]
      have hSub : ∀ a b c d e f : BusMat (Fin 3),
          c = d → (a + b + c) - (a + e + d) = b - e := fun a b c d e f h => by rw [h]; abel
      have hLHS :
          (7 / 20 : ℂ) • (c3UPPᴴ * Matrix.single k k (1 : ℂ) * c3UPP) +
          (1 / 40 : ℂ) • ((if (1 : Fin 2) = 0 then c3UMM3Pow r else -c3UMM3Pow r)ᴴ * Matrix.single k k (1 : ℂ) *
            (if (1 : Fin 2) = 0 then c3UMM3Pow r else -c3UMM3Pow r)) +
          (19 / 40 : ℂ) • (c3P2m5ᴴ * Matrix.single k k (1 : ℂ) * c3P2m5 +
            (c3UH10 - Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 - Complex.I • c3UH01)) +
          (3 / 20 : ℂ) • ((-c3P2m5)ᴴ * Matrix.single k k (1 : ℂ) * (-c3P2m5) +
            (Complex.I • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (Complex.I • c3UH10 + c3UH01)) +
          (Complex.I / 8) • (c3P2m5ᴴ * Matrix.single k k (1 : ℂ) * (Complex.I • c3UH10 + c3UH01) +
            (c3UH10 - Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (-c3P2m5)) +
          (-(Complex.I / 8)) • ((Complex.I • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * c3P2m5 +
            (-c3P2m5)ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 - Complex.I • c3UH01)) -
          ((7 / 20 : ℂ) • (c3UPPᴴ * Matrix.single k k (1 : ℂ) * c3UPP) +
          (1 / 40 : ℂ) • (c3UMM3ᴴ * Matrix.single k k (1 : ℂ) * c3UMM3) +
          (19 / 40 : ℂ) • (c3P25ᴴ * Matrix.single k k (1 : ℂ) * c3P25 +
            (c3UH10 + Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 + Complex.I • c3UH01)) +
          (3 / 20 : ℂ) • (c3P25ᴴ * Matrix.single k k (1 : ℂ) * c3P25 +
            ((-Complex.I) • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * ((-Complex.I) • c3UH10 + c3UH01)) +
          (Complex.I / 8) • (c3P25ᴴ * Matrix.single k k (1 : ℂ) * ((-Complex.I) • c3UH10 + c3UH01) +
            (c3UH10 + Complex.I • c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * c3P25) +
          (-(Complex.I / 8)) • (((-Complex.I) • c3UH10 + c3UH01)ᴴ * Matrix.single k k (1 : ℂ) * c3P25 +
            c3P25ᴴ * Matrix.single k k (1 : ℂ) * (c3UH10 + Complex.I • c3UH01))) =
          (1 / 40 : ℂ) • ((if (1 : Fin 2) = 0 then c3UMM3Pow r else -c3UMM3Pow r)ᴴ * Matrix.single k k (1 : ℂ) *
            (if (1 : Fin 2) = 0 then c3UMM3Pow r else -c3UMM3Pow r)) -
          (1 / 40 : ℂ) • (c3UMM3ᴴ * Matrix.single k k (1 : ℂ) * c3UMM3) := by
        have hEq1 : ∀ u v a1 a2 a3 a4 : BusMat (Fin 3), u + v + a1 + a2 + a3 + a4 = u + v + (a1 + a2 + a3 + a4) := by
          intros; abel
        rw [hEq1, hEq1]
        exact hSub _ _ _ _ _ 0 hSameCDEF
      exact hLHS
  fin_cases p <;> fin_cases j
  · -- `(p = 0, j = 0)`: `bellBlock 1 Bmm 1 1 0 0`
    refine ⟨?_, fun k => ?_⟩
    · simp only [c3Elem, partialTraceRight_bellBlock_c3Omega,
        Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.trace_zero,
        hTrX, hUnitTr _ hBmmU, mul_zero, add_zero, sub_zero, zero_smul]
    · obtain ⟨d, hd⟩ := hBmmPermDiag k
      simp only [c3Elem, compressedEffect_bellBlock_c3Omega,
        Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_zero, hd,
        Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hPrD : Matrix.single k k (1 : ℂ) = Matrix.diagonal (fun i : Bus3 => if i = k then 1 else 0) := by
        ext a b; by_cases h : a = b
        · subst h; simp [Matrix.single_apply, eq_comm]
        · simp only [Matrix.single_apply, Matrix.diagonal_apply_ne _ h, ite_eq_right_iff]
          intro ⟨h1, h2⟩; exact False.elim (h (h1.symm.trans h2))
      rw [hPrD, trace_diag_mul_eq_zero _ X hDiag, trace_diag_mul_eq_zero d X hDiag]
      ring
  · -- `(p = 0, j = 1)`: `bellBlock 1 Bmm c3ZOrd (-c3ZOrd) 0 0`
    refine ⟨?_, fun k => ?_⟩
    · have hZTr : (c3ZOrd * X * c3ZOrdᴴ).trace = 0 :=
        hUnitTr c3ZOrd (by rw [bus3_adj.2.2.2.2.2.1, bus3_mul_H.2.2.2.2.1])
      have hZTr2 : (c3ZOrd * X * (-c3ZOrd)ᴴ).trace = 0 := by
        simp [Matrix.conjTranspose_neg, hZTr]
      have hZTr3 : ((-c3ZOrd) * X * c3ZOrdᴴ).trace = 0 := by
        simp [hZTr]
      have hZTr4 : ((-c3ZOrd) * X * (-c3ZOrd)ᴴ).trace = 0 := by
        simp [Matrix.conjTranspose_neg, hZTr]
      simp only [c3Elem, partialTraceRight_bellBlock_c3Omega,
        Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.trace_zero,
        hTrX, hUnitTr _ hBmmU, hZTr, hZTr2, hZTr3, hZTr4, mul_zero, add_zero, sub_zero, zero_smul]
    · obtain ⟨d, hd⟩ := hBmmPermDiag k
      simp only [c3Elem, compressedEffect_bellBlock_c3Omega,
        Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
        Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, neg_zero, add_zero, smul_zero, hd, c3ZOrd_conj_single k,
        Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul]
      have hPrD : Matrix.single k k (1 : ℂ) = Matrix.diagonal (fun i : Bus3 => if i = k then 1 else 0) := by
        ext a b; by_cases h : a = b
        · subst h; simp [Matrix.single_apply, eq_comm]
        · simp only [Matrix.single_apply, Matrix.diagonal_apply_ne _ h, ite_eq_right_iff]
          intro ⟨h1, h2⟩; exact False.elim (h (h1.symm.trans h2))
      rw [hPrD, trace_diag_mul_eq_zero _ X hDiag, trace_diag_mul_eq_zero d X hDiag]
      ring
  · -- `(p = 1, j = 0)`
    refine ⟨?_, fun k => ?_⟩
    · have hA := hUnitTr c3UPP (by rw [bus3_adj.1, bus3_mul_PP])
      have hB := hUnitTr _ hBmmU
      have hCC := trace_mul_X_conjTranspose_eq_zero_of_diag c3P25 c3P25 X hDiag _ hP25_1
      have hEE := trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hH_diag1
      have hFF := trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hH_diag2
      have hEF := trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hH_cross1
      have hFE : (((-Complex.I) • c3UH10 + c3UH01) * X * (c3UH10 + Complex.I • c3UH01)ᴴ).trace = 0 := by
        have hC : (c3UH10 + Complex.I • c3UH01)ᴴ * ((-Complex.I) • c3UH10 + c3UH01) =
            Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then -Complex.I else 0) := by
          have h1 := congrArg Matrix.conjTranspose hH_cross1
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
          rw [h1]
          ext ⟨q1, b1⟩ ⟨q2, b2⟩
          fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
            simp [Matrix.conjTranspose_apply, Complex.conj_I]
        exact trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hC
      have hCE : (c3P25 * X * (c3UH10 + Complex.I • c3UH01)ᴴ).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP25_H10, Matrix.zero_mul, Matrix.trace_zero]
      have hCF : (c3P25 * X * ((-Complex.I) • c3UH10 + c3UH01)ᴴ).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP25_H01, Matrix.zero_mul, Matrix.trace_zero]
      have hEC : ((c3UH10 + Complex.I • c3UH01) * X * c3P25ᴴ).trace = 0 := by
        have h0 : c3P25ᴴ * (c3UH10 + Complex.I • c3UH01) = 0 := by
          have h := congrArg Matrix.conjTranspose hP25_H10
          simpa [Matrix.conjTranspose_mul] using h
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.trace_zero]
      have hFC : (((-Complex.I) • c3UH10 + c3UH01) * X * c3P25ᴴ).trace = 0 := by
        have h0 : c3P25ᴴ * ((-Complex.I) • c3UH10 + c3UH01) = 0 := by
          have h := congrArg Matrix.conjTranspose hP25_H01
          simpa [Matrix.conjTranspose_mul] using h
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.trace_zero]
      simp only [c3Elem, partialTraceRight_bellBlock_c3Omega,
        hA, hB, hCC, hEE, hFF, hEF, hFE, hCE, hCF, hEC, hFC,
        mul_zero, add_zero, sub_zero, zero_smul]
    · have hDiff := congrArg (fun M => (M * X).trace) (hOddPopDiff k)
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hDiff
      obtain ⟨d1, hd1⟩ := hBmmPermDiag k
      have hD0 : c3UMM3ᴴ * Matrix.single k k (1 : ℂ) * c3UMM3 =
          Matrix.diagonal (fun i : Bus3 => if c3CyclePow 1 i = k then (1 : ℂ) else 0) :=
        c3UMM3Pow_conj_single_diag 1 k
      rw [hd1, hD0, trace_diag_mul_eq_zero d1 X hDiag, trace_diag_mul_eq_zero _ X hDiag,
        hX.1 k, sub_zero, sub_zero, mul_zero] at hDiff
      exact hDiff
  · -- `(p = 1, j = 1)`
    refine ⟨?_, fun k => ?_⟩
    · have hA := hUnitTr c3UPP (by rw [bus3_adj.1, bus3_mul_PP])
      have hB := hUnitTr _ hBmmU
      have hCC := trace_mul_X_conjTranspose_eq_zero_of_diag c3P2m5 c3P2m5 X hDiag _ hP2m5_1
      have hDD : ((-c3P2m5) * X * (-c3P2m5)ᴴ).trace = 0 := by
        simp [Matrix.conjTranspose_neg, hCC]
      have hCD : (c3P2m5 * X * (-c3P2m5)ᴴ).trace = 0 := by
        simp [Matrix.conjTranspose_neg, hCC]
      have hDC : ((-c3P2m5) * X * c3P2m5ᴴ).trace = 0 := by
        simp [hCC]
      have hEE := trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hH_diag3
      have hFF := trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hH_diag4
      have hEF := trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hH_cross2
      have hFE : ((Complex.I • c3UH10 + c3UH01) * X * (c3UH10 - Complex.I • c3UH01)ᴴ).trace = 0 := by
        have hC : (c3UH10 - Complex.I • c3UH01)ᴴ * (Complex.I • c3UH10 + c3UH01) =
            Matrix.diagonal (fun i : Bus3 => if i.2 ≠ 2 then Complex.I else 0) := by
          have h1 := congrArg Matrix.conjTranspose hH_cross2
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
          rw [h1]
          ext ⟨q1, b1⟩ ⟨q2, b2⟩
          fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
            simp [Matrix.conjTranspose_apply, Complex.conj_I]
        exact trace_mul_X_conjTranspose_eq_zero_of_diag _ _ X hDiag _ hC
      have hCE : (c3P2m5 * X * (c3UH10 - Complex.I • c3UH01)ᴴ).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP2m5_H10, Matrix.zero_mul, Matrix.trace_zero]
      have hDE : ((-c3P2m5) * X * (c3UH10 - Complex.I • c3UH01)ᴴ).trace = 0 := by
        simp only [Matrix.neg_mul, Matrix.trace_neg, hCE, neg_zero]
      have hCF : (c3P2m5 * X * (Complex.I • c3UH10 + c3UH01)ᴴ).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP2m5_H01, Matrix.zero_mul, Matrix.trace_zero]
      have hDF : ((-c3P2m5) * X * (Complex.I • c3UH10 + c3UH01)ᴴ).trace = 0 := by
        simp only [Matrix.neg_mul, Matrix.trace_neg, hCF, neg_zero]
      have hEC : ((c3UH10 - Complex.I • c3UH01) * X * c3P2m5ᴴ).trace = 0 := by
        have h0 : c3P2m5ᴴ * (c3UH10 - Complex.I • c3UH01) = 0 := by
          have h := congrArg Matrix.conjTranspose hP2m5_H10
          simpa [Matrix.conjTranspose_mul] using h
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.trace_zero]
      have hED : ((c3UH10 - Complex.I • c3UH01) * X * (-c3P2m5)ᴴ).trace = 0 := by
        simp [Matrix.conjTranspose_neg, hEC]
      have hFC : ((Complex.I • c3UH10 + c3UH01) * X * c3P2m5ᴴ).trace = 0 := by
        have h0 : c3P2m5ᴴ * (Complex.I • c3UH10 + c3UH01) = 0 := by
          have h := congrArg Matrix.conjTranspose hP2m5_H01
          simpa [Matrix.conjTranspose_mul] using h
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.trace_zero]
      have hFD : ((Complex.I • c3UH10 + c3UH01) * X * (-c3P2m5)ᴴ).trace = 0 := by
        simp [Matrix.conjTranspose_neg, hFC]
      simp only [c3Elem, partialTraceRight_bellBlock_c3Omega,
        hA, hB, hCC, hDD, hCD, hDC, hEE, hFF, hEF, hFE, hCE, hDE, hCF, hDF, hEC, hED, hFC, hFD,
        mul_zero, add_zero, sub_zero, zero_smul]
    · have hDiff := congrArg (fun M => (M * X).trace) (hOddPopDiff k)
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hDiff
      obtain ⟨d1, hd1⟩ := hBmmPermDiag k
      have hD0 : c3UMM3ᴴ * Matrix.single k k (1 : ℂ) * c3UMM3 =
          Matrix.diagonal (fun i : Bus3 => if c3CyclePow 1 i = k then (1 : ℂ) else 0) :=
        c3UMM3Pow_conj_single_diag 1 k
      rw [hd1, hD0, trace_diag_mul_eq_zero d1 X hDiag, trace_diag_mul_eq_zero _ X hDiag,
        hX.1 k, sub_zero, sub_zero, mul_zero] at hDiff
      exact hDiff

/-! ### 2.5 Assembly of `cell3Ctx`, `cell3Data`, Cell-3 Membership, Negative Schur Form & `DA` Kill -/

/-- Exact `ℚ(i)` inhabitant of `QuantumContext (Fin 3)` for `II_C3_NONSCALAR_K_TWO_SIGN_H`! -/
def cell3Ctx : QuantumContext (Fin 3) where
  ω := c3Omega
  hSep := c3Omega_sep
  LA := c3L
  LB := c3L
  hLA_unit := c3L_unit
  hLB_unit := c3L_unit
  hLA_sim := c3L_sim
  hLB_sim := c3L_sim
  hTO_not_prop := ⟨c3L_not_prop, c3L_not_prop⟩
  hTO_not_same_ray_A := c3_not_same_ray_A
  hTO_not_same_ray_B := c3_not_same_ray_B
  G := c3G
  hG_unit := by rintro W ⟨p, r, j, rfl⟩; exact c3Elem_unitary p r j
  hG_one := ⟨0, 0, 0, c3Elem_zero.symm⟩
  hG_mul := by
    rintro W₁ ⟨p₁, r₁, j₁, rfl⟩ W₂ ⟨p₂, r₂, j₂, rfl⟩
    exact ⟨p₁ + p₂, r₁ + r₂, j₁ + j₂, c3Elem_mul p₁ r₁ j₁ p₂ r₂ j₂⟩
  hG_adj := by
    rintro W ⟨p, r, j, rfl⟩
    exact ⟨p, -r, j, c3Elem_conjTranspose p r j⟩
  hD_mem := ⟨0, 0, 1, c3Elem_D.symm⟩
  T := c3T
  hT_mem := ⟨1, 1, 0, c3Elem_T.symm⟩
  hAnn := by
    rintro W ⟨p, r, j, rfl⟩ X hX
    exact c3Elem_hAnn p r j X hX

/-- Exact `StrictIIContextData cell3Ctx` matching every field literally! -/
def cell3Data : StrictIIContextData cell3Ctx where
  H := c3H
  hH := c3H_props.1
  hd := c3H_props.2.1
  hn := c3H_props.2.2
  hk := c3T_kernel_iff
  f := c3F
  hf := c3F_pm
  hOppBus := c3F_opp
  Ktilde := c3Ktilde
  hKh := c3Ktilde_props.1
  hKsq := c3Ktilde_props.2.1
  hComm := c3Ktilde_props.2.2
  hCompare := by
    have hZeq : reachedOrderReflection cell3Ctx = c3Tᴴ * ((1 : Matter) ⊗ₖ c3ZOrd) * c3T := by
      unfold reachedOrderReflection
      have hO : outputOrderSign (M := Bus3) Prod.fst = (1 : Matter) ⊗ₖ c3ZOrd := by
        rw [c3ZOrd_eq_diag]
        ext ⟨p1, q1, b1⟩ ⟨p2, q2, b2⟩
        by_cases hp : p1 = p2 <;> by_cases hq : q1 = q2 <;> by_cases hb : b1 = b2
        · subst hp; subst hq; subst hb
          fin_cases q1 <;> simp [outputOrderSign, physicalSign, Matrix.kroneckerMap_apply]
        · simp [outputOrderSign, Matrix.kroneckerMap_apply, hb]
        · simp [outputOrderSign, Matrix.kroneckerMap_apply, hq]
        · simp [outputOrderSign, Matrix.kroneckerMap_apply, hq]
        · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp]
        · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp]
        · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp]
        · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp]
      rw [hO]; rfl
    rw [hZeq, c3T_reached_comparison]
    change (c3Ktilde ⊗ₖ Matrix.diagonal c3F) * (cell3Ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 3))) = _
    rw [kronecker_mul_kronecker, Matrix.mul_one]

/-- Literal membership `IICell_C3_NONSCALAR_K_TWO_SIGN_H cell3Ctx cell3Data`! -/
theorem cell3_mem_cell3 : IICell_C3_NONSCALAR_K_TWO_SIGN_H cell3Ctx cell3Data := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · -- `¬ IsScalarK cell3Ctx cell3Data`
    rintro ⟨ε, hε, hEq⟩
    change c3Ktilde * c3OmegaMat = ε • c3OmegaMat at hEq
    have h00 := congrFun (congrFun hEq (0, 0)) (0, 0)
    simp [c3Ktilde_eq_bell, c3OmegaMat, bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM,
      Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h00
    rcases hε with rfl | rfl <;> (have hRe := congrArg Complex.re h00; norm_num at hRe)
  · -- `sectorH c3H c3F 1 ≠ 0`
    intro h0
    have hEnt := congrFun (congrFun h0 ⟨(0, 0), by simp [cell3Data, c3F, zF]⟩)
      ⟨(0, 1), by simp [cell3Data, c3F, zF]⟩
    simp [sectorH, cell3Data, c3H] at hEnt
  · -- `sectorH c3H c3F (-1) ≠ 0`
    intro h0
    have hEnt := congrFun (congrFun h0 ⟨(1, 0), by simp [cell3Data, c3F, zF]⟩)
      ⟨(1, 1), by simp [cell3Data, c3F, zF]⟩
    simp [sectorH, cell3Data, c3H] at hEnt

/-- Admitted `f = +1` sector basis vector `z₀ = e_{(0, 0)}`. -/
private def cell3Z0 : Bus3 → ℂ := Pi.single (0, 0) (1 : ℂ)

private def cell3Rho0 : Matter :=
  (7 / 20 : ℂ) • bPP + (1 / 40 : ℂ) • bmm +
  (3 / 20 : ℂ) • bMM + (19 / 40 : ℂ) • bpp +
  (1 / 8 : ℂ) • bpM + (1 / 8 : ℂ) • bMp

private lemma cell3_terminalMatter_z0 :
    terminalMatter cell3Ctx (Matrix.vecMulVec cell3Z0 (star cell3Z0)) = cell3Rho0 := by
  have hE00 : Matrix.vecMulVec cell3Z0 (star cell3Z0) = Matrix.single (0, 0) (0, 0) (1 : ℂ) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [cell3Z0, Matrix.vecMulVec_apply]
  change partialTraceRight (c3T * (c3OmegaMat ⊗ₖ Matrix.vecMulVec cell3Z0 (star cell3Z0)) * c3Tᴴ) = cell3Rho0
  rw [hE00, c3T, partialTraceRight_bellBlock_c3Omega]
  have hTr1 : (c3UPP * Matrix.single (0, 0) (0, 0) (1 : ℂ) * c3UPPᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, bus3_adj.1, bus3_mul_PP, Matrix.one_mul]
    simp [Matrix.trace]
  have hTr2 : (c3UMM3 * Matrix.single (0, 0) (0, 0) (1 : ℂ) * c3UMM3ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, bus3_adj.2.1, bus3_mul_MM3.2.2.1, Matrix.one_mul]
    simp [Matrix.trace]
  have hP25_0 : c3P25 * Matrix.single (0, 0) (0, 0) (1 : ℂ) = 0 := by
    rw [c3P25_eq_diag]; ext i j; rw [Matrix.diagonal_mul]
    by_cases h : i = (0, 0)
    · subst h; simp
    · simp [Ne.symm h]
  have hP25_0r : Matrix.single (0, 0) (0, 0) (1 : ℂ) * c3P25ᴴ = 0 := by
    rw [bus3_adj.2.2.2.1, c3P25_eq_diag]; ext i j; rw [Matrix.mul_diagonal]
    by_cases h : j = (0, 0)
    · subst h; simp
    · simp [Ne.symm h]
  have hTr3 : (c3P25 * Matrix.single (0, 0) (0, 0) (1 : ℂ) * c3P25ᴴ).trace = 0 := by
    rw [hP25_0, Matrix.zero_mul, Matrix.trace_zero]
  have hTrS (M₁ M₂ : BusMat (Fin 3)) :
      (M₁ * Matrix.single (0, 0) (0, 0) (1 : ℂ) * M₂ᴴ).trace = (M₂ᴴ * M₁) (0, 0) (0, 0) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single (0, 0)]
    · rw [Finset.sum_eq_single (0, 0)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ (0, 0))).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ (0, 0))).elim
  have hTr4 : ((c3UH10 + Complex.I • c3UH01) * Matrix.single (0, 0) (0, 0) (1 : ℂ) *
      (c3UH10 + Complex.I • c3UH01)ᴴ).trace = 1 := by
    rw [hTrS]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, c3UH10, c3UH01, zUH10_25, zUH01_25, zLift_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, map_ofNat]; norm_num
  have hTr5 : (((-Complex.I) • c3UH10 + c3UH01) * Matrix.single (0, 0) (0, 0) (1 : ℂ) *
      ((-Complex.I) • c3UH10 + c3UH01)ᴴ).trace = 1 := by
    rw [hTrS]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, c3UH10, c3UH01, zUH10_25, zUH01_25, zLift_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, map_ofNat]
    ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; norm_num
  have hTr6 : (((-Complex.I) • c3UH10 + c3UH01) * Matrix.single (0, 0) (0, 0) (1 : ℂ) *
      (c3UH10 + Complex.I • c3UH01)ᴴ).trace = -Complex.I := by
    rw [hTrS]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, c3UH10, c3UH01, zUH10_25, zUH01_25, zLift_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, map_ofNat]
    ring
  have hTr7 : ((c3UH10 + Complex.I • c3UH01) * Matrix.single (0, 0) (0, 0) (1 : ℂ) *
      ((-Complex.I) • c3UH10 + c3UH01)ᴴ).trace = Complex.I := by
    rw [hTrS]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, c3UH10, c3UH01, zUH10_25, zUH01_25, zLift_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, map_ofNat]
    ring
  have hTrZ1 : (c3P25 * Matrix.single (0, 0) (0, 0) (1 : ℂ) * (c3UH10 + Complex.I • c3UH01)ᴴ).trace = 0 := by
    rw [hP25_0, Matrix.zero_mul, Matrix.trace_zero]
  have hTrZ2 : (c3P25 * Matrix.single (0, 0) (0, 0) (1 : ℂ) * ((-Complex.I) • c3UH10 + c3UH01)ᴴ).trace = 0 := by
    rw [hP25_0, Matrix.zero_mul, Matrix.trace_zero]
  have hTrZ3 : ((c3UH10 + Complex.I • c3UH01) * Matrix.single (0, 0) (0, 0) (1 : ℂ) * c3P25ᴴ).trace = 0 := by
    rw [Matrix.mul_assoc, hP25_0r, Matrix.mul_zero, Matrix.trace_zero]
  have hTrZ4 : (((-Complex.I) • c3UH10 + c3UH01) * Matrix.single (0, 0) (0, 0) (1 : ℂ) * c3P25ᴴ).trace = 0 := by
    rw [Matrix.mul_assoc, hP25_0r, Matrix.mul_zero, Matrix.trace_zero]
  simp only [hTr1, hTr2, hTr3, hTr4, hTr5, hTr6, hTr7, hTrZ1, hTrZ2, hTrZ3, hTrZ4]
  unfold cell3Rho0
  congr 1 <;> (ring_nf; try rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; norm_num)

/-- Integer PT witness vector `w = (-3, 1, 1, 3)` (`‖w‖² = 20`, `wᴴ ρ₀^{PT} w = -7/20`). -/
private def c3NegVec : Path → ℂ
  | (0, 0) => -3
  | (0, 1) => 1
  | (1, 0) => 1
  | (1, 1) => 3

private lemma c3NegVec_normSq : star c3NegVec ⬝ᵥ c3NegVec = (20 : ℂ) := by
  simp [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, c3NegVec, map_ofNat]
  norm_num

private lemma cell3_PT_rayleigh :
    star c3NegVec ⬝ᵥ (Classification.partialTranspose cell3Rho0 *ᵥ c3NegVec) = (-7 / 20 : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Classification.partialTranspose, cell3Rho0,
    bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM, c3NegVec,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **MAIN OBSTRUCTION THEOREM (`exists_cell3_quantumContext_entangled_neg_schur_countermodel`):**
Exhibits an exact `ℚ(i)` inhabitant `(cell3Ctx, cell3Data, cell3Z0)` of
`IICell_C3_NONSCALAR_K_TWO_SIGN_H` whose terminal matter state on `z₀ = e_{(0, 0)}` simultaneously:
1. FAILS `reachedOrderSchurForm.PosSemidef` at literal `η = 11/1000` (triggering the exact kill criterion!),
2. FAILS `IsPPT` (`¬ (partialTranspose (terminalMatter ...)).PosSemidef`), AND
3. EXCEEDS the literal `1/100 + 1/1000` entanglement threshold (`1/100 + 1/1000 < negativity`,
   with proved `7/400 ≤ negativity`)! -/
theorem exists_cell3_quantumContext_entangled_neg_schur_countermodel :
    ∃ (ctx : QuantumContext (Fin 3)) (d : StrictIIContextData ctx) (z : Bus3 → ℂ),
      IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d ∧
      (∀ i : Bus3, d.f i ≠ 1 → z i = 0) ∧
      (∑ i : Bus3, star (z i) * z i = 1) ∧
      ¬ (reachedOrderSchurForm ctx d.Ktilde d.hKh 1 z).PosSemidef ∧
      ¬ (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))).PosSemidef ∧
      (1 / 100 : ℝ) + 1 / 1000 <
        negativity (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))) := by
  refine ⟨cell3Ctx, cell3Data, cell3Z0, cell3_mem_cell3, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨q, b⟩ hne
    fin_cases q <;> fin_cases b <;> simp [cell3Data, c3F, zF, cell3Z0] at hne ⊢
  · rw [Finset.sum_eq_single ((0 : Qubit), (0 : Fin 3))]
    · simp [cell3Z0]
    · intro x _ hx; simp [cell3Z0, hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- `¬ reachedOrderSchurForm.PosSemidef` via exact single-`z` equivalence from Module #193!
    intro hSchur
    have hPSD := (terminalPT_rankOne_add_margin_posSemidef_iff_reachedOrderSchurForm
      cell3Ctx cell3Data.f cell3Data.hf cell3Data.Ktilde cell3Data.hKh cell3Data.hKsq
      cell3Data.hComm cell3Data.hCompare 1 (Or.inl rfl) cell3Z0
      (fun ⟨q, b⟩ hne => by
        fin_cases q <;> fin_cases b <;> simp [cell3Data, c3F, zF, cell3Z0] at hne ⊢)).mpr hSchur
    have hNN := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 c3NegVec)).1
    change (0 : ℝ) ≤ (star c3NegVec ⬝ᵥ
      ((Classification.partialTranspose
          (terminalMatter cell3Ctx (Matrix.vecMulVec cell3Z0 (star cell3Z0))) +
        (11 / 1000 : ℂ) • (1 : Matter)) *ᵥ c3NegVec)).re at hNN
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, c3NegVec_normSq, cell3_terminalMatter_z0,
      cell3_PT_rayleigh] at hNN
    norm_num at hNN
  · -- `¬ IsPPT`
    intro hPPT
    rw [cell3_terminalMatter_z0] at hPPT
    have hNN := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPPT).2 c3NegVec)).1
    rw [cell3_PT_rayleigh] at hNN
    norm_num at hNN
  · -- `1/100 + 1/1000 < negativity` via exact Rayleigh bound `7/400 ≤ negativity`!
    rw [cell3_terminalMatter_z0]
    have hHerm : (Classification.partialTranspose cell3Rho0).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [Classification.partialTranspose, cell3Rho0, bPP, bMM, bpp, bmm, bpM, bMp,
          vPhiP, vPhiM, vPsiP, vPsiM, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]
    have hTr : (Classification.partialTranspose cell3Rho0).trace = 1 := by
      simp [Classification.partialTranspose, cell3Rho0, bPP, bMM, bpp, bmm, bpM, bMp,
        vPhiP, vPhiM, vPsiP, vPsiM, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    have hNegBound : -(star c3NegVec ⬝ᵥ (Classification.partialTranspose cell3Rho0 *ᵥ c3NegVec)).re /
        (∑ i : Path, Complex.normSq (c3NegVec i)) ≤ negativity (Classification.partialTranspose cell3Rho0) := by
      set M := Classification.partialTranspose cell3Rho0
      rw [negativity_eq_sum_negative M hHerm hTr]
      let U : Matter := hHerm.eigenvectorUnitary
      have hSpec : M = U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ := by
        simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hHerm.spectral_theorem
      let c : Path → ℂ := Uᴴ *ᵥ c3NegVec
      have hcNorm : ∑ i : Path, Complex.normSq (c i) = ∑ i : Path, Complex.normSq (c3NegVec i) := by
        have hDot : star c ⬝ᵥ c = star c3NegVec ⬝ᵥ c3NegVec := by
          calc star (Uᴴ *ᵥ c3NegVec) ⬝ᵥ (Uᴴ *ᵥ c3NegVec)
              = star c3NegVec ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ c3NegVec)) := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
                    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
                  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                    Finset.sum_congr rfl fun k _ => by ring
            _ = star c3NegVec ⬝ᵥ ((U * Uᴴ) *ᵥ c3NegVec) := by rw [Matrix.mulVec_mulVec]
            _ = star c3NegVec ⬝ᵥ c3NegVec := by
                have hUr : U * Uᴴ = 1 := by
                  simpa only [U, Matrix.star_eq_conjTranspose] using
                    Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
                rw [hUr, Matrix.one_mulVec]
        have hL : (star c ⬝ᵥ c).re = ∑ i : Path, Complex.normSq (c i) := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hR : (star c3NegVec ⬝ᵥ c3NegVec).re = ∑ i : Path, Complex.normSq (c3NegVec i) := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [← hL, ← hR, hDot]
      have hQuad : (star c3NegVec ⬝ᵥ (M *ᵥ c3NegVec)).re =
          ∑ i : Path, hHerm.eigenvalues i * Complex.normSq (c i) := by
        have hAdjDot (z : Path → ℂ) : star c3NegVec ⬝ᵥ (U *ᵥ z) = star (Uᴴ *ᵥ c3NegVec) ⬝ᵥ z := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        have hEq : star c3NegVec ⬝ᵥ (M *ᵥ c3NegVec) =
            star c ⬝ᵥ (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) *ᵥ c) := by
          conv_lhs => rw [hSpec]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
        rw [hEq]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : star (c i) * ((hHerm.eigenvalues i : ℂ) * c i) =
            ((hHerm.eigenvalues i * Complex.normSq (c i) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul]
          have hcs : c i * star (c i) = (Complex.normSq (c i) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          rw [← hcs]; ring
        rw [h1, Complex.ofReal_re]
      have hNorm20 : ∑ i : Path, Complex.normSq (c3NegVec i) = 20 := by
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, c3NegVec, Complex.normSq_apply]
        norm_num
      have hNormPos : 0 < ∑ i : Path, Complex.normSq (c3NegVec i) := by rw [hNorm20]; norm_num
      rw [div_le_iff₀ hNormPos]
      have hNeg : -(star c3NegVec ⬝ᵥ (M *ᵥ c3NegVec)).re =
          ∑ i : Path, (-hHerm.eigenvalues i) * Complex.normSq (c i) := by
        rw [hQuad, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hNeg, ← hcNorm]
      calc ∑ i : Path, (-hHerm.eigenvalues i) * Complex.normSq (c i)
          ≤ ∑ i : Path, max 0 (-hHerm.eigenvalues i) * Complex.normSq (c i) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (le_max_right 0 _) (Complex.normSq_nonneg _)
        _ ≤ ∑ i : Path, (∑ j : Path, max 0 (-hHerm.eigenvalues j)) * Complex.normSq (c i) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun j _ => le_max_left (0 : ℝ) (-hHerm.eigenvalues j))
                  (Finset.mem_univ i))
                (Complex.normSq_nonneg _)
        _ = (∑ j : Path, max 0 (-hHerm.eigenvalues j)) * ∑ i : Path, Complex.normSq (c i) := by
            rw [← Finset.mul_sum]
    have hNorm20 : ∑ i : Path, Complex.normSq (c3NegVec i) = 20 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, c3NegVec, Complex.normSq_apply]
      norm_num
    rw [cell3_PT_rayleigh, hNorm20] at hNegBound
    norm_num at hNegBound
    linarith

/-- **EXACT REPAIR WITNESS (`cell3_miracle_killed_by_DA`):**
Adding the sitewise clock arm `DA = sharedTemporalOp cell3Ctx.LA (fun _ => 1)` to ANY
`QuantumContext (Fin 3)` carrying `(c3Omega, c3L, c3T)` IMMEDIATELY yields `False`!
(Witness: `(partialTraceRight ((c3T * DA) * (c3Omega ⊗ E_{(0,0),(1,2)}) * (c3T * DA)ᴴ)) (0,1) (0,0) = 3/40 ≠ 0`
on `E_{(0,0),(1,2)} ∈ Ker_T`!) -/
theorem cell3_miracle_killed_by_DA (ctx : QuantumContext (Fin 3))
    (hω : ctx.ω = c3Omega) (hLA : ctx.LA = c3L) (hT : ctx.T = c3T)
    (hDA : sharedTemporalOp (B := Fin 3) ctx.LA (fun _ => 1) ∈ ctx.G) :
    False := by
  have hE05_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single (0, 0) (1, 2) (1 : ℂ)) := by
    rw [hω, hT]
    change InQuantumShadowKernel c3OmegaMat c3T (Matrix.single (0, 0) (1, 2) (1 : ℂ))
    rw [c3T_kernel_iff]
    refine ⟨fun ⟨q, b⟩ => ?_, ?_⟩
    · fin_cases q <;> fin_cases b <;> simp
    · simp [c3H, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  let DA : Gate (Fin 3) := sharedTemporalOp (B := Fin 3) c3L (fun _ => 1)
  have hTDA_mem : c3T * DA ∈ ctx.G := by
    rw [← hT]
    have hDA' : DA ∈ ctx.G := by simpa [DA, hLA] using hDA
    exact ctx.hG_mul _ ctx.hT_mem _ hDA'
  have hMat := (ctx.hAnn (c3T * DA) hTDA_mem _ hE05_ker).1
  rw [hω] at hMat
  have hEnt := congrFun (congrFun hMat (0, 1)) (0, 0)
  -- Express `DA` cleanly via `orderProj` and `c3L`, and evaluate `partialTraceRight` directly!
  -- Actually `DA = (Z ⊗ 1) ⊗ P_0 + (X ⊗ 1) ⊗ P_1`:
  -- Notice `(Z ⊗ 1)` swaps `bPP ↔ bMM` and `bpp ↔ bmm`; `(X ⊗ 1)` swaps `bPP ↔ bpp` and `bMM ↔ bmm`!
  -- Even simpler: for `E_{(0,0),(1,2)}`, `partialTraceRight ((T * DA) * (ω ⊗ E_{(0,0),(1,2)}) * (T * DA)ᴴ) (0,1) (0,0)`
  -- = `∑ r : Bus3, (matterBlock (T * DA) r (0,0) * ω * (matterBlock (T * DA) r (1,2))ᴴ) (0,1) (0,0)`!
  -- Let's evaluate `matterBlock (c3T * DA) r (0,0)` and `matterBlock (c3T * DA) r (1,2)` cleanly!
  have hDA_col0 : ∀ r : Bus3, matterBlock (c3T * DA) r (0, 0) =
      matterBlock c3T r (0, 0) * (c3Z ⊗ₖ (1 : QMat)) := by
    intro r; ext p q
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, DA, sharedTemporalOp,
      c3L, orderProj, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ((0 : Qubit), (0 : Fin 3))]
    · by_cases hx : x.2 = q.2 <;> simp [Matrix.one_apply, hx]
    · intro m _ hm
      simp [hm]
    · intro h; exact (h (Finset.mem_univ (0, 0))).elim
  have hDA_col5 : ∀ r : Bus3, matterBlock (c3T * DA) r (1, 2) =
      matterBlock c3T r (1, 2) * (c3X ⊗ₖ (1 : QMat)) := by
    intro r; ext p q
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, DA, sharedTemporalOp,
      c3L, orderProj, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ((1 : Qubit), (2 : Fin 3))]
    · by_cases hx : x.2 = q.2 <;> simp [Matrix.one_apply, hx]
    · intro m _ hm
      simp [hm]
    · intro h; exact (h (Finset.mem_univ (1, 2))).elim
  have hPTR_single :
      partialTraceRight ((c3T * DA) * (c3OmegaMat ⊗ₖ Matrix.single (0, 0) (1, 2) (1 : ℂ)) * (c3T * DA)ᴴ) =
      ∑ r : Bus3, matterBlock (c3T * DA) r (0, 0) * c3OmegaMat * (matterBlock (c3T * DA) r (1, 2))ᴴ := by
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single (1, 2)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single (0, 0)]
      · simp
      · intro m _ hm
        exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hm]
      · intro h; exact (h (Finset.mem_univ (0, 0))).elim
    · intro m _ hm
      exact Finset.sum_eq_zero fun x _ => by
        rw [Finset.sum_eq_zero fun y _ => by simp [Ne.symm hm], zero_mul]
    · intro h; exact (h (Finset.mem_univ (1, 2))).elim
  change (partialTraceRight ((c3T * DA) * (c3OmegaMat ⊗ₖ Matrix.single (0, 0) (1, 2) (1 : ℂ)) * (c3T * DA)ᴴ)) (0, 1) (0, 0) = 0 at hEnt
  rw [hPTR_single] at hEnt
  simp_rw [hDA_col0, hDA_col5] at hEnt
  -- Now evaluate the 6 terms `r : Bus3` of `∑ r, matterBlock c3T r (0,0) * (Z⊗1) * ω * (X⊗1)ᴴ * (matterBlock c3T r (1,2))ᴴ`!
  -- Only `r = (0, 0)` and `r = (0, 2)` have BOTH `matterBlock c3T r (0, 0) ≠ 0` and `matterBlock c3T r (1, 2) ≠ 0`!
  have hM : (c3Z ⊗ₖ (1 : QMat)) * c3OmegaMat * (c3X ⊗ₖ (1 : QMat))ᴴ =
      Matrix.of fun p q =>
        match p, q with
        | (0, 0), (0, 0) => (-Complex.I / 16 : ℂ)
        | (0, 0), (0, 1) => (-1 / 16 : ℂ)
        | (0, 0), (1, 0) => (33 / 80 : ℂ)
        | (0, 0), (1, 1) => (-Complex.I / 16 : ℂ)
        | (0, 1), (0, 0) => (1 / 16 : ℂ)
        | (0, 1), (0, 1) => (-Complex.I / 16 : ℂ)
        | (0, 1), (1, 0) => (Complex.I / 16 : ℂ)
        | (0, 1), (1, 1) => (7 / 80 : ℂ)
        | (1, 0), (0, 0) => (-7 / 80 : ℂ)
        | (1, 0), (0, 1) => (Complex.I / 16 : ℂ)
        | (1, 0), (1, 0) => (-Complex.I / 16 : ℂ)
        | (1, 0), (1, 1) => (-1 / 16 : ℂ)
        | (1, 1), (0, 0) => (-Complex.I / 16 : ℂ)
        | (1, 1), (0, 1) => (-33 / 80 : ℂ)
        | (1, 1), (1, 0) => (1 / 16 : ℂ)
        | (1, 1), (1, 1) => (-Complex.I / 16 : ℂ) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [c3Z, c3X, c3OmegaMat, bPP, bMM, bpp, bmm, bpM, bMp, vPhiP, vPhiM, vPsiP, vPsiM,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]; ring)
  have hAssoc : ∀ r : Bus3,
      matterBlock c3T r (0, 0) * (c3Z ⊗ₖ (1 : QMat)) * c3OmegaMat * (matterBlock c3T r (1, 2) * (c3X ⊗ₖ (1 : QMat)))ᴴ =
      matterBlock c3T r (0, 0) * ((c3Z ⊗ₖ (1 : QMat)) * c3OmegaMat * (c3X ⊗ₖ (1 : QMat))ᴴ) * (matterBlock c3T r (1, 2))ᴴ := by
    intro r; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hMB_00 : matterBlock c3T (0, 0) (0, 0) = (3 / 5 : ℂ) • bPP := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]; ring
  have hMB_05 : matterBlock c3T (0, 0) (1, 2) = bmm := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
  have hMB_20 : matterBlock c3T (0, 2) (0, 0) = bmm := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
  have hMB_25 : matterBlock c3T (0, 2) (1, 2) = bPP := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
  have hMB_15 : matterBlock c3T (0, 1) (1, 2) = 0 := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
  have hMB_35 : matterBlock c3T (1, 0) (1, 2) = 0 := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
  have hMB_45 : matterBlock c3T (1, 1) (1, 2) = 0 := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
  have hMB_50 : matterBlock c3T (1, 2) (0, 0) = 0 := by
    ext p q
    simp [matterBlock, Matrix.submatrix_apply, c3T, bellBlock, c3UPP, c3UMM3, c3P25, c3UH10, c3UH01,
      zUPP5, zUMM3, zP25, zUH10_25, zUH01_25, zLift_apply]
  simp_rw [hAssoc, hM] at hEnt
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three] at hEnt
  simp only [hMB_00, hMB_05, hMB_20, hMB_25, hMB_15, hMB_35, hMB_45, hMB_50,
    Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply,
    add_zero, bell_herm.1, bell_herm.2.2.2.1] at hEnt
  simp [bPP, bmm, vPhiP, vPsiM, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hEnt
  have hRe := congrArg Complex.re hEnt
  norm_num at hRe

end Cell3Countermodel

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICell3Obstruction

/-! ## Top-Level Short-Name Exports (`SixBirdsQGGR.Verdict.*`) -/

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
open HeadlineShadowGQuantumB2NativeR2IIFinitePartition
open HeadlineShadowGQuantumB2NativeR2IICell3Obstruction

/-- Short-name export: arbitrary-`|B|` Cell-3 spectral-sector forced structure. -/
theorem ii_cell3_forced_structure
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (d : StrictIIContextData ctx)
    (hC3 : IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d) :
    ((1 : CMatrix Path Path) + d.Ktilde) * ctx.ω.matrix ≠ 0 ∧
    ((1 : CMatrix Path Path) - d.Ktilde) * ctx.ω.matrix ≠ 0 ∧
    (∃ b₁ b₂ : B, b₁ ≠ b₂) ∧
    (∃ X₀ : CMatrix (Qubit × B) (Qubit × B),
      X₀ ≠ 0 ∧
      InQuantumShadowKernel ctx.ω.matrix ctx.T X₀ ∧
      (∀ W ∈ ctx.G,
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X₀) * Wᴴ) = 0 ∧
        ∀ r : Qubit × B, (compressedEffect ctx.ω.matrix W r * X₀).trace = 0)) ∧
    (∀ a b : Qubit × B, d.f a ≠ d.f b →
      InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)) ∧
      ∀ W ∈ ctx.G,
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single a b (1 : ℂ)) * Wᴴ) = 0 ∧
        ∀ r : Qubit × B, (compressedEffect ctx.ω.matrix W r * Matrix.single a b (1 : ℂ)).trace = 0) :=
  cell3_forced_structure ctx d hC3

/-- Short-name export: exact `ℚ(i)` Cell-3 `⟨T, D⟩` countermodel failing `reachedOrderSchurForm`,
`IsPPT`, and `negativity ≤ 1/100 + 1/1000`. -/
theorem ii_cell3_countermodel_exists :
    ∃ (ctx : QuantumContext (Fin 3)) (d : StrictIIContextData ctx) (z : Qubit × Fin 3 → ℂ),
      IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d ∧
      (∀ i : Qubit × Fin 3, d.f i ≠ 1 → z i = 0) ∧
      (∑ i : Qubit × Fin 3, star (z i) * z i = 1) ∧
      ¬ (reachedOrderSchurForm ctx d.Ktilde d.hKh 1 z).PosSemidef ∧
      ¬ (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))).PosSemidef ∧
      (1 / 100 : ℝ) + 1 / 1000 <
        negativity (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))) :=
  exists_cell3_quantumContext_entangled_neg_schur_countermodel

/-- Short-name export: formal refutation of ALL `⟨T, D⟩`-only Cell-3 closures (`False`, `IsPPT`,
`reachedOrderSchurForm ⪰ 0`, and `negativity ≤ 1/100 + 1/1000`), proving a Row-1 Information
Obstruction (`FS13`) on the `QuantumContext`-only interface for `II_C3_NONSCALAR_K_TWO_SIGN_H`. -/
theorem ii_cell3_no_td_only_close :
    ¬ (∀ (ctx : QuantumContext (Fin 3)) (d : StrictIIContextData ctx),
        IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d → False) ∧
    ¬ (∀ (ctx : QuantumContext (Fin 3)) (d : StrictIIContextData ctx) (z : Qubit × Fin 3 → ℂ),
        IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d →
        (∀ i : Qubit × Fin 3, d.f i ≠ 1 → z i = 0) →
        (∑ i : Qubit × Fin 3, star (z i) * z i = 1) →
        (reachedOrderSchurForm ctx d.Ktilde d.hKh 1 z).PosSemidef) ∧
    ¬ (∀ (ctx : QuantumContext (Fin 3)) (d : StrictIIContextData ctx) (z : Qubit × Fin 3 → ℂ),
        IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d →
        (∀ i : Qubit × Fin 3, d.f i ≠ 1 → z i = 0) →
        (∑ i : Qubit × Fin 3, star (z i) * z i = 1) →
        (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))).PosSemidef) ∧
    ¬ (∀ (ctx : QuantumContext (Fin 3)) (d : StrictIIContextData ctx) (z : Qubit × Fin 3 → ℂ),
        IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d →
        (∀ i : Qubit × Fin 3, d.f i ≠ 1 → z i = 0) →
        (∑ i : Qubit × Fin 3, star (z i) * z i = 1) →
        negativity (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))) ≤ (1 / 100 : ℝ) + 1 / 1000) := by
  obtain ⟨ctx, d, z, hC3, hzS, hzN, hNoSchur, hNoPPT, hNegGt⟩ := ii_cell3_countermodel_exists
  refine ⟨fun h => h ctx d hC3,
          fun h => hNoSchur (h ctx d z hC3 hzS hzN),
          fun h => hNoPPT (h ctx d z hC3 hzS hzN),
          fun h => not_lt_of_ge (h ctx d z hC3 hzS hzN) hNegGt⟩

/-- Short-name export: exact sitewise clock-arm `DA` kill witness refuting the Cell-3 countermodel
the moment `DA = sharedTemporalOp ctx.LA (fun _ => 1)` enters `ctx.G`. -/
theorem ii_cell3_miracle_killed_by_DA (ctx : QuantumContext (Fin 3))
    (hω : ctx.ω = cell3Ctx.ω) (hLA : ctx.LA = cell3Ctx.LA) (hT : ctx.T = cell3Ctx.T)
    (hDA : sharedTemporalOp (B := Fin 3) ctx.LA (fun _ => 1) ∈ ctx.G) :
    False :=
  cell3_miracle_killed_by_DA ctx hω hLA hT hDA

end SixBirdsQGGR.Verdict
