import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BFinitePartition
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCloseAll

/-!
# Universal Density-Cone Obstruction to Cone-Only `HasPosReadoutDecomp` &
Case-K1 Active-Sector Structural Theorems for `V2.V.ROWS.Q.1B` Cell `C1`

Strictly additive Lean 4 module under
`WAVE-20261203A-R1-1B-CELL1-DIAG-PPT-NONZERO-PHASE-CLOSE-NEON`
(`V2.V.ROWS.Q.1B`, route `ROUTE-R1-1B-SIGNED-WITNESS`), with ZERO edits to any frozen
upstream Lean file and ZERO extra axioms.

Establishes uniformly across EVERY finite nonempty bus `B` (ZERO `ω`-invertibility,
ZERO word-length restrictions, ZERO unpaid callbacks):

1. **Universal Density-Cone Containment (`r1_1b_density_mem_polytopePF`):**
   Every valid PSD sector density matrix `ρ = sectorBoundaryInput H f s lam σ t ⪰ 0`
   (`lam ≥ 0, ∑ lam = 1, t ≥ 0`, `H` Hermitian zero-diagonal, `sectorH H f s ≠ 0`, `σ = ±1`)
   satisfies `(lam, t) ∈ polytopePF F` for EVERY finite ratio family
   `F ⊆ signedBudgetSet ctx S H f s σ` and EVERY subset `S : Set (Gate B)`.

2. **Universal Cone-Only Obstruction to `HasPosReadoutDecomp`
   (`r1_1b_posDecomp_imp_density_ppt` & `r1_1b_not_posDecomp_of_neg_quad`):**
   Pointwise `HasPosReadoutDecomp ctx S H f s σ η v (ε / 2)` (for all `ε > 0`, unit `v ∈ S^3`)
   unconditionally implies `(terminalPT ctx ρ + η • 1).PosSemidef` on EVERY valid PSD sector
   density matrix `ρ = sectorBoundaryInput H f s lam σ t ⪰ 0`. Consequently, ANY single PSD
   sector density matrix violating `η`-shifted PPT refutes pointwise `HasPosReadoutDecomp` for
   EVERY `S : Set (Gate B)` simultaneously (combining with Phase 0A exact `ℚ` `16 × 16` witness
   `T_bell` to prove cone-duality alone cannot close Cell `C1` without `T * D`, `T^2`, or
   `wordLetters` structure).

3. **Cell `C1` Nonzero Terminal Phase (`r1_1b_cell1_phase_ne_zero`):**
   `CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H` unconditionally implies
   `terminalMatter ctx H ≠ 0 ∧ terminalPT ctx H ≠ 0`.

4. **Case-K1 Active-Sector Localization & Cross-Order Coarrival
   (`r1_1b_case_K1_single_sector_H` & `r1_1b_case_K1_cross_coarrival`):**
   Whenever `K * ctx.ω.matrix = cK • ctx.ω.matrix` (`cK = ±1`), `H` is localized strictly inside
   a SINGLE sign sector `s₀ ∈ {±1}`, every opposite-sector terminal effect `D_k(T)`
   (`cK * σ_k ≠ s₀`) is purely diagonal, and strict B2 rank forces an output `k₀` with
   cross-order coarrival `a.1 = 0, b.1 = 1, f a = f b = cK * σ_{k₀}` and strictly positive
   diagonal weights `(D_{k₀}(T) a a).re > 0, (D_{k₀}(T) b b).re > 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1Obstruction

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
open HeadlineShadowGQuantumB2R3EqEqFibreElim

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

section DensityConeObstruction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- For any two PSD matrices `E, R` on a finite type `α`, `0 ≤ (E * R).trace.re`. -/
private theorem psd_trace_mul_re_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {E R : CMatrix α α} (hE : E.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ (E * R).trace.re := by
  let U : CMatrix α α := hR.isHermitian.eigenvectorUnitary
  let ev : α → ℝ := hR.isHermitian.eigenvalues
  have hevNN : ∀ k : α, 0 ≤ ev k := fun k => hR.eigenvalues_nonneg k
  have hSpec : R = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hR.isHermitian.spectral_theorem
  have hREntry (p q : α) : R p q = ∑ k : α, (ev k : ℂ) * (U p k * star (U q k)) := by
    conv_lhs => rw [hSpec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro r _ hrk; simp [Ne.symm hrk]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  have hExpand :
      (E * R).trace =
        ∑ k : α, (ev k : ℂ) * (star (fun q : α => U q k) ⬝ᵥ (E *ᵥ (fun q : α => U q k))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply]
    have hL :
        (∑ p : α, ∑ q : α, E p q * R q p) =
          ∑ k : α, ∑ p : α, ∑ q : α, (ev k : ℂ) * (star (U p k) * (E p q * U q k)) := by
      simp_rw [hREntry, Finset.mul_sum]
      calc
        ∑ p : α, ∑ q : α, ∑ k : α, E p q * ((ev k : ℂ) * (U q k * star (U p k)))
            = ∑ p : α, ∑ k : α, ∑ q : α, E p q * ((ev k : ℂ) * (U q k * star (U p k))) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ k : α, ∑ p : α, ∑ q : α, E p q * ((ev k : ℂ) * (U q k * star (U p k))) :=
              Finset.sum_comm
        _ = ∑ k : α, ∑ p : α, ∑ q : α, (ev k : ℂ) * (star (U p k) * (E p q * U q k)) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ =>
                Finset.sum_congr rfl fun q _ => by ring
    rw [hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.mul_sum]
  rw [hExpand, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have hQ : (0 : ℂ) ≤ star (fun q : α => U q k) ⬝ᵥ (E *ᵥ (fun q : α => U q k)) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hE).2 (fun q => U q k)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hevNN k) (Complex.le_def.mp hQ).1

omit [DecidableEq B] [Nonempty B] in
private theorem embedSectorPhase_trace_sq_eq (H : BusMat B) (f : Label B → ℂ) (s : ℂ) :
    (embedSectorPhase H f s * embedSectorPhase H f s).trace =
      (sectorH H f s * sectorH H f s).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embedSectorPhase, sectorH,
    Matrix.submatrix_apply]
  have hOuter :
      (∑ i : Label B, ∑ j : Label B,
          (if f i = s ∧ f j = s then H i j else 0) *
            (if f j = s ∧ f i = s then H j i else 0)) =
        ∑ i : Label B, if f i = s then
          ∑ j : Label B, if f j = s then H i j * H j i else 0
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : f i = s
    · simp only [hi, true_and, and_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : f j = s <;> simp [hj]
    · simp [hi]
  rw [hOuter, ← Finset.sum_filter]
  have hInner (i : Label B) :
      (∑ j : Label B, if f j = s then H i j * H j i else 0) =
        ∑ j : {j : Label B // f j = s}, H i j.1 * H j.1 i := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [hInner]
  refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun _ _ => rfl)

/-- **Universal Density-Cone Containment (`sectorBoundaryInput ⪰ 0 ⇒ (λ, t) ∈ polytopePF F`):**
Every valid PSD sector bus density matrix `sectorBoundaryInput H f s lam σ t ⪰ 0` lies inside
`polytopePF F` for EVERY finite ratio family `F ⊆ signedBudgetSet ctx S H f s σ` and EVERY
subset `S : Set (Gate B)`. -/
theorem density_mem_polytopePF (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (f : Label B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (lam : {i : Label B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hDens : (sectorBoundaryInput H f s lam σ t).PosSemidef)
    (F : Finset ({i : Label B // f i = s} → ℝ))
    (hFsub : ∀ q ∈ F, q ∈ signedBudgetSet ctx S H f s σ) :
    (lam, t) ∈ polytopePF F := by
  refine ⟨hlam, hSum, ht, fun q hq => ?_⟩
  have hqMem := hFsub q hq
  -- Extract actual positive readout cone generator `(p, c)` with `0 < σ * c` and `q i = p i / (σ * c)`
  obtain ⟨p, c, hScPos, hEntry, hqEq⟩ :
      ∃ (p : {i : Label B // f i = s} → ℝ) (c : ℝ),
        0 < σ * c ∧ ReadoutConeEntry ctx S H f s p c ∧ q = fun i => p i / (σ * c) := by
    rcases hσ with rfl | rfl
    · simp only [signedBudgetSet, ↓reduceIte, posBudgetSet, Set.mem_setOf_eq] at hqMem
      rcases hqMem with ⟨p, c, hcPos, hE, hqE⟩
      exact ⟨p, c, by simpa using hcPos, hE, by ext i; simp [hqE]⟩
    · have hNe1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [signedBudgetSet, if_neg hNe1, negBudgetSet, Set.mem_setOf_eq] at hqMem
      rcases hqMem with ⟨p, c, hcNeg, hE, hqE⟩
      exact ⟨p, c, by linarith, hE, by ext i; simp [hqE]⟩
  let Hs := sectorH H f s
  let E : CMatrix {i : Label B // f i = s} {i : Label B // f i = s} := sectorSliceMatrix Hs p c
  have hE : E.PosSemidef := readoutConeEntry_posSemidef ctx S H f s hEntry
  let R : CMatrix {i : Label B // f i = s} {i : Label B // f i = s} :=
    (sectorBoundaryInput H f s lam σ t).submatrix Subtype.val Subtype.val
  have hR : R.PosSemidef := hDens.submatrix Subtype.val
  have hTrNN : 0 ≤ (E * R).trace.re := psd_trace_mul_re_nonneg hE hR
  have hEsH : (embedSectorPhase H f s).IsHermitian := embedSectorPhase_isHermitian hH f s
  have hEsNe : embedSectorPhase H f s ≠ 0 := embedSectorPhase_ne_zero_of_sectorH_ne_zero hHsNe
  have hTrNe : (embedSectorPhase H f s * embedSectorPhase H f s).trace ≠ 0 :=
    trace_mul_self_ne_zero_of_isHermitian_ne_zero hEsH hEsNe
  have hREq :
      R = Matrix.diagonal (fun i => (lam i : ℂ)) -
        (((σ * t : ℝ) : ℂ) * ((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹) • Hs := by
    ext i j
    simp only [R, sectorBoundaryInput, embedSectorDiag, embedSectorPhase, Hs, sectorH,
      Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, i.2, j.2, ↓reduceDIte, and_self, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hval]; ring
  have hHsDiag : ∀ i : {i : Label B // f i = s}, Hs i i = 0 := fun i => hd i.1
  have hTrDiagHs (d : {i : Label B // f i = s} → ℝ) :
      (Matrix.diagonal (fun i => (d i : ℂ)) * Hs).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hHsDiag]
  have hTrHsDiag (d : {i : Label B // f i = s} → ℝ) :
      (Hs * Matrix.diagonal (fun i => (d i : ℂ))).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, hHsDiag]
  have hTrER :
      (E * R).trace = (((∑ i, lam i * p i) - (σ * c) * t : ℝ) : ℂ) := by
    rw [show E = Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • Hs from rfl, hREq]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      hTrDiagHs, hTrHsDiag, mul_zero, add_zero, zero_add]
    have hD : (Matrix.diagonal (fun i => (p i : ℂ)) * Matrix.diagonal (fun i => (lam i : ℂ))).trace =
        ((∑ i, lam i * p i : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        ↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hD, ← embedSectorPhase_trace_sq_eq H f s]
    have hCancel :
        ((σ * t : ℝ) : ℂ) * ((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ *
          ((c : ℂ) * (embedSectorPhase H f s * embedSectorPhase H f s).trace) =
          (((σ * c) * t : ℝ) : ℂ) := by
      calc
        ((σ * t : ℝ) : ℂ) * ((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ *
            ((c : ℂ) * (embedSectorPhase H f s * embedSectorPhase H f s).trace)
            = ((σ * t : ℝ) : ℂ) * (c : ℂ) *
                (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ *
                  (embedSectorPhase H f s * embedSectorPhase H f s).trace) := by ring
        _ = ((σ * t : ℝ) : ℂ) * (c : ℂ) * 1 := by rw [inv_mul_cancel₀ hTrNe]
        _ = (((σ * c) * t : ℝ) : ℂ) := by push_cast; ring
    rw [hCancel]
    push_cast; ring
  rw [hTrER, Complex.ofReal_re] at hTrNN
  have hBound : (σ * c) * t ≤ ∑ i, lam i * p i := by linarith
  calc
    t = ((σ * c) * t) / (σ * c) := (mul_div_cancel_left₀ t hScPos.ne').symm
    _ ≤ (∑ i, lam i * p i) / (σ * c) := div_le_div_of_nonneg_right hBound hScPos.le
    _ = ∑ i, lam i * q i := by
          rw [hqEq, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring

/-- **Universal Cone-Only Obstruction to `HasPosReadoutDecomp`:**
If pointwise `HasPosReadoutDecomp ctx S H f s σ η v (ε / 2)` holds for every `ε > 0` and every
unit vector `v ∈ S^3`, then EVERY valid PSD sector bus density matrix
`ρ = sectorBoundaryInput H f s lam σ t ⪰ 0` MUST satisfy
`(terminalPT ctx ρ + η • 1).PosSemidef`. -/
theorem posDecomp_imp_density_ppt (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (f : Label B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (σ η : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hBNe : (signedBudgetSet ctx S H f s σ).Nonempty)
    (hPointwise : ∀ ε : ℝ, 0 < ε →
      ∀ v : Path → ℂ, (∑ p : Path, ‖v p‖ ^ 2 = 1) →
        HasPosReadoutDecomp ctx S H f s σ η v (ε / 2))
    (lam : {i : Label B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hDens : (sectorBoundaryInput H f s lam σ t).PosSemidef) :
    (terminalPT ctx (sectorBoundaryInput H f s lam σ t) + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  refine posSemidef_of_forall_pos_add_smul_one _ fun ε hε => ?_
  obtain ⟨F, _, hFsub, hPencil⟩ :=
    exists_finite_polytope_of_pointwise_posReadoutDecomp ctx S H hH f s σ η hσ hBNe ε hε
      (hPointwise ε hε)
  have hMem : (lam, t) ∈ polytopePF F :=
    density_mem_polytopePF ctx S H hH hd f s hHsNe σ hσ lam hlam hSum t ht hDens F hFsub
  have hEq :
      terminalPT ctx (sectorBoundaryInput H f s lam σ t) + ((η : ℝ) : ℂ) • (1 : Matter) +
        ((ε : ℝ) : ℂ) • (1 : Matter) =
      sectorBoundaryPencil ctx H f s σ (η + ε) (lam, t) := by
    unfold sectorBoundaryPencil
    have hCast : ((η + ε : ℝ) : ℂ) = ((η : ℝ) : ℂ) + ((ε : ℝ) : ℂ) := by push_cast; ring
    rw [hCast, add_smul, add_assoc]
  rw [hEq]
  exact hPencil (lam, t) hMem

/-- **Direct Contrapositive Refutation of Pointwise `HasPosReadoutDecomp`:**
If ANY valid PSD sector density matrix `ρ = sectorBoundaryInput H f s lam σ t ⪰ 0` admits a
vector `v : Path → ℂ` with `(star v ⬝ᵥ (terminalPT ctx ρ + η • 1) *ᵥ v).re < 0`, then pointwise
`HasPosReadoutDecomp` at `η` fails for EVERY `S : Set (Gate B)` simultaneously. -/
theorem not_posDecomp_of_density_neg_quad (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (f : Label B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (σ η : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hBNe : (signedBudgetSet ctx S H f s σ).Nonempty)
    (lam : {i : Label B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hDens : (sectorBoundaryInput H f s lam σ t).PosSemidef)
    (v : Path → ℂ)
    (hNeg : (star v ⬝ᵥ
      (terminalPT ctx (sectorBoundaryInput H f s lam σ t) +
        ((η : ℝ) : ℂ) • (1 : Matter)).mulVec v).re < 0) :
    ¬ (∀ ε : ℝ, 0 < ε →
      ∀ w : Path → ℂ, (∑ p : Path, ‖w p‖ ^ 2 = 1) →
        HasPosReadoutDecomp ctx S H f s σ η w (ε / 2)) := by
  intro hPointwise
  have hPSD :=
    posDecomp_imp_density_ppt ctx S H hH hd f s hHsNe σ η hσ hBNe hPointwise
      lam hlam hSum t ht hDens
  have hNN : 0 ≤ (star v ⬝ᵥ
      (terminalPT ctx (sectorBoundaryInput H f s lam σ t) +
        ((η : ℝ) : ℂ) • (1 : Matter)).mulVec v).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 v)).1
  linarith

end DensityConeObstruction

section Cell1AndCaseK1Structure

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Cell `C1` Nonzero Terminal Phase:**
Every instance in `CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H` has strictly nonzero
`terminalMatter ctx H` and `terminalPT ctx H`. -/
theorem cell1_phase_ne_zero (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hC1 : CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H) :
    terminalMatter ctx H ≠ 0 ∧ terminalPT ctx H ≠ 0 := by
  have hNotZero := hC1.2
  unfold AllDecoupledZeroPhase1B at hNotZero
  push_neg at hNotZero
  obtain ⟨f, Ktilde, _, _, _, _, _, _, s, _, hHsNe, hPTsNe⟩ := hNotZero
  have hEq := terminalPT_embedSectorPhase_eq ctx H hH hd hn hk f s hHsNe
  have hTPT_smul (c : ℂ) (X : BusMat B) : terminalPT ctx (c • X) = c • terminalPT ctx X := by
    have hM : terminalMatter ctx (c • X) = c • terminalMatter ctx X := by
      unfold terminalMatter
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      ext p q; simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [terminalPT, Classification.partialTranspose, hM]
  have hPTHNe : terminalPT ctx H ≠ 0 := by
    intro hZero
    rw [hTPT_smul, hTPT_smul, hZero, smul_zero] at hEq
    have hEsH := embedSectorPhase_isHermitian hH f s
    have hEsNe := embedSectorPhase_ne_zero_of_sectorH_ne_zero hHsNe
    have hTrNe := trace_mul_self_ne_zero_of_isHermitian_ne_zero hEsH hEsNe
    have hSc := congrArg (fun M : Matter =>
      (embedSectorPhase H f s * embedSectorPhase H f s).trace • M) hEq
    dsimp only at hSc
    rw [smul_smul, mul_inv_cancel₀ hTrNe, one_smul, smul_zero] at hSc
    exact hPTsNe hSc
  refine ⟨?_, hPTHNe⟩
  intro hMatZero
  apply hPTHNe
  unfold terminalPT
  rw [hMatZero]
  rfl

/-- **Case-K1 Exact Sector Support of Terminal Population Effects:**
Whenever `K * ctx.ω.matrix = cK • ctx.ω.matrix` (`cK = ±1`), every nonzero entry
`(compressedEffect ctx.ω.matrix ctx.T k) i j ≠ 0` satisfies
`f i = cK * (if k.1 = 0 then 1 else -1)` and `f j = cK * (if k.1 = 0 then 1 else -1)`. -/
theorem case_K1_effect_support (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (k i j : Label B) (hNe : compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0) :
    f i = cK * (if k.1 = 0 then (1 : ℂ) else -1) ∧
    f j = cK * (if k.1 = 0 then (1 : ℂ) else -1) := by
  let Z : Gate B := outputOrderSign (M := Label B) Prod.fst
  let J : Gate B := reachedOrderReflection ctx
  let σk : ℂ := if k.1 = 0 then (1 : ℂ) else -1
  let Pk : Gate B := ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T
  have hPkJ : Pk * J = σk • Pk := by
    have hTunit := (ctx.hG_unit ctx.T ctx.hT_mem).2
    have hMid : ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * Z =
        σk • ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
      ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩
      simp only [Z, outputOrderSign, σk, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h1 : k = l₁ ∧ k = l₂
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases hp : p₁ = p₂ <;> simp [hp, mul_comm]
      · simp [h1]
    calc
      Pk * J = ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * (ctx.T * ctx.Tᴴ) * Z * ctx.T := by
            simp only [Pk, J, Z, reachedOrderReflection, Matrix.mul_assoc]
      _ = ctx.Tᴴ * (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * Z) * ctx.T := by
            rw [hTunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ctx.Tᴴ * (σk • ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) * ctx.T := by
            rw [hMid]
      _ = σk • Pk := by
            simp only [Pk, Matrix.mul_smul, Matrix.smul_mul]
  have hJX (X : BusMat B) :
      J * (ctx.ω.matrix ⊗ₖ X) = cK • (ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X)) := by
    have hSplit : ctx.ω.matrix ⊗ₖ X = (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * ((1 : Matter) ⊗ₖ X) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hSplit, ← Matrix.mul_assoc, hCompare, hK1, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.smul_kronecker]
  have hEntryEq (a b : Label B) :
      σk * compressedEffect ctx.ω.matrix ctx.T k a b =
        cK * (compressedEffect ctx.ω.matrix ctx.T k a b * f b) := by
    let X : BusMat B := Matrix.single b a (1 : ℂ)
    have hTr1 :
        (Pk * J * (ctx.ω.matrix ⊗ₖ X)).trace =
          σk * (compressedEffect ctx.ω.matrix ctx.T k * X).trace := by
      rw [hPkJ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hD : (compressedEffect ctx.ω.matrix ctx.T k * X).trace =
          (Pk * (ctx.ω.matrix ⊗ₖ X)).trace :=
        compressedOpEffect_trace_duality ctx.ω.matrix Pk X
      rw [← hD]
    have hTr2 :
        (Pk * (J * (ctx.ω.matrix ⊗ₖ X))).trace =
          cK * (compressedEffect ctx.ω.matrix ctx.T k * (Matrix.diagonal f * X)).trace := by
      rw [hJX X, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hD : (compressedEffect ctx.ω.matrix ctx.T k * (Matrix.diagonal f * X)).trace =
          (Pk * (ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X))).trace :=
        compressedOpEffect_trace_duality ctx.ω.matrix Pk (Matrix.diagonal f * X)
      rw [← hD]
    have hEqTr :
        σk * (compressedEffect ctx.ω.matrix ctx.T k * X).trace =
          cK * (compressedEffect ctx.ω.matrix ctx.T k * (Matrix.diagonal f * X)).trace := by
      rw [← hTr1, ← hTr2, Matrix.mul_assoc]
    have hTrSingle (M : BusMat B) : (M * Matrix.single b a (1 : ℂ)).trace = M a b := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [Ne.symm hxb]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      · intro x _ hxa
        refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxa]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    rw [hTrSingle, ← Matrix.mul_assoc, hTrSingle, Matrix.mul_diagonal] at hEqTr
    exact hEqTr
  have hcKsq : cK * cK = 1 := by rcases hcK with rfl | rfl <;> norm_num
  have hRight (a b : Label B) (hab : compressedEffect ctx.ω.matrix ctx.T k a b ≠ 0) :
      f b = cK * σk := by
    have h1 := hEntryEq a b
    have h2 : σk = cK * f b := by
      apply mul_right_cancel₀ hab
      calc
        σk * compressedEffect ctx.ω.matrix ctx.T k a b
            = cK * (compressedEffect ctx.ω.matrix ctx.T k a b * f b) := h1
        _ = (cK * f b) * compressedEffect ctx.ω.matrix ctx.T k a b := by ring
    calc
      f b = (cK * cK) * f b := by rw [hcKsq, one_mul]
      _ = cK * (cK * f b) := by ring
      _ = cK * σk := by rw [← h2]
  have hHerm : (compressedEffect ctx.ω.matrix ctx.T k).IsHermitian :=
    (compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive ctx.T k).isHermitian
  have hjiNe : compressedEffect ctx.ω.matrix ctx.T k j i ≠ 0 := by
    have hji : compressedEffect ctx.ω.matrix ctx.T k j i =
        star (compressedEffect ctx.ω.matrix ctx.T k i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq j) i).symm
    rw [hji]
    exact star_ne_zero.mpr hNe
  exact ⟨hRight j i hjiNe, hRight i j hNe⟩

/-- **Case-K1 Single-Sector Localization of `H` & Opposite-Sector Diagonality:**
In Case K1 (`K * ctx.ω.matrix = cK • ctx.ω.matrix`, `cK = ±1`), `H` is supported strictly
inside a single sign sector `s₀ ∈ {±1}`, and every terminal effect `D_k(T)` in the opposite
output order (`cK * σ_k ≠ s₀`) is purely diagonal. -/
theorem case_K1_single_sector_H (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ s₀ : ℂ, (s₀ = 1 ∨ s₀ = -1) ∧
      (∀ i j : Label B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      (∀ k : Label B, cK * (if k.1 = 0 then (1 : ℂ) else -1) ≠ s₀ →
        ∀ i j : Label B, i ≠ j → compressedEffect ctx.ω.matrix ctx.T k i j = 0) := by
  obtain ⟨⟨jp, pp, cp, hcpPos, _, hEqJp⟩, _⟩ :=
    exists_terminal_pop_pos_and_neg_coeff ctx H hH hd hn hk
  let s₀ : ℂ := cK * (if jp.1 = 0 then (1 : ℂ) else -1)
  have hs₀ : s₀ = 1 ∨ s₀ = -1 := by
    dsimp only [s₀]
    rcases hcK with rfl | rfl <;> by_cases hjp : jp.1 = 0 <;> simp [hjp]
  have hSuppH : ∀ i j : Label B, H i j ≠ 0 → f i = s₀ ∧ f j = s₀ := by
    intro i j hHij
    have hij : i ≠ j := fun eq => hHij (eq ▸ hd i)
    have hDne : compressedEffect ctx.ω.matrix ctx.T jp i j ≠ 0 := by
      rw [hEqJp]
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply,
        smul_eq_mul]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcpPos.ne') hHij
    exact case_K1_effect_support ctx K f hCompare cK hcK hK1 jp i j hDne
  refine ⟨s₀, hs₀, hSuppH, ?_⟩
  intro k hkOpp i j hij
  obtain ⟨c, hc⟩ := offDiag_proportional_to_H_of_mem_G ctx H hH hd hn hk ctx.hT_mem k
  rw [hc i j hij]
  by_cases hHij : H i j = 0
  · simp [hHij]
  · have hfi : f i = s₀ := (hSuppH i j hHij).1
    by_contra hNe
    have hDne : compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0 := by rwa [hc i j hij]
    have hfi' : f i = cK * (if k.1 = 0 then (1 : ℂ) else -1) :=
      (case_K1_effect_support ctx K f hCompare cK hcK hK1 k i j hDne).1
    exact hkOpp (hfi'.symm.trans hfi)

/-- **Case-K1 Forced Cross-Order Coarrival:**
In Case K1 (`K * ctx.ω.matrix = cK • ctx.ω.matrix`, `cK = ±1`), strict B2 rank forces an
output label `k₀ : Label B` and input labels `a, b : Label B` of OPPOSITE physical orders
(`a.1 = 0`, `b.1 = 1`) lying in the SAME `f`-sector `cK * σ_{k₀}` with strictly positive
diagonal weights `(D_{k₀}(T) a a).re > 0` and `(D_{k₀}(T) b b).re > 0`. -/
theorem case_K1_cross_coarrival (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ k₀ a b : Label B,
      f a = cK * (if k₀.1 = 0 then (1 : ℂ) else -1) ∧
      f b = cK * (if k₀.1 = 0 then (1 : ℂ) else -1) ∧
      a.1 = 0 ∧ b.1 = 1 ∧
      0 < (compressedEffect ctx.ω.matrix ctx.T k₀ a a).re ∧
      0 < (compressedEffect ctx.ω.matrix ctx.T k₀ b b).re := by
  have hNotSep :
      ¬ (∀ k : Label B,
          (∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0) ∨
          (∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0)) :=
    fun hSep => ctx_strict_b2_orderSeparated_false ctx H hd hn hk hSep
  push_neg at hNotSep
  obtain ⟨k₀, ⟨b, hb1, hbNe⟩, ⟨a, ha0, haNe⟩⟩ := hNotSep
  have hfa := (case_K1_effect_support ctx K f hCompare cK hcK hK1 k₀ a a haNe).1
  have hfb := (case_K1_effect_support ctx K f hCompare cK hcK hK1 k₀ b b hbNe).1
  have hPSD := compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive ctx.T k₀
  have hDiagPos (x : Label B) (hxNe : compressedEffect ctx.ω.matrix ctx.T k₀ x x ≠ 0) :
      0 < (compressedEffect ctx.ω.matrix ctx.T k₀ x x).re := by
    have hDot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 (Pi.single x (1 : ℂ))
    have hEval : star (Pi.single x (1 : ℂ)) ⬝ᵥ
        (compressedEffect ctx.ω.matrix ctx.T k₀ *ᵥ Pi.single x (1 : ℂ)) =
        compressedEffect ctx.ω.matrix ctx.T k₀ x x := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hEval] at hDot
    have hReNN := (Complex.le_def.mp hDot).1
    have hIm0 := (Complex.le_def.mp hDot).2
    refine lt_of_le_of_ne hReNN (fun hEq => hxNe (Complex.ext hEq.symm hIm0.symm))
  exact ⟨k₀, a, b, hfa, hfb, ha0, hb1, hDiagPos a haNe, hDiagPos b hbNe⟩

end Cell1AndCaseK1Structure

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1Obstruction

namespace SixBirdsQGGR.Verdict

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
open HeadlineShadowGQuantumB2NativeR1BCell1Obstruction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Short-name top-level export: every PSD sector density matrix lies in `polytopePF F`. -/
theorem r1_1b_density_mem_polytopePF (ctx : QuantumContext B)
    (S : Set (CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (f : Qubit × B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (lam : {i : Qubit × B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hDens : (sectorBoundaryInput H f s lam σ t).PosSemidef)
    (F : Finset ({i : Qubit × B // f i = s} → ℝ))
    (hFsub : ∀ q ∈ F, q ∈ signedBudgetSet ctx S H f s σ) :
    (lam, t) ∈ polytopePF F :=
  density_mem_polytopePF ctx S H hH hd f s hHsNe σ hσ lam hlam hSum t ht hDens F hFsub

/-- Short-name top-level export: pointwise `HasPosReadoutDecomp` implies shifted-PPT on every
valid PSD sector bus density matrix. -/
theorem r1_1b_posDecomp_imp_density_ppt (ctx : QuantumContext B)
    (S : Set (CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (f : Qubit × B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (σ η : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hBNe : (signedBudgetSet ctx S H f s σ).Nonempty)
    (hPointwise : ∀ ε : ℝ, 0 < ε →
      ∀ v : Path → ℂ, (∑ p : Path, ‖v p‖ ^ 2 = 1) →
        HasPosReadoutDecomp ctx S H f s σ η v (ε / 2))
    (lam : {i : Qubit × B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hDens : (sectorBoundaryInput H f s lam σ t).PosSemidef) :
    (terminalPT ctx (sectorBoundaryInput H f s lam σ t) +
      ((η : ℝ) : ℂ) • (1 : CMatrix Path Path)).PosSemidef :=
  posDecomp_imp_density_ppt ctx S H hH hd f s hHsNe σ η hσ hBNe hPointwise
    lam hlam hSum t ht hDens

/-- Short-name top-level export: any single PSD sector density matrix violating `η`-shifted PPT
refutes pointwise `HasPosReadoutDecomp` for every `S`. -/
theorem r1_1b_not_posDecomp_of_neg_quad (ctx : QuantumContext B)
    (S : Set (CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (f : Qubit × B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (σ η : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hBNe : (signedBudgetSet ctx S H f s σ).Nonempty)
    (lam : {i : Qubit × B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hDens : (sectorBoundaryInput H f s lam σ t).PosSemidef)
    (v : Path → ℂ)
    (hNeg : (star v ⬝ᵥ
      (terminalPT ctx (sectorBoundaryInput H f s lam σ t) +
        ((η : ℝ) : ℂ) • (1 : CMatrix Path Path)).mulVec v).re < 0) :
    ¬ (∀ ε : ℝ, 0 < ε →
      ∀ w : Path → ℂ, (∑ p : Path, ‖w p‖ ^ 2 = 1) →
        HasPosReadoutDecomp ctx S H f s σ η w (ε / 2)) :=
  not_posDecomp_of_density_neg_quad ctx S H hH hd f s hHsNe σ η hσ hBNe
    lam hlam hSum t ht hDens v hNeg

/-- Short-name top-level export: Cell `C1` forces nonzero `terminalMatter ctx H` and
`terminalPT ctx H`. -/
theorem r1_1b_cell1_phase_ne_zero (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hC1 : CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H) :
    terminalMatter ctx H ≠ 0 ∧ terminalPT ctx H ≠ 0 :=
  cell1_phase_ne_zero ctx H hH hd hn hk hC1

/-- Short-name top-level export: Case-K1 single-sector localization of `H` and opposite-sector
diagonality of `D_k(T)`. -/
theorem r1_1b_case_K1_single_sector_H (ctx : QuantumContext B)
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
      (∀ k : Qubit × B, cK * (if k.1 = 0 then (1 : ℂ) else -1) ≠ s₀ →
        ∀ i j : Qubit × B, i ≠ j → compressedEffect ctx.ω.matrix ctx.T k i j = 0) :=
  case_K1_single_sector_H ctx K f hCompare cK hcK hK1 H hH hd hn hk

/-- Short-name top-level export: Case-K1 forced cross-order coarrival inside a single `f`-sector. -/
theorem r1_1b_case_K1_cross_coarrival (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cK : ℂ) (hcK : cK = 1 ∨ cK = -1) (hK1 : K * ctx.ω.matrix = cK • ctx.ω.matrix)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ k₀ a b : Qubit × B,
      f a = cK * (if k₀.1 = 0 then (1 : ℂ) else -1) ∧
      f b = cK * (if k₀.1 = 0 then (1 : ℂ) else -1) ∧
      a.1 = 0 ∧ b.1 = 1 ∧
      0 < (compressedEffect ctx.ω.matrix ctx.T k₀ a a).re ∧
      0 < (compressedEffect ctx.ω.matrix ctx.T k₀ b b).re :=
  case_K1_cross_coarrival ctx K f hCompare cK hcK hK1 H hd hn hk

end SixBirdsQGGR.Verdict
