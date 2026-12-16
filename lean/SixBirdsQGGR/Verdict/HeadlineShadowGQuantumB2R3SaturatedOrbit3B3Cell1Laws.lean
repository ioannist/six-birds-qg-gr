import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition

/-!
# Zero-`hSliceA` Structural Laws, `|B| = 2` Unconditional Closure & Cell 1 Extraction (`V2.V.ROWS.Q.3.3B3`)

**Wave:** `WAVE-20261203A-3B3-CELL1-ZERO-PHASE-NONPPT-DIAG-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.3B3`
**Route:** `ROUTE-3B3-ADMITTED-TERMINAL-FULLSUM`

Imports ONLY frozen verified module `HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition.lean`
with ZERO edits to any frozen upstream file, ZERO extra axioms, and ZERO `hSliceA`/`hSliceB`
hypotheses.

## Main Unconditional Results (Arbitrary Finite Nonempty `B`, ZERO `hSliceA`/`hSliceB`)

1. **Section 1 — Cell 1 (`3B3_C1_ZERO_PHASE_NONPPT_DIAG`) Structural Extraction:**
   - `r3_3B3_cell1_all_offdiag_fullMatterBlock_zero`: from `HasTerminalZeroPhaseEdge3B3 ctx H`,
     proves `∀ i j, i ≠ j → fullMatterBlock ctx.ω.matrix ctx.T i j = 0`.
   - `r3_3B3_cell1_exists_nonppt_matterBlock`: from `¬ HasAllOccupiedBasisPPT3B3 ctx ρ`, extracts
     explicit `(i₀, m₀)` with `ρ i₀ i₀ ≠ 0` and `¬ (PT (matterBlock ω T m₀ i₀ i₀)).PosSemidef`.
   - `r3_3B3_cell1_not_pairWord`: proves `¬ Is3B3PairWord ctx w` directly from `Cell3B3_C1`.

2. **Section 2 — Law 1 (Zero-`hSliceA` Clock-Sector Split Preservation):**
   - `isR3SplitOrLocal_conjTranspose`: adjoint closure of `IsR3SplitOrLocal` for unitary site gates.
   - `r3_3B3_splitA_busDiagA_equal_on_targets` & `unitary_prop_of_offdiag_conj_eq`.
   - `r3_3B3_splitA_preserves_order_sector` & `r3_3B3_splitB_preserves_order_sector`: EVERY split
     pair `(u, j) → (m0, m1)` of EVERY `IsR3SplitOrLocal` gate in `ctx.G` satisfies
     **`u.1 = j.1 ∧ m0.1 = m1.1`** (using ONLY `ctx.hD_mem`, `ctx.hTO_not_prop`, `hEqA`/`hEqB`,
     `|c₀| ≥ 3`, and `r3_3B3_no_terminal_of_maxComp_le_two` — ZERO `hSliceA`/`hSliceB`!).

3. **Section 3 — Law 2 (Zero-`hSliceA` Local-Gate Split-Pair Proportionality & Sector Lock):**
   - `r3_3B3_localA_proportional_on_splitA_pair`: any `siteA` local gate `g₂` (`IsR3SplitOrLocal g₂ ∅`)
     acts by proportional `2 × 2` unitaries (`∃ c, c * star c = 1 ∧ U m0 = c • U m1`) on every
     split target pair `(m0, m1)` of every `siteA` split gate `g₁` (ruling out the `g₂ * g₁`
     non-PPT gadget of Phase 0A Suite 2 unconditionally!).
   - `r3_3B3_localA_preserves_splitA_sector` & `r3_3B3_localB_preserves_splitA_sector`: every
     `siteA` OR `siteB` local gate preserves sector equality `(σ m0).1 = (σ m1).1` on every split
     target pair `(m0, m1)`.

4. **Section 4 — Law 3 (Zero-`hSliceA`, Zero-`|c₀| ≥ 3` Opposite-Site Same-Pair Impossibility):**
   - `r3_3B3_no_same_pair_splitB_after_splitA`: if `g_A` (`siteA` split) has split pair
     `(u, j) → (m0, m1)` and `g_B` (`siteB` split) also has `(m0, m1)` as a split pair, then
     `False` via an explicit `2 × 2` off-diagonal minor (`|M₁ u j|² = 1/4 ≠ 0`)!

5. **Section 5 — Unconditional `|B| = 2` (`Fintype.card B = 2`) Whole-Word Closure:**
   - `b2r3_3b3_cardB_two_not_gie`: combining Laws 1 & 2, proves that when `Fintype.card B = 2`,
     EVERY legal `Is3B3LegalWord ctx w` (arbitrary length, ZERO `hSliceA`/`hSliceB`, ZERO unpaid
     callbacks!) satisfies scalar adjoint order reflection
     `∃ f, ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ = Matrix.diagonal (fun i => if f i.2 = 0 then 1 else -1)`,
     discharging `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`!
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3Finish3B3 HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3PrefixMatter3B3 HeadlineShadowGQuantumB2R3PrefixSplit3B3
open HeadlineShadowGQuantumB2R3SplitProj3B3 HeadlineShadowGQuantumB2R3PairAppend3B3
open HeadlineShadowGQuantumB2R3FirstExitOrbit3B3 HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## Section 1: Cell 1 (`3B3_C1_ZERO_PHASE_NONPPT_DIAG`) Structural Extraction -/

section Cell1Extraction

theorem r3_3B3_cell1_all_offdiag_fullMatterBlock_zero [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hZ : HasTerminalZeroPhaseEdge3B3 ctx H) :
    ∀ i j : Bus B, i ≠ j → fullMatterBlock ctx.ω.matrix ctx.T i j = 0 := by
  obtain ⟨r₀, s₀, hPivot, hZero⟩ := hZ
  intro i j hij
  rw [fullMatterBlock_eq_phase_smul ctx H hDiag hKern ctx.T ctx.hT_mem r₀ s₀ hPivot i j hij,
    hZero, smul_zero, smul_zero]

theorem r3_3B3_cell1_exists_nonppt_matterBlock [Nonempty B]
    (ctx : QuantumContext B) (ρ : CMatrix (Bus B) (Bus B))
    (hNP : ¬ HasAllOccupiedBasisPPT3B3 ctx ρ) :
    ∃ i₀ m₀ : Bus B, ρ i₀ i₀ ≠ 0 ∧
      ¬ (Classification.partialTranspose (matterBlock ctx.ω.matrix ctx.T m₀ i₀ i₀)).PosSemidef := by
  unfold HasAllOccupiedBasisPPT3B3 at hNP
  push_neg at hNP
  obtain ⟨i₀, hOcc, hNotPPT⟩ := hNP
  by_contra hAll
  push_neg at hAll
  apply hNotPPT
  rw [fullMatterBlock, Classification.partialTranspose_sum]
  exact Matrix.posSemidef_sum _ fun m _ => hAll i₀ m hOcc

theorem r3_3B3_cell1_not_pairWord [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B))
    (hNP : ¬ HasAllOccupiedBasisPPT3B3 ctx ρ) :
    ¬ Is3B3PairWord ctx w := by
  intro hPW
  unfold HasAllOccupiedBasisPPT3B3 at hNP
  push_neg at hNP
  obtain ⟨i₀, _, hNotPPT⟩ := hNP
  apply hNotPPT
  exact r3_3B3_pairWord_basis_ppt ctx H hH hDiag hNe hKern w hLeg.1 hTerm hPW i₀

end Cell1Extraction

/-! ## Section 2: Unified Bus-Diagonal Alice-Operator Test & Law 1 (Clock-Sector Split Preservation) -/

section Law1ClockSectorPreservation

private lemma qubit_one_sub_ne' (c : Qubit) : 1 - c ≠ c := by
  fin_cases c <;> decide

private lemma qubit_eq_or_one_sub (c a : Qubit) : a = c ∨ a = 1 - c := by
  fin_cases c <;> fin_cases a <;> decide

private lemma qubit_one_sub_one_sub (c : Qubit) : 1 - (1 - c) = c := by
  fin_cases c <;> decide

private lemma unit_phase_ne_zero {z : ℂ} (hz : z * star z = 1) : z ≠ 0 := by
  intro h0; rw [h0, zero_mul] at hz; exact zero_ne_one hz

private lemma complex_sum_mul_star_eq_zero_iff {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i : ι, f i * star (f i)) = 0 ↔ ∀ i : ι, f i = 0 := by
  constructor
  · intro h i
    have hre : (∑ j : ι, (f j * star (f j)).re) = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (f j * star (f j)).re := fun j _ => by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]
      nlinarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre i (Finset.mem_univ i)
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at hi
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  · intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h i, zero_mul]

/-- Exact `2 × 2` unitary proportionality lemma:
if unitaries `U, V` satisfy `(Uᴴ * M * U) cu (1 - cu) = (Vᴴ * M * V) cu (1 - cu)` for all
`2 × 2` matrices `M`, then `∃ c, c * star c = 1 ∧ U = c • V`! -/
theorem unitary_prop_of_offdiag_conj_eq (U V : QMat)
    (hUl : Uᴴ * U = 1) (hVl : Vᴴ * V = 1) (cu : Qubit)
    (hEq : ∀ M : QMat, (Uᴴ * M * U) cu (1 - cu) = (Vᴴ * M * V) cu (1 - cu)) :
    ∃ c : ℂ, c * star c = 1 ∧ U = c • V := by
  have hEntry (p q : Qubit) : star (U p cu) * U q (1 - cu) = star (V p cu) * V q (1 - cu) := by
    have hM := hEq (Matrix.single p q (1 : ℂ))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply] at hM
    have hLHS :
        (∑ x : Qubit, (∑ y : Qubit, star (U y cu) * (if p = y ∧ q = x then (1 : ℂ) else 0)) * U x (1 - cu)) =
        star (U p cu) * U q (1 - cu) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro y _ hyp; simp [Ne.symm hyp]
        · simp
      · intro x _ hxq
        have h0 : (∑ y : Qubit, star (U y cu) * (if p = y ∧ q = x then (1 : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hxq]
        rw [h0, zero_mul]
      · simp
    have hRHS :
        (∑ x : Qubit, (∑ y : Qubit, star (V y cu) * (if p = y ∧ q = x then (1 : ℂ) else 0)) * V x (1 - cu)) =
        star (V p cu) * V q (1 - cu) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro y _ hyp; simp [Ne.symm hyp]
        · simp
      · intro x _ hxq
        have h0 : (∑ y : Qubit, star (V y cu) * (if p = y ∧ q = x then (1 : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hxq]
        rw [h0, zero_mul]
      · simp
    rw [hLHS, hRHS] at hM
    exact hM
  let c : ℂ := ∑ p : Qubit, U p cu * star (V p cu)
  have hUnorm (a : Qubit) : ∑ p : Qubit, star (U p a) * U p a = 1 := by
    have h := congrFun (congrFun hUl a) a
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hVnorm (a : Qubit) : ∑ p : Qubit, star (V p a) * V p a = 1 := by
    have h := congrFun (congrFun hVl a) a
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hCol1 (q : Qubit) : U q (1 - cu) = c * V q (1 - cu) := by
    calc U q (1 - cu)
        = (∑ p : Qubit, star (U p cu) * U p cu) * U q (1 - cu) := by rw [hUnorm cu, one_mul]
      _ = ∑ p : Qubit, U p cu * (star (U p cu) * U q (1 - cu)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p : Qubit, U p cu * (star (V p cu) * V q (1 - cu)) := by
            refine Finset.sum_congr rfl fun p _ => by rw [hEntry p q]
      _ = c * V q (1 - cu) := by
            dsimp only [c]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by ring
  have hcUnit : c * star c = 1 := by
    have h1 := hUnorm (1 - cu)
    have h2 : ∑ q : Qubit, star (U q (1 - cu)) * U q (1 - cu) =
        (c * star c) * ∑ q : Qubit, star (V q (1 - cu)) * V q (1 - cu) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hCol1 q, star_mul']; ring
    rw [h2, hVnorm (1 - cu), mul_one] at h1
    exact h1
  have hCol0 (p : Qubit) : U p cu = c * V p cu := by
    have hStar : star (U p cu) = star c * star (V p cu) := by
      calc star (U p cu)
          = star (U p cu) * (∑ q : Qubit, star (U q (1 - cu)) * U q (1 - cu)) := by
              rw [hUnorm (1 - cu), mul_one]
        _ = ∑ q : Qubit, star (U q (1 - cu)) * (star (U p cu) * U q (1 - cu)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ q : Qubit, star (c * V q (1 - cu)) * (star (V p cu) * V q (1 - cu)) := by
              refine Finset.sum_congr rfl fun q _ => by rw [hEntry p q, hCol1 q]
        _ = star c * star (V p cu) * (∑ q : Qubit, star (V q (1 - cu)) * V q (1 - cu)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [star_mul']; ring
        _ = star c * star (V p cu) := by rw [hVnorm (1 - cu), mul_one]
    have h := congrArg star hStar
    simpa [star_mul', star_star, mul_comm] using h
  refine ⟨c, hcUnit, ?_⟩
  ext p a
  simp only [Matrix.smul_apply, smul_eq_mul]
  rcases qubit_eq_or_one_sub cu a with rfl | rfl
  · exact hCol0 p
  · exact hCol1 p

/-- Entrywise bus-diagonal Alice-only operator `∑_k (N k ⊗ₖ I_B) ⊗ₖ |k⟩⟨k|`. -/
def busDiagAOp (N : Bus B → QMat) : Gate B :=
  Matrix.of fun r c => if r.2 = c.2 ∧ r.1.2 = c.1.2 then N r.2 r.1.1 c.1.1 else 0

/-- For `g` unitary and `IsR3SplitOrLocal g Splus`, a non-split column `x ∉ Splus` maps exclusively
to `mu`, and NO other input `y ≠ x` has any nonzero entry in output row `(c, mu)`! -/
private lemma splitOrLocal_nonSplit_row_zero_other
    (g : SiteGate B) (hgr : g * gᴴ = 1) (Splus : Set (Bus B))
    (hSplit : IsR3SplitOrLocal g Splus) {x : Bus B} (hx : x ∉ Splus) :
    ∃ mu : Bus B,
      (∀ c m a, m ≠ mu → g (c, m) (a, x) = 0) ∧
      (∀ c a y, y ≠ x → g (c, mu) (a, y) = 0) := by
  obtain ⟨mu, Uu, _, hUr, hCol⟩ := hSplit.1 x hx
  refine ⟨mu, fun c m a hm => by rw [hCol c m a, if_neg hm], fun c a y hy => ?_⟩
  have hRowNorm : ∑ z : Qubit × Bus B, g (c, mu) z * star (g (c, mu) z) = 1 := by
    have h := congrFun (congrFun hgr (c, mu)) (c, mu)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hXNorm : ∑ a' : Qubit, g (c, mu) (a', x) * star (g (c, mu) (a', x)) = 1 := by
    have h := congrFun (congrFun hUr c) c
    have hEq : ∀ a' : Qubit, g (c, mu) (a', x) = Uu c a' := fun a' => by simp [hCol]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hEq] using h
  have hSplitSum :
      (∑ z : Qubit × Bus B, g (c, mu) z * star (g (c, mu) z)) =
      (∑ a' : Qubit, g (c, mu) (a', x) * star (g (c, mu) (a', x))) +
      ∑ z : Qubit × Bus B, if z.2 = x then 0 else g (c, mu) z * star (g (c, mu) z) := by
    have hL :
        (∑ z : Qubit × Bus B, g (c, mu) z * star (g (c, mu) z)) =
        (∑ a' : Qubit, g (c, mu) (a', x) * star (g (c, mu) (a', x))) +
        ∑ y ∈ Finset.univ.erase x, ∑ a' : Qubit, g (c, mu) (a', y) * star (g (c, mu) (a', y)) := by
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hR :
        (∑ z : Qubit × Bus B, if z.2 = x then 0 else g (c, mu) z * star (g (c, mu) z)) =
        ∑ y ∈ Finset.univ.erase x, ∑ a' : Qubit, g (c, mu) (a', y) * star (g (c, mu) (a', y)) := by
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun a' _ => ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [hne]
    rw [hL, hR]
  have hRestZero :
      ∑ z : Qubit × Bus B, (if z.2 = x then (0 : ℂ) else g (c, mu) z) *
        star (if z.2 = x then (0 : ℂ) else g (c, mu) z) = 0 := by
    have hEq :
        (∑ z : Qubit × Bus B, (if z.2 = x then (0 : ℂ) else g (c, mu) z) *
          star (if z.2 = x then (0 : ℂ) else g (c, mu) z)) =
        ∑ z : Qubit × Bus B, if z.2 = x then 0 else g (c, mu) z * star (g (c, mu) z) := by
      refine Finset.sum_congr rfl fun z _ => by by_cases hz : z.2 = x <;> simp [hz]
    rw [hEq]
    rw [hSplitSum, hXNorm] at hRowNorm
    exact add_left_cancel (hRowNorm.trans (add_zero 1).symm)
  have hAllZero := (complex_sum_mul_star_eq_zero_iff _).mp hRestZero (a, y)
  simpa [hy] using hAllZero

/-- For `g` unitary and `IsR3SplitOrLocal g Splus`, a split pair `(u, j) → (m0, m1)` saturates
all 4 rows `(·, m0)` and `(·, m1)`, so NO `y ∉ {u, j}` has any nonzero entry in rows `m0` or `m1`! -/
private lemma splitOrLocal_split_row_zero_other
    (g : SiteGate B) (hgr : g * gᴴ = 1)
    {u j m0 m1 : Bus B} {cu : Qubit} {φ0 φ1 ψ0 ψ1 : ℂ}
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hColU0 : ∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    ∀ c m a y, (m = m0 ∨ m = m1) → y ≠ u → y ≠ j → g (c, m) (a, y) = 0 := by
  have hSingleRow : ∀ (r : Qubit × Bus B) (z₀ : Qubit × Bus B) (val : ℂ),
      g r z₀ = val → val * star val = 1 → ∀ z : Qubit × Bus B, z ≠ z₀ → g r z = 0 := by
    intro r z₀ val hval hunit z hz
    have hRowNorm : ∑ w : Qubit × Bus B, g r w * star (g r w) = 1 := by
      have h := congrFun (congrFun hgr r) r
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hval, hunit] at hRowNorm
    have hRest0 : ∑ w : Qubit × Bus B, (if w = z₀ then (0 : ℂ) else g r w) *
        star (if w = z₀ then (0 : ℂ) else g r w) = 0 := by
      have hEq :
          (∑ w : Qubit × Bus B, (if w = z₀ then (0 : ℂ) else g r w) *
            star (if w = z₀ then (0 : ℂ) else g r w)) =
          ∑ w ∈ Finset.univ.erase z₀, g r w * star (g r w) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
        simp only [↓reduceIte, star_zero, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun w hw => ?_
        simp [(Finset.mem_erase.mp hw).1]
      rw [hEq]
      exact add_left_cancel (hRowNorm.trans (add_zero 1).symm)
    have hAll := (complex_sum_mul_star_eq_zero_iff _).mp hRest0 z
    simpa [hz] using hAll
  intro c m a y hm hyu hyj
  rcases hm with hm0 | hm1
  · rw [hm0]
    rcases qubit_eq_or_one_sub cu c with hc | hc
    · rw [hc]; exact hSingleRow (cu, m0) (0, u) φ0 (by simp [hColU0]) hφ0 (a, y)
        (fun h => hyu (congrArg Prod.snd h))
    · rw [hc]; exact hSingleRow (1 - cu, m0) (0, j) ψ0 (by simp [hColJ0]) hψ0 (a, y)
        (fun h => hyj (congrArg Prod.snd h))
  · rw [hm1]
    rcases qubit_eq_or_one_sub cu c with hc | hc
    · rw [hc]; exact hSingleRow (cu, m1) (1, u) φ1 (by simp [hColU1]) hφ1 (a, y)
        (fun h => hyu (congrArg Prod.snd h))
    · rw [hc]; exact hSingleRow (1 - cu, m1) (1, j) ψ1 (by simp [hColJ1]) hψ1 (a, y)
        (fun h => hyj (congrArg Prod.snd h))

/-- Exact row saturation for a single split entry of a unitary `g`. -/
private lemma splitOrLocal_row_of_entry
    (g : SiteGate B) (hgr : g * gᴴ = 1) (r z₀ : Qubit × Bus B) (val : ℂ)
    (hval : g r z₀ = val) (hunit : val * star val = 1) :
    ∀ z : Qubit × Bus B, g r z = if z = z₀ then val else 0 := by
  intro z
  by_cases hz : z = z₀
  · subst hz; simp [hval]
  · rw [if_neg hz]
    have hRowNorm : ∑ w : Qubit × Bus B, g r w * star (g r w) = 1 := by
      have h := congrFun (congrFun hgr r) r
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hval, hunit] at hRowNorm
    have hRest0 : ∑ w : Qubit × Bus B, (if w = z₀ then (0 : ℂ) else g r w) *
        star (if w = z₀ then (0 : ℂ) else g r w) = 0 := by
      have hEq :
          (∑ w : Qubit × Bus B, (if w = z₀ then (0 : ℂ) else g r w) *
            star (if w = z₀ then (0 : ℂ) else g r w)) =
          ∑ w ∈ Finset.univ.erase z₀, g r w * star (g r w) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
        simp only [↓reduceIte, star_zero, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun w hw => ?_
        simp [(Finset.mem_erase.mp hw).1]
      rw [hEq]
      exact add_left_cancel (hRowNorm.trans (add_zero 1).symm)
    have hAll := (complex_sum_mul_star_eq_zero_iff _).mp hRest0 z
    simpa [hz] using hAll

/-- **Adjoint Closure of `IsR3SplitOrLocal`:**
If `g` is unitary and satisfies `IsR3SplitOrLocal g Splus`, then `gᴴ` ALSO satisfies
`IsR3SplitOrLocal gᴴ SplusOut`, where every split pair `(u, j) → (m0, m1)` of `g` becomes a
split pair `(m0, m1) → (u, j)` of `gᴴ`! -/
theorem isR3SplitOrLocal_conjTranspose (g : SiteGate B) (hgr : g * gᴴ = 1)
    (Splus : Set (Bus B)) (hSplit : IsR3SplitOrLocal g Splus) :
    ∃ SplusOut : Set (Bus B), IsR3SplitOrLocal gᴴ SplusOut ∧
      ∀ (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
        j ≠ u → m0 ≠ m1 →
        φ0 * star φ0 = 1 → φ1 * star φ1 = 1 → ψ0 * star ψ0 = 1 → ψ1 * star ψ1 = 1 →
        star ψ1 * φ1 = -(star ψ0 * φ0) →
        (∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0) →
        (∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0) →
        (∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0) →
        (∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) →
        ∃ (c' : Qubit) (a0 a1 b0 b1 : ℂ),
          m0 ∈ SplusOut ∧ m1 ∈ SplusOut ∧
          a0 * star a0 = 1 ∧ a1 * star a1 = 1 ∧ b0 * star b0 = 1 ∧ b1 * star b1 = 1 ∧
          star b1 * a1 = -(star b0 * a0) ∧
          ((∀ b m, gᴴ (b, m) (0, m0) = if b = c' ∧ m = u then a0 else 0) ∧
           (∀ b m, gᴴ (b, m) (1, m0) = if b = c' ∧ m = j then a1 else 0) ∧
           (∀ b m, gᴴ (b, m) (0, m1) = if b = 1 - c' ∧ m = u then b0 else 0) ∧
           (∀ b m, gᴴ (b, m) (1, m1) = if b = 1 - c' ∧ m = j then b1 else 0) ∨
           (∀ b m, gᴴ (b, m) (0, m0) = if b = c' ∧ m = j then a0 else 0) ∧
           (∀ b m, gᴴ (b, m) (1, m0) = if b = c' ∧ m = u then a1 else 0) ∧
           (∀ b m, gᴴ (b, m) (0, m1) = if b = 1 - c' ∧ m = j then b0 else 0) ∧
           (∀ b m, gᴴ (b, m) (1, m1) = if b = 1 - c' ∧ m = u then b1 else 0)) := by
  let SplusOut : Set (Bus B) := {m | ∃ u ∈ Splus, ∃ a c : Qubit, g (c, m) (a, u) ≠ 0}
  -- Helper: from any split pair `(u, j) → (m0, m1)`, build exact `gᴴ` split equations on `(m0, m1)`!
  have hPairDual : ∀ (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
      j ≠ u → m0 ≠ m1 →
      φ0 * star φ0 = 1 → φ1 * star φ1 = 1 → ψ0 * star ψ0 = 1 → ψ1 * star ψ1 = 1 →
      star ψ1 * φ1 = -(star ψ0 * φ0) →
      (∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0) →
      (∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0) →
      (∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0) →
      (∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) →
      (∀ b m, gᴴ (b, m) (cu, m0) = if b = 0 ∧ m = u then star φ0 else 0) ∧
      (∀ b m, gᴴ (b, m) (1 - cu, m0) = if b = 0 ∧ m = j then star ψ0 else 0) ∧
      (∀ b m, gᴴ (b, m) (cu, m1) = if b = 1 ∧ m = u then star φ1 else 0) ∧
      (∀ b m, gᴴ (b, m) (1 - cu, m1) = if b = 1 ∧ m = j then star ψ1 else 0) := by
    intro u j m0 m1 cu φ0 φ1 ψ0 ψ1 _ _ hφ0 hφ1 hψ0 hψ1 _ hU0 hU1 hJ0 hJ1
    have hr0 := splitOrLocal_row_of_entry g hgr (cu, m0) (0, u) φ0 (by simp [hU0]) hφ0
    have hr1 := splitOrLocal_row_of_entry g hgr (1 - cu, m0) (0, j) ψ0 (by simp [hJ0]) hψ0
    have hr2 := splitOrLocal_row_of_entry g hgr (cu, m1) (1, u) φ1 (by simp [hU1]) hφ1
    have hr3 := splitOrLocal_row_of_entry g hgr (1 - cu, m1) (1, j) ψ1 (by simp [hJ1]) hψ1
    refine ⟨fun b m => ?_, fun b m => ?_, fun b m => ?_, fun b m => ?_⟩
    · simp only [Matrix.conjTranspose_apply, hr0 (b, m), Prod.mk.injEq]; split_ifs <;> simp
    · simp only [Matrix.conjTranspose_apply, hr1 (b, m), Prod.mk.injEq]; split_ifs <;> simp
    · simp only [Matrix.conjTranspose_apply, hr2 (b, m), Prod.mk.injEq]; split_ifs <;> simp
    · simp only [Matrix.conjTranspose_apply, hr3 (b, m), Prod.mk.injEq]; split_ifs <;> simp
  have hOppDual : ∀ {φ0 φ1 ψ0 ψ1 : ℂ},
      φ0 * star φ0 = 1 → ψ1 * star ψ1 = 1 → star ψ1 * φ1 = -(star ψ0 * φ0) →
      ψ1 * star ψ0 = -(φ1 * star φ0) := by
    intro φ0 φ1 ψ0 ψ1 hφ0 hψ1 hOpp
    have h1 : ψ1 * (star ψ1 * φ1) * star φ0 = ψ1 * (-(star ψ0 * φ0)) * star φ0 := by rw [hOpp]
    have hL : ψ1 * (star ψ1 * φ1) * star φ0 = φ1 * star φ0 := by
      calc ψ1 * (star ψ1 * φ1) * star φ0 = (ψ1 * star ψ1) * (φ1 * star φ0) := by ring
        _ = φ1 * star φ0 := by rw [hψ1, one_mul]
    have hR : ψ1 * (-(star ψ0 * φ0)) * star φ0 = -(ψ1 * star ψ0) := by
      calc ψ1 * (-(star ψ0 * φ0)) * star φ0 = -(ψ1 * star ψ0 * (φ0 * star φ0)) := by ring
        _ = -(ψ1 * star ψ0) := by rw [hφ0, mul_one]
    rw [hL, hR] at h1
    exact (neg_eq_iff_eq_neg.mp h1.symm)
  refine ⟨SplusOut, ⟨?_, ?_⟩, ?_⟩
  · -- Non-split output `m ∉ SplusOut`
    intro m hm
    -- Row `(0, m)` is nonzero at some `(a, x)` since `g * gᴴ = 1`; necessarily `x ∉ Splus`!
    have hEx : ∃ a x, g (0, m) (a, x) ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h1 := congrFun (congrFun hgr (0, m)) (0, m)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)] at h1
      have h0 : (∑ a : Qubit, ∑ x : Bus B, g (0, m) (a, x) * star (g (0, m) (a, x))) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => by simp [hAll a x]
      rw [h0] at h1; exact zero_ne_one h1
    obtain ⟨a₀, x, hNe⟩ := hEx
    have hxNot : x ∉ Splus := fun hxS => hm ⟨x, hxS, a₀, 0, hNe⟩
    obtain ⟨mu, Uu, hUl, hUr, hCol⟩ := hSplit.1 x hxNot
    have hmu : m = mu := by
      by_contra hne
      exact hNe (by rw [hCol 0 m a₀, if_neg hne])
    subst hmu
    refine ⟨x, Uuᴴ, ?_, ?_, fun b k c => ?_⟩
    · simpa [Matrix.conjTranspose_conjTranspose] using hUr
    · simpa [Matrix.conjTranspose_conjTranspose] using hUl
    · simp only [Matrix.conjTranspose_apply]
      by_cases hkx : k = x
      · subst hkx; simp [hCol c m b]
      · rw [if_neg hkx]
        -- Since `g (c, m) (·, x)` already has row-norm 1, `g (c, m) (b, k) = 0`!
        have hOtherM : ∀ c' b' y, y ≠ x → g (c', m) (b', y) = 0 := by
          obtain ⟨mu₀, hOut₀, hOth₀⟩ := splitOrLocal_nonSplit_row_zero_other g hgr Splus hSplit hxNot
          have hEqM : m = mu₀ := by
            by_contra hne
            exact hNe (hOut₀ 0 m a₀ hne)
          subst hEqM; exact hOth₀
        rw [hOtherM c b k hkx, star_zero]
  · -- Split output `m ∈ SplusOut`
    rintro m ⟨u, huS, a₀, c₀, hNe⟩
    obtain ⟨j, cu, m0, m1, φ0, φ1, ψ0, ψ1, hju, _, hm, hφ0, hφ1, hψ0, hψ1, hOpp,
      hU0, hU1, hJ0, hJ1⟩ := hSplit.2 u huS
    have hmCases : m = m0 ∨ m = m1 := by
      fin_cases a₀
      · by_contra hNot; push_neg at hNot; exact hNe (by simp [hU0 c₀ m, hNot.1])
      · by_contra hNot; push_neg at hNot; exact hNe (by simp [hU1 c₀ m, hNot.2])
    have hm0Out : m0 ∈ SplusOut := ⟨u, huS, 0, cu, by simp [hU0, unit_phase_ne_zero hφ0]⟩
    have hm1Out : m1 ∈ SplusOut := ⟨u, huS, 1, cu, by simp [hU1, unit_phase_ne_zero hφ1]⟩
    obtain ⟨hD0, hD1, hD2, hD3⟩ :=
      hPairDual u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hOpp hU0 hU1 hJ0 hJ1
    have hOppD := hOppDual hφ0 hψ1 hOpp
    rcases hmCases with rfl | rfl
    · fin_cases cu
      · refine ⟨m1, 0, u, j, star φ0, star ψ0, star φ1, star ψ1, hm.symm, hm1Out, hju.symm,
          by simpa [star_star, mul_comm] using hφ0,
          by simpa [star_star, mul_comm] using hψ0,
          by simpa [star_star, mul_comm] using hφ1,
          by simpa [star_star, mul_comm] using hψ1,
          by simpa [star_star] using hOppD,
          hD0, by simpa using hD1, hD2, by simpa using hD3⟩
      · refine ⟨m1, 0, j, u, star ψ0, star φ0, star ψ1, star φ1, hm.symm, hm1Out, hju,
          by simpa [star_star, mul_comm] using hψ0,
          by simpa [star_star, mul_comm] using hφ0,
          by simpa [star_star, mul_comm] using hψ1,
          by simpa [star_star, mul_comm] using hφ1,
          by simpa [star_star] using (neg_eq_iff_eq_neg.mpr hOppD).symm,
          by simpa using hD1, hD0, by simpa using hD3, hD2⟩
    · fin_cases cu
      · refine ⟨m0, 1, u, j, star φ1, star ψ1, star φ0, star ψ0, hm, hm0Out, hju.symm,
          by simpa [star_star, mul_comm] using hφ1,
          by simpa [star_star, mul_comm] using hψ1,
          by simpa [star_star, mul_comm] using hφ0,
          by simpa [star_star, mul_comm] using hψ0,
          by simpa [star_star, mul_comm] using congrArg star hOppD,
          hD2, by simpa using hD3, hD0, by simpa using hD1⟩
      · refine ⟨m0, 1, j, u, star ψ1, star φ1, star ψ0, star φ0, hm, hm0Out, hju,
          by simpa [star_star, mul_comm] using hψ1,
          by simpa [star_star, mul_comm] using hφ1,
          by simpa [star_star, mul_comm] using hψ0,
          by simpa [star_star, mul_comm] using hφ0,
          by
            have h1 := congrArg star hOppD
            simp only [star_mul', star_neg, star_star] at h1 ⊢
            linear_combination h1,
          by simpa using hD3, hD2, by simpa using hD1, hD0⟩
  · -- Explicit dual witness for any given split pair `(u, j) → (m0, m1)`
    intro u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hOpp hU0 hU1 hJ0 hJ1
    have huS : u ∈ Splus := by
      by_contra hNot
      obtain ⟨mu, _, _, _, hCol⟩ := hSplit.1 u hNot
      have h0 : g (cu, m0) (0, u) = φ0 := by simp [hU0]
      have h1 : g (cu, m1) (1, u) = φ1 := by simp [hU1]
      have hm0 : m0 = mu := by
        by_contra hne; rw [hCol cu m0 0, if_neg hne] at h0; exact unit_phase_ne_zero hφ0 h0.symm
      have hm1 : m1 = mu := by
        by_contra hne; rw [hCol cu m1 1, if_neg hne] at h1; exact unit_phase_ne_zero hφ1 h1.symm
      exact hm (hm0.trans hm1.symm)
    have hm0Out : m0 ∈ SplusOut := ⟨u, huS, 0, cu, by simp [hU0, unit_phase_ne_zero hφ0]⟩
    have hm1Out : m1 ∈ SplusOut := ⟨u, huS, 1, cu, by simp [hU1, unit_phase_ne_zero hφ1]⟩
    obtain ⟨hD0, hD1, hD2, hD3⟩ :=
      hPairDual u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hOpp hU0 hU1 hJ0 hJ1
    have hOppD := hOppDual hφ0 hψ1 hOpp
    fin_cases cu
    · exact ⟨0, star φ0, star ψ0, star φ1, star ψ1, hm0Out, hm1Out,
        by simpa [star_star, mul_comm] using hφ0,
        by simpa [star_star, mul_comm] using hψ0,
        by simpa [star_star, mul_comm] using hφ1,
        by simpa [star_star, mul_comm] using hψ1,
        by simpa [star_star] using hOppD,
        Or.inl ⟨hD0, by simpa using hD1, hD2, by simpa using hD3⟩⟩
    · exact ⟨0, star ψ0, star φ0, star ψ1, star φ1, hm0Out, hm1Out,
        by simpa [star_star, mul_comm] using hψ0,
        by simpa [star_star, mul_comm] using hφ0,
        by simpa [star_star, mul_comm] using hψ1,
        by simpa [star_star, mul_comm] using hφ1,
        by simpa [star_star] using (neg_eq_iff_eq_neg.mpr hOppD).symm,
        Or.inr ⟨by simpa using hD1, hD0, by simpa using hD3, hD2⟩⟩

/-- Entry formula for `(localLiftA g)ᴴ * busDiagAOp N * localLiftA g`. -/
private lemma conj_busDiagAOp_apply (g : SiteGate B) (N : Bus B → QMat)
    (a a' b b' : Qubit) (x y : Bus B) :
    ((localLiftA g)ᴴ * busDiagAOp N * localLiftA g) ((a, b), x) ((a', b'), y) =
      if b = b' then
        ∑ m : Bus B, ∑ c₁ : Qubit, ∑ c₂ : Qubit,
          star (g (c₁, m) (a, x)) * N m c₁ c₂ * g (c₂, m) (a', y)
      else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, busDiagAOp, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [localLiftA_apply]
  by_cases hbb : b = b'
  · subst hbb
    rw [if_pos rfl]
    have hOuter (c₂ : Qubit) :
        (∑ b₂ : Qubit, ∑ m : Bus B,
          (∑ z : Whole (Bus B), star (localLiftA g z ((a, b), x)) *
            (if z.2 = m ∧ z.1.2 = b₂ then N z.2 z.1.1 c₂ else 0)) *
          (if b₂ = b then g (c₂, m) (a', y) else 0)) =
        ∑ m : Bus B,
          (∑ z : Whole (Bus B), star (localLiftA g z ((a, b), x)) *
            (if z.2 = m ∧ z.1.2 = b then N z.2 z.1.1 c₂ else 0)) *
          g (c₂, m) (a', y) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b₂ _ hb₂
        refine Finset.sum_eq_zero fun m _ => by simp [hb₂]
      · simp
    simp_rw [hOuter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    have hInner :
        (∑ z : Whole (Bus B), star (localLiftA g z ((a, b), x)) *
          (if z.2 = m ∧ z.1.2 = b then N z.2 z.1.1 c₂ else 0)) =
        ∑ c₁ : Qubit, star (g (c₁, m) (a, x)) * N m c₁ c₂ := by
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      simp only [localLiftA_apply]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'; simp [hm']
        · simp
      · intro b₁ _ hb₁
        refine Finset.sum_eq_zero fun m' _ => by simp [hb₁]
      · simp
    rw [hInner, Finset.sum_mul]
  · rw [if_neg hbb]
    refine Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases hb2 : b₂ = b'
    · rw [hb2]
      have hL0 :
          (∑ z : Whole (Bus B),
            star (localLiftA g z ((a, b), x)) *
              if z.2 = m ∧ z.1.2 = b' then N z.2 z.1.1 c₂ else 0) = 0 := by
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        simp only [localLiftA_apply]
        refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun m' _ => ?_
        by_cases hzb : b₁ = b
        · have hne : b₁ ≠ b' := hzb ▸ hbb
          simp [hne]
        · simp [hzb]
      rw [hL0, zero_mul]
    · simp [hb2]

/-- **UNIFIED ZERO-`hSliceA` BUS-DIAGONAL ALICE-OPERATOR LAW (`Targets`):**
Whenever `busDiagAOp N ∈ InSignedPacketSpan ctx` and `g` is a `siteA` `IsR3SplitOrLocal` gate in
`ctx.G`, the pullback `(localLiftA g)ᴴ * busDiagAOp N * localLiftA g` has all off-diagonal support
components of size `≤ 2 < 3`, forcing **`N m0 cu (1 - cu) = N m1 cu (1 - cu)`** on every split
pair `(u, j) → (m0, m1)` of `g` (using ONLY `hEqA` and `|c₀| ≥ 3`, ZERO `hSliceA`!)! -/
theorem r3_3B3_splitA_busDiagA_equal_on_targets [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (Splus : Set (Bus B))
    (hSplit : IsR3SplitOrLocal g Splus)
    (N : Bus B → QMat) (hO : InSignedPacketSpan ctx (busDiagAOp N))
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    N m0 cu (1 - cu) = N m1 cu (1 - cu) := by
  let V : Gate B := (localLiftA g)ᴴ * busDiagAOp N * localLiftA g
  have hV_in : InSignedPacketSpan ctx V := InSignedPacketSpan.conj hg hO
  have hgr : g * gᴴ = 1 :=
    mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  let M : CMatrix (Bus B) (Bus B) := compressedObservable ctx.ω.matrix V
  have hZeroEntry : ∀ x y : Bus B, (∀ a a' b b', V ((a, b), x) ((a', b'), y) = 0) → M x y = 0 := by
    intro x y hZ
    have hBlk : columnBlock V x y = 0 := by
      ext ⟨a, b⟩ ⟨a', b'⟩; exact hZ a a' b b'
    simp [M, compressedObservable, hBlk]
  have hNonSplitZero : ∀ x : Bus B, x ∉ Splus → ∀ y : Bus B, y ≠ x → M x y = 0 ∧ M y x = 0 := by
    intro x hx y hyx
    obtain ⟨mu, hOut, hOther⟩ := splitOrLocal_nonSplit_row_zero_other g hgr Splus hSplit hx
    refine ⟨hZeroEntry x y fun a a' b b' => ?_, hZeroEntry y x fun a a' b b' => ?_⟩
    · dsimp only [V]; rw [conj_busDiagAOp_apply]
      split_ifs
      · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        by_cases hm' : m = mu
        · subst hm'; rw [hOther c₂ a' y hyx, mul_zero]
        · rw [hOut c₁ m a hm', star_zero, zero_mul, zero_mul]
      · rfl
    · dsimp only [V]; rw [conj_busDiagAOp_apply]
      split_ifs
      · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        by_cases hm' : m = mu
        · subst hm'; rw [hOther c₁ a y hyx, star_zero, zero_mul, zero_mul]
        · rw [hOut c₂ m a' hm', mul_zero]
      · rfl
  have hSplitPairZero : ∀ x : Bus B, x ∈ Splus → ∃ jx : Bus B,
      ∀ z : Bus B, (z = x ∨ z = jx) → ∀ y : Bus B, y ≠ x → y ≠ jx → M z y = 0 ∧ M y z = 0 := by
    intro x hx
    obtain ⟨jx, cx, mx0, mx1, a0, a1, b0, b1, _, _, _, ha0, ha1, hb0, hb1, _,
      hX0, hX1, hJ0, hJ1⟩ := hSplit.2 x hx
    have hRowZ := splitOrLocal_split_row_zero_other g hgr ha0 ha1 hb0 hb1 hX0 hX1 hJ0 hJ1
    have hZout : ∀ z, (z = x ∨ z = jx) → ∀ c m a, m ≠ mx0 → m ≠ mx1 → g (c, m) (a, z) = 0 := by
      intro z hz c m a hm0 hm1
      rcases hz with rfl | rfl <;> fin_cases a
      · simp [hX0 c m, hm0]
      · simp [hX1 c m, hm1]
      · simp [hJ0 c m, hm0]
      · simp [hJ1 c m, hm1]
    refine ⟨jx, fun z hz y hyx hyj =>
      ⟨hZeroEntry z y fun a a' b b' => ?_, hZeroEntry y z fun a a' b b' => ?_⟩⟩
    · dsimp only [V]; rw [conj_busDiagAOp_apply]
      split_ifs
      · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        by_cases hm' : m = mx0 ∨ m = mx1
        · rw [hRowZ c₂ m a' y hm' hyx hyj, mul_zero]
        · push_neg at hm'; rw [hZout z hz c₁ m a hm'.1 hm'.2, star_zero, zero_mul, zero_mul]
      · rfl
    · dsimp only [V]; rw [conj_busDiagAOp_apply]
      split_ifs
      · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        by_cases hm' : m = mx0 ∨ m = mx1
        · rw [hRowZ c₁ m a y hm' hyx hyj, star_zero, zero_mul, zero_mul]
        · push_neg at hm'; rw [hZout z hz c₂ m a' hm'.1 hm'.2, mul_zero]
      · rfl
  have hMaxTwo : ∀ i : Bus B, (offDiagCompSet M i).card ≤ 2 := by
    intro i
    by_cases hi : i ∈ Splus
    · obtain ⟨ji, hPairZ⟩ := hSplitPairZero i hi
      have hSub : offDiagCompSet M i ⊆ ({i, ji} : Finset (Bus B)) := by
        intro v hv
        have hR : offDiagReach M i v := (Finset.mem_filter.mp hv).2
        have hClosed : ∀ z : Bus B, offDiagReach M i z → z = i ∨ z = ji := by
          intro z hz
          induction hz with
          | refl => exact Or.inl rfl
          | @tail a b _ hab ih =>
            by_contra hNot; push_neg at hNot
            have h0 := hPairZ a ih b hNot.1 hNot.2
            exact hab.2.elim (fun h => h h0.1) (fun h => h h0.2)
        rcases hClosed v hR with rfl | rfl <;> simp
      exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
    · have hSub : offDiagCompSet M i ⊆ {i} := by
        intro v hv
        have hR : offDiagReach M i v := (Finset.mem_filter.mp hv).2
        rcases Relation.ReflTransGen.cases_head hR with rfl | ⟨b, hab, _⟩
        · exact Finset.mem_singleton_self i
        · have h0 := hNonSplitZero i hi b hab.1.symm
          exact (hab.2.elim (fun h => h h0.1) (fun h => h h0.2)).elim
      exact le_trans (Finset.card_le_card hSub) (by simp)
  -- Step 2: Therefore `M u j = 0`!
  have hMuj0 : M u j = 0 := by
    by_contra hNz
    exact r3_3B3_no_terminal_of_maxComp_le_two ctx H hH hDiag hKern c₀ hCard V hV_in hju.symm hNz hMaxTwo
  -- Step 3: Evaluate `M u j` explicitly!
  have hBlk_uj : ∀ a a' b b' : Qubit,
      columnBlock V u j (a, b) (a', b') =
        if b = b' ∧ a = a' then
          if a = 0 then star φ0 * N m0 cu (1 - cu) * ψ0
          else star φ1 * N m1 cu (1 - cu) * ψ1
        else 0 := by
    intro a a' b b'
    change V ((a, b), u) ((a', b'), j) = _
    dsimp only [V]; rw [conj_busDiagAOp_apply]
    by_cases hbb : b = b'
    · subst hbb
      rw [if_pos rfl]
      fin_cases a <;> fin_cases a' <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp only [↓reduceIte, and_self]
        rw [Finset.sum_eq_single m0]
        · rw [Finset.sum_eq_single cu]
          · rw [Finset.sum_eq_single (1 - cu)]
            · simp [hColU0, hColJ0]
            · intro c₂ _ hc₂; simp [hColJ0, hc₂]
            · simp
          · intro c₁ _ hc₁
            refine Finset.sum_eq_zero fun c₂ _ => by simp [hColU0, hc₁]
          · simp
        · intro m _ hm0
          refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by simp [hColU0, hm0]
        · simp
      · simp only [zero_ne_one, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        by_cases hm0 : m = m0
        · subst hm0; simp [hColJ1, hm]
        · simp [hColU0, hm0]
      · simp only [one_ne_zero, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        by_cases hm1 : m = m1
        · subst hm1; simp [hColJ0, hm.symm]
        · simp [hColU1, hm1]
      · simp only [↓reduceIte, and_self, one_ne_zero]
        rw [Finset.sum_eq_single m1]
        · rw [Finset.sum_eq_single cu]
          · rw [Finset.sum_eq_single (1 - cu)]
            · simp [hColU1, hColJ1]
            · intro c₂ _ hc₂; simp [hColJ1, hc₂]
            · simp
          · intro c₁ _ hc₁
            refine Finset.sum_eq_zero fun c₂ _ => by simp [hColU1, hc₁]
          · simp
        · intro m _ hm1
          refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by simp [hColU1, hm1]
        · simp
    · simp [hbb]
  have hTr0 : ∑ b : Qubit, ctx.ω.matrix (0, b) (0, b) = (2 : ℂ)⁻¹ := by
    have hEqSum : (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) = ∑ b : Qubit, ctx.ω.matrix (1, b) (1, b) :=
      Finset.sum_congr rfl fun b _ => hEqA b b
    have hTot : (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) + (∑ b : Qubit, ctx.ω.matrix (1, b) (1, b)) = 1 := by
      have h1 := ctx.ω.trace_one
      simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] using h1
    rw [← hEqSum] at hTot
    have h2 : (2 : ℂ) * (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) = 1 := by linear_combination hTot
    calc (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b))
        = (2 : ℂ)⁻¹ * ((2 : ℂ) * ∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) := by ring
      _ = (2 : ℂ)⁻¹ := by rw [h2, mul_one]
  have hTr1 : ∑ b : Qubit, ctx.ω.matrix (1, b) (1, b) = (2 : ℂ)⁻¹ := by
    rw [← hTr0]; exact (Finset.sum_congr rfl fun b _ => hEqA b b).symm
  have hOpp' : star φ1 * ψ1 = -(star φ0 * ψ0) := by
    have h := congrArg star hOpp
    simpa [star_mul', star_neg, star_star, mul_comm] using h
  have hEval : M u j = (2 : ℂ)⁻¹ * (star φ0 * ψ0) * (N m0 cu (1 - cu) - N m1 cu (1 - cu)) := by
    simp only [M, compressedObservable, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    simp_rw [hBlk_uj]
    have hSimp :
        (∑ a : Qubit, ∑ b : Qubit, ∑ a' : Qubit, ∑ b' : Qubit,
          ctx.ω.matrix (a, b) (a', b') *
            (if b' = b ∧ a' = a then
              if a' = 0 then star φ0 * N m0 cu (1 - cu) * ψ0 else star φ1 * N m1 cu (1 - cu) * ψ1
            else 0)) =
        (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) * (star φ0 * N m0 cu (1 - cu) * ψ0) +
        (∑ b : Qubit, ctx.ω.matrix (1, b) (1, b)) * (star φ1 * N m1 cu (1 - cu) * ψ1) := by
      rw [Fin.sum_univ_two]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (0 : Qubit)]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · simp
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => by simp [ha']
        · simp
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (1 : Qubit)]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · simp
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => by simp [ha']
        · simp
    rw [hSimp, hTr0, hTr1]
    calc (2 : ℂ)⁻¹ * (star φ0 * N m0 cu (1 - cu) * ψ0) +
          (2 : ℂ)⁻¹ * (star φ1 * N m1 cu (1 - cu) * ψ1)
        = (2 : ℂ)⁻¹ * ((star φ0 * ψ0) * N m0 cu (1 - cu) + (star φ1 * ψ1) * N m1 cu (1 - cu)) := by ring
      _ = (2 : ℂ)⁻¹ * ((star φ0 * ψ0) * N m0 cu (1 - cu) + (-(star φ0 * ψ0)) * N m1 cu (1 - cu)) := by rw [hOpp']
      _ = (2 : ℂ)⁻¹ * (star φ0 * ψ0) * (N m0 cu (1 - cu) - N m1 cu (1 - cu)) := by ring
  rw [hEval] at hMuj0
  have hCoeff : (2 : ℂ)⁻¹ * (star φ0 * ψ0) ≠ 0 :=
    mul_ne_zero (inv_ne_zero two_ne_zero)
      (mul_ne_zero (star_ne_zero.mpr (unit_phase_ne_zero hφ0)) (unit_phase_ne_zero hψ0))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hMuj0).resolve_left hCoeff)

/-- Exact identity: `Dᴴ * ((M ⊗ₖ 1) ⊗ₖ 1) * D = busDiagAOp (fun k => (LA k.1)ᴴ * M * LA k.1)`. -/
private lemma clock_conj_matterA_eq_busDiagAOp [Nonempty B] (ctx : QuantumContext B) (M : QMat) :
    (sharedTemporalOp ctx.LA ctx.LB)ᴴ *
      ((M ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
      sharedTemporalOp ctx.LA ctx.LB =
    busDiagAOp (fun k : Bus B => (ctx.LA k.1)ᴴ * M * ctx.LA k.1) := by
  have hD_apply : ∀ (p q : Path) (k l : Bus B),
      sharedTemporalOp ctx.LA ctx.LB (p, k) (q, l) =
        if k = l then ctx.LA k.1 p.1 q.1 * ctx.LB k.1 p.2 q.2 else 0 := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ k l
    simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, Finset.sum_eq_single k.1]
      · simp
      · intro c _ hc; simp [hc.symm]
      · simp
    · rw [if_neg hkl]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hkl]
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, busDiagAOp, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
  rw [Finset.sum_eq_single k2]
  · simp_rw [hD_apply]
    simp only [↓reduceIte]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hStep1 :
        (∑ p1 : Qubit, ∑ p2 : Qubit,
          (∑ z : Whole (Bus B),
            star (if z.2 = k1 then ctx.LA z.2.1 z.1.1 a1 * ctx.LB z.2.1 z.1.2 b1 else 0) *
              ((M ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) z ((p1, p2), k2)) *
            (ctx.LA k2.1 (p1, p2).1 a2 * ctx.LB k2.1 (p1, p2).2 b2)) =
        ∑ p1 : Qubit, ∑ p2 : Qubit,
          (∑ q1 : Qubit, ∑ q2 : Qubit,
            star (ctx.LA k1.1 q1 a1 * ctx.LB k1.1 q2 b1) *
              ((M ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((q1, q2), k1) ((p1, p2), k2)) *
            (ctx.LA k2.1 p1 a2 * ctx.LB k2.1 p2 b2) := by
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      congr 1
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
      rw [Finset.sum_eq_single k1]
      · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        simp
      · intro l _ hl
        refine Finset.sum_eq_zero fun q _ => by simp [hl]
      · simp
    rw [hStep1]
    by_cases hk : k1 = k2
    · subst hk
      have hSimp :
          (∑ p1 : Qubit, ∑ p2 : Qubit,
            (∑ q1 : Qubit, ∑ q2 : Qubit,
              star (ctx.LA k1.1 q1 a1 * ctx.LB k1.1 q2 b1) *
                ((M ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((q1, q2), k1) ((p1, p2), k1)) *
              (ctx.LA k1.1 p1 a2 * ctx.LB k1.1 p2 b2)) =
          ((ctx.LA k1.1)ᴴ * M * ctx.LA k1.1) a1 a2 * ((ctx.LB k1.1)ᴴ * ctx.LB k1.1) b1 b2 := by
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one, star_mul',
          Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hInner (p1 p2 : Qubit) :
            (∑ q1 : Qubit, ∑ q2 : Qubit,
              star (ctx.LA k1.1 q1 a1) * star (ctx.LB k1.1 q2 b1) *
                (M q1 p1 * if q2 = p2 then 1 else 0)) =
            (∑ q1 : Qubit, star (ctx.LA k1.1 q1 a1) * M q1 p1) * star (ctx.LB k1.1 p2 b1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.sum_eq_single p2]
          · simp; ring
          · intro q2 _ hq2; simp [hq2]
          · simp
        simp_rw [hInner]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => by ring
      rw [hSimp, (ctx.hLB_unit k1.1).1, Matrix.one_apply]
      by_cases hb : b1 = b2
      · simp [hb, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · simp [hb]
    · rw [if_neg (fun h => hk h.1)]
      refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ => ?_
      have h0 :
          (∑ q1 : Qubit, ∑ q2 : Qubit,
            star (ctx.LA k1.1 q1 a1 * ctx.LB k1.1 q2 b1) *
              ((M ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((q1, q2), k1) ((p1, p2), k2)) = 0 := by
        refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ => ?_
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hk]
      rw [h0, zero_mul]
  · intro l _ hl
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hD_apply p (a2, b2) l k2, if_neg hl, mul_zero]
  · simp

/-- **LAW 1A (ZERO-`hSliceA` CLOCK-SECTOR SPLIT PRESERVATION FOR `siteA`):**
For EVERY `siteA` split gate `g` (`localLiftA g ∈ ctx.G`, `IsR3SplitOrLocal g Splus`), EVERY
split pair `(u, j) → (m0, m1)` preserves order sectors on BOTH inputs and outputs:
**`u.1 = j.1 ∧ m0.1 = m1.1`** (ZERO `hSliceA`/`hSliceB` hypotheses!!)! -/
theorem r3_3B3_splitA_preserves_order_sector [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (Splus : Set (Bus B))
    (hSplit : IsR3SplitOrLocal g Splus)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    u.1 = j.1 ∧ m0.1 = m1.1 := by
  have hTargetEq : ∀ (g' : SiteGate B) (hg' : localLiftA g' ∈ ctx.G) (S' : Set (Bus B))
      (_ : IsR3SplitOrLocal g' S')
      (u' j' m0' m1' : Bus B) (cu' : Qubit) (a0 a1 b0 b1 : ℂ),
      j' ≠ u' → m0' ≠ m1' → a0 * star a0 = 1 → b0 * star b0 = 1 →
      star b1 * a1 = -(star b0 * a0) →
      (∀ b m, g' (b, m) (0, u') = if b = cu' ∧ m = m0' then a0 else 0) →
      (∀ b m, g' (b, m) (1, u') = if b = cu' ∧ m = m1' then a1 else 0) →
      (∀ b m, g' (b, m) (0, j') = if b = 1 - cu' ∧ m = m0' then b0 else 0) →
      (∀ b m, g' (b, m) (1, j') = if b = 1 - cu' ∧ m = m1' then b1 else 0) →
      m0'.1 = m1'.1 := by
    intro g' hg' S' hS' u' j' m0' m1' cu' a0 a1 b0 b1 hju' hm' ha0 hb0 hOpp' hU0' hU1' hJ0' hJ1'
    have hConjEq : ∀ M : QMat,
        ((ctx.LA m0'.1)ᴴ * M * ctx.LA m0'.1) cu' (1 - cu') =
        ((ctx.LA m1'.1)ᴴ * M * ctx.LA m1'.1) cu' (1 - cu') := by
      intro M
      have hO : InSignedPacketSpan ctx
          (busDiagAOp (fun k : Bus B => (ctx.LA k.1)ᴴ * M * ctx.LA k.1)) := by
        rw [← clock_conj_matterA_eq_busDiagAOp ctx M]
        exact InSignedPacketSpan.conj ctx.hD_mem (InSignedPacketSpan.matter (M ⊗ₖ 1))
      exact r3_3B3_splitA_busDiagA_equal_on_targets ctx H hH hDiag hKern c₀ hCard hEqA
        g' hg' S' hS' _ hO u' j' m0' m1' cu' a0 a1 b0 b1 hju' hm' ha0 hb0 hOpp'
        hU0' hU1' hJ0' hJ1'
    obtain ⟨c, hcUnit, hProp⟩ := unitary_prop_of_offdiag_conj_eq
      (ctx.LA m0'.1) (ctx.LA m1'.1) (ctx.hLA_unit m0'.1).1 (ctx.hLA_unit m1'.1).1 cu' hConjEq
    by_contra hne
    have h01 : (m0'.1 = 0 ∧ m1'.1 = 1) ∨ (m0'.1 = 1 ∧ m1'.1 = 0) := by
      generalize m0'.1 = x at hne ⊢; generalize m1'.1 = y at hne ⊢
      fin_cases x <;> fin_cases y <;> simp_all
    rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h0, h1] at hProp
      exact ctx.hTO_not_prop.1 c hProp
    · rw [h1, h0] at hProp
      have hInv : ctx.LA 0 = star c • ctx.LA 1 := by
        rw [hProp, smul_smul, mul_comm, hcUnit, one_smul]
      exact ctx.hTO_not_prop.1 (star c) hInv
  have hM : m0.1 = m1.1 :=
    hTargetEq g hg Splus hSplit u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hψ0 hOpp hColU0 hColU1 hColJ0 hColJ1
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp hgl
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    have hEq : localLiftA gᴴ = (localLiftA g)ᴴ := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
      simp only [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hb : b1 = b2 <;> simp [hb, eq_comm]
    rw [hEq]; exact ctx.hG_adj _ hg
  obtain ⟨SOut, hSplitOut, hDual⟩ := isR3SplitOrLocal_conjTranspose g hgr Splus hSplit
  obtain ⟨c', a0, a1, b0, b1, _, _, ha0, _, hb0, _, hOppD, hCases⟩ :=
    hDual u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hOpp hColU0 hColU1 hColJ0 hColJ1
  have hU : u.1 = j.1 := by
    rcases hCases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact hTargetEq gᴴ hgAdj SOut hSplitOut m0 m1 u j c' a0 a1 b0 b1 hm.symm hju.symm
        ha0 hb0 hOppD h0 h1 h2 h3
    · exact (hTargetEq gᴴ hgAdj SOut hSplitOut m0 m1 j u c' a0 a1 b0 b1 hm.symm hju
        ha0 hb0 hOppD h0 h1 h2 h3).symm
  exact ⟨hU, hM⟩

/-- **LAW 1B (ZERO-`hSliceA` CLOCK-SECTOR SPLIT PRESERVATION FOR `siteB`, EXACT SWAP MIRROR):** -/
theorem r3_3B3_splitB_preserves_order_sector [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (Splus : Set (Bus B))
    (hSplit : IsR3SplitOrLocal h Splus)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, h (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, h (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, h (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, h (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    u.1 = j.1 ∧ m0.1 = m1.1 := by
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h) = localLiftB h := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    rw [hEq]; exact hh
  have hEqASwap : ∀ b d : Qubit,
      ctx.swap.ω.matrix (0, b) (0, d) = ctx.swap.ω.matrix (1, b) (1, d) :=
    fun b d => by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hEqB b d
  exact r3_3B3_splitA_preserves_order_sector ctx.swap H hH hDiag hKernSwap c₀ hCard hEqASwap
    h hhSwap Splus hSplit u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hOpp
    hColU0 hColU1 hColJ0 hColJ1

end Law1ClockSectorPreservation

/-! ## Section 3: Law 2 (Zero-`hSliceA` Local-Gate Split-Pair Proportionality & Sector Lock) -/

section Law2LocalGateLock

/-- Extract bus bijection `σ` and local `2 × 2` unitaries `U` from any unitary local site gate
(`IsR3SplitOrLocal g ∅`). -/
private lemma local_gate_extract_perm (g : SiteGate B) (hgr : g * gᴴ = 1)
    (hLoc : IsR3SplitOrLocal g ∅) :
    ∃ (σ : Bus B → Bus B) (U : Bus B → QMat),
      Function.Injective σ ∧
      (∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1) ∧
      (∀ k b m a, g (b, m) (a, k) = if m = σ k then U k b a else 0) := by
  have hEx : ∀ k : Bus B, ∃ (mu : Bus B) (Uu : QMat),
      (Uuᴴ * Uu = 1 ∧ Uu * Uuᴴ = 1) ∧ ∀ b m a, g (b, m) (a, k) = if m = mu then Uu b a else 0 := by
    intro k
    obtain ⟨mu, Uu, hUl, hUr, hCol⟩ := hLoc.1 k (Set.notMem_empty k)
    exact ⟨mu, Uu, ⟨hUl, hUr⟩, hCol⟩
  choose σ U hU hCol using hEx
  refine ⟨σ, U, ?_, hU, hCol⟩
  intro x y hσxy
  by_contra hxy
  obtain ⟨mu, hOut, hOther⟩ := splitOrLocal_nonSplit_row_zero_other g hgr ∅ hLoc (Set.notMem_empty x)
  have hUxNz : ∃ b a, U x b a ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have h1 := congrFun (congrFun (hU x).2 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
  obtain ⟨b₀, a₀, hba⟩ := hUxNz
  have hmu : σ x = mu := by
    by_contra hne
    have h0 := hOut b₀ (σ x) a₀ hne
    rw [hCol x b₀ (σ x) a₀, if_pos rfl] at h0
    exact hba h0
  have hUy0 : ∀ b a, U y b a = 0 := by
    intro b a
    have h0 := hOther b a y (Ne.symm hxy)
    rw [← hmu, hσxy, hCol y b (σ y) a, if_pos rfl] at h0
    exact h0
  have h1 := congrFun (congrFun (hU y).2 0) 0
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hUy0] at h1

/-- Conjugation of `busDiagAOp N` by a local `siteA` gate `g₂` (`IsR3SplitOrLocal g₂ ∅`) yields
another `busDiagAOp` with `k ↦ (U k)ᴴ * N (σ k) * U k`! -/
private lemma localA_conj_busDiagAOp (g₂ : SiteGate B) (σ : Bus B → Bus B) (U : Bus B → QMat)
    (hσ : Function.Injective σ)
    (hCol : ∀ k b m a, g₂ (b, m) (a, k) = if m = σ k then U k b a else 0)
    (N : Bus B → QMat) :
    (localLiftA g₂)ᴴ * busDiagAOp N * localLiftA g₂ =
      busDiagAOp (fun k => (U k)ᴴ * N (σ k) * U k) := by
  ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
  rw [conj_busDiagAOp_apply]
  simp only [busDiagAOp, Matrix.of_apply]
  by_cases hbb : b1 = b2
  · subst hbb
    rw [if_pos rfl]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single (σ x)]
      · simp only [hCol, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Finset.sum_mul]
      · intro m _ hm
        refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by simp [hCol, hm]
      · simp
    · rw [if_neg (fun h => hxy h.1)]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
      by_cases hm : m = σ x
      · subst hm
        have hne : σ x ≠ σ y := fun h => hxy (hσ h)
        simp [hCol, hne]
      · simp [hCol, hm]
  · simp [hbb]

/-- Conjugation of `busDiagAOp N` by a local `siteB` gate `h₂` (`IsR3SplitOrLocal h₂ ∅`) simply
reindexes `N` by `σ` (`k ↦ N (σ k)`), since `localLiftB` commutes with Alice's qubit! -/
private lemma localB_conj_busDiagAOp (h₂ : SiteGate B) (σ : Bus B → Bus B) (V : Bus B → QMat)
    (hσ : Function.Injective σ) (hV : ∀ k, (V k)ᴴ * V k = 1)
    (hCol : ∀ k b m a, h₂ (b, m) (a, k) = if m = σ k then V k b a else 0)
    (N : Bus B → QMat) :
    (localLiftB h₂)ᴴ * busDiagAOp N * localLiftB h₂ =
      busDiagAOp (fun k => N (σ k)) := by
  ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, busDiagAOp, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [localLiftB_apply]
  rw [Finset.sum_eq_single a2]
  · have hStepOuter :
        (∑ d2 : Qubit, ∑ m : Bus B,
          (∑ z : Whole (Bus B), star (localLiftB h₂ z ((a1, b1), x)) *
            (if z.2 = m ∧ z.1.2 = d2 then N z.2 z.1.1 a2 else 0)) *
          (if a2 = a2 then h₂ (d2, m) (b2, y) else 0)) =
        ∑ d2 : Qubit,
          (∑ z : Whole (Bus B), star (localLiftB h₂ z ((a1, b1), x)) *
            (if z.2 = σ y ∧ z.1.2 = d2 then N z.2 z.1.1 a2 else 0)) *
          V y d2 b2 := by
      refine Finset.sum_congr rfl fun d2 _ => ?_
      rw [Finset.sum_eq_single (σ y)]
      · simp [hCol]
      · intro m _ hm; simp [hCol, hm]
      · simp
    rw [hStepOuter]
    by_cases hxy : x = y
    · subst hxy
      have hInner (d2 : Qubit) :
          (∑ z : Whole (Bus B),
            star (localLiftB h₂ z ((a1, b1), x)) *
              if z.2 = σ x ∧ z.1.2 = d2 then N z.2 z.1.1 a2 else 0) =
          star (V x d2 b1) * N (σ x) a1 a2 := by
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        simp only [localLiftB_apply]
        rw [Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single d2]
          · rw [Finset.sum_eq_single (σ x)]
            · simp [hCol]
            · intro m _ hm; simp [hm]
            · simp
          · intro d1 _ hd1
            refine Finset.sum_eq_zero fun m _ => by simp [hd1]
          · simp
        · intro c1 _ hc1
          refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun m _ => by simp [hc1]
        · simp
      simp_rw [hInner]
      have hSum :
          (∑ d2 : Qubit, star (V x d2 b1) * N (σ x) a1 a2 * V x d2 b2) =
          ((V x)ᴴ * V x) b1 b2 * N (σ x) a1 a2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d2 _ => by ring
      rw [hSum, hV x, Matrix.one_apply]
      by_cases hb : b1 = b2 <;> simp [hb]
    · rw [if_neg (fun h => hxy h.1)]
      refine Finset.sum_eq_zero fun d2 _ => ?_
      have hL0 :
          (∑ z : Whole (Bus B),
            star (localLiftB h₂ z ((a1, b1), x)) *
              if z.2 = σ y ∧ z.1.2 = d2 then N z.2 z.1.1 a2 else 0) = 0 := by
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        simp only [localLiftB_apply]
        refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases hzy : m = σ y
        · have hzx : m ≠ σ x := by rw [hzy]; exact fun h => hxy (hσ h.symm)
          simp [hCol, hzx]
        · simp [hzy]
      rw [hL0, zero_mul]
  · intro c2 _ hc2
    refine Finset.sum_eq_zero fun d2 _ => Finset.sum_eq_zero fun m _ => by simp [hc2]
  · simp

omit [Fintype B] in
/-- Exact constant Alice matter operator identity `((M ⊗ₖ 1) ⊗ₖ 1) = busDiagAOp (fun _ => M)`. -/
private lemma matterA_eq_busDiagAOp (M : QMat) :
    ((M ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = busDiagAOp (fun _ : Bus B => M) := by
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, busDiagAOp, Matrix.of_apply]
  by_cases hk : k1 = k2 <;> by_cases hb : b1 = b2 <;> simp [hk, hb]

/-- **LAW 2A (ZERO-`hSliceA` LOCAL-GATE PROPORTIONALITY ON SPLIT TARGET PAIRS):**
For ANY `siteA` split gate `g₁` (with split pair `(u, j) → (m0, m1)`) and ANY `siteA` local gate
`g₂` (`IsR3SplitOrLocal g₂ ∅`, local unitaries `U : Bus B → QMat`), `g₂` acts by PROPORTIONAL
`2 × 2` unitaries on `m0` and `m1`: **`∃ c, c * star c = 1 ∧ U m0 = c • U m1`**!
(Unconditionally rules out the `g₂ * g₁` non-PPT gadget of Phase 0A Suite 2 with ZERO `hSliceA`!) -/
theorem r3_3B3_localA_proportional_on_splitA_pair [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (g₁ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (S₁ : Set (Bus B))
    (hSplit₁ : IsR3SplitOrLocal g₁ S₁)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, g₁ (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g₁ (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g₁ (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g₁ (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0)
    (g₂ : SiteGate B) (hg₂ : localLiftA g₂ ∈ ctx.G) (σ : Bus B → Bus B) (U : Bus B → QMat)
    (hσ : Function.Injective σ) (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hCol₂ : ∀ k b m a, g₂ (b, m) (a, k) = if m = σ k then U k b a else 0) :
    ∃ c : ℂ, c * star c = 1 ∧ U m0 = c • U m1 := by
  refine unitary_prop_of_offdiag_conj_eq (U m0) (U m1) (hU m0) (hU m1) cu fun M => ?_
  have hO : InSignedPacketSpan ctx (busDiagAOp (fun k => (U k)ᴴ * M * U k)) := by
    rw [← localA_conj_busDiagAOp g₂ σ U hσ hCol₂ (fun _ => M), ← matterA_eq_busDiagAOp M]
    exact InSignedPacketSpan.conj hg₂ (InSignedPacketSpan.matter (M ⊗ₖ 1))
  exact r3_3B3_splitA_busDiagA_equal_on_targets ctx H hH hDiag hKern c₀ hCard hEqA
    g₁ hg₁ S₁ hSplit₁ _ hO u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hψ0 hOpp
    hColU0 hColU1 hColJ0 hColJ1

/-- **LAW 2B (ZERO-`hSliceA` LOCAL `siteA` SECTOR LOCK ON `siteA` SPLIT TARGET PAIRS):**
Any `siteA` local gate `g₂` (`localLiftA g₂ ∈ ctx.G`) preserves order-sector equality on every
`siteA` split target pair `(m0, m1)`: **`(σ m0).1 = (σ m1).1`**! -/
theorem r3_3B3_localA_preserves_splitA_sector [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (g₁ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (S₁ : Set (Bus B))
    (hSplit₁ : IsR3SplitOrLocal g₁ S₁)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, g₁ (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g₁ (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g₁ (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g₁ (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0)
    (g₂ : SiteGate B) (hg₂ : localLiftA g₂ ∈ ctx.G) (σ : Bus B → Bus B) (U : Bus B → QMat)
    (hσ : Function.Injective σ) (hU : ∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1)
    (hCol₂ : ∀ k b m a, g₂ (b, m) (a, k) = if m = σ k then U k b a else 0) :
    (σ m0).1 = (σ m1).1 := by
  obtain ⟨c, hcUnit, hUprop⟩ := r3_3B3_localA_proportional_on_splitA_pair ctx H hH hDiag hKern
    c₀ hCard hEqA g₁ hg₁ S₁ hSplit₁ u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hψ0 hOpp
    hColU0 hColU1 hColJ0 hColJ1 g₂ hg₂ σ U hσ (fun k => (hU k).1) hCol₂
  have hConjEq : ∀ M : QMat,
      ((ctx.LA (σ m0).1 * U m0)ᴴ * M * (ctx.LA (σ m0).1 * U m0)) cu (1 - cu) =
      ((ctx.LA (σ m1).1 * U m1)ᴴ * M * (ctx.LA (σ m1).1 * U m1)) cu (1 - cu) := by
    intro M
    have hO : InSignedPacketSpan ctx
        (busDiagAOp (fun k => (ctx.LA (σ k).1 * U k)ᴴ * M * (ctx.LA (σ k).1 * U k))) := by
      have hEq :
          busDiagAOp (fun k => (ctx.LA (σ k).1 * U k)ᴴ * M * (ctx.LA (σ k).1 * U k)) =
          (localLiftA g₂)ᴴ *
            ((sharedTemporalOp ctx.LA ctx.LB)ᴴ *
              ((M ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              sharedTemporalOp ctx.LA ctx.LB) *
            localLiftA g₂ := by
        rw [clock_conj_matterA_eq_busDiagAOp ctx M,
          localA_conj_busDiagAOp g₂ σ U hσ hCol₂]
        congr 1; funext k
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hEq]
      exact InSignedPacketSpan.conj hg₂
        (InSignedPacketSpan.conj ctx.hD_mem (InSignedPacketSpan.matter (M ⊗ₖ 1)))
    exact r3_3B3_splitA_busDiagA_equal_on_targets ctx H hH hDiag hKern c₀ hCard hEqA
      g₁ hg₁ S₁ hSplit₁ _ hO u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hψ0 hOpp
      hColU0 hColU1 hColJ0 hColJ1
  have hUnitProd : ∀ k : Bus B, (ctx.LA (σ k).1 * U k)ᴴ * (ctx.LA (σ k).1 * U k) = 1 := fun k => by
    calc (ctx.LA (σ k).1 * U k)ᴴ * (ctx.LA (σ k).1 * U k)
        = (U k)ᴴ * ((ctx.LA (σ k).1)ᴴ * ctx.LA (σ k).1) * U k := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (U k)ᴴ * U k := by rw [(ctx.hLA_unit (σ k).1).1, Matrix.mul_one]
      _ = 1 := (hU k).1
  obtain ⟨d, hdUnit, hProdProp⟩ := unitary_prop_of_offdiag_conj_eq
    (ctx.LA (σ m0).1 * U m0) (ctx.LA (σ m1).1 * U m1) (hUnitProd m0) (hUnitProd m1) cu hConjEq
  have hLAProp : ctx.LA (σ m0).1 = (d * star c) • ctx.LA (σ m1).1 := by
    rw [hUprop, Matrix.mul_smul] at hProdProp
    have h1 := congrArg (fun X => star c • (X * (U m1)ᴴ)) hProdProp
    simp only [Matrix.smul_mul, Matrix.mul_assoc, (hU m1).2, Matrix.mul_one, smul_smul] at h1
    have hcc : star c * c = 1 := by rw [mul_comm]; exact hcUnit
    rw [hcc, one_smul] at h1
    simpa [mul_comm] using h1
  by_contra hne
  have h01 : ((σ m0).1 = 0 ∧ (σ m1).1 = 1) ∨ ((σ m0).1 = 1 ∧ (σ m1).1 = 0) := by
    generalize (σ m0).1 = x at hne ⊢; generalize (σ m1).1 = y at hne ⊢
    fin_cases x <;> fin_cases y <;> simp_all
  rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · rw [h0, h1] at hLAProp
    exact ctx.hTO_not_prop.1 (d * star c) hLAProp
  · rw [h1, h0] at hLAProp
    have hInv : ctx.LA 0 = (c * star d) • ctx.LA 1 := by
      rw [hLAProp, smul_smul]
      have hProd : c * star d * (d * star c) = 1 := by
        calc c * star d * (d * star c) = (c * star c) * (d * star d) := by ring
          _ = 1 := by rw [hcUnit, hdUnit, mul_one]
      rw [hProd, one_smul]
    exact ctx.hTO_not_prop.1 (c * star d) hInv

/-- **LAW 2C (ZERO-`hSliceA` LOCAL `siteB` SECTOR LOCK ON `siteA` SPLIT TARGET PAIRS):**
Any `siteB` local gate `h₂` (`localLiftB h₂ ∈ ctx.G`) ALSO preserves order-sector equality on every
`siteA` split target pair `(m0, m1)`: **`(σ m0).1 = (σ m1).1`**! -/
theorem r3_3B3_localB_preserves_splitA_sector [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (g₁ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (S₁ : Set (Bus B))
    (hSplit₁ : IsR3SplitOrLocal g₁ S₁)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, g₁ (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g₁ (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g₁ (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g₁ (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0)
    (h₂ : SiteGate B) (hh₂ : localLiftB h₂ ∈ ctx.G) (σ : Bus B → Bus B) (V : Bus B → QMat)
    (hσ : Function.Injective σ) (hV : ∀ k, (V k)ᴴ * V k = 1)
    (hCol₂ : ∀ k b m a, h₂ (b, m) (a, k) = if m = σ k then V k b a else 0) :
    (σ m0).1 = (σ m1).1 := by
  have hConjEq : ∀ M : QMat,
      ((ctx.LA (σ m0).1)ᴴ * M * ctx.LA (σ m0).1) cu (1 - cu) =
      ((ctx.LA (σ m1).1)ᴴ * M * ctx.LA (σ m1).1) cu (1 - cu) := by
    intro M
    have hO : InSignedPacketSpan ctx
        (busDiagAOp (fun k => (ctx.LA (σ k).1)ᴴ * M * ctx.LA (σ k).1)) := by
      rw [← localB_conj_busDiagAOp h₂ σ V hσ hV hCol₂
          (fun k : Bus B => (ctx.LA k.1)ᴴ * M * ctx.LA k.1),
        ← clock_conj_matterA_eq_busDiagAOp ctx M]
      exact InSignedPacketSpan.conj hh₂
        (InSignedPacketSpan.conj ctx.hD_mem (InSignedPacketSpan.matter (M ⊗ₖ 1)))
    exact r3_3B3_splitA_busDiagA_equal_on_targets ctx H hH hDiag hKern c₀ hCard hEqA
      g₁ hg₁ S₁ hSplit₁ _ hO u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hψ0 hOpp
      hColU0 hColU1 hColJ0 hColJ1
  obtain ⟨c, hcUnit, hProp⟩ := unitary_prop_of_offdiag_conj_eq
    (ctx.LA (σ m0).1) (ctx.LA (σ m1).1) (ctx.hLA_unit (σ m0).1).1 (ctx.hLA_unit (σ m1).1).1 cu hConjEq
  by_contra hne
  have h01 : ((σ m0).1 = 0 ∧ (σ m1).1 = 1) ∨ ((σ m0).1 = 1 ∧ (σ m1).1 = 0) := by
    generalize (σ m0).1 = x at hne ⊢; generalize (σ m1).1 = y at hne ⊢
    fin_cases x <;> fin_cases y <;> simp_all
  rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · rw [h0, h1] at hProp; exact ctx.hTO_not_prop.1 c hProp
  · rw [h1, h0] at hProp
    have hInv : ctx.LA 0 = star c • ctx.LA 1 := by
      rw [hProp, smul_smul, mul_comm, hcUnit, one_smul]
    exact ctx.hTO_not_prop.1 (star c) hInv

/-- **LAW 2B' & 2C' (EXACT `ctx.swap` MIRRORS FOR `siteB` SPLIT TARGET PAIRS):** -/
theorem r3_3B3_localB_preserves_splitB_sector [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (h₁ : SiteGate B) (hh₁ : localLiftB h₁ ∈ ctx.G) (S₁ : Set (Bus B))
    (hSplit₁ : IsR3SplitOrLocal h₁ S₁)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, h₁ (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, h₁ (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, h₁ (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, h₁ (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0)
    (h₂ : SiteGate B) (hh₂ : localLiftB h₂ ∈ ctx.G) (σ : Bus B → Bus B) (U : Bus B → QMat)
    (hσ : Function.Injective σ) (hU : ∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1)
    (hCol₂ : ∀ k b m a, h₂ (b, m) (a, k) = if m = σ k then U k b a else 0) :
    (σ m0).1 = (σ m1).1 := by
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hSw : ∀ g : SiteGate B, localLiftB g ∈ ctx.G → localLiftA g ∈ ctx.swap.G := by
    intro g hg
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA g) = localLiftB g := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    rwa [hEq]
  have hEqASwap : ∀ b d : Qubit,
      ctx.swap.ω.matrix (0, b) (0, d) = ctx.swap.ω.matrix (1, b) (1, d) :=
    fun b d => by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hEqB b d
  exact r3_3B3_localA_preserves_splitA_sector ctx.swap H hH hDiag hKernSwap c₀ hCard hEqASwap
    h₁ (hSw h₁ hh₁) S₁ hSplit₁ u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hψ0 hOpp
    hColU0 hColU1 hColJ0 hColJ1 h₂ (hSw h₂ hh₂) σ U hσ hU hCol₂

theorem r3_3B3_localA_preserves_splitB_sector [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (h₁ : SiteGate B) (hh₁ : localLiftB h₁ ∈ ctx.G) (S₁ : Set (Bus B))
    (hSplit₁ : IsR3SplitOrLocal h₁ S₁)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hColU0 : ∀ b m, h₁ (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, h₁ (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, h₁ (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, h₁ (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0)
    (g₂ : SiteGate B) (hg₂ : localLiftA g₂ ∈ ctx.G) (σ : Bus B → Bus B) (V : Bus B → QMat)
    (hσ : Function.Injective σ) (hV : ∀ k, (V k)ᴴ * V k = 1)
    (hCol₂ : ∀ k b m a, g₂ (b, m) (a, k) = if m = σ k then V k b a else 0) :
    (σ m0).1 = (σ m1).1 := by
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hSwB : localLiftA h₁ ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h₁) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h₁) = localLiftB h₁ := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    rwa [hEq]
  have hSwA : localLiftB g₂ ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g₂) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftB g₂) = localLiftA g₂ := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    rwa [hEq]
  have hEqASwap : ∀ b d : Qubit,
      ctx.swap.ω.matrix (0, b) (0, d) = ctx.swap.ω.matrix (1, b) (1, d) :=
    fun b d => by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hEqB b d
  exact r3_3B3_localB_preserves_splitA_sector ctx.swap H hH hDiag hKernSwap c₀ hCard hEqASwap
    h₁ hSwB S₁ hSplit₁ u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hψ0 hOpp
    hColU0 hColU1 hColJ0 hColJ1 g₂ hSwA σ V hσ hV hCol₂

end Law2LocalGateLock

/-! ## Section 4: Law 3 (Zero-`hSliceA`, Zero-`|c₀| ≥ 3` Opposite-Site Same-Pair Impossibility) -/

section Law3OppositeSiteSamePair

/-- **LAW 3 (ZERO-`hSliceA`, ZERO-`D`, ZERO-`|c₀| ≥ 3` OPPOSITE-SITE SAME-PAIR IMPOSSIBILITY):**
If `gA` (`siteA` split in `ctx.G`) maps split pair `(u, j) → (m0, m1)` and `gB` (`siteB` split
in `ctx.G`) maps `(m0, m1) → (n0, n1)`, then `O₁ = Wᴴ * ((E_{cu, 1-cu} ⊗ₖ E_{cB, cB}) ⊗ₖ 1) * W`
and `O₂ = Wᴴ * ((E_{1-cu, cu} ⊗ₖ E_{cB, cB}) ⊗ₖ 1) * W` (for `W = localLiftB gB * localLiftA gA`)
realize an exact `2 × 2` off-diagonal minor `|M₁ u j|² = 1/4 ≠ 0`, discharging `False` immediately! -/
theorem r3_3B3_no_same_pair_splitB_after_splitA [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (u j m0 m1 n0 n1 : Bus B) (cu cB : Qubit)
    (φ0 φ1 ψ0 ψ1 α0 α1 β0 β1 : ℂ)
    (hju : j ≠ u) (hn : n0 ≠ n1)
    (hφ0 : φ0 * star φ0 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hα0 : α0 * star α0 = 1) (hα1 : α1 * star α1 = 1)
    (hA_U0 : ∀ b m, gA (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hA_U1 : ∀ b m, gA (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hA_J0 : ∀ b m, gA (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hA_J1 : ∀ b m, gA (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0)
    (hB_M00 : ∀ b n, gB (b, n) (0, m0) = if b = cB ∧ n = n0 then α0 else 0)
    (hB_M01 : ∀ b n, gB (b, n) (1, m0) = if b = cB ∧ n = n1 then α1 else 0)
    (hB_M10 : ∀ b n, gB (b, n) (0, m1) = if b = 1 - cB ∧ n = n0 then β0 else 0)
    (hB_M11 : ∀ b n, gB (b, n) (1, m1) = if b = 1 - cB ∧ n = n1 then β1 else 0) :
    False := by
  let W : Gate B := localLiftB gB * localLiftA gA
  have hW : W ∈ ctx.G := ctx.hG_mul _ hgB _ hgA
  let A₁ : PMat := Matrix.single cu (1 - cu) (1 : ℂ) ⊗ₖ Matrix.single cB cB (1 : ℂ)
  let A₂ : PMat := Matrix.single (1 - cu) cu (1 : ℂ) ⊗ₖ Matrix.single cB cB (1 : ℂ)
  let O₁ : Gate B := Wᴴ * (A₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
  let O₂ : Gate B := Wᴴ * (A₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
  have hO₁ : InSignedPacketSpan ctx O₁ := InSignedPacketSpan.conj hW (InSignedPacketSpan.matter A₁)
  have hO₂ : InSignedPacketSpan ctx O₂ := InSignedPacketSpan.conj hW (InSignedPacketSpan.matter A₂)
  -- Exact evaluation of `W ((p1, q1), n) ((a, b), x)` for `x ∈ {u, j}`
  have hW_u : ∀ (p1 q1 a b : Qubit) (n : Bus B),
      W ((p1, q1), n) ((a, b), u) =
        if p1 = cu then
          if a = 0 then
            if b = 0 then (if q1 = cB ∧ n = n0 then α0 * φ0 else 0)
            else (if q1 = cB ∧ n = n1 then α1 * φ0 else 0)
          else
            if b = 0 then (if q1 = 1 - cB ∧ n = n0 then β0 * φ1 else 0)
            else (if q1 = 1 - cB ∧ n = n1 then β1 * φ1 else 0)
        else 0 := by
    intro p1 q1 a b n
    simp only [W, Matrix.mul_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    simp only [localLiftA_apply, localLiftB_apply]
    rw [Finset.sum_eq_single p1]
    · rw [Finset.sum_eq_single b]
      · fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [Finset.sum_eq_single m0]
          · simp only [↓reduceIte, hA_U0, hB_M00]
            by_cases hp : p1 = cu <;> by_cases hqn : q1 = cB ∧ n = n0 <;> simp [hp, hqn]
          · intro m _ hm0; simp [hA_U0, hm0]
          · simp
        · rw [Finset.sum_eq_single m0]
          · simp only [↓reduceIte, hA_U0, hB_M01, one_ne_zero]
            by_cases hp : p1 = cu <;> by_cases hqn : q1 = cB ∧ n = n1 <;> simp [hp, hqn]
          · intro m _ hm0; simp [hA_U0, hm0]
          · simp
        · rw [Finset.sum_eq_single m1]
          · simp only [↓reduceIte, hA_U1, hB_M10, one_ne_zero]
            by_cases hp : p1 = cu <;> by_cases hqn : q1 = 1 - cB ∧ n = n0 <;> simp [hp, hqn]
          · intro m _ hm1; simp [hA_U1, hm1]
          · simp
        · rw [Finset.sum_eq_single m1]
          · simp only [↓reduceIte, hA_U1, hB_M11, one_ne_zero]
            by_cases hp : p1 = cu <;> by_cases hqn : q1 = 1 - cB ∧ n = n1 <;> simp [hp, hqn]
          · intro m _ hm1; simp [hA_U1, hm1]
          · simp
      · intro d _ hd
        refine Finset.sum_eq_zero fun m _ => by simp [hd]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun m _ => by simp [hc.symm]
    · simp
  have hW_j : ∀ (p1 q1 a b : Qubit) (n : Bus B),
      W ((p1, q1), n) ((a, b), j) =
        if p1 = 1 - cu then
          if a = 0 then
            if b = 0 then (if q1 = cB ∧ n = n0 then α0 * ψ0 else 0)
            else (if q1 = cB ∧ n = n1 then α1 * ψ0 else 0)
          else
            if b = 0 then (if q1 = 1 - cB ∧ n = n0 then β0 * ψ1 else 0)
            else (if q1 = 1 - cB ∧ n = n1 then β1 * ψ1 else 0)
        else 0 := by
    intro p1 q1 a b n
    simp only [W, Matrix.mul_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    simp only [localLiftA_apply, localLiftB_apply]
    rw [Finset.sum_eq_single p1]
    · rw [Finset.sum_eq_single b]
      · fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [Finset.sum_eq_single m0]
          · simp only [↓reduceIte, hA_J0, hB_M00]
            by_cases hp : p1 = 1 - cu <;> by_cases hqn : q1 = cB ∧ n = n0 <;> simp [hp, hqn]
          · intro m _ hm0; simp [hA_J0, hm0]
          · simp
        · rw [Finset.sum_eq_single m0]
          · simp only [↓reduceIte, hA_J0, hB_M01, one_ne_zero]
            by_cases hp : p1 = 1 - cu <;> by_cases hqn : q1 = cB ∧ n = n1 <;> simp [hp, hqn]
          · intro m _ hm0; simp [hA_J0, hm0]
          · simp
        · rw [Finset.sum_eq_single m1]
          · simp only [↓reduceIte, hA_J1, hB_M10, one_ne_zero]
            by_cases hp : p1 = 1 - cu <;> by_cases hqn : q1 = 1 - cB ∧ n = n0 <;> simp [hp, hqn]
          · intro m _ hm1; simp [hA_J1, hm1]
          · simp
        · rw [Finset.sum_eq_single m1]
          · simp only [↓reduceIte, hA_J1, hB_M11, one_ne_zero]
            by_cases hp : p1 = 1 - cu <;> by_cases hqn : q1 = 1 - cB ∧ n = n1 <;> simp [hp, hqn]
          · intro m _ hm1; simp [hA_J1, hm1]
          · simp
      · intro d _ hd
        refine Finset.sum_eq_zero fun m _ => by simp [hd]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun m _ => by simp [hc.symm]
    · simp
  -- Entry formula for `Wᴴ * ((Matrix.single r1 r2 1 ⊗ₖ Matrix.single cB cB 1) ⊗ₖ 1) * W`
  have hEntrySingle : ∀ (r1 r2 : Qubit) (p q : Path) (x y : Bus B),
      (Wᴴ * (((Matrix.single r1 r2 (1 : ℂ) ⊗ₖ Matrix.single cB cB (1 : ℂ)) ⊗ₖ
        (1 : CMatrix (Bus B) (Bus B)))) * W) (p, x) (q, y) =
      ∑ n : Bus B, star (W ((r1, cB), n) (p, x)) * W ((r2, cB), n) (q, y) := by
    intro r1 r2 p q x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single r2]
    · rw [Finset.sum_eq_single cB]
      · refine Finset.sum_congr rfl fun n _ => ?_
        congr 1
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single r1]
        · rw [Finset.sum_eq_single cB]
          · rw [Finset.sum_eq_single n]
            · simp
            · intro n' _ hn'; simp [hn']
            · simp
          · intro q1 _ hq1; refine Finset.sum_eq_zero fun n' _ => by simp [Ne.symm hq1]
          · simp
        · intro p1 _ hp1
          refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun n' _ => by simp [Ne.symm hp1]
        · simp
      · intro q2 _ hq2
        refine Finset.sum_eq_zero fun n _ => ?_
        have h0 : (∑ z : Whole (Bus B),
            star (W z (p, x)) * ((if r1 = z.1.1 ∧ r2 = r2 then (1 : ℂ) else 0) *
              (if cB = z.1.2 ∧ cB = q2 then 1 else 0) * if z.2 = n then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hq2]
        rw [h0, zero_mul]
      · simp
    · intro p2 _ hp2
      refine Finset.sum_eq_zero fun q2 _ => Finset.sum_eq_zero fun n _ => ?_
      have h0 : (∑ z : Whole (Bus B),
          star (W z (p, x)) * ((if r1 = z.1.1 ∧ r2 = p2 then (1 : ℂ) else 0) *
            (if cB = z.1.2 ∧ cB = q2 then 1 else 0) * if z.2 = n then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hp2]
      rw [h0, zero_mul]
    · simp
  have hTr0 : ∑ b : Qubit, ctx.ω.matrix (0, b) (0, b) = (2 : ℂ)⁻¹ := by
    have hEqSum : (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) = ∑ b : Qubit, ctx.ω.matrix (1, b) (1, b) :=
      Finset.sum_congr rfl fun b _ => hEqA b b
    have hTot : (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) + (∑ b : Qubit, ctx.ω.matrix (1, b) (1, b)) = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] using ctx.ω.trace_one
    rw [← hEqSum] at hTot
    have h2 : (2 : ℂ) * (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) = 1 := by linear_combination hTot
    calc (∑ b : Qubit, ctx.ω.matrix (0, b) (0, b))
        = (2 : ℂ)⁻¹ * ((2 : ℂ) * ∑ b : Qubit, ctx.ω.matrix (0, b) (0, b)) := by ring
      _ = (2 : ℂ)⁻¹ := by rw [h2, mul_one]
  -- Evaluate the 4 matrix entries `(O₁, O₂)` at `(u, j)` and `(j, u)`:
  have hO1_ju : compressedObservable ctx.ω.matrix O₁ j u = 0 := by
    have hBlk : columnBlock O₁ j u = 0 := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      change O₁ ((a, b), j) ((a', b'), u) = 0
      dsimp only [O₁, A₁]; rw [hEntrySingle cu (1 - cu)]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [hW_j, if_neg (Ne.symm (qubit_one_sub_ne' cu)), star_zero, zero_mul]
    simp [compressedObservable, hBlk]
  have hO2_uj : compressedObservable ctx.ω.matrix O₂ u j = 0 := by
    have hBlk : columnBlock O₂ u j = 0 := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      change O₂ ((a, b), u) ((a', b'), j) = 0
      dsimp only [O₂, A₂]; rw [hEntrySingle (1 - cu) cu]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [hW_u, if_neg (qubit_one_sub_ne' cu), star_zero, zero_mul]
    simp [compressedObservable, hBlk]
  have hBlk1_uj : ∀ a b a' b' : Qubit,
      columnBlock O₁ u j (a, b) (a', b') =
        if a = 0 ∧ a' = 0 ∧ b = b' then star φ0 * ψ0 else 0 := by
    intro a b a' b'
    change O₁ ((a, b), u) ((a', b'), j) = _
    dsimp only [O₁, A₁]; rw [hEntrySingle cu (1 - cu)]
    have hneCB : cB ≠ 1 - cB := Ne.symm (qubit_one_sub_ne' cB)
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single n0]
      · simp only [hW_u, hW_j, and_self, ↓reduceIte, star_mul']
        calc star α0 * star φ0 * (α0 * ψ0) = (α0 * star α0) * (star φ0 * ψ0) := by ring
          _ = star φ0 * ψ0 := by rw [hα0, one_mul]
      · intro n _ hn0; simp [hW_u, hn0]
      · simp
    · simp only [zero_ne_one, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases h0 : n = n0
      · subst h0; simp [hW_u, hW_j, hn]
      · simp [hW_u, h0]
    · simp only [one_ne_zero, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases h1 : n = n1
      · subst h1; simp [hW_u, hW_j, hn.symm]
      · simp [hW_u, h1]
    · simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single n1]
      · simp only [hW_u, hW_j, and_self, ↓reduceIte, one_ne_zero, star_mul']
        calc star α1 * star φ0 * (α1 * ψ0) = (α1 * star α1) * (star φ0 * ψ0) := by ring
          _ = star φ0 * ψ0 := by rw [hα1, one_mul]
      · intro n _ hn1; simp [hW_u, hn1]
      · simp
    all_goals
      simp only [zero_ne_one, one_ne_zero, false_and, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ => by simp [hW_u, hW_j, hneCB]
  have hBlk2_ju : ∀ a b a' b' : Qubit,
      columnBlock O₂ j u (a, b) (a', b') =
        if a = 0 ∧ a' = 0 ∧ b = b' then star ψ0 * φ0 else 0 := by
    intro a b a' b'
    change O₂ ((a, b), j) ((a', b'), u) = _
    dsimp only [O₂, A₂]; rw [hEntrySingle (1 - cu) cu]
    have hneCB : cB ≠ 1 - cB := Ne.symm (qubit_one_sub_ne' cB)
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single n0]
      · simp only [hW_u, hW_j, and_self, ↓reduceIte, star_mul']
        calc star α0 * star ψ0 * (α0 * φ0) = (α0 * star α0) * (star ψ0 * φ0) := by ring
          _ = star ψ0 * φ0 := by rw [hα0, one_mul]
      · intro n _ hn0; simp [hW_j, hn0]
      · simp
    · simp only [zero_ne_one, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases h0 : n = n0
      · subst h0; simp [hW_u, hW_j, hn]
      · simp [hW_j, h0]
    · simp only [one_ne_zero, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases h1 : n = n1
      · subst h1; simp [hW_u, hW_j, hn.symm]
      · simp [hW_j, h1]
    · simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single n1]
      · simp only [hW_u, hW_j, and_self, ↓reduceIte, one_ne_zero, star_mul']
        calc star α1 * star ψ0 * (α1 * φ0) = (α1 * star α1) * (star ψ0 * φ0) := by ring
          _ = star ψ0 * φ0 := by rw [hα1, one_mul]
      · intro n _ hn1; simp [hW_j, hn1]
      · simp
    all_goals
      simp only [zero_ne_one, one_ne_zero, false_and, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ => by simp [hW_u, hW_j, hneCB]
  have hEvalTrace : ∀ (X : PMat) (val : ℂ),
      (∀ a b a' b', X (a, b) (a', b') = if a = 0 ∧ a' = 0 ∧ b = b' then val else 0) →
      (ctx.ω.matrix * X).trace = (2 : ℂ)⁻¹ * val := by
    intro X val hX
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hX]
    rw [Fin.sum_univ_two]
    have h1 : (∑ b : Qubit, ∑ a' : Qubit, ∑ b' : Qubit,
        ctx.ω.matrix (1, b) (a', b') * if a' = 0 ∧ (1 : Qubit) = 0 ∧ b' = b then val else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by
        simp [one_ne_zero]
    rw [h1, add_zero, ← hTr0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (0 : Qubit)]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · simp
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => by simp [ha']
    · simp
  have hO1_uj : compressedObservable ctx.ω.matrix O₁ u j = (2 : ℂ)⁻¹ * (star φ0 * ψ0) :=
    hEvalTrace (columnBlock O₁ u j) (star φ0 * ψ0) hBlk1_uj
  have hO2_ju : compressedObservable ctx.ω.matrix O₂ j u = (2 : ℂ)⁻¹ * (star ψ0 * φ0) :=
    hEvalTrace (columnBlock O₂ j u) (star ψ0 * φ0) hBlk2_ju
  have hMinor :
      compressedObservable ctx.ω.matrix O₁ u j * compressedObservable ctx.ω.matrix O₂ j u -
      compressedObservable ctx.ω.matrix O₁ j u * compressedObservable ctx.ω.matrix O₂ u j ≠ 0 := by
    rw [hO1_uj, hO2_ju, hO1_ju, hO2_uj, mul_zero, sub_zero]
    have hVal : (2 : ℂ)⁻¹ * (star φ0 * ψ0) * ((2 : ℂ)⁻¹ * (star ψ0 * φ0)) = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by
      calc (2 : ℂ)⁻¹ * (star φ0 * ψ0) * ((2 : ℂ)⁻¹ * (star ψ0 * φ0))
          = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ((φ0 * star φ0) * (ψ0 * star ψ0)) := by ring
        _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by rw [hφ0, hψ0, mul_one, mul_one]
    rw [hVal]
    exact mul_ne_zero (inv_ne_zero two_ne_zero) (inv_ne_zero two_ne_zero)
  exact r3_3B3_no_terminal_of_two_obs_minor ctx H hDiag hNe hKern O₁ O₂ hO₁ hO₂ hju.symm hju hMinor

end Law3OppositeSiteSamePair

/-! ## Section 5: Law 4 — Unconditional `|B| = 2` Whole-Word Closure (`ZERO hSliceA`, `ZERO Callbacks`) -/

section Law4CardBTwoClosure

/-- When `Fintype.card B = 2`, any two distinct elements `x ≠ y` in the same sector `x.1 = y.1`
exhaust that entire order sector `{z : Bus B | z.1 = x.1}`! -/
private lemma cardB_two_sector_exhaust (hCardB : Fintype.card B = 2)
    {x y : Bus B} (hxy : x ≠ y) (hSec : x.1 = y.1) :
    ∀ z : Bus B, z.1 = x.1 ↔ z = x ∨ z = y := by
  have hNeB : x.2 ≠ y.2 := fun hb => hxy (Prod.ext hSec hb)
  have hAllB : ∀ b : B, b = x.2 ∨ b = y.2 := by
    have hCardPair : ({x.2, y.2} : Finset B).card = 2 := Finset.card_pair hNeB
    have hEqUniv : ({x.2, y.2} : Finset B) = Finset.univ :=
      Finset.eq_univ_of_card _ (hCardPair.trans hCardB.symm)
    intro b
    have hb : b ∈ ({x.2, y.2} : Finset B) := hEqUniv.symm ▸ Finset.mem_univ b
    simpa using hb
  intro z
  constructor
  · intro hz
    rcases hAllB z.2 with h1 | h2
    · exact Or.inl (Prod.ext hz h1)
    · exact Or.inr (Prod.ext (hz.trans hSec) h2)
  · rintro (rfl | rfl)
    · rfl
    · exact hSec.symm

/-- Any unitary gate `U` whose output labels determine input order sectors (`U (p, k) (q, l) ≠ 0 → l.1 = f k`)
conjugates `outputOrderSign Prod.fst` to a pure bus-diagonal sign matrix! -/
private lemma conj_orderSign_of_sector_determined (U : Gate B) (hUr : U * Uᴴ = 1)
    (f : Bus B → Qubit) (hDet : ∀ p q k l, U (p, k) (q, l) ≠ 0 → l.1 = f k) :
    U * outputOrderSign Prod.fst * Uᴴ =
      Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then (1 : ℂ) else -1) := by
  ext ⟨p1, k1⟩ ⟨p2, k2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outputOrderSign, Matrix.diagonal_apply]
  have hStep :
      (∑ z : Whole (Bus B),
        (∑ w : Whole (Bus B), U (p1, k1) w *
          if w = z then (if w.2.1 = 0 then (1 : ℂ) else -1) else 0) *
        star (U (p2, k2) z)) =
      (if f k1 = 0 then (1 : ℂ) else -1) *
        ∑ z : Whole (Bus B), U (p1, k1) z * star (U (p2, k2) z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte]
      by_cases hU0 : U (p1, k1) z = 0
      · simp [hU0]
      · have hfz : z.2.1 = f k1 := hDet p1 z.1 k1 z.2 hU0
        rw [hfz]; ring
    · intro w _ hw; simp [hw]
    · simp
  rw [hStep]
  have hUU : ∑ z : Whole (Bus B), U (p1, k1) z * star (U (p2, k2) z) =
      if (p1, k1) = (p2, k2) then (1 : ℂ) else 0 := by
    have h := congrFun (congrFun hUr (p1, k1)) (p2, k2)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  rw [hUU]
  by_cases hEq : (p1, k1) = (p2, k2) <;> simp [hEq]

private lemma localLiftB_unitary_left (h : SiteGate B)
    (hL : (localLiftB h)ᴴ * localLiftB h = 1) : hᴴ * h = 1 := by
  ext ⟨b1, m1⟩ ⟨b2, m2⟩
  have he := congrFun (congrFun hL ((0, b1), m1)) ((0, b2), m2)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at he ⊢
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] at he
  simp only [localLiftB_apply, ↓reduceIte, one_ne_zero, star_zero,
    zero_mul, Finset.sum_const_zero, add_zero] at he
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
  simpa using he

/-- On `Fintype.card B = 2`, EVERY split gate `g` (whether `siteA` or `siteB`) preserves order
sectors globally up to a sector map `τ : Qubit → Qubit`! -/
private lemma splitGate_sectorPreserving_of_cardB_two
    (hCardB : Fintype.card B = 2) (g : SiteGate B) (hgr : g * gᴴ = 1)
    {u j m0 m1 : Bus B} {cu : Qubit} {φ0 φ1 ψ0 ψ1 : ℂ}
    (hju : j ≠ u) (hm : m0 ≠ m1) (hSecU : u.1 = j.1) (hSecM : m0.1 = m1.1)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hColU0 : ∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    ∃ τ : Qubit → Qubit, ∀ c k a l, g (c, k) (a, l) ≠ 0 → l.1 = τ k.1 := by
  let τ : Qubit → Qubit := fun q => if q = m0.1 then u.1 else 1 - u.1
  refine ⟨τ, fun c k a l hNz => ?_⟩
  have hRowZ := splitOrLocal_split_row_zero_other g hgr hφ0 hφ1 hψ0 hψ1 hColU0 hColU1 hColJ0 hColJ1
  have hExM := cardB_two_sector_exhaust hCardB hm hSecM
  have hExU := cardB_two_sector_exhaust hCardB hju.symm hSecU
  by_cases hk : k.1 = m0.1
  · simp only [τ, hk, ↓reduceIte]
    have hkm : k = m0 ∨ k = m1 := (hExM k).mp hk
    have hlu : l = u ∨ l = j := by
      by_contra hNot; push_neg at hNot
      exact hNz (hRowZ c k a l hkm hNot.1 hNot.2)
    exact (hExU l).mpr hlu
  · simp only [τ, hk, ↓reduceIte]
    have hlu : l ≠ u ∧ l ≠ j := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h
        have hkm : k = m0 ∨ k = m1 := by
          fin_cases a
          · by_contra hNot; push_neg at hNot; exact hNz (by simp [hColU0 c k, hNot.1])
          · by_contra hNot; push_neg at hNot; exact hNz (by simp [hColU1 c k, hNot.2])
        exact hk ((hExM k).mpr hkm)
      · subst h
        have hkm : k = m0 ∨ k = m1 := by
          fin_cases a
          · by_contra hNot; push_neg at hNot; exact hNz (by simp [hColJ0 c k, hNot.1])
          · by_contra hNot; push_neg at hNot; exact hNz (by simp [hColJ1 c k, hNot.2])
        exact hk ((hExM k).mpr hkm)
    have hlne : l.1 ≠ u.1 := fun h => by
      rcases (hExU l).mp h with rfl | rfl
      · exact hlu.1 rfl
      · exact hlu.2 rfl
    rcases qubit_eq_or_one_sub u.1 l.1 with h1 | h2
    · exact (hlne h1).elim
    · exact h2

/-- On `Fintype.card B = 2`, any bus injection `σ` mapping a whole sector `{m0, m1}` into one
sector `(σ m0).1 = (σ m1).1` preserves order sectors globally! -/
private lemma localPerm_sectorPreserving_of_cardB_two
    (hCardB : Fintype.card B = 2) {m0 m1 : Bus B} (hm : m0 ≠ m1) (hSecM : m0.1 = m1.1)
    (σ : Bus B → Bus B) (hσ : Function.Injective σ) (hPres : (σ m0).1 = (σ m1).1) :
    ∃ τ : Qubit → Qubit, ∀ k l : Bus B, k = σ l → l.1 = τ k.1 := by
  let τ : Qubit → Qubit := fun q => if q = (σ m0).1 then m0.1 else 1 - m0.1
  have hExM := cardB_two_sector_exhaust hCardB hm hSecM
  have hExS := cardB_two_sector_exhaust hCardB (fun h => hm (hσ h)) hPres
  refine ⟨τ, fun k l hkl => ?_⟩
  subst hkl
  by_cases hk : (σ l).1 = (σ m0).1
  · simp only [τ, hk, ↓reduceIte]
    rcases (hExS (σ l)).mp hk with h0 | h1
    · exact (hExM l).mpr (Or.inl (hσ h0))
    · exact (hExM l).mpr (Or.inr (hσ h1))
  · simp only [τ, hk, ↓reduceIte]
    have hlne : l.1 ≠ m0.1 := fun h => by
      rcases (hExM l).mp h with rfl | rfl
      · exact hk rfl
      · exact hk hPres.symm
    rcases qubit_eq_or_one_sub m0.1 l.1 with h1 | h2
    · exact (hlne h1).elim
    · exact h2

/-- **UNCONDITIONAL `|B| = 2` SCALAR ADJOINT ORDER REFLECTION (`ZERO hSliceA`, `ZERO Callbacks`):**
When `Fintype.card B = 2`, EVERY legal `Is3B3LegalWord ctx w` (arbitrary length!) satisfies
`∃ f : Bus B → Qubit, ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ = diag(sign f)`! -/
theorem r3_3B3_cardB_two_scalar_adjoint_order_reflection [Nonempty B]
    (hCardB : Fintype.card B = 2) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w) :
    ∃ f : Bus B → Qubit,
      ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ =
        Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then (1 : ℂ) else -1) := by
  -- Helper: check whether a word has a split letter with nonempty `Splus`
  have hGateSectorOfSplitA : ∀ (g : SiteGate B), localLiftA g ∈ ctx.G →
      ∀ (S : Set (Bus B)), IsR3SplitOrLocal g S → S.Nonempty →
      ∃ τ : Qubit → Qubit, ∀ p q k l, (localLiftA g) (p, k) (q, l) ≠ 0 → l.1 = τ k.1 := by
    intro g hg S hSplit ⟨u, hu⟩
    obtain ⟨j, cu, m0, m1, φ0, φ1, ψ0, ψ1, hju, _, hm, hφ0, hφ1, hψ0, hψ1, hOpp,
      hU0, hU1, hJ0, hJ1⟩ := hSplit.2 u hu
    obtain ⟨hSecU, hSecM⟩ := r3_3B3_splitA_preserves_order_sector ctx H hH hDiag hKern c₀ hCard
      hEqA g hg S hSplit u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hOpp hU0 hU1 hJ0 hJ1
    have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
    obtain ⟨τ, hτ⟩ := splitGate_sectorPreserving_of_cardB_two hCardB g hgr hju hm hSecU hSecM
      hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1
    refine ⟨τ, fun ⟨a1, b1⟩ ⟨a2, b2⟩ k l hNz => ?_⟩
    simp only [localLiftA_apply] at hNz
    by_cases hb : b1 = b2
    · rw [if_pos hb] at hNz; exact hτ a1 k a2 l hNz
    · rw [if_neg hb] at hNz; exact (hNz rfl).elim
  have hGateSectorOfSplitB : ∀ (h : SiteGate B), localLiftB h ∈ ctx.G →
      ∀ (S : Set (Bus B)), IsR3SplitOrLocal h S → S.Nonempty →
      ∃ τ : Qubit → Qubit, ∀ p q k l, (localLiftB h) (p, k) (q, l) ≠ 0 → l.1 = τ k.1 := by
    intro h hh S hSplit ⟨u, hu⟩
    obtain ⟨j, cu, m0, m1, φ0, φ1, ψ0, ψ1, hju, _, hm, hφ0, hφ1, hψ0, hψ1, hOpp,
      hU0, hU1, hJ0, hJ1⟩ := hSplit.2 u hu
    obtain ⟨hSecU, hSecM⟩ := r3_3B3_splitB_preserves_order_sector ctx H hH hDiag hKern c₀ hCard
      hEqB h hh S hSplit u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hOpp hU0 hU1 hJ0 hJ1
    have hhr : h * hᴴ = 1 := mul_eq_one_comm.mp (localLiftB_unitary_left h (ctx.hG_unit _ hh).1)
    obtain ⟨τ, hτ⟩ := splitGate_sectorPreserving_of_cardB_two hCardB h hhr hju hm hSecU hSecM
      hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1
    refine ⟨τ, fun ⟨a1, b1⟩ ⟨a2, b2⟩ k l hNz => ?_⟩
    simp only [localLiftB_apply] at hNz
    by_cases ha : a1 = a2
    · rw [if_pos ha] at hNz; exact hτ b1 k b2 l hNz
    · rw [if_neg ha] at hNz; exact (hNz rfl).elim
  -- Case split: does `w` contain ANY split letter (`S.Nonempty`), OR is EVERY letter local (`S = ∅`)?
  by_cases hHasSplit : ∃ ℓ ∈ w,
      (∃ g S, ℓ = LocalLetter.siteA g ∧ IsR3SplitOrLocal g S ∧ S.Nonempty) ∨
      (∃ h S, ℓ = LocalLetter.siteB h ∧ IsR3SplitOrLocal h S ∧ S.Nonempty)
  · -- Case A: Some letter in `w` splits → EVERY letter in `w` is `SectorPreserving`!
    have hLetterSector : ∀ ℓ ∈ w,
        ∃ τ : Qubit → Qubit, ∀ p q k l, ℓ.toMatrix (p, k) (q, l) ≠ 0 → l.1 = τ k.1 := by
      intro ℓ hℓ
      have hℓG : ℓ.toMatrix ∈ ctx.G := hLeg.1 ℓ hℓ
      cases ℓ with
      | siteA g =>
        obtain ⟨S, hSplit⟩ := hLeg.2.1 g hℓ
        by_cases hS : S.Nonempty
        · exact hGateSectorOfSplitA g hℓG S hSplit hS
        · have hSEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
          subst hSEmpty
          have hgr : g * gᴴ = 1 :=
            mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hℓG).1)
          obtain ⟨σ, U, hσ, hU, hCol⟩ := local_gate_extract_perm g hgr hSplit
          obtain ⟨ℓ₀, hℓ₀, hSp₀⟩ := hHasSplit
          have hℓ₀G : ℓ₀.toMatrix ∈ ctx.G := hLeg.1 ℓ₀ hℓ₀
          have hPermPres : ∃ (m0 m1 : Bus B), m0 ≠ m1 ∧ m0.1 = m1.1 ∧ (σ m0).1 = (σ m1).1 := by
            rcases hSp₀ with ⟨g₀, S₀, rfl, hSpA, ⟨u₀, hu₀⟩⟩ | ⟨h₀, S₀, rfl, hSpB, ⟨u₀, hu₀⟩⟩
            · obtain ⟨j₀, cu₀, m0, m1, φ0, φ1, ψ0, ψ1, hju₀, _, hm₀, hφ0, hφ1, hψ0, hψ1, hOpp₀,
                hU0, hU1, hJ0, hJ1⟩ := hSpA.2 u₀ hu₀
              obtain ⟨_, hSecM⟩ := r3_3B3_splitA_preserves_order_sector ctx H hH hDiag hKern
                c₀ hCard hEqA g₀ hℓ₀G S₀ hSpA u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hφ1 hψ0 hψ1 hOpp₀ hU0 hU1 hJ0 hJ1
              exact ⟨m0, m1, hm₀, hSecM, r3_3B3_localA_preserves_splitA_sector ctx H hH hDiag hKern
                c₀ hCard hEqA g₀ hℓ₀G S₀ hSpA u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hψ0 hOpp₀ hU0 hU1 hJ0 hJ1 g hℓG σ U hσ hU hCol⟩
            · obtain ⟨j₀, cu₀, m0, m1, φ0, φ1, ψ0, ψ1, hju₀, _, hm₀, hφ0, hφ1, hψ0, hψ1, hOpp₀,
                hU0, hU1, hJ0, hJ1⟩ := hSpB.2 u₀ hu₀
              obtain ⟨_, hSecM⟩ := r3_3B3_splitB_preserves_order_sector ctx H hH hDiag hKern
                c₀ hCard hEqB h₀ hℓ₀G S₀ hSpB u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hφ1 hψ0 hψ1 hOpp₀ hU0 hU1 hJ0 hJ1
              exact ⟨m0, m1, hm₀, hSecM, r3_3B3_localA_preserves_splitB_sector ctx H hH hDiag hKern
                c₀ hCard hEqB h₀ hℓ₀G S₀ hSpB u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hψ0 hOpp₀ hU0 hU1 hJ0 hJ1 g hℓG σ U hσ (fun k => (hU k).1) hCol⟩
          obtain ⟨m0, m1, hm, hSecM, hPres⟩ := hPermPres
          obtain ⟨τ, hτ⟩ := localPerm_sectorPreserving_of_cardB_two hCardB hm hSecM σ hσ hPres
          refine ⟨τ, fun ⟨a1, b1⟩ ⟨a2, b2⟩ k l hNz => ?_⟩
          simp only [LocalLetter.toMatrix, localLiftA_apply] at hNz
          by_cases hb : b1 = b2
          · rw [if_pos hb, hCol l a1 k a2] at hNz
            by_cases hkl : k = σ l
            · exact hτ k l hkl
            · rw [if_neg hkl] at hNz; exact (hNz rfl).elim
          · rw [if_neg hb] at hNz; exact (hNz rfl).elim
      | siteB h =>
        obtain ⟨S, hSplit⟩ := hLeg.2.2 h hℓ
        by_cases hS : S.Nonempty
        · exact hGateSectorOfSplitB h hℓG S hSplit hS
        · have hSEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
          subst hSEmpty
          have hhr : h * hᴴ = 1 :=
            mul_eq_one_comm.mp (localLiftB_unitary_left h (ctx.hG_unit _ hℓG).1)
          obtain ⟨σ, V, hσ, hV, hCol⟩ := local_gate_extract_perm h hhr hSplit
          obtain ⟨ℓ₀, hℓ₀, hSp₀⟩ := hHasSplit
          have hℓ₀G : ℓ₀.toMatrix ∈ ctx.G := hLeg.1 ℓ₀ hℓ₀
          have hPermPres : ∃ (m0 m1 : Bus B), m0 ≠ m1 ∧ m0.1 = m1.1 ∧ (σ m0).1 = (σ m1).1 := by
            rcases hSp₀ with ⟨g₀, S₀, rfl, hSpA, ⟨u₀, hu₀⟩⟩ | ⟨h₀, S₀, rfl, hSpB, ⟨u₀, hu₀⟩⟩
            · obtain ⟨j₀, cu₀, m0, m1, φ0, φ1, ψ0, ψ1, hju₀, _, hm₀, hφ0, hφ1, hψ0, hψ1, hOpp₀,
                hU0, hU1, hJ0, hJ1⟩ := hSpA.2 u₀ hu₀
              obtain ⟨_, hSecM⟩ := r3_3B3_splitA_preserves_order_sector ctx H hH hDiag hKern
                c₀ hCard hEqA g₀ hℓ₀G S₀ hSpA u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hφ1 hψ0 hψ1 hOpp₀ hU0 hU1 hJ0 hJ1
              exact ⟨m0, m1, hm₀, hSecM, r3_3B3_localB_preserves_splitA_sector ctx H hH hDiag hKern
                c₀ hCard hEqA g₀ hℓ₀G S₀ hSpA u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hψ0 hOpp₀ hU0 hU1 hJ0 hJ1 h hℓG σ V hσ (fun k => (hV k).1) hCol⟩
            · obtain ⟨j₀, cu₀, m0, m1, φ0, φ1, ψ0, ψ1, hju₀, _, hm₀, hφ0, hφ1, hψ0, hψ1, hOpp₀,
                hU0, hU1, hJ0, hJ1⟩ := hSpB.2 u₀ hu₀
              obtain ⟨_, hSecM⟩ := r3_3B3_splitB_preserves_order_sector ctx H hH hDiag hKern
                c₀ hCard hEqB h₀ hℓ₀G S₀ hSpB u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hφ1 hψ0 hψ1 hOpp₀ hU0 hU1 hJ0 hJ1
              exact ⟨m0, m1, hm₀, hSecM, r3_3B3_localB_preserves_splitB_sector ctx H hH hDiag hKern
                c₀ hCard hEqB h₀ hℓ₀G S₀ hSpB u₀ j₀ m0 m1 cu₀ φ0 φ1 ψ0 ψ1 hju₀ hm₀
                hφ0 hψ0 hOpp₀ hU0 hU1 hJ0 hJ1 h hℓG σ V hσ hV hCol⟩
          obtain ⟨m0, m1, hm, hSecM, hPres⟩ := hPermPres
          obtain ⟨τ, hτ⟩ := localPerm_sectorPreserving_of_cardB_two hCardB hm hSecM σ hσ hPres
          refine ⟨τ, fun ⟨a1, b1⟩ ⟨a2, b2⟩ k l hNz => ?_⟩
          simp only [LocalLetter.toMatrix, localLiftB_apply] at hNz
          by_cases ha : a1 = a2
          · rw [if_pos ha, hCol l b1 k b2] at hNz
            by_cases hkl : k = σ l
            · exact hτ k l hkl
            · rw [if_neg hkl] at hNz; exact (hNz rfl).elim
          · rw [if_neg ha] at hNz; exact (hNz rfl).elim
    -- Compose `SectorPreserving` along `w`
    have hWordSector : ∀ (s : List (LocalLetter B)),
        (∀ ℓ ∈ s, ∃ τ : Qubit → Qubit, ∀ p q k l, ℓ.toMatrix (p, k) (q, l) ≠ 0 → l.1 = τ k.1) →
        ∃ τ : Qubit → Qubit, ∀ p q k l, localCircuit s (p, k) (q, l) ≠ 0 → l.1 = τ k.1 := by
      intro s
      induction s with
      | nil =>
        intro _
        refine ⟨id, fun p q k l hNz => ?_⟩
        simp only [localCircuit, Matrix.one_apply] at hNz
        have hEq : (p, k) = (q, l) := by by_contra h; exact hNz (if_neg h)
        exact (congrArg (fun x : Whole (Bus B) => x.2.1) hEq).symm
      | cons ℓ rest ih =>
        intro hAll
        obtain ⟨τ₁, hτ₁⟩ := hAll ℓ (List.mem_cons_self ..)
        obtain ⟨τ₂, hτ₂⟩ := ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        refine ⟨τ₁ ∘ τ₂, fun p q k l hNz => ?_⟩
        simp only [localCircuit, Matrix.mul_apply] at hNz
        have hEx : ∃ z : Whole (Bus B),
            localCircuit rest (p, k) z * ℓ.toMatrix z (q, l) ≠ 0 := by
          by_contra hAll0; push_neg at hAll0
          exact hNz (Finset.sum_eq_zero fun z _ => hAll0 z)
        obtain ⟨⟨r, m⟩, hMul⟩ := hEx
        have h1 : localCircuit rest (p, k) (r, m) ≠ 0 := left_ne_zero_of_mul hMul
        have h2 : ℓ.toMatrix (r, m) (q, l) ≠ 0 := right_ne_zero_of_mul hMul
        exact (hτ₁ r q m l h2).trans (congrArg τ₁ (hτ₂ p r k m h1))
    obtain ⟨τ, hτ⟩ := hWordSector w hLetterSector
    refine ⟨fun k => τ k.1, ?_⟩
    exact conj_orderSign_of_sector_determined ctx.T (ctx.hG_unit _ ctx.hT_mem).2
      (fun k => τ k.1) (fun p q k l hNz => hτ p q k l (hTerm ▸ hNz))
  · -- Case B: EVERY letter in `w` is pure local (`S = ∅`) → `localCircuit w` is a bus-bijection!
    have hLetterLocal : ∀ ℓ ∈ w,
        ∃ σ : Bus B → Bus B, ∀ p q k l, ℓ.toMatrix (p, k) (q, l) ≠ 0 → l = σ k := by
      intro ℓ hℓ
      have hℓG : ℓ.toMatrix ∈ ctx.G := hLeg.1 ℓ hℓ
      cases ℓ with
      | siteA g =>
        obtain ⟨S, hSplit⟩ := hLeg.2.1 g hℓ
        have hSEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hNe =>
          hHasSplit ⟨LocalLetter.siteA g, hℓ, Or.inl ⟨g, S, rfl, hSplit, hNe⟩⟩
        subst hSEmpty
        have hgr : g * gᴴ = 1 :=
          mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hℓG).1)
        obtain ⟨σ, U, hσ, _, hCol⟩ := local_gate_extract_perm g hgr hSplit
        have hBij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ
        let e := Equiv.ofBijective σ hBij
        refine ⟨e.symm, fun ⟨a1, b1⟩ ⟨a2, b2⟩ k l hNz => ?_⟩
        simp only [LocalLetter.toMatrix, localLiftA_apply] at hNz
        by_cases hb : b1 = b2
        · rw [if_pos hb, hCol l a1 k a2] at hNz
          have hkl : k = σ l := by by_contra h; exact hNz (if_neg h)
          exact (e.symm_apply_eq.mpr hkl).symm
        · rw [if_neg hb] at hNz; exact (hNz rfl).elim
      | siteB h =>
        obtain ⟨S, hSplit⟩ := hLeg.2.2 h hℓ
        have hSEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hNe =>
          hHasSplit ⟨LocalLetter.siteB h, hℓ, Or.inr ⟨h, S, rfl, hSplit, hNe⟩⟩
        subst hSEmpty
        have hhr : h * hᴴ = 1 :=
          mul_eq_one_comm.mp (localLiftB_unitary_left h (ctx.hG_unit _ hℓG).1)
        obtain ⟨σ, V, hσ, _, hCol⟩ := local_gate_extract_perm h hhr hSplit
        have hBij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ
        let e := Equiv.ofBijective σ hBij
        refine ⟨e.symm, fun ⟨a1, b1⟩ ⟨a2, b2⟩ k l hNz => ?_⟩
        simp only [LocalLetter.toMatrix, localLiftB_apply] at hNz
        by_cases ha : a1 = a2
        · rw [if_pos ha, hCol l b1 k b2] at hNz
          have hkl : k = σ l := by by_contra h; exact hNz (if_neg h)
          exact (e.symm_apply_eq.mpr hkl).symm
        · rw [if_neg ha] at hNz; exact (hNz rfl).elim
    have hWordLocal : ∀ (s : List (LocalLetter B)),
        (∀ ℓ ∈ s, ∃ σ : Bus B → Bus B, ∀ p q k l, ℓ.toMatrix (p, k) (q, l) ≠ 0 → l = σ k) →
        ∃ σ : Bus B → Bus B, ∀ p q k l, localCircuit s (p, k) (q, l) ≠ 0 → l = σ k := by
      intro s
      induction s with
      | nil =>
        intro _
        refine ⟨id, fun p q k l hNz => ?_⟩
        simp only [localCircuit, Matrix.one_apply] at hNz
        have hEq : (p, k) = (q, l) := by by_contra h; exact hNz (if_neg h)
        exact (congrArg Prod.snd hEq).symm
      | cons ℓ rest ih =>
        intro hAll
        obtain ⟨σ₁, hσ₁⟩ := hAll ℓ (List.mem_cons_self ..)
        obtain ⟨σ₂, hσ₂⟩ := ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        refine ⟨σ₁ ∘ σ₂, fun p q k l hNz => ?_⟩
        simp only [localCircuit, Matrix.mul_apply] at hNz
        have hEx : ∃ z : Whole (Bus B),
            localCircuit rest (p, k) z * ℓ.toMatrix z (q, l) ≠ 0 := by
          by_contra hAll0; push_neg at hAll0
          exact hNz (Finset.sum_eq_zero fun z _ => hAll0 z)
        obtain ⟨⟨r, m⟩, hMul⟩ := hEx
        have h1 : localCircuit rest (p, k) (r, m) ≠ 0 := left_ne_zero_of_mul hMul
        have h2 : ℓ.toMatrix (r, m) (q, l) ≠ 0 := right_ne_zero_of_mul hMul
        exact (hσ₁ r q m l h2).trans (congrArg σ₁ (hσ₂ p r k m h1))
    obtain ⟨σ, hσ⟩ := hWordLocal w hLetterLocal
    refine ⟨fun k => (σ k).1, ?_⟩
    exact conj_orderSign_of_sector_determined ctx.T (ctx.hG_unit _ ctx.hT_mem).2
      (fun k => (σ k).1) (fun p q k l hNz => congrArg Prod.fst (hσ p q k l (hTerm ▸ hNz)))

/-- **UNCONDITIONAL `|B| = 2` WHOLE-WORD CLOSURE OF `V2.V.ROWS.Q.3.3B3` (`ZERO hSliceA`, `ZERO Callbacks`):**
For `Fintype.card B = 2` (`|Bus B| = 4`), discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
for EVERY legal `Is3B3LegalWord ctx w` (arbitrary length!) via Case II.5 of
`r3_3B3_saturatedOrbit_terminal_coverage_not_gie`! -/
theorem quantum_strict_b2_r3_3b3_cardB_two_not_gie [Nonempty B]
    (hCardB : Fintype.card B = 2)
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hRefl := r3_3B3_cardB_two_scalar_adjoint_order_reflection hCardB ctx H hH hDiag hKern
    c₀ hCard hEqA hEqB w hLeg hTerm
  exact r3_3B3_saturatedOrbit_terminal_coverage_not_gie m ctx H hH hDiag hNe hKern
    c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative
    (fun _ _ _ _ _ _ _ _ _ _ => Or.inr (Or.inr (Or.inr (Or.inr hRefl))))

end Law4CardBTwoClosure

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws

/-- **Short-Name Top-Level Export: Unconditional `|B| = 2` Whole-Word Closure (`ZERO hSliceA`, `ZERO Callbacks`):**
Honestly scoped to `Fintype.card B = 2` (`|Bus B| = 4`); arbitrary `|B| ≥ 3` whole-cell closure of
`3B3_C1_ZERO_PHASE_NONPPT_DIAG` remains open under `B2R3_3B3_CASEII_EXHAUSTIVE_3CELL_V1`. -/
theorem b2r3_3b3_cardB_two_not_gie {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hCardB : Fintype.card B = 2)
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r3_3b3_cardB_two_not_gie
    hCardB m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative

end SixBirdsQGGR.Verdict
